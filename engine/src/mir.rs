//! 自研中层：稳定 ID、显式边 PHI 和状态链。机器来源不参与节点身份。
use crate::pcode::Result;
mod dataflow;
mod import;
mod indirect;
mod interpret;
mod passes;
mod text;
pub mod types;
mod unflatten;
mod verify;
pub use passes::PassReport;
pub use types::{BitConst, Predicate, PureOp, Type};

macro_rules! id {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub usize);
    };
}
id!(ValueId);
id!(InstId);
id!(BlockId);
id!(EdgeId);
pub type Origins = Vec<(u64, u64)>;

#[derive(Clone, Debug)]
pub enum ValueDef {
    Parameter(usize),
    Constant(BitConst),
    Instruction { inst: InstId, result: usize },
}
#[derive(Clone, Debug)]
pub struct Value {
    pub ty: Type,
    pub def: ValueDef,
}
#[derive(Clone, Debug)]
pub enum EffectOp {
    Load {
        bits: u32,
    },
    Store,
    /// args[0] 是目标，随后为 ABI 输入；结果依序为可能被调用修改的机器值。
    Call {
        indirect: bool,
        clobbers: Vec<(String, u32)>,
    },
}
impl EffectOp {
    fn types(&self, args: &[Type]) -> Result<Vec<Type>> {
        use Type::*;
        if !matches!(args.first(), Some(Bits(32 | 64))) {
            return Err("效果地址必须为 b32/b64".into());
        }
        let mut results = match self {
            Self::Load { bits } if args.len() == 1 && *bits > 0 && bits % 8 == 0 => vec![Bits(*bits)],
            Self::Store if matches!(args, [_,Bits(n)] if *n>0 && n%8==0) => vec![],
            Self::Call { clobbers, .. } if args.iter().all(|ty| matches!(ty, Bits(_))) && clobbers.iter().all(|(_, n)| *n > 0) => {
                clobbers.iter().map(|(_, w)| Bits(*w)).collect()
            }
            _ => return Err("非法访存或调用契约".into()),
        };
        results.push(State);
        Ok(results)
    }
}
#[derive(Clone, Debug)]
pub enum InstKind {
    Phi { incoming: Vec<(EdgeId, ValueId)> },
    Pure { op: PureOp, args: Vec<ValueId> },
    Effect { op: EffectOp, state: ValueId, args: Vec<ValueId> },
}
#[derive(Clone, Debug)]
pub struct Inst {
    pub kind: InstKind,
    pub results: Vec<ValueId>,
    pub origins: Origins,
}
#[derive(Clone, Debug)]
pub struct Edge {
    pub from: BlockId,
    pub to: BlockId,
}
#[derive(Clone, Debug)]
pub enum Terminator {
    Jump { edge: EdgeId, state: ValueId },
    Branch { condition: ValueId, yes: EdgeId, no: EdgeId, state: ValueId },
    Switch { index: ValueId, cases: Vec<(BitConst, EdgeId)>, default: EdgeId, state: ValueId },
    Return { value: ValueId, state: ValueId },
    ResidualExit { selector: ValueId, state: ValueId },
}
impl Terminator {
    pub fn edges(&self) -> Vec<EdgeId> {
        match self {
            Self::Jump { edge, .. } => vec![*edge],
            Self::Branch { yes, no, .. } => vec![*yes, *no],
            Self::Switch { cases, default, .. } => cases.iter().map(|(_, e)| *e).chain([*default]).collect(),
            _ => vec![],
        }
    }
    pub fn state(&self) -> ValueId {
        match self {
            Self::Jump { state, .. }
            | Self::Branch { state, .. }
            | Self::Switch { state, .. }
            | Self::Return { state, .. }
            | Self::ResidualExit { state, .. } => *state,
        }
    }
    pub fn values(&self) -> Vec<ValueId> {
        let mut out = vec![self.state()];
        match self {
            Self::Branch { condition, .. } => out.push(*condition),
            Self::Switch { index, .. } => out.push(*index),
            Self::Return { value, .. } => out.push(*value),
            Self::ResidualExit { selector, .. } => out.push(*selector),
            _ => {}
        }
        out
    }
}
#[derive(Clone, Debug)]
pub struct Block {
    pub phis: Vec<InstId>,
    pub body: Vec<InstId>,
    pub terminator: Option<Terminator>,
    pub origins: Origins,
}
#[derive(Clone, Debug)]
pub struct Parameter {
    pub name: String,
    pub value: ValueId,
}
#[derive(Clone, Debug)]
pub struct MirFunction {
    pub name: String,
    pub entry: BlockId,
    pub parameters: Vec<Parameter>,
    pub return_bits: u32,
    pub blocks: Vec<Block>,
    pub edges: Vec<Edge>,
    pub insts: Vec<Option<Inst>>,
    pub values: Vec<Value>,
    pub revision: u64,
}

impl MirFunction {
    pub fn new(name: String, return_bits: u32) -> Self {
        Self {
            name,
            entry: BlockId(0),
            parameters: Vec::new(),
            return_bits,
            blocks: Vec::new(),
            edges: Vec::new(),
            insts: Vec::new(),
            values: Vec::new(),
            revision: 0,
        }
    }
    pub fn parameter(&mut self, name: String, ty: Type) -> ValueId {
        let id = ValueId(self.values.len());
        self.values.push(Value { ty, def: ValueDef::Parameter(self.parameters.len()) });
        self.parameters.push(Parameter { name, value: id });
        id
    }
    pub fn constant(&mut self, value: BitConst) -> ValueId {
        if let Some(i) = self.values.iter().position(|v| matches!(&v.def, ValueDef::Constant(c) if c == &value)) {
            return ValueId(i);
        }
        let id = ValueId(self.values.len());
        self.values.push(Value { ty: Type::Bits(value.width), def: ValueDef::Constant(value) });
        id
    }
    pub fn block(&mut self, origins: Origins) -> BlockId {
        let id = BlockId(self.blocks.len());
        self.blocks.push(Block { phis: vec![], body: vec![], terminator: None, origins });
        id
    }
    pub fn edge(&mut self, from: BlockId, to: BlockId) -> EdgeId {
        let id = EdgeId(self.edges.len());
        self.edges.push(Edge { from, to });
        id
    }
    pub fn emit(&mut self, block: BlockId, op: PureOp, args: Vec<ValueId>) -> Result<ValueId> {
        let ty = op.result_type(&args.iter().map(|v| self.values[v.0].ty.clone()).collect::<Vec<_>>())?;
        Ok(self.insert(block, InstKind::Pure { op, args }, ty, false))
    }
    pub fn phi(&mut self, block: BlockId, ty: Type) -> ValueId {
        self.insert(block, InstKind::Phi { incoming: vec![] }, ty, true)
    }
    pub fn effect(&mut self, block: BlockId, op: EffectOp, state: ValueId, args: Vec<ValueId>) -> Result<Vec<ValueId>> {
        if self.values[state.0].ty != Type::State {
            return Err("效果缺少 State".into());
        }
        let types = op.types(&args.iter().map(|v| self.values[v.0].ty.clone()).collect::<Vec<_>>())?;
        let id = InstId(self.insts.len());
        let results: Vec<_> = types
            .into_iter()
            .enumerate()
            .map(|(result, ty)| {
                let v = ValueId(self.values.len());
                self.values.push(Value { ty, def: ValueDef::Instruction { inst: id, result } });
                v
            })
            .collect();
        self.insts.push(Some(Inst {
            kind: InstKind::Effect { op, state, args },
            results: results.clone(),
            origins: self.blocks[block.0].origins.clone(),
        }));
        self.blocks[block.0].body.push(id);
        self.revision += 1;
        Ok(results)
    }
    fn insert(&mut self, block: BlockId, kind: InstKind, ty: Type, phi: bool) -> ValueId {
        let id = InstId(self.insts.len());
        let value = ValueId(self.values.len());
        self.values.push(Value { ty, def: ValueDef::Instruction { inst: id, result: 0 } });
        self.insts.push(Some(Inst { kind, results: vec![value], origins: self.blocks[block.0].origins.clone() }));
        if phi {
            self.blocks[block.0].phis.push(id);
        } else {
            self.blocks[block.0].body.push(id);
        }
        self.revision += 1;
        value
    }
    pub fn set_phi(&mut self, value: ValueId, incoming: Vec<(EdgeId, ValueId)>) {
        let ValueDef::Instruction { inst, .. } = self.values[value.0].def else { panic!("不是 PHI") };
        self.insts[inst.0].as_mut().unwrap().kind = InstKind::Phi { incoming };
        self.revision += 1;
    }
    pub fn replace_uses(&mut self, old: ValueId, new: ValueId) {
        assert_eq!(self.values[old.0].ty, self.values[new.0].ty);
        let replace = |v: &mut ValueId| {
            if *v == old {
                *v = new;
            }
        };
        for inst in self.insts.iter_mut().flatten() {
            match &mut inst.kind {
                InstKind::Phi { incoming } => incoming.iter_mut().for_each(|(_, v)| replace(v)),
                InstKind::Pure { args, .. } => args.iter_mut().for_each(replace),
                InstKind::Effect { args, state, .. } => {
                    replace(state);
                    args.iter_mut().for_each(replace);
                }
            }
        }
        for b in &mut self.blocks {
            if let Some(t) = &mut b.terminator {
                match t {
                    Terminator::Jump { state, .. } => replace(state),
                    Terminator::Branch { condition, state, .. } => {
                        replace(condition);
                        replace(state);
                    }
                    Terminator::Switch { index, state, .. } => {
                        replace(index);
                        replace(state);
                    }
                    Terminator::Return { value, state } => {
                        replace(value);
                        replace(state);
                    }
                    Terminator::ResidualExit { selector, state } => {
                        replace(selector);
                        replace(state);
                    }
                }
            }
        }
        self.revision += 1;
    }
    pub fn constant_value(&self, v: ValueId) -> Option<&BitConst> {
        if let ValueDef::Constant(c) = &self.values[v.0].def { Some(c) } else { None }
    }
    pub fn bits(&self, v: ValueId) -> u32 {
        if let Type::Bits(n) = self.values[v.0].ty { n } else { panic!("不是数据值") }
    }
}
