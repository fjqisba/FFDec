//! 普通机器函数的原生前端。一个块只有一个机器终结式；调用留在正文中。
use crate::{
    disasm::Architecture,
    image::BinaryImage,
    mir::*,
    pcode::{ContextDatabase, Opcode, PcodeLifter, PcodeOp, Result, Varnode},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque},
    fmt::Write,
    fs,
    path::Path,
    rc::Rc,
};
mod lift;
pub(crate) mod object;

struct MachineInst {
    pc: u64,
    text: String,
    ops: Vec<PcodeOp>,
    next: u64,
}
struct NativeBlock {
    code: Vec<MachineInst>,
    successors: Vec<u64>,
}

pub struct NativeFunction {
    pub entry: u64,
    pub end: Option<u64>,
    pub instruction_count: usize,
    pub op_count: usize,
    blocks: BTreeMap<u64, NativeBlock>,
    lifter: Rc<PcodeLifter>,
    elf: bool,
}

impl NativeFunction {
    pub fn decode(image: &BinaryImage, entry: u64, end: Option<u64>) -> Result<Self> {
        let (cs, lifter) = image.decoders(entry)?;
        Self::decode_with(image, entry, end, &cs, lifter)
    }

    pub(crate) fn decode_with(
        image: &BinaryImage,
        entry: u64,
        end: Option<u64>,
        cs: &capstone::Capstone,
        lifter: Rc<PcodeLifter>,
    ) -> Result<Self> {
        let arch = lifter.architecture;
        let entry = if arch == Architecture::Thumb { entry & !1 } else { entry };
        let mut ctx = ContextDatabase::new(lifter.specification());
        let mut decoded = BTreeMap::new();
        let mut leaders = BTreeSet::from([entry]);
        let mut work = VecDeque::from([entry]);
        let mut op_count = 0;
        loop {
            while let Some(mut pc) = work.pop_front() {
                while !decoded.contains_key(&pc) {
                    if matches!(arch, Architecture::Arm64 | Architecture::Arm) && pc % 4 != 0 || arch == Architecture::Thumb && pc % 2 != 0
                    {
                        return Err(format!("{arch:?} 未对齐目标 {pc:#x}").into());
                    }
                    let data = image.code(pc)?;
                    let list = cs.disasm_count(data, pc, 1)?;
                    let ins = list.iter().next().ok_or_else(|| format!("解码失败 {pc:#x}"))?;
                    let next = pc.checked_add(ins.bytes().len() as u64).ok_or("指令地址溢出")?;
                    if end.is_some_and(|last| next > last) {
                        return Err(format!("指令越过函数边界 {pc:#x}").into());
                    }
                    let mut ops = vec![];
                    for lifted in lifter.lift(ins.bytes(), pc, &ctx.context_at(pc)).map_err(|e| format!("Lift {pc:#x}: {e}"))? {
                        if lifted.decoded.len() != ins.bytes().len() {
                            return Err(format!("解码长度不一致 {pc:#x}").into());
                        }
                        ctx.apply(&lifted.decoded);
                        ops.extend(lifted.pcode.ops);
                    }
                    op_count += ops.len();
                    let mut succ = vec![];
                    let mut stop = false;
                    let mut fall = true;
                    for (i, op) in ops.iter().enumerate() {
                        // x86 CMOV 的 SLEIGH 用跳至 inst_next 跳过剩余赋值，不是函数级条件分支。
                        if op.opcode == Opcode::CBranch && !op.inputs[0].is_constant() && i + 1 < ops.len() && op.inputs[0].offset == next {
                            continue;
                        }
                        match op.opcode {
                            Opcode::Branch | Opcode::CBranch if !op.inputs[0].is_constant() => {
                                stop = true;
                                succ.push(op.inputs[0].offset);
                                fall = op.opcode == Opcode::CBranch;
                            }
                            Opcode::Return | Opcode::BranchInd => {
                                stop = true;
                                fall = false;
                            }
                            _ => {}
                        }
                    }
                    if fall {
                        succ.push(next);
                    }
                    if end == Some(next) && fall {
                        stop = true;
                    }
                    if stop {
                        for &to in &succ {
                            if end.is_none_or(|last| entry <= to && to < last) && image.code(to).is_ok() && leaders.insert(to) {
                                work.push_back(to);
                            }
                        }
                    }
                    let text = format!("{} {}", ins.mnemonic().unwrap_or("?"), ins.op_str().unwrap_or(""));
                    decoded.insert(pc, (MachineInst { pc, text, ops, next }, succ, stop));
                    if stop {
                        break;
                    }
                    pc = next;
                }
            }
            let instruction_count = decoded.len();
            let mut blocks = BTreeMap::new();
            let mut current = None;
            let mut prev = 0;
            for (pc, (ins, succ, stop)) in decoded {
                if prev > pc {
                    return Err(format!("重叠指令 {pc:#x}，不合并不同解码流").into());
                }
                prev = ins.next;
                if leaders.contains(&pc) || current.is_none() {
                    current = Some(pc);
                }
                let b = blocks.entry(current.unwrap()).or_insert_with(|| NativeBlock { code: vec![], successors: vec![] });
                b.code.push(ins);
                b.successors = succ;
                if stop {
                    current = None
                }
            }
            let mut code =
                Self { entry, end, instruction_count, op_count, blocks, lifter: lifter.clone(), elf: matches!(image, BinaryImage::Elf(_)) };
            // 先按直接边构图。只有函数范围有证据时才从 RELATIVE 表扩展，并在每轮新边后重建 SSA。
            let (BinaryImage::Elf(elf), Some(limit), Architecture::Arm64) = (image, end, arch) else { return Ok(code) };
            let unresolved = |b: &NativeBlock| {
                b.successors.is_empty() && b.code.last().and_then(|i| i.ops.last()).is_some_and(|op| op.opcode == Opcode::BranchInd)
            };
            if !code.blocks.values().any(unresolved) {
                return Ok(code);
            }
            let ir = code.lift_mir(32)?;
            let mut changed = false;
            for (pc, choice) in ir.indirect_edges(elf) {
                let Some(block) = code.blocks.get_mut(&pc).filter(|b| unresolved(b)) else { continue };
                for target in choice.targets {
                    if target % 4 != 0 || !(entry..limit).contains(&target) || image.code(target).is_err() {
                        continue;
                    }
                    if block.successors.contains(&target) {
                        continue;
                    }
                    changed = true;
                    block.successors.push(target);
                    if leaders.insert(target) {
                        work.push_back(target);
                    }
                }
            }
            if !changed {
                return Ok(code);
            }
            // 搬回已提升的机器指令，保留旧边；新落点可能把已有基本块一分为二。
            decoded = BTreeMap::new();
            for (_, mut b) in code.blocks {
                let last = b.code.pop().unwrap();
                // 新落点位于旧块中部时，前半块必须保留顺序边。
                for inst in b.code {
                    let next = inst.next;
                    decoded.insert(inst.pc, (inst, vec![next], false));
                }
                decoded.insert(last.pc, (last, b.successors, true));
            }
        }
    }

    pub fn counts(&self) -> (usize, usize) {
        (self.blocks.len(), self.blocks.values().map(|b| b.successors.iter().filter(|to| self.blocks.contains_key(to)).count()).sum())
    }
    pub fn dot(&self) -> String {
        let mut dot = String::from(HEADER);
        for (&pc, b) in &self.blocks {
            let mut label = format!("{pc:#x}\\l");
            for i in &b.code {
                write!(label, "{:x}  {}\\l", i.pc, i.text.replace('"', "'")).unwrap();
            }
            writeln!(dot, "  n{pc:x} [label=\"{label}\"];").unwrap();
            for (i, to) in b.successors.iter().enumerate() {
                let arm = if b.code.last().unwrap().ops.last().is_some_and(|p| p.opcode == Opcode::BranchInd) {
                    "RELA candidate"
                } else if b.successors.len() == 2 {
                    if i == 0 { "true" } else { "false" }
                } else {
                    ""
                };
                if !self.blocks.contains_key(to) {
                    writeln!(dot, "  n{to:x} [label=\"external {to:#x}\"];").unwrap();
                }
                writeln!(dot, "  n{pc:x} -> n{to:x} [label=\"{arm}\"];").unwrap();
            }
        }
        dot + "}\n"
    }
}

const HEADER: &str = "digraph Native {\n  node [shape=box,fontname=\"Consolas\",fontsize=11];\n  graph [ranksep=0.35,nodesep=0.3];\n";

#[cfg(test)]
#[test]
fn conditional_store_is_not_speculated() {
    let lifter = PcodeLifter::new(Architecture::Arm64).unwrap();
    let spec = lifter.specification();
    let x = spec.register_varnode(spec.register("x0").unwrap().id).unwrap();
    let ram = Varnode::constant(usize::from(spec.default_space()) as u64, 4);
    let saved = Varnode::new(spec.space("unique").unwrap().id, 0, 8);
    let ops = vec![
        PcodeOp::new(Opcode::Copy, Some(saved), vec![x]),
        PcodeOp::new(Opcode::CBranch, None, vec![Varnode::constant(2, 4), x]),
        PcodeOp::new(Opcode::Store, None, vec![ram, Varnode::constant(0x1000, 8), saved]),
        PcodeOp::new(Opcode::Return, None, vec![x]),
    ];
    let inst = MachineInst { pc: 4, text: "conditional store".into(), ops, next: 8 };
    let func = NativeFunction {
        entry: 4,
        end: Some(8),
        instruction_count: 1,
        op_count: 4,
        blocks: BTreeMap::from([(4, NativeBlock { code: vec![inst], successors: vec![] })]),
        lifter: Rc::new(lifter),
        elf: true,
    };
    let f = func.lift_mir(32).unwrap();
    let (mut opt, _) = f.recover_dispatch().unwrap();
    opt.optimize().unwrap();
    for m in [&f, &opt] {
        assert_eq!(m.evaluate(&[BitConst::new(64, 1)]).unwrap().as_u128(), Some(1));
        let error = m.evaluate_with(&[BitConst::zero(64)], |_, _, _| Err("store fault".into())).unwrap_err();
        assert_eq!(error.to_string(), "store fault");
    }
}

pub fn write_graph(dir: &Path, stem: &str, dot: &str) -> Result<()> {
    fs::write(dir.join(format!("{stem}.dot")), dot)?;
    let svg = graphviz_pure::render_dot(dot, "dot", "svg")?.into_output();
    fs::write(dir.join(format!("{stem}.svg")), svg)?;
    Ok(())
}

impl MirFunction {
    pub fn native_dot(&self) -> String {
        let mut dot = String::from(HEADER);
        for (i, b) in self.blocks.iter().enumerate() {
            let mut label = format!("bb{i}");
            if let Some((va, _)) = b.origins.first() {
                write!(label, "  {va:#x}").unwrap();
            }
            for id in &b.body {
                let ins = self.insts[id.0].as_ref().unwrap();
                match &ins.kind {
                    InstKind::Effect { op, .. } => write!(
                        label,
                        "\\l{:#x}  {}",
                        ins.origins.first().map_or(0, |o| o.0),
                        match op {
                            EffectOp::Load { .. } => "load",
                            EffectOp::Store => "store",
                            EffectOp::Call { indirect: true, .. } => "call_indirect",
                            _ => "call",
                        }
                    )
                    .unwrap(),
                    InstKind::Pure { .. } => {}
                    _ => {}
                }
            }
            let t = b.terminator.as_ref().unwrap();
            let term = match t {
                Terminator::Jump { .. } => "jump",
                Terminator::Branch { .. } => "branch",
                Terminator::Return { .. } => "return",
                Terminator::Switch { .. } => "switch",
                Terminator::ResidualExit { .. } => "residual",
            };
            let color = match t {
                Terminator::Return { .. } => "#d1fae5",
                Terminator::Branch { .. } => "#fef3c7",
                Terminator::ResidualExit { .. } => "#fee2e2",
                _ => "#eff6ff",
            };
            if let Terminator::Branch { condition, .. } = t {
                write!(label, "\\l%{}", condition.0).unwrap();
            }
            writeln!(dot, "  b{i} [style=\"filled,rounded\",fillcolor=\"{color}\",label=\"{label}\\l{term}\\l\"];").unwrap();
            for e in t.edges() {
                let arm = match t {
                    Terminator::Branch { yes, .. } if *yes == e => "true".into(),
                    Terminator::Branch { .. } => "false".into(),
                    Terminator::Switch { cases, .. } => {
                        cases.iter().find(|(_, id)| *id == e).map_or_else(|| "default".into(), |(key, _)| key.hex())
                    }
                    _ => String::new(),
                };
                writeln!(dot, "  b{i} -> b{} [label=\"e{} {arm}\"];", self.edges[e.0].to.0, e.0).unwrap();
            }
        }
        dot + "}\n"
    }
}
