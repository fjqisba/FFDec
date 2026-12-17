//! Handler 摘要是构造期输入；Memory 在这里明确解释为块入口 cell，而非真实加载。
use super::*;
use crate::{
    Expr, PcodeFunction,
    pcode::{Opcode::*, Varnode},
    pcode_function::Terminator as OldTerm,
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    rc::Rc,
};
// 当前 Handler 的两个私有空间分别使用栈相对偏移和工作槽偏移。
// 以写入端点分区：同一 cell 内的字节总是一起定义，因此窄读无须切碎整值。
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Cell {
    space: usize,
    start: i128,
    end: i128,
}
type Env = BTreeMap<Cell, ValueId>;

impl Cell {
    fn new(v: Varnode) -> Result<Self> {
        let start = v.offset as i64 as i128;
        let end = start + v.size as i128;
        if v.size == 0 || v.size > (u32::MAX / 8) as usize || end > i64::MAX as i128 + 1 {
            return Err(format!("非法 MIR 存储区间 {v:?}").into());
        }
        Ok(Self { space: v.space.into(), start, end })
    }

    fn bits(self) -> u32 {
        ((self.end - self.start) * 8) as u32
    }

    fn pieces(self, cuts: &BTreeSet<(usize, i128)>) -> impl Iterator<Item = Self> + '_ {
        let mut start = self.start;
        cuts.range((self.space, start + 1)..=(self.space, self.end)).map(move |&(_, end)| {
            let piece = Self { start, end, ..self };
            start = end;
            piece
        })
    }

    fn read(self, f: &mut MirFunction, b: BlockId, env: &Env) -> Result<ValueId> {
        let mut at = self.start;
        let mut result = None;
        while at < self.end {
            let probe = Self { start: at, end: i128::MAX, ..self };
            let (&cell, &v) = env
                .range(..=probe)
                .next_back()
                .filter(|(c, _)| c.space == self.space && c.end > at)
                .ok_or_else(|| format!("bb{} 缺少入口定义 {self:?}，偏移 {at}", b.0))?;
            let part = Self { start: at, end: cell.end.min(self.end), ..self };
            let high = part.extract(f, b, cell, v)?;
            result = Some(match result {
                Some(low) => f.emit(b, PureOp::Concat, vec![high, low])?,
                None => high,
            });
            at = part.end;
        }
        Ok(result.unwrap())
    }

    fn extract(self, f: &mut MirFunction, b: BlockId, whole: Self, v: ValueId) -> Result<ValueId> {
        if self == whole {
            return Ok(v);
        }
        let offset = ((self.start - whole.start) * 8) as u32;
        f.emit(b, PureOp::Extract { offset, bits: self.bits() }, vec![v])
    }
}

// 只遍历一次共享子图。这里的 Memory 只表示块入口绑定，动态访存不在此处猜测。
fn scan(root: &Expr, regs: &mut HashMap<Varnode, bool>, reads: &mut BTreeSet<Cell>) -> Result<()> {
    let mut todo = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(e) = todo.pop() {
        if !seen.insert(std::ptr::from_ref(e)) {
            continue;
        }
        match e {
            Expr::Memory { space, address, size } => {
                let at = address.as_const().ok_or("块入口 cell 不是常量偏移")? as u64;
                reads.insert(Cell::new(Varnode::new(*space, at, *size))?);
            }
            Expr::Input(v) => {
                regs.entry(*v).or_insert(false);
            }
            Expr::FlagInput(v) => {
                regs.insert(*v, true);
            }
            _ => e.children(|c| todo.push(c)),
        }
    }
    Ok(())
}

// 已知完整 CFG 时，用迭代支配边界放置活跃数据 Phi。下标与 BlockId 一致，0 是合成入口。
fn place_phis(pred: &[Vec<usize>], defs: &[BTreeSet<Cell>], live: &mut [BTreeSet<Cell>]) -> Result<(Vec<usize>, Vec<BTreeSet<Cell>>)> {
    let n = pred.len();
    let mut dom = vec![(0..n).collect::<BTreeSet<_>>(); n];
    dom[0] = BTreeSet::from([0]);
    loop {
        let mut changed = false;
        for b in 1..n {
            let mut next = dom[*pred[b].first().ok_or("无前驱的 Handler 块")?].clone();
            for &p in &pred[b][1..] {
                next.retain(|i| dom[p].contains(i));
            }
            next.insert(b);
            if next != dom[b] {
                dom[b] = next;
                changed = true;
            }
            // 正文每个 RHS 只读块入口，def 只能杀死后继的需求。
            for &p in &pred[b] {
                let add: Vec<_> = live[b].difference(&defs[p]).copied().collect();
                let before = live[p].len();
                live[p].extend(add);
                changed |= live[p].len() != before;
            }
        }
        if !changed {
            break;
        }
    }
    if let Some(cell) = live[0].first() {
        return Err(format!("MIR 入口缺少定义 {cell:?}").into());
    }
    let mut idom = vec![0; n];
    for b in 1..n {
        idom[b] = *dom[b].iter().filter(|&&i| i != b).max_by_key(|&&i| dom[i].len()).ok_or("缺少直接支配块")?;
        if dom[idom[b]].len() >= dom[b].len() {
            return Err("Handler 图含不可达块".into());
        }
    }
    let mut frontier = vec![BTreeSet::new(); n];
    for b in 1..n {
        if pred[b].len() < 2 {
            continue;
        }
        for &p in &pred[b] {
            let mut runner = p;
            while runner != idom[b] {
                frontier[runner].insert(b);
                runner = idom[runner];
            }
        }
    }
    let mut phis = vec![BTreeSet::new(); n];
    let mut work: Vec<_> = defs.iter().enumerate().flat_map(|(b, set)| set.iter().map(move |&c| (b, c))).collect();
    while let Some((b, c)) = work.pop() {
        for &join in &frontier[b] {
            if live[join].contains(&c) && phis[join].insert(c) && !defs[join].contains(&c) {
                work.push((join, c));
            }
        }
    }
    Ok((idom, phis))
}
fn term_value(t: &OldTerm) -> Option<&Rc<Expr>> {
    match t {
        OldTerm::Return(v)
        | OldTerm::Switch { vip: v, .. }
        | OldTerm::IndexedSwitch { index: v, .. }
        | OldTerm::Branch { condition: v, .. } => Some(v),
        _ => None,
    }
}
fn successors(t: &OldTerm) -> Vec<(u64, u64)> {
    match t {
        OldTerm::Jump(k) => vec![*k],
        OldTerm::Branch { yes, no, .. } => vec![*yes, *no],
        OldTerm::Switch { targets, .. } => targets.clone(),
        OldTerm::IndexedSwitch { cases, default, .. } => cases.iter().copied().chain([*default]).collect(),
        _ => vec![],
    }
}

impl PcodeFunction {
    pub fn lift_mir(&self, return_bits: usize) -> Result<MirFunction> {
        let old = self.lift_handlers(return_bits)?;
        // 旧 guards 丢失了效果位置和类别，不能偷偷转换为块首 Trap。
        if old.blocks.values().any(|b| !b.guards.is_empty()) {
            return Err("此 Handler 摘要含未分类 guards，需要按指令序列导入异常/读表范围".into());
        }
        let mut f = MirFunction::new(format!("recover_{:x}", self.entry_address), return_bits as u32);
        let mut input_regs = HashMap::new();
        let entry = f.block(vec![]);
        let blocks: BTreeMap<_, _> = old.blocks.iter().map(|(&k, b)| (k, f.block(b.handlers.clone()))).collect();
        let n = f.blocks.len();
        let mut pred = vec![Vec::new(); n];
        pred[blocks[&old.entry].0].push(entry.0);
        let mut cuts = BTreeSet::new();
        let mut reads = vec![BTreeSet::new(); n];
        let mut writes = vec![&old.inputs; n];
        for (k, b) in &old.blocks {
            let i = blocks[k].0;
            writes[i] = &b.writes;
            if let Some(v) = term_value(&b.terminator) {
                scan(v, &mut input_regs, &mut reads[i])?;
            }
            for next in successors(&b.terminator) {
                pred[blocks[&next].0].push(i);
            }
        }
        for (i, list) in writes.iter().enumerate() {
            for (slot, v) in *list {
                let c = Cell::new(*slot)?;
                cuts.insert((c.space, c.start));
                cuts.insert((c.space, c.end));
                scan(v, &mut input_regs, &mut reads[i])?;
            }
        }
        if !reads[0].is_empty() {
            return Err("入口绑定不能读取未定义的私有槽".into());
        }
        let mut defs = vec![BTreeSet::new(); n];
        let mut live = vec![BTreeSet::new(); n];
        for i in 0..n {
            for (slot, _) in writes[i] {
                for c in Cell::new(*slot)?.pieces(&cuts) {
                    if !defs[i].insert(c) {
                        return Err(format!("bb{i} 出口写重叠 {c:?}").into());
                    }
                }
            }
            for r in &reads[i] {
                let mut at = r.start;
                while at < r.end {
                    let &(space, start) = cuts.range(..=(r.space, at)).next_back().ok_or("缺少槽起点")?;
                    let &(s, end) = cuts.range((r.space, at + 1)..).next().ok_or("缺少槽终点")?;
                    if space != r.space || s != space {
                        return Err(format!("bb{i} 缺少存储区间 {r:?}").into());
                    }
                    live[i].insert(Cell { space, start, end });
                    at = end;
                }
            }
        }
        let (idom, phis) = place_phis(&pred, &defs, &mut live)?;
        let spec = self.lifter.specification();
        let mut regs: Vec<_> = input_regs
            .into_iter()
            .map(|(v, flag)| {
                let name = if v.space == spec.default_space() {
                    format!("arg_{}", (v.offset-4)/4)
                } else { spec
                    .register_at(v)
                    .and_then(|r| spec.registers().nth(usize::from(r)))
                    .map(|r| r.name().to_ascii_lowercase())
                    .unwrap_or_else(|| format!("input_{:x}", v.offset)) };
                (name, v, flag)
            })
            .collect();
        let abi: &[&str] = if spec.register("x30").is_some() { &["x0","x1","x2","x3","x4","x5","x6","x7"] } else { &["rcx", "rdx", "r8", "r9"] };
        regs.sort_by_key(|(name, reg, _)| (abi.iter().position(|n| *n == name).unwrap_or(abi.len()), if reg.space == spec.default_space() { reg.offset } else { u64::MAX }, name.clone()));
        let mut bindings = HashMap::new();
        for (name, v, flag) in regs {
            bindings.insert(v, f.parameter(name, Type::Bits(if flag { 1 } else { v.size as u32 * 8 })));
        }
        let state = f.parameter("state".into(), Type::State);
        let mut states = vec![state; n];
        let mut incoming = vec![Env::new(); n];
        let mut children = vec![Vec::new(); n];
        let mut keys = vec![old.entry; n];
        for (&k, &b) in &blocks {
            keys[b.0] = k;
            children[idom[b.0]].push(b.0);
            states[b.0] = f.phi(b, Type::State);
            for &c in &phis[b.0] {
                incoming[b.0].insert(c, f.phi(b, Type::Bits(c.bits())));
            }
        }
        let mut outgoing = vec![Env::new(); n];
        let mut order = vec![0];
        while let Some(i) = order.pop() {
            order.extend(children[i].iter().rev().copied());
            let block = BlockId(i);
            let mut env = Env::new();
            // 直接支配块的出口给出沿支配树最近的定义；只有合流位置需要覆盖为 Phi。
            for &c in &live[i] {
                let v = incoming[i].get(&c).or_else(|| outgoing[idom[i]].get(&c)).ok_or_else(|| format!("bb{i} 缺少支配定义 {c:?}"))?;
                env.insert(c, *v);
            }
            let mut memo = HashMap::new();
            for (slot, expr) in writes[i] {
                let v = import_expr(&mut f, block, expr, &env, &bindings, &mut memo)?;
                let whole = Cell::new(*slot)?;
                if f.bits(v) != whole.bits() {
                    return Err(format!("bb{i} 出口值宽度不匹配 {whole:?}").into());
                }
                for c in whole.pieces(&cuts) {
                    outgoing[i].insert(c, c.extract(&mut f, block, whole, v)?);
                }
            }
            if i == 0 {
                let edge = f.edge(entry, blocks[&old.entry]);
                f.blocks[0].terminator = Some(Terminator::Jump { edge, state });
                continue;
            }
            let b = &old.blocks[&keys[i]];
            let s = states[i];
            let value = term_value(&b.terminator).map(|v| import_expr(&mut f, block, v, &env, &bindings, &mut memo)).transpose()?;
            for (c, v) in env {
                outgoing[i].entry(c).or_insert(v);
            }
            let term = match &b.terminator {
                OldTerm::Return(_) => Terminator::Return { value: value.unwrap(), state: s },
                OldTerm::Jump(k) => Terminator::Jump { edge: f.edge(block, blocks[k]), state: s },
                OldTerm::Branch { yes, no, .. } => {
                    let condition = boolean(&mut f, block, value.unwrap())?;
                    Terminator::Branch { condition, yes: f.edge(block, blocks[yes]), no: f.edge(block, blocks[no]), state: s }
                }
                OldTerm::IndexedSwitch { cases, default, .. } => {
                    let v = value.unwrap();
                    let width = f.bits(v);
                    let cases =
                        cases.iter().enumerate().map(|(i, k)| (BitConst::new(width, i as u128), f.edge(block, blocks[k]))).collect();
                    Terminator::Switch { index: v, cases, default: f.edge(block, blocks[default]), state: s }
                }
                OldTerm::Switch { targets, .. } => {
                    let v = value.unwrap();
                    let width = f.bits(v);
                    let residual = f.block(b.handlers.clone());
                    let rs = f.phi(residual, Type::State);
                    let edge = f.edge(block, residual);
                    f.set_phi(rs, vec![(edge, s)]);
                    f.blocks[residual.0].terminator = Some(Terminator::ResidualExit { selector: v, state: rs });
                    let cases = targets.iter().map(|k| (BitConst::new(width, k.0 as u128), f.edge(block, blocks[k]))).collect();
                    Terminator::Switch { index: v, cases, default: edge, state: s }
                }
            };
            f.blocks[block.0].terminator = Some(term);
        }
        // 所有块的出口就绪后再按实际边填回边；共享目的块的 case 不能合并。
        let mut edges = vec![Vec::new(); n];
        for (i, edge) in f.edges.iter().enumerate() {
            if edge.to.0 < n {
                edges[edge.to.0].push((EdgeId(i), edge.from.0));
            }
        }
        for i in 1..n {
            f.set_phi(states[i], edges[i].iter().map(|&(edge, p)| (edge, states[p])).collect());
            for (&c, &phi) in &incoming[i] {
                let mut args = Vec::new();
                for &(edge, p) in &edges[i] {
                    let v = outgoing[p].get(&c).ok_or_else(|| format!("bb{i} 入边 {edge:?} 未定义 {c:?}"))?;
                    args.push((edge, *v));
                }
                f.set_phi(phi, args);
            }
        }
        f.verify()?;
        Ok(f)
    }
}

fn boolean(f: &mut MirFunction, b: BlockId, v: ValueId) -> Result<ValueId> {
    if f.bits(v) == 1 {
        return Ok(v);
    }
    let z = f.constant(BitConst::zero(f.bits(v)));
    f.emit(b, PureOp::ICmp(Predicate::Ne), vec![v, z])
}
fn resize(f: &mut MirFunction, b: BlockId, v: ValueId, width: u32) -> Result<ValueId> {
    match f.bits(v).cmp(&width) {
        std::cmp::Ordering::Equal => Ok(v),
        std::cmp::Ordering::Less => f.emit(b, PureOp::ZExt(width), vec![v]),
        _ => f.emit(b, PureOp::Extract { offset: 0, bits: width }, vec![v]),
    }
}
fn import_expr(
    f: &mut MirFunction,
    b: BlockId,
    e: &Rc<Expr>,
    env: &Env,
    bindings: &HashMap<Varnode, ValueId>,
    memo: &mut HashMap<*const Expr, ValueId>,
) -> Result<ValueId> {
    let key = Rc::as_ptr(e);
    if let Some(v) = memo.get(&key) {
        return Ok(*v);
    }
    let width = e.size() as u32 * 8;
    let v = match e.as_ref() {
        Expr::Const { value, .. } => f.constant(BitConst::new(width, *value)),
        Expr::Input(v) | Expr::FlagInput(v) => resize(f, b, *bindings.get(v).ok_or("缺少入口寄存器")?, width)?,
        Expr::Memory { space, address, size } => {
            let at = address.as_const().ok_or("MIR 不接受未分类的动态 Memory 摘要")? as u64;
            Cell::new(Varnode::new(*space, at, *size))?.read(f, b, env)?
        }
        Expr::Extract { value, offset, size } => {
            let v = import_expr(f, b, value, env, bindings, memo)?;
            f.emit(b, PureOp::Extract { offset: *offset as u32 * 8, bits: *size as u32 * 8 }, vec![v])?
        }
        Expr::Concat { high, low } => {
            let h = import_expr(f, b, high, env, bindings, memo)?;
            let l = import_expr(f, b, low, env, bindings, memo)?;
            f.emit(b, PureOp::Concat, vec![h, l])?
        }
        Expr::Ite { condition, yes, no } => {
            let c = import_expr(f, b, condition, env, bindings, memo)?;
            let c = boolean(f, b, c)?;
            let y = import_expr(f, b, yes, env, bindings, memo)?;
            let n = import_expr(f, b, no, env, bindings, memo)?;
            f.emit(b, PureOp::Select, vec![c, y, n])?
        }
        Expr::Op { opcode, args, .. } => {
            let mut a = Vec::new();
            for e in args {
                a.push(import_expr(f, b, e, env, bindings, memo)?);
            }
            let op = match opcode {
                IntAdd => PureOp::Add,
                IntSub => PureOp::Sub,
                IntMult => PureOp::Mul,
                Int2Comp => PureOp::Neg,
                IntNegate => PureOp::Not,
                IntAnd => PureOp::And,
                IntOr => PureOp::Or,
                IntXor => PureOp::Xor,
                IntLeft => PureOp::Shl,
                IntRight => PureOp::LShr,
                IntSRight => PureOp::AShr,
                IntZext => PureOp::ZExt(width),
                IntSext => PureOp::SExt(width),
                PopCount => PureOp::PopCount,
                LzCount => PureOp::Clz,
                IntEqual => PureOp::ICmp(Predicate::Eq),
                IntNotEqual => PureOp::ICmp(Predicate::Ne),
                IntLess => PureOp::ICmp(Predicate::Ult),
                IntLessEqual => PureOp::ICmp(Predicate::Ule),
                IntSLess => PureOp::ICmp(Predicate::Slt),
                IntSLessEqual => PureOp::ICmp(Predicate::Sle),
                BoolAnd | BoolOr | BoolXor | BoolNegate => {
                    for v in &mut a {
                        *v = boolean(f, b, *v)?;
                    }
                    match opcode {
                        BoolAnd => PureOp::And,
                        BoolOr => PureOp::Or,
                        BoolXor => PureOp::Xor,
                        _ => PureOp::Not,
                    }
                }
                _ => return Err(format!("MIR 缺少有序语义导入：{opcode:?}").into()),
            };
            let v = f.emit(b, op, a)?;
            resize(f, b, v, width)?
        }
    };
    memo.insert(key, v);
    Ok(v)
}
