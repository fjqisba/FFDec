use super::*;
use Fact::*;
use Opcode::*;
use std::collections::HashSet;

// 只传播分派所需事实。业务值不具体化；两个不同常量来自同一条条件赋值时保留两臂。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Fact {
    Num(u64),
    Stack(i64),
    Pair(u64, u64),
    Unknown,
}
fn mask(size: usize) -> u64 {
    u64::MAX >> (64 - 8 * size.min(8))
}
impl Fact {
    fn narrow(self, n: usize) -> Self {
        match self {
            Num(x) => Num(x & mask(n)),
            Pair(a, b) => Pair(a & mask(n), b & mask(n)),
            Stack(_) if n != 8 => Unknown,
            _ => self,
        }
    }
    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Num(a), Num(b)) => Pair(a, b),
            _ => Unknown,
        }
    }
    fn number(self, pc: u64) -> Result<u64> {
        if let Num(n) = self { Ok(n) } else { Err(format!("{pc:#x}: 未确定的控制目标 {self:?}").into()) }
    }
}
type RegFacts = HashMap<Varnode, Fact>;
fn read(regs: &RegFacts, v: Varnode) -> Fact {
    if v.is_constant() {
        return Num(v.offset).narrow(v.size);
    }
    if let Some(&v) = regs.get(&v) {
        return v;
    }
    if v.size < 8 {
        return regs.get(&Varnode::new(v.space, v.offset, 8)).copied().unwrap_or(Unknown).narrow(v.size);
    }
    Unknown
}
fn evaluate(p: &PcodeOp, regs: &RegFacts) -> Fact {
    let output = p.output.unwrap();
    let a = read(regs, p.inputs[0]);
    let b = p.inputs.get(1).map_or(Num(0), |&x| read(regs, x));
    let n = output.size;
    let bits = p.inputs[0].size * 8;
    if n > 8 || bits > 64 {
        return Unknown;
    }
    let signed = |x: u64| ((x << (64 - bits)) as i64) >> (64 - bits);
    if matches!(p.opcode, Copy | Cast | IntZext) {
        return a.narrow(n);
    }
    if let (Stack(s), Num(k)) = (a, b) {
        return match p.opcode {
            IntAdd => Stack(s.wrapping_add(k as i64)),
            IntSub => Stack(s.wrapping_sub(k as i64)),
            _ => Unknown,
        };
    }
    let (Num(x), Num(y)) = (a, b) else { return Unknown };
    let k = match p.opcode {
        IntSext => signed(x) as u64,
        IntAdd => x.wrapping_add(y),
        IntSub => x.wrapping_sub(y),
        IntMult => x.wrapping_mul(y),
        Int2Comp => x.wrapping_neg(),
        IntNegate => !x,
        IntAnd => x & y,
        IntOr => x | y,
        IntXor => x ^ y,
        IntLeft => {
            if y >= 64 {
                0
            } else {
                x << y
            }
        }
        IntRight => {
            if y >= 64 {
                0
            } else {
                x >> y
            }
        }
        IntSRight => (signed(x) >> y.min(63)) as u64,
        SubPiece => {
            if y >= 8 {
                0
            } else {
                x >> (y * 8)
            }
        }
        IntEqual => (x == y) as u64,
        IntNotEqual => (x != y) as u64,
        IntLess => (x < y) as u64,
        IntLessEqual => (x <= y) as u64,
        IntSLess => (signed(x) < signed(y)) as u64,
        IntSLessEqual => (signed(x) <= signed(y)) as u64,
        IntSBorrow => (((x ^ y) & (x ^ x.wrapping_sub(y))) >> (bits - 1)) & 1,
        IntSCarry => ((!(x ^ y) & (x ^ x.wrapping_add(y))) >> (bits - 1)) & 1,
        IntCarry => ((x as u128 + y as u128) >> bits) as u64,
        BoolNegate => (x == 0) as u64,
        BoolAnd => (x != 0 && y != 0) as u64,
        BoolOr => (x != 0 || y != 0) as u64,
        BoolXor => ((x != 0) ^ (y != 0)) as u64,
        _ => return Unknown,
    };
    Num(k & mask(n))
}

struct ObjectCode<'a> {
    spec: &'a CompiledSpec,
    instructions: &'a BTreeMap<u64, MachineInst>,
    table: &'a BTreeMap<u64, u64>,
    start: u64,
    end: u64,
    clobbers: Vec<Varnode>,
    unique: sleigh::SpaceId,
}
impl ObjectCode<'_> {
    fn reg(&self, name: &str) -> Varnode {
        self.spec.register_varnode(self.spec.register(name).unwrap().id).unwrap()
    }
    // 入口处有“保存局部地址 + 写入状态字”两条独立证据。以 SP 初值为坐标，不依赖寄存器分配。
    fn selector(&self, initial: &RegFacts) -> Result<Option<(i64, i64, bool)>> {
        let mut regs = initial.clone();
        let mut pointers = BTreeMap::new();
        let mut words = BTreeSet::new();
        for (_, inst) in self.instructions.range(self.start..self.end) {
            regs.retain(|v, _| v.space != self.unique);
            for p in &inst.ops {
                match p.opcode {
                    Store => {
                        if let Stack(at) = read(&regs, p.inputs[1]) {
                            match (read(&regs, p.inputs[2]), p.inputs[2].size) {
                                (Stack(to), 8) => {
                                    pointers.insert(at, to);
                                }
                                (Num(_), 4) => {
                                    words.insert(at);
                                }
                                _ => {}
                            }
                        }
                    }
                    Branch | Return | BranchInd | CBranch if !p.inputs[0].is_constant() => {
                        let mut pairs = pointers.iter().filter(|(_, addr)| words.contains(*addr));
                        let Some((&ptr, &slot)) = pairs.next() else { return Ok(None) };
                        if pairs.next().is_some() {
                            return Err("状态字存在多个栈别名".into());
                        }
                        return Ok(Some((ptr, slot, p.opcode == BranchInd)));
                    }
                    Call | CallInd => regs.retain(|v, _| !self.clobbers.contains(v)),
                    _ => {
                        if let Some(v) = p.output {
                            let value = if matches!(p.opcode, Load | CallOther) { Unknown } else { evaluate(p, &regs) };
                            regs.insert(v, value);
                        }
                    }
                }
            }
        }
        Ok(None)
    }
}

// 状态标号只在局部图中作键；原始机器 PC 仍在每条 MachineInst 上。
fn key(token: u64) -> u64 {
    (1u64 << 32) | token
}

struct PathState {
    pc: u64,
    regs: RegFacts,
    code: Vec<MachineInst>,
    next: Option<Fact>,
    visited: BTreeSet<u64>,
    slots: BTreeSet<u64>,
}

impl ObjectCode<'_> {
    fn walk(&self, s: &mut PathState, selector: Option<(i64, i64, bool)>, mut token: Option<u64>, tail: bool) -> Result<()> {
        let mut initial = token.is_none();
        let mut pending = None;
        let mut after_store = BTreeSet::new();
        loop {
            let pc = s.pc;
            if !(self.start..self.end).contains(&pc) {
                if pc % 4 != 0 || !self.instructions.contains_key(&pc) {
                    return Err(format!("非法尾跳 {pc:#x}").into());
                }
                let ram = Varnode::new(self.spec.default_space(), pc, 8);
                if tail || pending.is_some() {
                    return Err("分派尾部越过函数边界".into());
                }
                s.code.push(MachineInst {
                    pc: s.code.last().ok_or("空的尾跳路径")?.pc,
                    text: "tail call".into(),
                    next: pc,
                    ops: vec![PcodeOp::new(Call, None, vec![ram]), PcodeOp::new(Return, None, vec![self.reg("x30")])],
                });
                return Ok(());
            }
            let repeated = if pending.is_none() { s.visited.contains(&pc) } else { !after_store.insert(pc) };
            if repeated {
                return Err(format!("{pc:#x}: 分派路径循环").into());
            }
            let i = self.instructions.get(&pc).ok_or_else(|| format!("{pc:#x}: 分派目标未解码"))?;
            let mut next = pc + 4;
            let mut ops = vec![];
            let mut jump = false;
            let mut stop = false;
            s.regs.retain(|v, _| v.space != self.unique);
            let mut conditional = None;
            let mut n = 0;
            while n < i.ops.len() {
                let p = &i.ops[n];
                let a = &p.inputs;
                if conditional == Some(n) {
                    conditional = None
                }
                let mut val = Unknown;
                let mut keep = true;
                match p.opcode {
                    CBranch if a[0].is_constant() || a[0].offset == next && n + 1 < i.ops.len() => {
                        let end = if a[0].is_constant() {
                            n.checked_add(usize::try_from(a[0].offset)?).ok_or("微跳转越界")?
                        } else {
                            i.ops.len()
                        };
                        if end <= n || end > i.ops.len() || conditional.is_some() {
                            return Err(format!("{pc:#x}: 不支持嵌套微分支").into());
                        }
                        match read(&s.regs, a[1]) {
                            Num(0) => keep = false,
                            Num(_) => {
                                n = end;
                                continue;
                            }
                            _ => conditional = Some(end),
                        }
                    }
                    Branch | CBranch | BranchInd => {
                        if a[0].is_constant() {
                            return Err("未解析的微跳转".into());
                        }
                        if p.opcode != CBranch || read(&s.regs, a[1]).number(pc)? != 0 {
                            next = if p.opcode == BranchInd { read(&s.regs, a[0]).number(pc)? } else { a[0].offset };
                        }
                        keep = false;
                        jump = p.opcode == BranchInd;
                    }
                    Return => stop = true,
                    Call | CallInd => {
                        s.regs.retain(|v, _| !self.clobbers.contains(v));
                    }
                    Store => {
                        if let Some((ptr, slot, indirect)) = selector
                            && let Stack(at) = read(&s.regs, a[1])
                        {
                            let v = read(&s.regs, a[2]);
                            if at == ptr && a[2].size == 8 && v == Stack(slot) {
                                keep = false;
                            } else if at == slot && a[2].size == 4 {
                                keep = false;
                                if initial && indirect {
                                    token = Some(v.number(pc)?);
                                    initial = false;
                                } else {
                                    if pending.is_some() || !matches!(v, Num(_) | Pair(_, _)) {
                                        return Err(format!("{pc:#x}: 不明确的状态写 {v:?}").into());
                                    }
                                    pending = Some(v);
                                    if let Pair(first, _) = v {
                                        // 在写入点取条件，在分派尾部结束后才连边，不丢失延迟写入。
                                        let free = i
                                            .ops
                                            .iter()
                                            .flat_map(|p| p.inputs.iter().chain(&p.output))
                                            .filter(|v| v.space == self.unique)
                                            .map(|v| v.offset + v.size as u64)
                                            .max()
                                            .unwrap_or(0);
                                        let test = Varnode::new(self.unique, free, 1);
                                        ops.push(PcodeOp::new(IntEqual, Some(test), vec![a[2], Varnode::constant(first, 4)]));
                                        ops.push(PcodeOp::new(
                                            CBranch,
                                            None,
                                            vec![Varnode::new(self.spec.default_space(), key(first), 8), test],
                                        ));
                                    }
                                }
                            } else if at == slot || at == ptr {
                                return Err(format!("{pc:#x}: 状态槽重叠写").into());
                            }
                        }
                    }
                    Load => {
                        let addr = read(&s.regs, a[1]);
                        let size = p.output.unwrap().size;
                        match addr {
                            Stack(at) if selector.is_some_and(|(ptr, _, _)| ptr == at && size == 8) => {
                                val = Stack(selector.unwrap().1);
                                keep = false;
                            }
                            Stack(at) if selector.is_some_and(|(_, slot, _)| slot == at && size == 4) => {
                                if let Some(v) = pending {
                                    if n != 0 && i.ops[..n].iter().any(|op| op.opcode == Store) {
                                        return Err("状态读取前存在同指令存储".into());
                                    }
                                    s.next = Some(v);
                                    return Ok(());
                                }
                                val = Num(token.ok_or("状态读取早于初始化")?);
                            }
                            Num(slot) if size == 8 && self.table.contains_key(&slot) => {
                                s.slots.insert(slot);
                                val = Num(self.table[&slot]);
                            }
                            _ => {}
                        }
                    }
                    CallOther => {}
                    _ => {
                        if p.output.is_some() {
                            val = evaluate(p, &s.regs);
                        }
                    }
                }
                if let Some(dst) = p.output {
                    if conditional.is_some() {
                        val = read(&s.regs, dst).join(val);
                    }
                    if matches!(val, Num(_)) && conditional.is_none() && dst.size <= 8 {
                        let Num(x) = val else { unreachable!() };
                        ops.push(PcodeOp::new(Copy, Some(dst), vec![Varnode::constant(x, dst.size)]));
                        keep = false
                    }
                    s.regs.retain(|v, _| {
                        v.space != dst.space || v.offset + v.size as u64 <= dst.offset || dst.offset + dst.size as u64 <= v.offset
                    });
                    s.regs.insert(dst, val);
                }
                if keep {
                    ops.push(p.clone())
                }
                n += 1;
            }
            s.visited.insert(pc);
            s.pc = next;
            if !ops.is_empty() {
                s.code.push(MachineInst { pc, text: i.text.clone(), ops, next: i.next });
            }
            if stop || tail && jump {
                return Ok(());
            }
        }
    }
}

fn path(pc: u64, regs: RegFacts) -> PathState {
    PathState { pc, regs, code: vec![], next: None, visited: BTreeSet::new(), slots: BTreeSet::new() }
}
pub(super) fn specialize(
    instructions: &BTreeMap<u64, MachineInst>,
    start: u64,
    end: u64,
    table: &BTreeMap<u64, u64>,
    lifter: Rc<PcodeLifter>,
    dir: &Path,
    report: &mut String,
) -> Result<(MirFunction, HashSet<InstId>)> {
    let spec = lifter.specification();
    let mut obj = ObjectCode { spec, instructions, table, start, end, clobbers: vec![], unique: spec.space("unique").unwrap().id };
    for k in (0..18).chain([30]) {
        obj.clobbers.push(obj.reg(&format!("x{k}")));
    }
    for name in ["NG", "ZR", "CY", "OV"] {
        obj.clobbers.push(obj.reg(name));
    }
    let init = HashMap::from([(obj.reg("sp"), Stack(0)), (obj.reg("xzr"), Num(0))]);
    let selector = obj.selector(&init)?;
    let mut entries = BTreeMap::from([(start, (start, init))]);
    let mut queue = VecDeque::from([start]);
    let mut blocks = BTreeMap::new();
    let mut covered = BTreeSet::new();
    let mut slots = BTreeSet::new();
    while let Some(label) = queue.pop_front() {
        let (pc, regs) = entries[&label].clone();
        let mut s = path(pc, regs);
        obj.walk(&mut s, selector, (label != start).then_some(label & 0xffff_ffff), false)?;
        let targets = match s.next {
            None => vec![],
            Some(Num(a)) => vec![a],
            Some(Pair(a, b)) => vec![a, b],
            _ => unreachable!(),
        };
        let mut successors = vec![];
        let mut tail_effects = None;
        for (index, &token) in targets.iter().enumerate() {
            let mut out = path(s.pc, s.regs.clone());
            if selector.unwrap().2 {
                obj.walk(&mut out, selector, Some(token), true)?;
                if out.next.is_some() {
                    return Err("状态尾部再次发生分派".into());
                }
                let effects = out
                    .code
                    .iter()
                    .flat_map(|ins| {
                        ins.ops
                            .iter()
                            .filter(|p| matches!(p.opcode, Load | Store | Call | CallInd | CallOther))
                            .map(move |p| (ins.pc, p.clone()))
                    })
                    .collect::<Vec<_>>();
                if tail_effects.replace(effects.clone()).is_some_and(|prev| prev != effects) {
                    return Err("两臂尾部效果不同，不能共享".into());
                }
                covered.extend(out.visited);
                slots.extend(out.slots);
                if index == 0 {
                    s.code.extend(out.code)
                }
            }
            let target = key(token);
            successors.push(target);
            out.regs.retain(|v, f| v.space != obj.unique && matches!(f, Stack(_) | Num(_)));
            if let Some((prev, facts)) = entries.get_mut(&target) {
                if *prev != out.pc {
                    return Err(format!("同一状态 {token:#x} 有不同分派入口").into());
                }
                let count = facts.len();
                facts.retain(|v, f| out.regs.get(v) == Some(f));
                if facts.len() != count {
                    queue.push_back(target)
                }
            } else {
                entries.insert(target, (out.pc, out.regs));
                queue.push_back(target);
            }
        }
        if successors.len() == 2 {
            let ins = s
                .code
                .iter_mut()
                .find(|i| i.ops.last().is_some_and(|p| p.opcode == CBranch && p.inputs[0].offset == successors[0]))
                .ok_or("丢失状态谓词")?;
            ins.next = successors[1];
        } else if successors.len() == 1 {
            let to = Varnode::new(spec.default_space(), successors[0], 8);
            let pc = s.code.last().map_or(pc, |i| i.pc);
            s.code.push(MachineInst { pc, text: "dispatch".into(), ops: vec![PcodeOp::new(Branch, None, vec![to])], next: pc + 4 });
        }
        covered.extend(s.visited);
        slots.extend(s.slots);
        blocks.insert(label, NativeBlock { code: s.code, successors });
    }
    let op_count = blocks.values().flat_map(|b| &b.code).map(|ins| ins.ops.len()).sum();
    let native = NativeFunction { entry: start, end: Some(end), instruction_count: covered.len(), op_count, blocks, lifter, elf: true };
    let (n, e) = native.counts();
    writeln!(
        report,
        "{start:#06x}..{end:#06x} instructions={} states={n} edges={e} slots={} selector={selector:?}",
        covered.len(),
        slots.len()
    )?;
    let mut dot = String::from(HEADER);
    for (i, (&key, b)) in native.blocks.iter().enumerate() {
        let tail = b.code.last().ok_or("状态路径无机器指令")?.pc;
        writeln!(dot, "n{key} [label=\"B{i}  {tail:#x}  state={:#x}\"];", key & 0xffffffff)?;
        for (idx, to) in b.successors.iter().enumerate() {
            let arm = if b.successors.len() == 1 {
                ""
            } else if idx == 0 {
                "true"
            } else {
                "false"
            };
            writeln!(dot, "n{key} -> n{to} [label=\"{arm}\"];")?;
        }
    }
    write_graph(dir, &format!("{start:04x}"), &(dot + "}\n"))?;
    let mut f = native.lift_mir(64)?;
    let pass = f.optimize()?;
    fs::write(dir.join(format!("{start:04x}.effects.mir")), f.text())?;
    let (slots, hidden) = frame::promote(&mut f)?;
    let clean = f.optimize()?;
    writeln!(report, "  PromoteFrame: {slots} slots, {} -> {}", clean.before, clean.after)?;
    writeln!(report, "  MIR: {} -> {}", pass.before, pass.after)?;
    fs::write(dir.join(format!("{start:04x}.mir")), f.text())?;
    f.name = format!("sub_{start:X}");
    Ok((f, hidden))
}
