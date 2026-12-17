//! 面向阅读的类型化 HIR。引用 MIR 变量身份，保留调用、访存及 Phi 复制的求值顺序。
use crate::{image::ElfImage, mir::*, pcode::Result};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
mod bindings;
mod flow;
mod object;
mod regions;
mod render;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Expr {
    Fold(i64, Box<Expr>),
    Contains(Box<Expr>, String),
    Field(String),
    Load(Box<Expr>, u32),
    Value(ValueId),
    Number(u128, u32),
    Stack(i64),
    Op(PureOp, Vec<Expr>, u32),
}
#[derive(Clone, Debug, PartialEq, Eq)]
enum Stmt {
    // 仅在变量绑定完成后用于阅读投影，不对应机器调用。
    InvokeLocal(String),
    LeaveLocal,
    Repeat(usize, Vec<Stmt>),
    Clear(u128, u128),
    Init(u64, String),
    Call { id: InstId, dst: Option<ValueId>, target: Expr, args: Vec<Expr> },
    Read(ValueId, Expr, u32),
    Write(Expr, Expr, u32),
    Copy(Vec<(ValueId, Expr)>),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
    Switch(Expr, Vec<(Option<BitConst>, Vec<Stmt>)>),
    Loop(Vec<Stmt>),
    Break,
    Continue,
    Goto(BlockId),
    Return(Expr),
    Residual(Expr),
}

#[derive(Default)]
struct Frame {
    addresses: BTreeMap<i64, String>,
    slots: BTreeMap<i64, u32>,
    buffers: BTreeMap<i64, u64>,
    hidden: HashSet<InstId>,
    promoted: HashMap<ValueId, ValueId>,
    stores: usize,
}

pub(crate) struct SourceView<'a> {
    pub(crate) symbols: Option<&'a BTreeMap<u64, String>>,
    pub(crate) types: Option<&'a crate::image::dwarf::ObjectTypes>,
    f: &'a MirFunction,
    elf: Option<&'a ElfImage>,
    imports: HashMap<InstId, &'a str>,
    guards: BTreeMap<BlockId, BlockId>,
    table_reads: HashSet<InstId>,
    shared: HashSet<ValueId>,
    frame: Frame,
    widths: HashMap<ValueId, u32>,
    names: BTreeMap<ValueId, String>,
    signed: HashSet<ValueId>,
    locals: BTreeMap<u64, usize>,
    literals: BTreeMap<u64, String>,
    initializers: HashMap<InstId, u64>,
    fold: Option<Expr>,
}
fn contract(name: &str) -> Option<usize> {
    Some(match name {
        "getpid" | "getppid" | "getuid" | "fork" | "abort" => 0,
        "_exit" | "exit" | "free" | "malloc" | "strlen" => 1,
        "calloc" | "strcpy" | "strcmp" => 2,
        "memset" | "memcpy" | "memmove" | "memcmp" | "strncmp" => 3,
        _ => return None,
    })
}
impl<'a> SourceView<'a> {
    pub(crate) fn new(f: &'a MirFunction, elf: Option<&'a ElfImage>) -> Self {
        let mut view = Self {
            symbols: None,
            types: None,
            f,
            elf,
            imports: HashMap::new(),
            guards: BTreeMap::new(),
            table_reads: HashSet::new(),
            frame: Frame::default(),
            shared: HashSet::new(),
            widths: HashMap::new(),
            names: BTreeMap::new(),
            signed: HashSet::new(),
            locals: BTreeMap::new(),
            literals: BTreeMap::new(),
            initializers: HashMap::new(),
            fold: None,
        };
        for (i, ins) in f.insts.iter().enumerate() {
            if let Some(Inst { kind: InstKind::Effect { op: EffectOp::Call { indirect: false, .. }, args, .. }, .. }) = ins
                && let Some(pc) = f.constant_value(args[0]).and_then(BitConst::as_u128)
                && let Some(name) = elf.and_then(|e| e.plt_name(pc as u64))
            {
                view.imports.insert(InstId(i), name);
            }
        }
        view
    }

    pub(crate) fn import(&self, id: InstId) -> Option<&str> {
        self.imports.get(&id).copied().filter(|s| contract(s).is_some())
    }

    fn param(&self, v: ValueId) -> Option<&str> {
        let ValueDef::Parameter(p) = self.f.values[v.0].def else { return None };
        Some(&self.f.parameters.get(p)?.name)
    }

    // 地址按入口 SP 统一；只接受单基址、常量位移。
    fn offset(&self, mut v: ValueId) -> Option<i64> {
        let mut d = 0i64;
        while let Some((op, a)) = self.f.pure(v) {
            if !matches!(op, PureOp::Add | PureOp::Sub) {
                return None;
            }
            let (base, k) = if let Some(k) = self.f.constant_value(a[1]) {
                (a[0], k)
            } else if *op == PureOp::Add {
                (a[1], self.f.constant_value(a[0])?)
            } else {
                return None;
            };
            let n = k.as_u128()?;
            let n = match k.width {
                64 => n as i64,
                32 => n as i32 as i64,
                _ => return None,
            };
            d = if *op == PureOp::Add { d.checked_add(n)? } else { d.checked_sub(n)? };
            v = base;
        }
        matches!(self.param(v), Some("sp" | "rsp" | "esp")).then_some(d)
    }

    fn arity(&self, id: InstId, args: &[ValueId]) -> usize {
        if let Some(n) = self.f.constant_value(args[0]).and_then(BitConst::as_u128).and_then(|n| self.locals.get(&(n as u64))) {
            return (*n).min(args.len() - 1);
        }
        if let Some(n) = self.import(id).and_then(contract) {
            return n.min(args.len() - 1);
        }
        // 未知签名只报告可追溯的寄存器前缀，另外标注 ...，不把破坏集合当参数。
        let mut n = 0;
        for &v in &args[1..] {
            if self.param(v).is_some_and(|name| matches!(name, "sp" | "esp" | "rsp") || n != 0) {
                break;
            }
            if let ValueDef::Instruction { inst, result } = self.f.values[v.0].def {
                match &self.f.insts[inst.0].as_ref().unwrap().kind {
                    InstKind::Effect { op: EffectOp::Call { .. }, .. } if result != 0 => break,
                    InstKind::Phi { .. } => break,
                    _ => {}
                }
            }
            n += 1;
        }
        n
    }

    fn expr(&self, v: ValueId) -> Expr {
        if self.shared.contains(&v) {
            return Expr::Value(v);
        }
        if let Some(&other) = self.frame.promoted.get(&v) {
            return self.expr(other);
        }
        if let Some(c) = self.f.constant_value(v)
            && let Some(n) = c.as_u128()
        {
            return Expr::Number(n, c.width);
        }
        if let Some(d) = self.offset(v) {
            return Expr::Stack(d);
        }
        if let Some((op, args)) = self.f.pure(v) {
            let a = args.iter().map(|&x| self.expr(x)).collect();
            return Expr::Op(op.clone(), a, self.f.bits(v));
        }
        Expr::Value(v)
    }

    // 多次消费的复合值只在定义点展开一次；避免把共享 SSA DAG 递归打印成指数级的树。
    fn recover_variables(&mut self, blocks: &BTreeSet<BlockId>) {
        let mut uses = vec![0usize; self.f.values.len()];
        let mut add = |v: ValueId| {
            let mut x = v;
            while let Some(&p) = self.frame.promoted.get(&x) {
                x = p
            }
            uses[x.0] += 1;
        };
        for &b in blocks {
            let block = &self.f.blocks[b.0];
            for id in block.phis.iter().chain(&block.body) {
                if self.frame.hidden.contains(id) {
                    continue;
                }
                match &self.f.insts[id.0].as_ref().unwrap().kind {
                    InstKind::Phi { incoming } => {
                        for &(_, v) in incoming {
                            add(v)
                        }
                    }
                    InstKind::Pure { args, .. } | InstKind::Effect { args, .. } => {
                        for &v in args {
                            add(v)
                        }
                    }
                }
            }
            let end = self.guards.get(&b).copied().unwrap_or(b);
            for v in self.f.blocks[end.0].terminator.as_ref().unwrap().values() {
                add(v)
            }
        }
        for (i, n) in uses.into_iter().enumerate() {
            let v = ValueId(i);
            if n < 2 || self.offset(v).is_some() {
                continue;
            }
            let Some((op, args)) = self.f.pure(v) else { continue };
            if matches!(op, PureOp::ICmp(_) | PureOp::ZExt(_) | PureOp::Extract { .. }) || args.iter().all(|&x| self.f.pure(x).is_none()) {
                continue;
            }
            self.shared.insert(v);
        }
    }

    fn edge(&self, e: EdgeId) -> Vec<Stmt> {
        let to = self.f.edges[e.0].to;
        let mut copies = vec![];
        for id in &self.f.blocks[to.0].phis {
            let ins = self.f.insts[id.0].as_ref().unwrap();
            let dst = ins.results[0];
            if self.f.values[dst.0].ty == Type::State {
                continue;
            }
            let InstKind::Phi { incoming } = &ins.kind else { unreachable!() };
            let src = incoming.iter().find(|p| p.0 == e).unwrap().1;
            if src != dst {
                copies.push((dst, self.expr(src)))
            }
        }
        let mut out = vec![];
        if !copies.is_empty() {
            out.push(Stmt::Copy(copies))
        }
        out.push(Stmt::Goto(to));
        out
    }

    fn lower_block(&self, b: BlockId) -> Vec<Stmt> {
        let mut stmts = vec![];
        for &id in &self.f.blocks[b.0].body {
            if let Some(a) = self.initializers.get(&id) {
                stmts.push(Stmt::Init(*a, self.literals[a].clone()));
            }
            if self.frame.hidden.contains(&id) {
                continue;
            }
            let ins = self.f.insts[id.0].as_ref().unwrap();
            if let InstKind::Pure { op, args } = &ins.kind
                && self.shared.contains(&ins.results[0])
            {
                let v = ins.results[0];
                let rhs = Expr::Op(op.clone(), args.iter().map(|&x| self.expr(x)).collect(), self.f.bits(v));
                stmts.push(Stmt::Copy(vec![(v, rhs)]));
            }
            let InstKind::Effect { op, args, .. } = &ins.kind else { continue };
            let address = self.expr(args[0]);
            match op {
                EffectOp::Load { bits } => stmts.push(Stmt::Read(ins.results[0], address, *bits)),
                EffectOp::Store => stmts.push(Stmt::Write(address, self.expr(args[1]), self.f.bits(args[1]))),
                EffectOp::Call { clobbers, .. } => {
                    let n = self.arity(id, args);
                    let dst = (!clobbers.is_empty()).then_some(ins.results[0]);
                    let inputs = args[1..1 + n].iter().map(|&v| self.expr(v)).collect();
                    stmts.push(Stmt::Call { id, dst, target: address, args: inputs });
                    if matches!(self.import(id), Some("_exit" | "exit" | "abort")) {
                        return stmts;
                    }
                }
            }
        }
        let exit = self.guards.get(&b).copied().unwrap_or(b);
        match self.f.blocks[exit.0].terminator.as_ref().unwrap() {
            Terminator::Jump { edge, .. } => stmts.extend(self.edge(*edge)),
            Terminator::Branch { condition, yes, no, .. } => stmts.push(Stmt::If(self.expr(*condition), self.edge(*yes), self.edge(*no))),
            Terminator::Return { value, .. } => stmts.push(Stmt::Return(self.expr(*value))),
            Terminator::ResidualExit { selector, .. } => stmts.push(Stmt::Residual(self.expr(*selector))),
            Terminator::Switch { index, cases, default, .. } => {
                let mut arms = cases.iter().map(|(k, e)| (Some(k.clone()), self.edge(*e))).collect::<Vec<_>>();
                arms.push((None, self.edge(*default)));
                stmts.push(Stmt::Switch(self.expr(*index), arms))
            }
        }
        stmts
    }

    fn analyze_frame(&mut self, blocks: &BTreeSet<BlockId>) {
        let mut accesses = vec![];
        let mut escaped = vec![];
        let mut minimum = 0;
        for &b in blocks {
            for &id in &self.f.blocks[b.0].body {
                let inst = self.f.insts[id.0].as_ref().unwrap();
                let InstKind::Effect { op, args, .. } = &inst.kind else { continue };
                if let EffectOp::Call { .. } = op {
                    let name = self.import(id);
                    if let Some(d) = args.last().and_then(|&v| self.offset(v)) {
                        minimum = minimum.min(d)
                    }
                    if matches!(name, Some("memset" | "memcpy" | "memmove")) && args.len() >= 4 {
                        self.frame.promoted.insert(inst.results[0], args[1]);
                        if let Some(d) = self.offset(args[1])
                            && d < 0
                            && let Some(len) = self.f.constant_value(args[3]).and_then(BitConst::as_u128)
                            && len > 0
                            && len <= d.unsigned_abs() as u128
                        {
                            self.frame.buffers.entry(d).and_modify(|n| *n = (*n).max(len as u64)).or_insert(len as u64);
                        }
                    }
                    for &v in args.iter().skip(1).take(self.arity(id, args)) {
                        if let Some(d) = self.offset(v) {
                            escaped.push(d)
                        }
                    }
                    continue;
                }
                if let Some(start) = self.offset(args[0]) {
                    let bits = match op {
                        EffectOp::Load { bits } => *bits,
                        _ => self.f.bits(args[1]),
                    };
                    if let Some(end) = start.checked_add(i64::from(bits / 8)) {
                        accesses.push((b, id, start, end, bits, matches!(op, EffectOp::Load { .. })));
                    }
                }
                if matches!(op, EffectOp::Store)
                    && let Some(d) = self.offset(args[1])
                {
                    escaped.push(d)
                }
            }
        }
        // 阅读视图以 ABI 私有栈帧、已知缓冲区边界为假设。重叠、地址逃逸或非整槽访问不提升。
        let mut private = HashSet::new();
        for &(_, _, d, end, bits, _) in &accesses {
            if d >= 0
                || d < minimum
                || end > 0
                || escaped.iter().any(|&p| p >= d && p < end)
                || self.frame.buffers.iter().any(|(&p, &n)| p < end && d < p + n as i64)
                || accesses.iter().any(|&(_, _, a, z, _, _)| a < end && d < z && (a != d || end != z))
            {
                continue;
            }
            self.frame.slots.insert(d, bits);
            private.insert(d);
        }
        let mut saved = HashMap::new();
        // 保存/恢复是配对证据，不能因为某次 Load 没有数据用户就删除任意内存访问。
        for &(b, id, d, _, _, read) in &accesses {
            if read || b != self.f.entry || !private.contains(&d) {
                continue;
            }
            let InstKind::Effect { args, .. } = &self.f.insts[id.0].as_ref().unwrap().kind else { unreachable!() };
            if self
                .param(args[1])
                .is_some_and(|s| s.strip_prefix('x').and_then(|n| n.parse::<u8>().ok()).is_some_and(|n| (19..=30).contains(&n)))
                && accesses
                    .iter()
                    .any(|&(bb, _, a, _, _, rd)| rd && a == d && matches!(self.f.blocks[bb.0].terminator, Some(Terminator::Return { .. })))
                && accesses.iter().filter(|a| a.2 == d && !a.5).count() == 1
            {
                saved.insert(d, args[1]);
            }
        }
        // 所有可达前驱都指向同一写入才跨块转发。遇到调用或无法分类的写入即失效。
        let mut preds = vec![vec![]; self.f.blocks.len()];
        for &b in blocks {
            if self.f.blocks[b.0].body.iter().any(|&id| matches!(self.import(id), Some("_exit" | "exit" | "abort"))) {
                continue;
            }
            let exit = self.guards.get(&b).copied().unwrap_or(b);
            for e in self.f.blocks[exit.0].terminator.as_ref().unwrap().edges() {
                preds[self.f.edges[e.0].to.0].push(b)
            }
        }
        type Defs = HashMap<i64, (InstId, ValueId)>;
        let meet = |b: BlockId, out: &[Defs]| {
            let mut incoming = preds[b.0].iter();
            let Some(first) = incoming.next() else { return Defs::new() };
            let mut common = out[first.0].clone();
            for p in incoming {
                common.retain(|d, v| out[p.0].get(d) == Some(v));
            }
            common
        };
        let mut out = vec![Defs::new(); self.f.blocks.len()];
        loop {
            let mut changed = false;
            for &b in blocks {
                let mut defs = meet(b, &out);
                for &id in &self.f.blocks[b.0].body {
                    let ins = self.f.insts[id.0].as_ref().unwrap();
                    if let InstKind::Effect { op, args, .. } = &ins.kind {
                        match op {
                            EffectOp::Load { .. } => {}
                            EffectOp::Store if let Some(d) = self.offset(args[0]).filter(|d| private.contains(d)) => {
                                defs.insert(d, (id, args[1]));
                            }
                            _ => defs.clear(),
                        }
                    }
                }
                if out[b.0] != defs {
                    out[b.0] = defs;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut live_stores = HashSet::new();
        let mut uncertain = HashSet::new();
        for &b in blocks {
            let mut last = meet(b, &out);
            for &id in &self.f.blocks[b.0].body {
                let ins = self.f.insts[id.0].as_ref().unwrap();
                let InstKind::Effect { op, args, .. } = &ins.kind else { continue };
                let Some(d) = self.offset(args[0]).filter(|d| private.contains(d)) else {
                    if !matches!(op, EffectOp::Load { .. }) {
                        last.clear()
                    }
                    continue;
                };
                match op {
                    EffectOp::Store => {
                        last.insert(d, (id, args[1]));
                    }
                    EffectOp::Load { .. } => {
                        if let Some(&(store, v)) = last.get(&d) {
                            self.frame.promoted.insert(ins.results[0], v);
                            self.frame.hidden.insert(id);
                            live_stores.insert(store);
                        } else if let Some(&reg) = saved.get(&d) {
                            self.frame.promoted.insert(ins.results[0], reg);
                            self.frame.hidden.insert(id);
                        } else {
                            uncertain.insert(d);
                        }
                    }
                    _ => {}
                }
            }
        }
        for &(_, id, d, _, _, read) in &accesses {
            if !read && private.contains(&d) && !uncertain.contains(&d) {
                self.frame.hidden.insert(id);
                if !live_stores.contains(&id) {
                    self.frame.stores += 1
                }
            }
        }
    }

    pub(crate) fn decompile(mut self, log: &mut String) -> Result<String> {
        let mut todo = vec![self.f.entry];
        let mut reachable = BTreeSet::new();
        while let Some(b) = todo.pop() {
            if !reachable.insert(b) {
                continue;
            }
            if let Some((fast, load)) = self.elf.and_then(|image| self.f.table_region(b, image)) {
                self.guards.insert(b, fast);
                self.table_reads.insert(load);
            }
            if self.f.blocks[b.0].body.iter().any(|&id| matches!(self.import(id), Some("_exit" | "exit" | "abort"))) {
                continue;
            }
            let term = self.guards.get(&b).copied().unwrap_or(b);
            todo.extend(self.f.blocks[term.0].terminator.as_ref().unwrap().edges().into_iter().map(|e| self.f.edges[e.0].to));
        }
        writeln!(log, "ResolveCallContracts: {} known imports", self.imports.values().filter(|name| contract(name).is_some()).count())?;
        writeln!(log, "RecoverTableRegions: {} guards, {} reachable blocks", self.guards.len(), reachable.len())?;
        if self.locals.is_empty() {
            self.analyze_frame(&reachable);
        }
        self.recover_variables(&reachable);
        writeln!(
            log,
            "FrameRecovery: {} buffers, {} scalar slots; PromoteSlots: {} aliases; DSE: {} private writes",
            self.frame.buffers.len(),
            self.frame.slots.len(),
            self.frame.promoted.len(),
            self.frame.stores
        )?;
        let mut blocks: BTreeMap<_, _> = reachable.iter().map(|&b| (b, self.lower_block(b))).collect();
        self.structure(&mut blocks, log)?;
        if !self.locals.is_empty() {
            self.compact(&mut blocks, log)?;
            if self.fold_searches(&mut blocks, log)? {
                self.structure(&mut blocks, log)?;
                self.combine_tests(&mut blocks);
            }
            self.outline_folds(&mut blocks, log)?;
            self.reduce_flow(&mut blocks, log)?;
        }
        self.render(&mut blocks, log)
    }
}

#[test]
fn promote_only_matching_private_slots_across_edges() {
    for overlap in [false, true] {
        let mut f = MirFunction::new("slots".into(), 32);
        let start = f.block(vec![]);
        let next = f.block(vec![]);
        let state = f.parameter("state".into(), Type::State);
        let sp = f.parameter("sp".into(), Type::Bits(64));
        let arg = f.parameter("x0".into(), Type::Bits(32));
        let size = f.constant(BitConst::new(64, 64));
        let frame = f.emit(start, PureOp::Sub, vec![sp, size]).unwrap();
        let pc = f.constant(BitConst::new(64, 0x4000));
        let call = EffectOp::Call { indirect: false, clobbers: vec![] };
        let s = f.effect(start, call, state, vec![pc, frame]).unwrap()[0];
        let delta = f.constant(BitConst::new(64, 16));
        let slot = f.emit(start, PureOp::Add, vec![frame, delta]).unwrap();
        let mut s = f.effect(start, EffectOp::Store, s, vec![slot, arg]).unwrap()[0];
        if overlap {
            let n = f.constant(BitConst::new(64, 2));
            let at = f.emit(start, PureOp::Add, vec![slot, n]).unwrap();
            let word = f.constant(BitConst::new(16, 7));
            s = f.effect(start, EffectOp::Store, s, vec![at, word]).unwrap()[0];
        }
        let edge = f.edge(start, next);
        f.blocks[start.0].terminator = Some(Terminator::Jump { edge, state: s });
        let t = f.phi(next, Type::State);
        f.set_phi(t, vec![(edge, s)]);
        let out = f.effect(next, EffectOp::Load { bits: 32 }, t, vec![slot]).unwrap();
        f.blocks[next.0].terminator = Some(Terminator::Return { value: out[0], state: out[1] });
        f.verify().unwrap();
        let view = SourceView::new(&f, None).decompile(&mut String::new()).unwrap();
        if overlap {
            assert!(view.contains("store16") && view.contains("load32"), "{view}");
        } else {
            assert!(view.contains("return x0;") && !view.contains("store32"), "{view}");
        }
    }
}

#[test]
fn real_switch_and_loop_keep_their_exits() {
    let mut f = MirFunction::new("route".into(), 32);
    let state = f.parameter("state".into(), Type::State);
    let choice = f.parameter("choice".into(), Type::Bits(32));
    let cond = f.parameter("again".into(), Type::Bits(1));
    let start = f.block(vec![]);
    let head = f.block(vec![]);
    let done = f.block(vec![]);
    let enter = f.edge(start, head);
    let default = f.edge(start, done);
    let back = f.edge(head, head);
    let leave = f.edge(head, done);
    f.blocks[start.0].terminator = Some(Terminator::Switch { index: choice, cases: vec![(BitConst::new(32, 42), enter)], default, state });
    let s = f.phi(head, Type::State);
    f.set_phi(s, vec![(enter, state), (back, s)]);
    f.blocks[head.0].terminator = Some(Terminator::Branch { condition: cond, yes: back, no: leave, state: s });
    let last = f.phi(done, Type::State);
    f.set_phi(last, vec![(default, state), (leave, s)]);
    f.blocks[done.0].terminator = Some(Terminator::Return { value: choice, state: last });
    f.verify().unwrap();
    let view = SourceView::new(&f, None).decompile(&mut String::new()).unwrap();
    assert!(view.contains("switch (choice)") && view.contains("case 0x2a:") && view.contains("default:"), "{view}");
    assert!(view.contains("while (true)") && view.contains("return choice;"), "{view}");
}
