//! 原生块专用：按实际入边实例化寄存器 Phi，先求可行路径，再批量重建边和 Phi。
//! 控制上下文只带有限的常量事实；普通值和副作用始终来自原 SSA。
use super::*;
mod tree;
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fmt::Write,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Fact {
    Number(BitConst),
    Stack(u64),
}
#[derive(Clone, Default, Debug, PartialEq, Eq, Hash)]
struct Facts {
    known: BTreeMap<ValueId, Fact>,
    // 仅跟踪同一 SP 初值上的完整、无重叠写。真实 load/store 仍照常执行。
    slots: BTreeMap<(u64, u32), BitConst>,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Exit {
    Keep,
    Direct(EdgeId),
    Split(ValueId, EdgeId, EdgeId),
}

impl Facts {
    fn number(&self, v: ValueId) -> Option<&BitConst> {
        match self.known.get(&v)? {
            Fact::Number(c) => Some(c),
            _ => None,
        }
    }
    fn stack(&self, v: ValueId) -> Option<u64> {
        match self.known.get(&v)? {
            Fact::Stack(d) => Some(*d),
            _ => None,
        }
    }
    fn eval(&self, op: &PureOp, args: &[ValueId]) -> Option<Fact> {
        use PureOp::*;
        let x = args[0];
        if matches!(op, Copy) {
            return self.known.get(&x).cloned();
        }
        if matches!(op, Select) {
            if let Some(c) = self.number(x) {
                return self.known.get(&args[if c.is_zero() { 2 } else { 1 }]).cloned();
            }
            if self.known.get(&args[1]) == self.known.get(&args[2]) {
                return self.known.get(&args[1]).cloned();
            }
            return None;
        }
        if matches!(op, Add | Sub) {
            let y = args[1];
            let (base, k) = if matches!(op, Add) && self.stack(y).is_some() { (y, x) } else { (x, y) };
            if let Some(d) = self.stack(base) {
                let c = self.number(k)?;
                let value = c.as_u128()? as u64;
                let mask = if c.width == 32 { u32::MAX as u64 } else { u64::MAX };
                return Some(Fact::Stack((if matches!(op, Add) { d.wrapping_add(value) } else { d.wrapping_sub(value) }) & mask));
            }
        }
        if let ICmp(pred) = op
            && args[0] == args[1]
        {
            return Some(Fact::Number(BitConst::new(1, matches!(pred, Predicate::Eq | Predicate::Ule | Predicate::Sle) as u128)));
        }
        let values = args.iter().map(|&v| self.number(v).cloned()).collect::<Option<Vec<_>>>()?;
        Some(Fact::Number(op.evaluate(&values).ok()?))
    }
    fn run(&mut self, f: &MirFunction, b: BlockId, assume: Option<(ValueId, bool)>) -> Vec<ValueId> {
        let mut choices = vec![];
        for id in &f.blocks[b.0].body {
            let ins = f.insts[id.0].as_ref().unwrap();
            let dst = ins.results[0];
            match &ins.kind {
                InstKind::Pure { op, args } => {
                    if matches!(op, PureOp::Select)
                        && self.number(args[0]).is_none()
                        && self.number(args[1]).is_some()
                        && self.number(args[2]).is_some()
                        && self.number(args[1]) != self.number(args[2])
                    {
                        choices.push(args[0]);
                    }
                    if let Some(fact) = self.eval(op, args) {
                        self.known.insert(dst, fact);
                    }
                }
                InstKind::Effect { op, args, .. } => match op {
                    EffectOp::Call { .. } => self.slots.clear(),
                    EffectOp::Load { bits } => {
                        if let Some(d) = self.stack(args[0])
                            && let Some(c) = self.slots.get(&(d, *bits))
                        {
                            self.known.insert(dst, Fact::Number(c.clone()));
                        }
                    }
                    EffectOp::Store => {
                        let Some(at) = self.stack(args[0]) else {
                            self.slots.clear();
                            continue;
                        };
                        let n = f.bits(args[1]);
                        let mask = if f.bits(args[0]) == 32 { u32::MAX as u64 } else { u64::MAX };
                        self.slots.retain(|&(d, bits), _| {
                            (at.wrapping_sub(d) & mask) >= u64::from(bits / 8) && (d.wrapping_sub(at) & mask) >= u64::from(n / 8)
                        });
                        if let Some(c) = self.number(args[1]).cloned() {
                            self.slots.insert((at, n), c);
                        }
                    }
                },
                _ => unreachable!(),
            }
            if let Some((v, t)) = assume
                && dst == v
            {
                self.known.insert(v, Fact::Number(BitConst::new(1, t as u128)));
            }
        }
        choices
    }
    fn direct(&self, t: &Terminator) -> Option<EdgeId> {
        match t {
            Terminator::Jump { edge, .. } => Some(*edge),
            Terminator::Branch { condition, yes, no, .. } => Some(if self.number(*condition)?.is_zero() { *no } else { *yes }),
            Terminator::Switch { index, cases, default, .. } => {
                let x = self.number(*index)?;
                Some(cases.iter().find(|(c, _)| c == x).map_or(*default, |p| p.1))
            }
            _ => None,
        }
    }
}

struct Version {
    source: BlockId,
    facts: Facts,
    exit: Exit,
    edges: Vec<(EdgeId, usize)>,
}

pub(crate) struct DispatchPlan {
    versions: Vec<Version>,
    groups: Vec<usize>,
    incoming: Vec<Vec<(ValueId, ValueId)>>,
}

// SCC 只提供候选和解释，不凭强连通分量或高入度判死边。
fn components(f: &MirFunction) -> Vec<Vec<usize>> {
    let n = f.blocks.len();
    let (mut succ, mut pred) = (vec![vec![]; n], vec![vec![]; n]);
    for e in &f.edges {
        succ[e.from.0].push(e.to.0);
        pred[e.to.0].push(e.from.0);
    }
    let mut seen = vec![false; n];
    let mut finish = vec![];
    let mut work = vec![(f.entry.0, false)];
    while let Some((v, done)) = work.pop() {
        if done {
            finish.push(v);
            continue;
        }
        if std::mem::replace(&mut seen[v], true) {
            continue;
        }
        work.push((v, true));
        work.extend(succ[v].iter().map(|&x| (x, false)));
    }
    let mut result = vec![];
    while let Some(v) = finish.pop() {
        if !seen[v] {
            continue;
        }
        let mut scc = vec![];
        let mut queue = vec![v];
        while let Some(i) = queue.pop() {
            if !std::mem::replace(&mut seen[i], false) {
                continue;
            }
            scc.push(i);
            queue.extend(&pred[i]);
        }
        if scc.len() > 1 || succ[v].contains(&v) {
            result.push(scc);
        }
    }
    result
}

impl MirFunction {
    /// 只接收 native 导入器的未优化图。每个跨块引用都要经过目标 Phi，便于上下文特化。
    pub fn recover_dispatch(&self) -> Result<(Self, String)> {
        let (plan, report) = self.analyze_dispatch()?;
        Ok((self.apply_dispatch(plan)?, report))
    }
    pub(crate) fn analyze_dispatch(&self) -> Result<(DispatchPlan, String)> {
        self.verify()?;
        let mut report = String::from("# 原生控制流恢复\n\n按输入边实例化；未知调用仅分析正常返回，保留效果和调用点。\n\n");
        let scc = components(self);
        writeln!(report, "循环 SCC：{}；各分量块数：{:?}。\n", scc.len(), scc.iter().map(Vec::len).collect::<Vec<_>>())?;
        let mut proofs = HashMap::new();
        for b in &self.blocks {
            let Some(Terminator::Branch { condition, .. }) = b.terminator else { continue };
            let ValueDef::Instruction { inst, .. } = self.values[condition.0].def else { continue };
            let InstKind::Pure { op: PureOp::ICmp(pred @ (Predicate::Eq | Predicate::Ne)), args } =
                &self.insts[inst.0].as_ref().unwrap().kind
            else {
                continue;
            };
            let (mut atoms, mut memo) = (HashMap::new(), HashMap::new());
            if let Some(a) = self.to_expr(args[0], &mut atoms, &mut memo)
                && let Some(b) = self.to_expr(args[1], &mut atoms, &mut memo)
                && matches!(a.verify_mba(&b, None, Default::default()), crate::symbolic::mba::Verdict::Equivalent(_))
            {
                proofs.insert(condition, *pred == Predicate::Eq);
            }
        }
        writeln!(report, "全局恒定的相等/不等谓词（不含入边条件）：{}。\n", proofs.len())?;
        let mut constants = Facts::default();
        let mut domain = HashSet::new();
        let mut offsets = HashSet::from([0u64]);

        for (i, val) in self.values.iter().enumerate() {
            let v = ValueId(i);
            match &val.def {
                ValueDef::Constant(c) => {
                    constants.known.insert(v, Fact::Number(c.clone()));
                }
                _ => {}
            }
        }
        for p in &self.parameters {
            if matches!(p.name.as_str(), "rsp" | "esp" | "sp") {
                constants.known.insert(p.value, Fact::Stack(0));
            }
        }
        // 有限域由指令中的常量、块内可折叠值及帧偏移组成，不按某条路径的迭代次数截断。
        for b in 0..self.blocks.len() {
            let mut local = constants.clone();
            // 只用于收集有限偏移集合，不把假设带入后面的可达性证明。
            for &phi in &self.blocks[b].phis {
                let v = self.insts[phi.0].as_ref().unwrap().results[0];
                if matches!(self.values[v.0].ty, Type::Bits(32 | 64)) {
                    local.known.insert(v, Fact::Stack(0));
                }
            }
            local.run(self, BlockId(b), None);
            for fact in local.known.values() {
                if let Fact::Stack(d) = fact {
                    offsets.insert(*d);
                }
                if let Fact::Number(c) = fact
                    && let Some(x) = c.as_u128()
                {
                    domain.insert(x);
                    offsets.insert(x as u64);
                    offsets.insert((x as u64).wrapping_neg());
                }
            }
        }
        let mut incoming = vec![vec![]; self.edges.len()];
        for block in &self.blocks {
            for id in &block.phis {
                let ins = self.insts[id.0].as_ref().unwrap();
                let InstKind::Phi { incoming: args } = &ins.kind else { unreachable!() };
                for &(e, v) in args {
                    incoming[e.0].push((ins.results[0], v));
                }
            }
        }
        let mut versions = vec![Version { source: self.entry, facts: Facts::default(), exit: Exit::Keep, edges: vec![] }];
        let mut seen = HashMap::from([((self.entry, Facts::default()), 0)]);
        let mut cursor = 0;
        while cursor < versions.len() {
            let k = cursor;
            cursor += 1;
            let b = versions[k].source;
            let block = &self.blocks[b.0];
            let pc = block.origins.first().map_or(0, |o| o.0);
            let term = block.terminator.as_ref().unwrap();
            let mut env = versions[k].facts.clone();
            env.known.extend(constants.known.clone());
            let mut out = env.clone();
            let choices = out.run(self, b, None);
            if let Terminator::Branch { condition, .. } = term
                && let Some(&truth) = proofs.get(condition)
            {
                out.known.insert(*condition, Fact::Number(BitConst::new(1, truth as u128)));
            }
            let mut arms = vec![];
            let mut exit = Exit::Keep;
            if let Some(e) = out.direct(term)
                && !matches!(term, Terminator::Jump { .. })
            {
                exit = Exit::Direct(e);
                arms.push((e, out.clone()));
            } else if !matches!(term, Terminator::Return { .. } | Terminator::ResidualExit { .. }) {
                for c in choices {
                    let mut paths = Vec::new();
                    for test in [true, false] {
                        let mut path = env.clone();
                        path.known.insert(c, Fact::Number(BitConst::new(1, test as u128)));
                        path.run(self, b, Some((c, test)));
                        if let Some(e) = path.direct(term) {
                            paths.push((e, path));
                        }
                    }
                    if paths.len() == 2 {
                        exit = Exit::Split(c, paths[0].0, paths[1].0);
                        arms = paths;
                        break;
                    }
                }
                if arms.is_empty() {
                    for e in term.edges() {
                        arms.push((e, out.clone()));
                    }
                }
            }

            writeln!(report, "## v{k} · bb{} · {pc:#x}\n", b.0)?;
            writeln!(report, "- 终结：`{exit:?}`；原式 `{term:?}`")?;
            if matches!(exit, Exit::Keep) && matches!(term, Terminator::Branch { .. } | Terminator::Switch { .. }) {
                writeln!(report, "- 保留：当前事实不足以唯一判定，保留所有未证伪路径。")?;
            }
            let mut edges = vec![];
            for (arm, (edge, mut path)) in arms.into_iter().enumerate() {
                let to = self.edges[edge.0].to;
                let mut facts = Facts::default();
                for &(dst, old) in &incoming[edge.0] {
                    if let Some(v) = path.known.get(&old) {
                        let keep = match v {
                            Fact::Number(c) => c.as_u128().is_some_and(|x| domain.contains(&x) || x <= 1),
                            Fact::Stack(d) => offsets.contains(d),
                        };
                        if keep {
                            facts.known.insert(dst, v.clone());
                        }
                    }
                }
                // 只跨边保留固定栈偏移。调用和未知别名会使缓存失效。
                // 槽偏移是已知帧基址与指令位移之和，未必自身是指令常量。
                // 入口的栈基址已限制在有限域内，块内由此算出的写地址仍是有限集合。
                path.slots.retain(|_, c| c.as_u128().is_some_and(|x| domain.contains(&x)));
                facts.slots = std::mem::take(&mut path.slots);
                let id = *seen.entry((to, facts.clone())).or_insert_with(|| {
                    let id = versions.len();
                    versions.push(Version { source: to, facts, exit: Exit::Keep, edges: vec![] });
                    id
                });
                let dest = self.blocks[to.0].origins.first().map_or(0, |o| o.0);
                let binds = incoming[edge.0]
                    .iter()
                    .map(|&(dst, src)| {
                        let c = path.number(src).map(|x| format!("={}", x.hex())).unwrap_or_default();
                        format!("%{}←%{}{c}", dst.0, src.0)
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let guard = match exit {
                    Exit::Split(c, ..) => format!("%{} = {}", c.0, arm == 0),
                    _ => match term {
                        Terminator::Branch { condition, yes, .. } => format!("%{} = {}", condition.0, *yes == edge),
                        _ => "无条件或保留原目标".into(),
                    },
                };
                writeln!(report, "- {guard} · e{} → v{id} ({dest:#x})：`{binds}`", edge.0)?;
                edges.push((edge, id));
            }
            report.push('\n');
            versions[k].exit = exit;
            versions[k].edges = edges;
        }
        let mut summaries = String::new();
        let mut done = HashSet::new();
        for (i, v) in versions.iter().enumerate() {
            if !done.contains(&v.source)
                && let Some(text) = tree::describe(self, v.source, &v.facts, &incoming)
            {
                writeln!(summaries, "入边环境 v{i}\n\n{text}")?;
                done.insert(v.source);
            }
        }
        report.insert_str(report.find("## v0").unwrap_or(report.len()), &summaries);
        // 相同原块、相同出口和相同后继等价类才能合流。保留原边号以区分共享目标的 Phi。
        let mut groups: Vec<_> = versions.iter().map(|v| v.source.0).collect();
        loop {
            let mut classes = HashMap::new();
            let next: Vec<_> = versions
                .iter()
                .map(|v| {
                    let key = (v.source, v.exit.clone(), v.edges.iter().map(|&(e, k)| (e, groups[k])).collect::<Vec<_>>());
                    let n = classes.len();
                    *classes.entry(key).or_insert(n)
                })
                .collect();
            if next == groups {
                break;
            }
            groups = next;
        }
        let count = groups.iter().copied().max().unwrap() + 1;
        writeln!(report, "共 {} 个可达上下文，按后继等价关系归为 {count} 组（含入口）。", versions.len())?;
        Ok((DispatchPlan { versions, groups, incoming }, report))
    }
    pub(crate) fn apply_dispatch(&self, plan: DispatchPlan) -> Result<Self> {
        let DispatchPlan { versions, groups, incoming } = plan;
        let mut representatives = BTreeMap::new();
        for (i, &g) in groups.iter().enumerate() {
            representatives.entry(g).or_insert(i);
        }
        let mut f = Self::new(self.name.clone(), self.return_bits);
        let mut shared = HashMap::new();
        for p in &self.parameters {
            shared.insert(p.value, f.parameter(p.name.clone(), self.values[p.value.0].ty.clone()));
        }
        for (i, v) in self.values.iter().enumerate() {
            if let ValueDef::Constant(c) = &v.def {
                shared.insert(ValueId(i), f.constant(c.clone()));
            }
        }
        let mut maps = vec![];
        let mut links = vec![];
        for (&g, &k) in &representatives {
            let version = &versions[k];
            let src = &self.blocks[version.source.0];
            let b = f.block(src.origins.clone());
            let mut map = HashMap::new();
            for id in &src.phis {
                let old = self.insts[id.0].as_ref().unwrap().results[0];
                map.insert(old, f.phi(b, self.values[old.0].ty.clone()));
            }
            for id in &src.body {
                let ins = self.insts[id.0].as_ref().unwrap();
                let get = |v: &ValueId| {
                    map.get(v)
                        .or_else(|| shared.get(v))
                        .copied()
                        .ok_or_else(|| format!("bb{} 中存在未经入口 Phi 的跨块引用 {v:?}", version.source.0))
                };
                let args = |a: &[ValueId]| a.iter().map(get).collect::<std::result::Result<Vec<_>, _>>();
                let values = match &ins.kind {
                    InstKind::Pure { op, args: a } => vec![f.emit(b, op.clone(), args(a)?)?],
                    InstKind::Effect { op, state, args: a } => f.effect(b, op.clone(), get(state)?, args(a)?)?,
                    _ => unreachable!(),
                };
                f.insts.last_mut().unwrap().as_mut().unwrap().origins = ins.origins.clone();
                map.extend(ins.results.iter().copied().zip(values));
            }
            let get = |v: &ValueId| map.get(v).or_else(|| shared.get(v)).copied().ok_or("终结式含未绑定 SSA 值");
            let t = src.terminator.as_ref().unwrap();
            let state = get(&t.state())?;
            let mut new = vec![];
            for &(old, dest) in &version.edges {
                let to = BlockId(groups[dest]);
                let edge = f.edge(b, to);
                links.push((g, edge, old, to));
                new.push(edge);
            }
            let term = match &version.exit {
                Exit::Direct(_) => Terminator::Jump { edge: new[0], state },
                Exit::Split(cond, _, _) => Terminator::Branch { condition: get(cond)?, yes: new[0], no: new[1], state },
                Exit::Keep => match t {
                    Terminator::Jump { .. } => Terminator::Jump { edge: new[0], state },
                    Terminator::Branch { condition, .. } => {
                        Terminator::Branch { condition: get(condition)?, yes: new[0], no: new[1], state }
                    }
                    Terminator::Switch { index, cases, .. } => Terminator::Switch {
                        index: get(index)?,
                        cases: cases.iter().zip(&new).map(|((c, _), &e)| (c.clone(), e)).collect(),
                        default: *new.last().unwrap(),
                        state,
                    },
                    Terminator::Return { value, .. } => Terminator::Return { value: get(value)?, state },
                    Terminator::ResidualExit { selector, .. } => Terminator::ResidualExit { selector: get(selector)?, state },
                },
            };
            f.blocks[b.0].terminator = Some(term);
            maps.push(map);
        }
        for (from, e, old, to) in links {
            for &(dst, src) in &incoming[old.0] {
                let actual = maps[from].get(&src).or_else(|| shared.get(&src)).copied().ok_or("入边引用非局部 SSA 值")?;
                let ValueDef::Instruction { inst, .. } = f.values[maps[to.0][&dst].0].def else { unreachable!() };
                let InstKind::Phi { incoming } = &mut f.insts[inst.0].as_mut().unwrap().kind else { unreachable!() };
                incoming.push((e, actual));
            }
        }
        f.revision = self.revision + 1;
        f.verify()?;
        f.fuse_chains()?;
        Ok(f)
    }

    // 只合并无条件、目标没有其他前驱的串联块。先改写内部 Phi，再一次性重映射边。
    pub(super) fn fuse_chains(&mut self) -> Result<()> {
        let n = self.blocks.len();
        let mut internal = vec![None; n];
        let mut indegree = vec![0; n];
        for e in &self.edges {
            indegree[e.to.0] += 1;
        }
        let mut remove = HashSet::new();
        for (i, b) in self.blocks.iter().enumerate() {
            if let Some(Terminator::Jump { edge, .. }) = b.terminator {
                let dst = self.edges[edge.0].to;
                if indegree[dst.0] == 1 && dst.0 != i {
                    internal[dst.0] = Some(edge);
                    remove.insert(edge);
                }
            }
        }
        if remove.is_empty() {
            return Ok(());
        }
        let mut aliases = HashMap::new();
        for (i, e) in internal.iter().enumerate() {
            if e.is_none() {
                continue;
            }
            for &id in &self.blocks[i].phis {
                let phi = self.insts[id.0].take().unwrap();
                let InstKind::Phi { incoming } = phi.kind else { unreachable!() };
                aliases.insert(phi.results[0], incoming[0].1);
            }
        }
        let resolve = |v: &mut ValueId| {
            while let Some(&old) = aliases.get(v) {
                *v = old;
            }
        };
        let mut blocks = vec![];
        let mut block_ids = vec![BlockId(0); n];
        for i in 0..n {
            if internal[i].is_some() {
                continue;
            }
            let mut b = i;
            let mut merged = Block { phis: self.blocks[i].phis.clone(), body: vec![], terminator: None, origins: vec![] };
            loop {
                block_ids[b] = BlockId(blocks.len());
                let next = &mut self.blocks[b];
                merged.origins.append(&mut next.origins);
                merged.body.append(&mut next.body);
                let term = next.terminator.take().unwrap();
                if let Terminator::Jump { edge, .. } = term
                    && remove.contains(&edge)
                {
                    b = self.edges[edge.0].to.0;
                    continue;
                }
                merged.terminator = Some(term);
                break;
            }
            blocks.push(merged);
        }
        let mut edges = vec![];
        let mut ids = HashMap::new();
        for (i, e) in self.edges.iter().enumerate() {
            if remove.contains(&EdgeId(i)) {
                continue;
            }
            ids.insert(EdgeId(i), EdgeId(edges.len()));
            edges.push(Edge { from: block_ids[e.from.0], to: block_ids[e.to.0] });
        }
        for inst in self.insts.iter_mut().flatten() {
            match &mut inst.kind {
                InstKind::Phi { incoming } => {
                    for (e, v) in incoming {
                        *e = ids[e];
                        resolve(v);
                    }
                }
                InstKind::Pure { args, .. } => args.iter_mut().for_each(resolve),
                InstKind::Effect { args, state, .. } => {
                    args.iter_mut().for_each(resolve);
                    resolve(state);
                }
            }
        }
        for b in &mut blocks {
            match b.terminator.as_mut().unwrap() {
                Terminator::Jump { edge, state } => {
                    *edge = ids[edge];
                    resolve(state);
                }
                Terminator::Branch { condition, yes, no, state } => {
                    resolve(condition);
                    *yes = ids[yes];
                    *no = ids[no];
                    resolve(state);
                }
                Terminator::Switch { index, cases, default, state } => {
                    resolve(index);
                    resolve(state);
                    *default = ids[default];
                    for (_, e) in cases {
                        *e = ids[e];
                    }
                }
                Terminator::Return { value, state } => {
                    resolve(value);
                    resolve(state);
                }
                Terminator::ResidualExit { selector, state } => {
                    resolve(selector);
                    resolve(state);
                }
            }
        }
        self.entry = block_ids[self.entry.0];
        self.blocks = blocks;
        self.edges = edges;
        self.revision += 1;
        self.verify()
    }
}
