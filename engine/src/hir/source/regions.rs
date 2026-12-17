use super::*;
use Stmt::*;

impl Expr {
    pub(super) fn walk(&self, visit: &mut impl FnMut(ValueId)) {
        match self {
            Self::Value(v) => visit(*v),
            Self::Load(a, _) | Self::Contains(a, _) | Self::Fold(_, a) => a.walk(visit),
            Self::Op(_, args, _) => {
                for a in args {
                    a.walk(visit)
                }
            }
            _ => {}
        }
    }
    pub(super) fn substitute(&mut self, vars: &[(ValueId, Expr)]) {
        match self {
            Self::Value(v) => {
                if let Some((_, src)) = vars.iter().find(|p| p.0 == *v) {
                    *self = src.clone()
                }
            }
            Self::Load(a, _) | Self::Contains(a, _) | Self::Fold(_, a) => a.substitute(vars),
            Self::Op(_, args, _) => {
                for a in args {
                    a.substitute(vars)
                }
            }
            _ => {}
        }
    }
    pub(super) fn invert(self) -> Self {
        if let Self::Op(PureOp::ICmp(pred), args, 1) = self {
            let mut args = args;
            let opposite = match pred {
                Predicate::Eq => Predicate::Ne,
                Predicate::Ne => Predicate::Eq,
                Predicate::Slt => {
                    args.reverse();
                    Predicate::Sle
                }
                Predicate::Sle => {
                    args.reverse();
                    Predicate::Slt
                }
                Predicate::Ult => {
                    args.reverse();
                    Predicate::Ule
                }
                Predicate::Ule => {
                    args.reverse();
                    Predicate::Ult
                }
            };
            return Self::Op(PureOp::ICmp(opposite), args, 1);
        }
        Self::Op(PureOp::Not, vec![self], 1)
    }
}

pub(super) fn visit(body: &[Stmt], f: &mut impl FnMut(&Stmt)) {
    for s in body {
        f(s);
        match s {
            If(_, a, b) => {
                visit(a, f);
                visit(b, f);
            }
            Loop(inner) | Repeat(_, inner) => visit(inner, f),
            Switch(_, arms) => {
                for (_, arm) in arms {
                    visit(arm, f)
                }
            }
            _ => {}
        }
    }
}
impl Stmt {
    pub(super) fn uses(&self, mut f: impl FnMut(&Expr)) {
        match self {
            Call { args, target, .. } => {
                f(target);
                for v in args {
                    f(v)
                }
            }
            Read(_, a, _) | If(a, ..) | Return(a) | Residual(a) | Switch(a, _) => f(a),
            Write(a, v, _) => {
                f(a);
                f(v)
            }
            Copy(pairs) => {
                for (_, src) in pairs {
                    f(src)
                }
            }
            _ => {}
        }
    }
}

fn exits(body: &[Stmt]) -> bool {
    matches!(body.last(), Some(Return(_) | Residual(_) | Break))
}
pub(super) fn rewrite(body: &mut Vec<Stmt>, f: &mut impl FnMut(&mut Vec<Stmt>)) {
    for stmt in body.iter_mut() {
        match stmt {
            If(_, a, b) => {
                rewrite(a, f);
                rewrite(b, f)
            }
            Loop(inner) | Repeat(_, inner) => rewrite(inner, f),
            Switch(_, arms) => {
                for (_, arm) in arms {
                    rewrite(arm, f)
                }
            }
            _ => {}
        }
    }
    f(body)
}

// 将 Phi 的并行赋值代入只含 return 的共享出口。不能依次替换，否则交换两个值时会读到新值。
fn return_edge(body: &mut Vec<Stmt>, ret: &Expr) {
    body.pop();
    let mut value = ret.clone();
    if let Some(Copy(vars)) = body.last() {
        value.substitute(vars);
        body.pop();
    }
    body.push(Return(value));
}

impl SourceView<'_> {
    fn prune(&self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>) {
        loop {
            let mut live = HashSet::new();
            for stmts in blocks.values() {
                visit(stmts, &mut |s| {
                    s.uses(|v| {
                        v.walk(&mut |x| {
                            live.insert(x);
                        })
                    })
                })
            }
            let mut changed = false;
            for stmts in blocks.values_mut() {
                rewrite(stmts, &mut |body| {
                    body.retain_mut(|s| match s {
                        Copy(vars) => {
                            let n = vars.len();
                            vars.retain(|(dst, _)| live.contains(dst));
                            changed |= vars.len() != n;
                            !vars.is_empty()
                        }
                        Call { dst, .. } => {
                            if dst.is_some_and(|v| !live.contains(&v)) {
                                *dst = None
                            }
                            true
                        }
                        Read(v, _, _)
                            if !live.contains(v)
                                && matches!(self.f.values[v.0].def,ValueDef::Instruction{inst,..} if self.table_reads.contains(&inst)) =>
                        {
                            changed = true;
                            false
                        }
                        _ => true,
                    })
                });
            }
            if !changed {
                break;
            }
        }
    }

    // 仅当两臂将同一宽度的值交给同一 Phi、其提前返回也只依赖该值时合并公共测试。
    fn fold_tail(&mut self, a: &mut Vec<Stmt>, b: &mut Vec<Stmt>) -> Option<Stmt> {
        let candidate = |arm: &[Stmt]| {
            let [Call { dst: Some(out), .. }, If(test, yes, no), Copy(vars)] = arm else { return None };
            let [(dst, value)] = vars.as_slice() else { return None };
            let [Return(ret)] = yes.as_slice() else { return None };
            if !no.is_empty() {
                return None;
            }
            let src = match value {
                Expr::Op(PureOp::ZExt(_), args, _) => &args[0],
                _ => value,
            };
            if src != ret {
                return None;
            }
            let width = match src {
                Expr::Op(PureOp::Extract { offset: 0, bits }, args, _) if args[0] == Expr::Value(*out) => *bits,
                Expr::Value(v) if v == out => self.f.bits(*v),
                _ => return None,
            };
            let Expr::Op(PureOp::ICmp(p), args, _) = test else { return None };
            if &args[0] != src || !matches!(args[1], Expr::Number(..)) {
                return None;
            }
            Some((*dst, width, *p, args[1].clone()))
        };
        let (dst, w, p, k) = candidate(a)?;
        if candidate(b)? != (dst, w, p, k.clone()) {
            return None;
        }
        for arm in [a, b] {
            arm.truncate(1);
            let Call { dst: out, .. } = &mut arm[0] else { unreachable!() };
            *out = Some(dst);
        }
        self.widths.insert(dst, w);
        let v = Expr::Value(dst);
        Some(If(Expr::Op(PureOp::ICmp(p), vec![v.clone(), k], 1), vec![Return(v)], vec![]))
    }

    fn simplify_region(&mut self, body: &mut Vec<Stmt>) -> bool {
        let Some(If(_, _, _)) = body.last() else { return false };
        let If(mut test, mut a, mut b) = body.pop().unwrap() else { unreachable!() };
        // 两棵测试子树必须连同边上的并行复制都一致才能合并。
        if !self.locals.is_empty()
            && let ([If(l, x, y)], [If(r, u, v)]) = (a.as_slice(), b.as_slice())
            && x == u
            && y == v
        {
            body.push(If(Expr::Op(PureOp::Select, vec![test, l.clone(), r.clone()], 1), x.clone(), y.clone()));
            return true;
        }
        let join = match (a.last(), b.last()) {
            (Some(Goto(l)), Some(Goto(r))) if l == r => {
                b.pop();
                a.pop()
            }
            _ => None,
        };
        let tail = if join.is_some() { self.fold_tail(&mut a, &mut b) } else { None };
        if a.is_empty() && !b.is_empty() || exits(&b) && !exits(&a) && !a.is_empty() {
            test = test.invert();
            std::mem::swap(&mut a, &mut b);
        }
        let mut rest = vec![];
        if exits(&a) && !exits(&b) {
            rest = std::mem::take(&mut b)
        }
        let changed = join.is_some() || !rest.is_empty() || a.is_empty() && b.is_empty();
        if !a.is_empty() || !b.is_empty() {
            body.push(If(test, a, b))
        }
        body.extend(rest);
        body.extend(tail);
        body.extend(join);
        changed
    }

    pub(super) fn structure(&mut self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>, log: &mut String) -> Result<()> {
        self.prune(blocks);
        let before = blocks.len();
        // 从最内层的单入口区域向外收缩。只移动唯一入边块；共享尾部先收敛再移动。
        loop {
            let mut changed = false;
            for (&head, body) in blocks.iter_mut() {
                rewrite(body, &mut |v| changed |= self.simplify_region(v));
                // 自环可能位于嵌套判断中。每条出边先做原本的 Phi 复制再 break。
                if !self.locals.is_empty()
                    && let Some(exit) = loop_exit(body, head)
                {
                    let mut inner = std::mem::take(body);
                    rewrite(&mut inner, &mut |arm| {
                        if let Some(Goto(to)) = arm.last() {
                            if *to == head {
                                arm.pop();
                            } else if *to == exit {
                                arm.pop();
                                arm.push(Break);
                            }
                        }
                    });
                    body.extend([Loop(inner), Goto(exit)]);
                    changed = true;
                }
                // 提前返回可能已将尾测循环变成 if (stop) return; goto head。
                if matches!(body.last(),Some(Goto(t)) if *t==head) {
                    body.pop();
                    let inner = std::mem::take(body);
                    body.push(Loop(inner));
                    changed = true;
                }
            }
            let mut incoming = BTreeMap::<BlockId, Vec<BlockId>>::new();
            for (&b, stmts) in blocks.iter() {
                visit(stmts, &mut |s| {
                    if let Goto(dst) = s {
                        incoming.entry(*dst).or_default().push(b)
                    }
                });
            }
            let mut moved = false;
            for (&dst, sources) in &incoming {
                if dst == self.f.entry || sources.contains(&dst) {
                    continue;
                }
                let Some(target) = blocks.get(&dst) else { continue };
                if let [Return(v)] = target.as_slice() {
                    let ret = v.clone();
                    for from in sources {
                        rewrite(blocks.get_mut(from).unwrap(), &mut |arm| {
                            if matches!(arm.last(),Some(Goto(t)) if *t==dst) {
                                return_edge(arm, &ret)
                            }
                        });
                    }
                    blocks.remove(&dst);
                } else if let [from] = sources.as_slice() {
                    let mut moved_body = blocks.remove(&dst).unwrap();
                    rewrite(blocks.get_mut(from).unwrap(), &mut |arm| {
                        if matches!(arm.last(),Some(Goto(t)) if *t==dst) {
                            arm.pop();
                            arm.append(&mut moved_body);
                        }
                    });
                } else {
                    continue;
                }
                moved = true;
                break;
            }
            if !changed && !moved {
                break;
            }
        }
        // 单头尾测循环。多入口或尚有歧义的边保留显式 goto。
        for (&head, body) in blocks.iter_mut() {
            if let Some(If(_, a, b)) = body.last()
                && (matches!(a.last(),Some(Goto(x)) if *x==head) || matches!(b.last(),Some(Goto(x)) if *x==head))
            {
                let If(mut cond, mut again, mut leave) = body.pop().unwrap() else { unreachable!() };
                if !matches!(again.last(),Some(Goto(x)) if *x==head) {
                    cond = cond.invert();
                    std::mem::swap(&mut again, &mut leave);
                }
                again.pop();
                let mut inner = std::mem::take(body);
                inner.push(If(cond.invert(), vec![Break], vec![]));
                inner.extend(again);
                body.push(Loop(inner));
                body.extend(leave);
            }
        }
        self.prune(blocks);
        writeln!(log, "StructureRegions: {before} blocks -> {} regions", blocks.len())?;
        Ok(())
    }
}

fn loop_exit(body: &[Stmt], head: BlockId) -> Option<BlockId> {
    let mut targets = BTreeSet::new();
    fn leaves(body: &[Stmt], targets: &mut BTreeSet<BlockId>) -> bool {
        let Some((last, prefix)) = body.split_last() else { return false };
        if prefix.iter().any(|s| matches!(s, If(..) | Goto(_) | Switch(..) | Loop(_) | Return(_) | Break | Residual(_))) {
            return false;
        }
        match last {
            Goto(b) => {
                targets.insert(*b);
                true
            }
            If(_, a, b) => leaves(a, targets) && leaves(b, targets),
            _ => false,
        }
    }
    if !leaves(body, &mut targets) || targets.len() != 2 || !targets.remove(&head) {
        return None;
    }
    targets.first().copied()
}
