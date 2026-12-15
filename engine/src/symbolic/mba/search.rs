//! 先在整根上尝试重建，再自底向上优化可分离子图。候选生成器不能自行批准替换。
use super::*;
use std::collections::HashMap;

fn children(e: &E) -> Vec<E> {
    match e.as_ref() {
        Expr::Op { args, .. } => args.clone(),
        Expr::Ite { condition, yes, no } => vec![condition.clone(), yes.clone(), no.clone()],
        Expr::Extract { value, .. } => vec![value.clone()],
        Expr::Concat { high, low } => vec![high.clone(), low.clone()],
        _ => Vec::new(),
    }
}

fn rebuild(e: &E, args: Vec<E>) -> E {
    match e.as_ref() {
        Expr::Op { opcode, size, .. } => Expr::op(*opcode, args, *size).unwrap(),
        Expr::Ite { .. } => Expr::ite(args[0].clone(), args[1].clone(), args[2].clone()),
        Expr::Extract { offset, size, .. } => Expr::extract(&args[0], *offset, *size),
        Expr::Concat { .. } => Expr::concat(args[0].clone(), args[1].clone()),
        _ => e.clone(),
    }
}

pub(super) fn postorder(root: &E) -> Vec<E> {
    let mut order = Vec::new();
    let mut stack = vec![(root.clone(), false)];
    let mut seen = HashSet::new();
    while let Some((e, ready)) = stack.pop() {
        if ready {
            order.push(e);
        } else if seen.insert(Rc::as_ptr(&e)) {
            stack.push((e.clone(), true));
            stack.extend(children(&e).into_iter().rev().map(|c| (c, false)));
        }
    }
    order
}

// 定值探针只能用于证伪。即使所有探针匹配，也必须继续做精确判定。
pub(super) fn refuted(a: &E, b: &E, guard: Option<&E>) -> bool {
    let mut order = postorder(a);
    order.extend(postorder(b));
    if let Some(g) = guard {
        order.extend(postorder(g));
    }
    'sample: for sample in [0, 1, 2, 3, u64::MAX, 0x8080808080808080, 0xaaaaaaaaaaaaaaaa] {
        let mut values: HashMap<*const Expr, E> = HashMap::new();
        for e in &order {
            if let Expr::Op { opcode: IntDiv | IntSDiv | IntRem | IntSRem, args, .. } = e.as_ref()
                && values[&Rc::as_ptr(&args[1])].as_const() == Some(0)
            {
                continue 'sample;
            }
            let v = match e.as_ref() {
                Expr::Input(_) => constant(sample, e.size()),
                Expr::FlagInput(_) => constant(sample & 1, 1),
                _ => rebuild(e, children(e).iter().map(|v| values[&Rc::as_ptr(v)].clone()).collect()),
            };
            values.insert(Rc::as_ptr(e), v);
        }
        let val = |e: &E| values[&Rc::as_ptr(e)].as_const();
        if guard.is_none_or(|g| val(g).is_some_and(|v| v != 0))
            && let (Some(x), Some(y)) = (val(a), val(b))
            && x != y
        {
            return true;
        }
    }
    false
}

fn atoms(root: &E) -> Vec<E> {
    let mut vars = Vec::new();
    let mut todo = vec![root.clone()];
    let mut seen = HashSet::new();
    while let Some(e) = todo.pop() {
        if !seen.insert(Rc::as_ptr(&e)) {
            continue;
        }
        match e.as_ref() {
            Expr::Input(_) | Expr::FlagInput(_) => {
                if !vars.contains(&e) {
                    vars.push(e);
                }
            }
            Expr::Extract { value, .. } if matches!(value.as_ref(), Expr::Input(_)) => {
                if !vars.contains(&e) {
                    vars.push(e);
                }
            }
            _ => todo.extend(children(&e).into_iter().rev()),
        }
    }
    vars
}

// 同一窗口的所有候选共用预算、目标位向量及结构去重集合。
struct Window<'a> {
    root: &'a E,
    bits: &'a mut Bits<'static>,
    budget: &'a mut MbaBudget,
    best: E,
    score: Cost,
    method: Proof,
    attempts: HashSet<E>,
    target: Option<Vec<usize>>,
}

impl Window<'_> {
    // None 表示预算耗尽。验证失败不改变已证的最优候选。
    fn consider(&mut self, candidate: E, algebraic: bool) -> Option<()> {
        if candidate.size() != self.root.size() || candidate == *self.root {
            return Some(());
        }
        let price = cost(&candidate);
        if price >= self.score || price.depth > self.budget.max_depth || !self.attempts.insert(candidate.clone()) {
            return Some(());
        }
        self.budget.candidates = self.budget.candidates.checked_sub(1)?;
        let proof = if algebraic {
            let Some(p) = algebra::prove(self.root, &candidate, &mut self.budget.algebra_work) else { return Some(()) };
            p
        } else {
            if self.target.is_none() {
                self.target = Some(self.bits.mba_value(self.root)?);
            }
            if self.bits.mba_value(&candidate)? != *self.target.as_ref().unwrap() {
                return Some(());
            }
            Proof::DecisionDiagram
        };
        self.score = price;
        self.method = proof;
        self.best = candidate;
        Some(())
    }

    fn run(&mut self) -> Option<()> {
        if self.score.nodes == 1 {
            return Some(());
        }
        if self.budget.candidates == 0 {
            return None;
        }
        let width = self.root.size();
        if matches!(
            self.root.as_ref(),
            Expr::Op { opcode: IntAdd | IntSub | Int2Comp | IntNegate | IntMult | IntLeft | IntAnd | IntOr | IntXor, .. }
        ) && let Some(mut candidates) = algebra::synthesize(self.root, &mut self.budget.algebra_work)
        {
            candidates.sort_by_key(|e| cost(e));
            for c in &candidates {
                self.consider(c.clone(), true)?;
                if self.method != Proof::Structural {
                    return Some(());
                }
            }
            // 代数不完备时才交给位级证明，避免错误猜测先耗尽乘法器的 BDD 预算。
            self.attempts.clear();
            for c in candidates {
                self.consider(c, false)?;
                if self.method != Proof::Structural {
                    return Some(());
                }
            }
        }
        if self.method != Proof::Structural {
            return Some(());
        }
        if let Expr::Op { opcode: code @ (IntDiv | IntSDiv | IntRem | IntSRem), args, .. } = self.root.as_ref()
            && args[0] == args[1]
        {
            // 已在 check_domain 证明分母非零。
            self.consider(constant(matches!(code, IntDiv | IntSDiv) as u64, width), false)?;
            return Some(());
        }
        if self.target.is_none() {
            self.target = Some(self.bits.mba_value(self.root)?);
        }
        let vars = atoms(self.root);
        for atom in &vars {
            self.consider(atom.clone(), false)?;
            if self.score.nodes == 1 {
                return Some(());
            }
        }
        if let Some((p, yes, no)) = self.bits.mba_choice(self.target.as_ref().unwrap()) {
            let (a, b) = (constant(yes, width), constant(no, width));
            if p == 0 {
                return self.consider(b, false);
            }
            for (i, x) in vars.iter().enumerate() {
                let v = self.bits.mba_value(x)?;
                let [lo, hi, nlo, nhi] = self.bits.mba_bounds(&v, p)?;
                let mut predicate = |test: E| {
                    if width == 1 {
                        self.consider(test.clone(), false)?;
                    }
                    self.consider(Expr::ite(test.clone(), a.clone(), b.clone()), false)?;
                    self.consider(Expr::ite(test, b.clone(), a.clone()), false)
                };
                for (code, bound) in [
                    (IntSLess, 0),
                    (IntEqual, lo),
                    (IntEqual, nlo),
                    (IntLess, nlo),
                    (IntLess, lo),
                    (IntLessEqual, hi),
                    (IntLessEqual, nhi),
                    (IntSLess, nlo),
                    (IntSLess, lo),
                ] {
                    predicate(op(code, x.clone(), constant(bound, x.size())))?;
                }
                for y in &vars[i + 1..] {
                    if x.size() != y.size() {
                        continue;
                    }
                    for code in [IntEqual, IntNotEqual, IntLess, IntSLess, IntLessEqual, IntSLessEqual] {
                        predicate(op(code, x.clone(), y.clone()))?;
                    }
                }
            }
        }
        // 复用子式或直接从输入综合一元、二元字级候选，逐一验证，而非按样本命中替换。
        for child in children(self.root) {
            self.consider(child, false)?;
        }
        if self.score.nodes > 2 && self.method == Proof::Structural && !matches!(self.root.as_ref(), Expr::Ite { .. }) {
            for x in vars.iter().filter(|x| x.size() == width) {
                for code in [IntNegate, Int2Comp] {
                    self.consider(Expr::op(code, vec![x.clone()], width).unwrap(), false)?;
                }
                for y in vars.iter().filter(|y| y.size() == width && *y != x) {
                    for code in [IntAdd, IntSub, IntAnd, IntOr, IntXor] {
                        if self.budget.candidates == 0 {
                            return None;
                        }
                        self.consider(op(code, x.clone(), y.clone()), false)?;
                    }
                }
            }
        }
        if self.budget.algebra_work == 0 && self.method == Proof::Structural {
            return None;
        }
        Some(())
    }
}

fn choose(root: &E, bits: &mut Bits<'static>, budget: &mut MbaBudget, exhausted: &mut bool) -> (E, Proof) {
    let mut window = Window {
        root,
        bits,
        budget,
        best: root.clone(),
        score: cost(root),
        method: Proof::Structural,
        attempts: HashSet::new(),
        target: None,
    };
    if window.run().is_none() {
        *exhausted = true;
    }
    (window.best, window.method)
}

pub(super) fn optimize(root: &E, bits: &mut Bits<'static>, budget: &mut MbaBudget, exhausted: &mut bool) -> (E, Proof) {
    let (best, method) = choose(root, bits, budget, exhausted);
    if method != Proof::Structural || *exhausted {
        return (best, method);
    }
    let mut rewritten: HashMap<*const Expr, E> = HashMap::new();
    for node in postorder(root) {
        let mut changed = false;
        let args = children(&node)
            .iter()
            .map(|x| {
                let new = &rewritten[&Rc::as_ptr(x)];
                changed |= !Rc::ptr_eq(new, x);
                new.clone()
            })
            .collect();
        let mut result = if changed { rebuild(&node, args) } else { node.clone() };
        if !Rc::ptr_eq(root, &node) && !*exhausted && matches!(result.as_ref(), Expr::Op { .. } | Expr::Ite { .. }) {
            result = choose(&result, bits, budget, exhausted).0;
        }
        rewritten.insert(Rc::as_ptr(&node), result);
    }
    (rewritten.remove(&Rc::as_ptr(root)).unwrap(), Proof::Composition)
}
