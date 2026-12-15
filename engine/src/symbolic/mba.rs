//! 独立的定宽表达式优化。候选只读原 DAG，未获等价证明时返回原 Rc。
use super::{Expr, branch::Bits};
use crate::pcode::Opcode::{self, *};
use std::{collections::HashSet, rc::Rc};

mod algebra;
mod search;
#[cfg(test)]
mod tests;

type E = Rc<Expr>;

/// 仅约束一次显式优化或验证，不约束符号执行。各项独立计费，不是时间或内存承诺。
#[derive(Clone, Copy, Debug)]
pub struct MbaBudget {
    /// 多项式展开、签名表和遍历的工作量。
    pub algebra_work: usize,
    /// 同一个决策图的节点与 select 缓存条目总数。
    pub bdd_entries: usize,
    /// 进入验证的候选数。
    pub candidates: usize,
    /// 控制递归降位和代数展开的最大输入深度，超出时整个根保持原样。
    pub max_depth: usize,
}

impl Default for MbaBudget {
    fn default() -> Self {
        Self { algebra_work: 100_000, bdd_entries: 100_000, candidates: 1024, max_depth: 128 }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Proof {
    Structural,
    Polynomial,
    BitSignature,
    DecisionDiagram,
    /// 多次已证改写或子图等价替换的传递闭包。
    Composition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Equivalent(Proof),
    Different,
    Unreachable,
    Unsupported,
    BudgetExhausted,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Improved(Proof),
    NoImprovement,
    Unreachable,
    Unsupported,
    BudgetExhausted,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Cost {
    pub nodes: usize,
    pub depth: usize,
}

#[derive(Debug)]
pub struct MbaResult {
    pub expression: E,
    /// 有条件的结果只可用在此谓词为真处。
    pub guard: Option<E>,
    pub outcome: Outcome,
    pub before: Cost,
    pub after: Cost,
}

// 只处理全定义的整数运算。内存、浮点和可能除零的窗口不按无约束的常量处理。
fn supported(node: &Expr) -> bool {
    if !matches!(node.size(), 1 | 2 | 4 | 8) {
        return false;
    }
    match node {
        Expr::Memory { .. } => false,
        Expr::Op { opcode, args, size } => {
            let n = *size;
            match (*opcode, args.as_slice()) {
                (IntNegate | Int2Comp, [a]) => a.size() == n,
                (IntZext | IntSext, [a]) => a.size() <= n,
                (BoolNegate, [_]) => n == 1,
                (PopCount | LzCount, [_]) => true,
                (IntAdd | IntSub | IntMult | IntXor | IntAnd | IntOr, [a, b]) => a.size() == n && b.size() == n,
                (IntDiv | IntRem | IntSDiv | IntSRem, [a, b]) => a.size() == n && b.size() == n,
                (IntLeft | IntRight | IntSRight, [a, _]) => a.size() == n,
                (BoolOr | BoolAnd | BoolXor, [_, _]) => n == 1,
                (
                    IntEqual | IntNotEqual | IntLess | IntLessEqual | IntSLess | IntSLessEqual | IntCarry | IntSCarry
                    | IntSBorrow,
                    [a, b],
                ) => n == 1 && a.size() == b.size(),
                _ => false,
            }
        }
        Expr::Extract { value, offset, size } => offset.checked_add(*size).is_some_and(|end| end <= value.size()),
        Expr::Ite { yes, no, .. } => yes.size() == no.size(),
        Expr::Const { value, size } => *value <= mask(*size) as u128,
        _ => true,
    }
}

fn mask(size: usize) -> u64 {
    u64::MAX >> (64 - size * 8)
}
fn constant(value: u64, size: usize) -> E {
    Expr::constant(value as u128, size)
}
fn op(code: Opcode, a: E, b: E) -> E {
    let size =
        if matches!(code, IntEqual | IntNotEqual | IntLess | IntLessEqual | IntSLess | IntSLessEqual) { 1 } else { a.size() };
    Expr::op(code, vec![a, b], size).unwrap()
}

// 成本按结构去重，独立分配的相同叶节点也只计一次。
fn cost(root: &Expr) -> Cost {
    let mut todo = vec![root];
    let mut seen = HashSet::new();
    while let Some(e) = todo.pop() {
        if seen.insert(e) {
            e.children(|c| todo.push(c));
        }
    }
    Cost { nodes: seen.len(), depth: root.depth() }
}

fn check_domain(root: &E, bits: &mut Bits<'_>) -> Result<(), Verdict> {
    // 按依赖顺序验证；即使候选能消掉一个除法，也不能消掉原式的除零条件。
    for e in search::postorder(root) {
        if !supported(&e) {
            return Err(Verdict::Unsupported);
        }
        if let Expr::Op { opcode: IntDiv | IntRem | IntSDiv | IntSRem, args, .. } = e.as_ref() {
            let ok = match args[1].as_const() {
                Some(k) => k != 0,
                None => bits.mba_nonzero(&args[1]).ok_or(Verdict::BudgetExhausted)?,
            };
            if !ok {
                return Err(Verdict::Unsupported);
            }
        }
    }
    Ok(())
}

fn prepare(guard: Option<&E>, budget: MbaBudget) -> Result<Bits<'static>, Verdict> {
    let mut bits = Bits::for_mba(budget.bdd_entries);
    if let Some(g) = guard {
        check_domain(g, &mut bits)?;
        match bits.mba_guard(g) {
            Some(true) => {}
            Some(false) => return Err(Verdict::Unreachable),
            None => return Err(Verdict::BudgetExhausted),
        }
    }
    Ok(bits)
}

impl Expr {
    /// 验证任意同宽候选，不要求比原式短；不把未证明当作反例。
    pub fn verify_mba(self: &Rc<Self>, candidate: &Rc<Self>, guard: Option<&E>, mut budget: MbaBudget) -> Verdict {
        if self.size() != candidate.size() {
            return Verdict::Unsupported;
        }
        if self.depth() > budget.max_depth
            || candidate.depth() > budget.max_depth
            || guard.is_some_and(|g| g.depth() > budget.max_depth)
        {
            return Verdict::BudgetExhausted;
        }
        let mut bits = match prepare(guard, budget) {
            Ok(b) => b,
            Err(v) => return v,
        };
        if let Err(v) = check_domain(self, &mut bits).and_then(|_| check_domain(candidate, &mut bits)) {
            return v;
        }
        if self == candidate {
            return Verdict::Equivalent(Proof::Structural);
        }
        if let Some(proof) = algebra::prove(self, candidate, &mut budget.algebra_work) {
            return Verdict::Equivalent(proof);
        }
        if search::refuted(self, candidate, guard) {
            return Verdict::Different;
        }
        match (bits.mba_value(self), bits.mba_value(candidate)) {
            (Some(a), Some(b)) if a == b => Verdict::Equivalent(Proof::DecisionDiagram),
            (Some(_), Some(_)) => Verdict::Different,
            _ => Verdict::BudgetExhausted,
        }
    }

    /// 不写回寄存器或状态。guard=None 请求全域等价。
    pub fn simplify_mba(self: &Rc<Self>, guard: Option<&E>, mut budget: MbaBudget) -> MbaResult {
        let before = cost(self);
        let unchanged =
            |outcome| MbaResult { expression: self.clone(), guard: guard.cloned(), outcome, before, after: before };
        if before.depth > budget.max_depth || guard.is_some_and(|g| g.depth() > budget.max_depth) {
            return unchanged(Outcome::BudgetExhausted);
        }
        let mut bits = match prepare(guard, budget).and_then(|mut bits| {
            check_domain(self, &mut bits)?;
            Ok(bits)
        }) {
            Ok(b) => b,
            Err(Verdict::Unreachable) => return unchanged(Outcome::Unreachable),
            Err(Verdict::BudgetExhausted) => return unchanged(Outcome::BudgetExhausted),
            Err(_) => return unchanged(Outcome::Unsupported),
        };
        let mut exhausted = false;
        let mut current = self.clone();
        let mut proof = None;
        let mut after = before;
        loop {
            let (new, method) = search::optimize(&current, &mut bits, &mut budget, &mut exhausted);
            let score = cost(&new);
            if score.depth > budget.max_depth {
                exhausted = true;
                break;
            }
            if score >= after {
                break;
            }
            current = new;
            after = score;
            proof = Some(if proof.is_none() { method } else { Proof::Composition });
            if exhausted || after.nodes == 1 {
                break;
            }
        }
        let Some(method) = proof else {
            return unchanged(if exhausted { Outcome::BudgetExhausted } else { Outcome::NoImprovement });
        };
        MbaResult { expression: current, guard: guard.cloned(), outcome: Outcome::Improved(method), before, after }
    }
}
