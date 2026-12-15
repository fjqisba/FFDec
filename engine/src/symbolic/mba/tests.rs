use super::*;
use crate::pcode::Varnode;

fn input(offset: u64, size: usize) -> E {
    Rc::new(Expr::Input(Varnode::new(sleigh::SpaceId::from(2usize), offset, size)))
}

#[test]
fn reconstruct_distributed_coefficients_and_masks() {
    for n in [1, 2, 4, 8] {
        let (x, y) = (input(0, n), input(8, n));
        let scale = |a| op(IntMult, a, constant(13, n));
        let expr = op(IntSub, scale(op(IntOr, x.clone(), y.clone())), scale(op(IntAnd, y.clone(), x.clone())));
        let result = expr.simplify_mba(None, MbaBudget::default());
        assert!(result.after < result.before);
        let expected = scale(op(IntXor, x.clone(), y));
        assert!(matches!(result.expression.verify_mba(&expected, None, Default::default()), Verdict::Equivalent(_)));
        let m = 0x69b1_21fe_c7a2_033a;
        let fragments = op(IntAdd, op(IntAnd, x.clone(), constant(m, n)), op(IntAnd, x.clone(), constant(!m, n)));
        let res = fragments.simplify_mba(None, Default::default());
        assert_eq!(res.expression, x);
        assert_eq!(res.after.nodes, 1);
    }
}

#[test]
fn independent_atoms_do_not_assume_boolean_inputs() {
    for n in [1, 2, 4, 8] {
        let x = input(0, n);
        for bad in [op(IntMult, x.clone(), x.clone()), op(IntAnd, x.clone(), constant(1, n))] {
            assert_eq!(bad.verify_mba(&x, None, Default::default()), Verdict::Different);
        }
        let rare = op(IntEqual, x.clone(), constant(0x55ccd331, n));
        let fooled = Expr::ite(rare, op(IntXor, x.clone(), constant(1, n)), x.clone());
        assert_eq!(fooled.verify_mba(&x, None, Default::default()), Verdict::Different);
    }
}

#[test]
fn polynomial_and_mixed_terms() {
    let (x, y, z) = (input(0, 8), input(8, 8), input(16, 8));
    let a = op(IntMult, op(IntAdd, x.clone(), y.clone()), z.clone());
    let b = op(IntMult, z.clone(), y);
    let e = op(IntSub, a, b);
    let res = e.simplify_mba(None, Default::default());
    assert_eq!(res.outcome, Outcome::Improved(Proof::Polynomial));
    assert_eq!(res.expression, op(IntMult, x, z));
}

#[test]
fn guard_is_not_a_global_identity() {
    let x = input(0, 4);
    let y = input(8, 4);
    let zero = op(IntEqual, x.clone(), constant(0, 4));
    let sum = op(IntAdd, x.clone(), y.clone());
    assert_eq!(sum.verify_mba(&y, None, Default::default()), Verdict::Different);
    let local = sum.simplify_mba(Some(&zero), Default::default());
    assert_eq!(local.expression, y);
    assert_eq!(local.guard, Some(zero.clone()));
    let valid = op(IntNotEqual, x.clone(), constant(0, 4));
    let div = op(IntDiv, x.clone(), x);
    let one = constant(1, 4);
    assert_eq!(div.verify_mba(&one, None, Default::default()), Verdict::Unsupported);
    assert_eq!(div.simplify_mba(Some(&valid), Default::default()).expression, one);
    let impossible = op(BoolAnd, zero, valid);
    assert_eq!(sum.simplify_mba(Some(&impossible), Default::default()).outcome, Outcome::Unreachable);
}

#[test]
fn exhausted_or_unsupported_never_replaces() {
    let x = input(0, 8);
    let y = input(8, 8);
    let e = op(IntSub, op(IntOr, x.clone(), y.clone()), op(IntAnd, x.clone(), y));
    let none = MbaBudget { algebra_work: 0, bdd_entries: 0, candidates: 0, ..Default::default() };
    let result = e.simplify_mba(None, none);
    assert_eq!(result.outcome, Outcome::BudgetExhausted);
    assert!(Rc::ptr_eq(&e, &result.expression));
    let mem = Rc::new(Expr::Memory { space: sleigh::SpaceId::from(1usize), address: x, size: 4 });
    let result = mem.simplify_mba(None, Default::default());
    assert!(Rc::ptr_eq(&mem, &result.expression));
    assert_eq!(result.outcome, Outcome::Unsupported);
}

#[test]
fn synthesizes_comparison_and_preserves_the_arms() {
    let x = input(0, 4);
    let flag = op(IntLess, x.clone(), constant(123, 4));
    let wide = Expr::op(IntZext, vec![flag.clone()], 8).unwrap();
    let m = Expr::op(Int2Comp, vec![wide], 8).unwrap();
    let e = op(IntXor, op(IntAnd, m, constant(0xab, 8)), constant(0x1032, 8));
    let a = constant(0x1032 ^ 0xab, 8);
    let b = constant(0x1032, 8);
    let result = e.simplify_mba(None, Default::default());
    assert!(matches!(result.expression.as_ref(), Expr::Ite { .. }));
    assert!(result.after < result.before);
    assert_eq!(result.expression.verify_mba(&Expr::ite(flag, b, a), None, Default::default()), Verdict::Different);
}

#[test]
fn budgets_are_local_and_cannot_certify_a_false_candidate() {
    let x = input(0, 4);
    let y = input(4, 4);
    let diff = op(IntSub, x.clone(), y.clone());
    let wrong = op(IntSub, y, x);
    let tiny = MbaBudget { algebra_work: 0, bdd_entries: 1, ..Default::default() };
    assert!(!matches!(diff.verify_mba(&wrong, None, tiny), Verdict::Equivalent(_)));
    let limited = MbaBudget { max_depth: 0, ..Default::default() };
    assert_eq!(diff.simplify_mba(None, limited).outcome, Outcome::BudgetExhausted);
    assert_eq!(diff.verify_mba(&wrong, None, Default::default()), Verdict::Different);
}

#[test]
fn holdout_masks_and_coefficients_exhaustive_byte_check() {
    // 未使用基准中的掩码；对不同系数的分段组合穷举 256 个输入。
    for (k, m) in [(7u64, 0x36), (31, 0xe4), (128, 0x71), (5, 0x89)] {
        let x = input(0, 1);
        let part = |mask| op(IntMult, op(IntAnd, x.clone(), constant(mask, 1)), constant(k, 1));
        let source = op(IntAdd, part(m), part(!m));
        let out = source.simplify_mba(None, Default::default());
        assert!(out.after < out.before);
        for value in 0..=255u64 {
            let guard = op(IntEqual, x.clone(), constant(value, 1));
            let expected = constant((value & m) * k + (value & !m) * k, 1);
            assert!(matches!(out.expression.verify_mba(&expected, Some(&guard), Default::default()), Verdict::Equivalent(_)));
        }
    }
}
