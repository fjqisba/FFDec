//! 独立解释比较树：将重载的 selector 参数化，证明每个谓词等价于比较后再分区。
//! 这份全域表用于审计；实际重定向只依据 recover_dispatch 得出的可达入边。
use super::*;
use crate::{
    Expr,
    pcode::{Opcode, Varnode},
    symbolic::mba::Verdict,
};
use std::rc::Rc;
type E = Rc<Expr>;

fn expr(op: &PureOp, a: Vec<E>, w: u32) -> Option<E> {
    if !matches!(w, 1 | 8 | 16 | 32 | 64) {
        return None;
    }
    use Opcode::{
        BoolNegate, IntAdd, IntAnd, IntEqual, IntLeft, IntLess, IntLessEqual, IntNegate, IntNotEqual, IntOr, IntRight, IntSLess,
        IntSLessEqual, IntSext, IntSub, IntXor, IntZext,
    };
    use PureOp::*;
    let width = w.div_ceil(8) as usize;
    let code = match op {
        Copy => return Some(a[0].clone()),
        Extract { offset, bits: 1 } => {
            let x = Expr::op(IntRight, vec![a[0].clone(), Expr::constant(*offset as u128, 4)], a[0].size()).ok()?;
            return Expr::op(IntAnd, vec![Expr::extract(&x, 0, 1), Expr::constant(1, 1)], 1).ok();
        }
        Extract { offset, bits } if offset % 8 == 0 && bits % 8 == 0 => {
            return Some(Expr::extract(&a[0], (*offset / 8) as usize, width));
        }
        ZExt(_) => IntZext,
        SExt(_) if a[0].size() > 1 => IntSext,
        Sub => IntSub,
        Add => IntAdd,
        And => IntAnd,
        Xor => IntXor,
        Or => IntOr,
        Shl => IntLeft,
        LShr => IntRight,
        Not if w == 1 => BoolNegate,
        Not => IntNegate,
        ICmp(p) => match p {
            Predicate::Eq => IntEqual,
            Predicate::Ne => IntNotEqual,
            Predicate::Slt => IntSLess,
            Predicate::Sle => IntSLessEqual,
            Predicate::Ult => IntLess,
            Predicate::Ule => IntLessEqual,
        },
        _ => return None,
    };
    Expr::op(code, a, width).ok()
}

pub(super) fn describe(f: &MirFunction, root: BlockId, facts: &Facts, incoming: &[Vec<(ValueId, ValueId)>]) -> Option<String> {
    use Opcode::*;
    let block = &f.blocks[root.0];
    if !matches!(block.terminator, Some(Terminator::Branch { .. })) {
        return None;
    }
    let mut vars = HashMap::new();
    let mut candidate = None;
    for id in &block.phis {
        let p = f.insts[id.0].as_ref()?;
        let v = p.results[0];
        let InstKind::Phi { incoming: edges } = &p.kind else { return None };
        if edges.len() < 2 {
            return None;
        }
        if edges.iter().any(|(_, val)| {
            let mut val = *val;
            while let ValueDef::Instruction { inst, .. } = f.values[val.0].def {
                match &f.insts[inst.0].as_ref().unwrap().kind {
                    InstKind::Pure { op: PureOp::ZExt(_) | PureOp::Copy, args } => val = args[0],
                    InstKind::Effect { op: EffectOp::Load { bits: 32 }, .. } => return true,
                    _ => break,
                }
            }
            false
        }) && facts.number(v).is_some()
        {
            if candidate.replace(v).is_some() {
                return None;
            }
        }
    }
    let v = candidate?;
    let x = Rc::new(Expr::Input(Varnode::new(0usize.into(), v.0 as u64, 4)));
    for (&id, k) in &facts.known {
        if let Fact::Number(c) = k {
            vars.insert(id, Expr::constant(c.as_u128()?, c.width.div_ceil(8) as usize));
        }
    }
    vars.insert(v, Expr::op(IntZext, vec![x.clone()], (f.bits(v) / 8) as usize).ok()?);
    // 域采用无符号半开区间。带符号顺序在 0x80000000 处分开。
    let mut work = vec![(root, vars, None, 0u64, 1u64 << 32, HashSet::new())];
    let mut leaves = vec![];
    while let Some((b, mut env, mut threshold, lo, hi, mut seen)) = work.pop() {
        let bb = &f.blocks[b.0];
        let pc = bb.origins.first()?.0;
        if !seen.insert(b) {
            leaves.push((lo, hi, pc, "回边"));
            continue;
        }
        if bb.body.iter().any(|id| matches!(f.insts[id.0].as_ref().unwrap().kind, InstKind::Effect { .. }))
            || (!bb.body.is_empty() && matches!(bb.terminator, Some(Terminator::Jump { .. })))
        {
            leaves.push((lo, hi, pc, "出口"));
            continue;
        }
        for id in &bb.body {
            let inst = f.insts[id.0].as_ref()?;
            let InstKind::Pure { op, args } = &inst.kind else { return None };
            if args.iter().any(|v| f.bits(*v) == 1)
                && !matches!(
                    op,
                    PureOp::ZExt(_)
                        | PureOp::Copy
                        | PureOp::And
                        | PureOp::Xor
                        | PureOp::Or
                        | PureOp::Not
                        | PureOp::ICmp(Predicate::Eq | Predicate::Ne)
                )
            {
                return None;
            }
            let a = args
                .iter()
                .map(|v| {
                    env.get(v).cloned().or_else(|| {
                        let c = f.constant_value(*v)?;
                        Some(Expr::constant(c.as_u128()?, c.width.div_ceil(8) as usize))
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            if matches!(op, PureOp::Sub | PureOp::ICmp(_))
                && a[0] == x
                && a[1].size() == 4
                && let Some(k) = a[1].as_const()
            {
                threshold = Some(k as u64);
            }
            let dst = inst.results[0];
            env.insert(dst, expr(op, a, f.bits(dst))?);
        }
        let mut arms = vec![];
        match bb.terminator.as_ref()? {
            Terminator::Jump { edge, .. } => arms.push((*edge, lo, hi)),
            Terminator::Branch { condition, yes, no, .. } => {
                let k = threshold?;
                let pred = env.get(condition)?;
                let mut rule = None;
                'proof: for code in [IntEqual, IntSLess, IntLess, IntSLessEqual, IntLessEqual] {
                    let cmp = Expr::op(code, vec![x.clone(), Expr::constant(k as u128, 4)], 1).ok()?;
                    for inverse in [false, true] {
                        let test = if inverse { Expr::op(BoolNegate, vec![cmp.clone()], 1).ok()? } else { cmp.clone() };
                        if matches!(pred.verify_mba(&test, None, Default::default()), Verdict::Equivalent(_)) {
                            rule = Some((code, inverse));
                            break 'proof;
                        }
                    }
                }
                let (code, inv) = rule?;
                let mut cuts = vec![lo, hi];
                cuts.extend([k, k + 1, 1 << 31].into_iter().filter(|&t| lo < t && t < hi));
                cuts.sort_unstable();
                cuts.dedup();
                for pair in cuts.windows(2) {
                    let a = pair[0];
                    let take = match code {
                        IntEqual => a == k,
                        IntSLess => (a as i32) < k as i32,
                        IntSLessEqual => (a as i32) <= k as i32,
                        IntLess => a < k,
                        IntLessEqual => a <= k,
                        _ => unreachable!(),
                    } ^ inv;
                    arms.push((if take { *yes } else { *no }, a, pair[1]));
                }
            }
            _ => {
                leaves.push((lo, hi, pc, "出口"));
                continue;
            }
        }
        for (e, l, h) in arms {
            let mut next = HashMap::new();
            for &(dst, src) in &incoming[e.0] {
                if let Some(val) = env.get(&src) {
                    next.insert(dst, val.clone());
                }
            }
            work.push((f.edges[e.0].to, next, threshold, l, h, seen.clone()));
        }
    }
    leaves.sort_unstable();
    let mut report = format!(
        "### 比较树 {:#x} · %{} 的低 32 位\n\n只对当前入边的固定比较值成立；不是入口可达性结论。\n\n| 起始位模式 | 末尾位模式（含） | 到达 | 类型 |\n|---|---|---|---|\n",
        block.origins.first()?.0,
        v.0
    );
    let mut at = 0;
    for (lo, hi, pc, kind) in leaves {
        if at != lo {
            return None;
        }
        writeln!(report, "| {lo:#010x} | {:#010x} | {pc:#x} | {kind} |", hi - 1).ok()?;
        at = hi;
    }
    (at == 1 << 32).then_some(report)
}
