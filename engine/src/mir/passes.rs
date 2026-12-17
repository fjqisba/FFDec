use super::*;
use crate::{
    Expr,
    pcode::{Opcode, Opcode::*, Varnode},
    symbolic::mba::{MbaBudget, Outcome},
};
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

#[derive(Debug)]
pub struct PassReport {
    pub before: usize,
    pub after: usize,
    pub rewrites: usize,
    pub mba_proofs: usize,
    pub stages: Vec<String>,
}

// 顺序是契约：保留整值证据，然后做规范化；常量删边后重新计算支配关系。
#[derive(Debug, Clone, Copy)]
enum FunctionPass {
    WholePhi,
    RecoverCompare,
    InstCombine,
    KnownBits,
    Sccp,
    SimplifyCfg,
    Gvn,
    Dce,
    Mba,
}

impl MirFunction {
    pub fn optimize(&mut self) -> Result<PassReport> {
        use FunctionPass::*;
        self.verify()?;
        let before = self.insts.iter().flatten().count();
        let mut report = PassReport { before, after: before, rewrites: 0, mba_proofs: 0, stages: vec![] };
        let mut dirty = true;
        while dirty {
            dirty = false;
            for pass in [WholePhi, RecoverCompare, InstCombine, KnownBits, Sccp, SimplifyCfg, Gvn, Dce] {
                dirty |= self.run_pass(pass, &mut report)?;
            }
        }
        self.run_pass(Mba, &mut report)?;
        self.run_pass(Dce, &mut report)?;
        self.verify()?;
        Ok(report)
    }

    fn run_pass(&mut self, pass: FunctionPass, report: &mut PassReport) -> Result<bool> {
        use FunctionPass::*;
        let (blocks, edges) = (self.blocks.len(), self.edges.len());
        let count = match pass {
            WholePhi => self.recover_whole_phis(),
            RecoverCompare => self.recover_compare(),
            InstCombine => self.combine()?,
            KnownBits => self.known_bits()?,
            Sccp => self.sparse_constants()?,
            SimplifyCfg => {
                self.fuse_chains()?;
                blocks - self.blocks.len()
            }
            Gvn => self.global_values(),
            Dce => {
                self.cleanup()?;
                report.after.saturating_sub(self.insts.iter().flatten().count())
            }
            Mba => self.simplify_returns()?,
        };
        // 值替换后要同步清除悬空定义并恢复拓扑顺序，不能留到下一轮再校验。
        if count > 0 && !matches!(pass, Dce) {
            self.cleanup()?;
        }
        if count > 0 {
            self.verify()?;
        }
        let after = self.insts.iter().flatten().count();
        let removed = report.after.saturating_sub(after);
        report.stages.push(format!(
            "{pass:?}: rewrites={count} insts={}->{} blocks={blocks}->{} edges={edges}->{}",
            report.after,
            after,
            self.blocks.len(),
            self.edges.len()
        ));
        if matches!(pass, Mba) {
            report.mba_proofs += count;
        } else {
            report.rewrites += count;
        }
        report.after = after;
        Ok(count != 0 || removed != 0)
    }

    fn combine(&mut self) -> Result<usize> {
        let mut rewrites = 0;
        for b in 0..self.blocks.len() {
            let ids: Vec<_> = self.blocks[b].phis.iter().chain(&self.blocks[b].body).copied().collect();
            let mut common = HashMap::new();
            for id in ids {
                let Some(inst) = self.insts[id.0].clone() else {
                    continue;
                };
                let v = inst.results[0];
                let replacement = match &inst.kind {
                    InstKind::Phi { incoming } if self.values[v.0].ty != Type::State => {
                        let other: HashSet<_> = incoming.iter().map(|(_, x)| *x).filter(|x| *x != v).collect();
                        if other.len() == 1 { other.into_iter().next() } else { None }
                    }
                    InstKind::Pure { op, args } => {
                        let mut args = args.clone();
                        if matches!(op, PureOp::Add | PureOp::Mul | PureOp::And | PureOp::Or | PureOp::Xor) {
                            args.sort();
                        }
                        let key = (op.clone(), args.clone());
                        if let Some(old) = common.get(&key) {
                            Some(*old)
                        } else {
                            common.insert(key, v);
                            self.simplify(BlockId(b), op, &args)?
                        }
                    }
                    _ => None,
                };
                if let Some(new) = replacement
                    && new != v
                {
                    for value in common.values_mut() {
                        if *value == v {
                            *value = new;
                        }
                    }
                    self.replace_uses(v, new);
                    self.insts[id.0] = None;
                    rewrites += 1;
                }
            }
        }

        Ok(rewrites)
    }

    fn simplify_returns(&mut self) -> Result<usize> {
        let mut mba_proofs = 0;
        for b in 0..self.blocks.len() {
            let Some(Terminator::Return { value, .. }) = self.blocks[b].terminator.clone() else {
                continue;
            };
            let mut atoms = HashMap::new();
            if let Some(expr) = self.to_expr(value, &mut atoms, &mut HashMap::new()) {
                let result = expr.simplify_mba(None, MbaBudget::default());
                if matches!(result.outcome, Outcome::Improved(_)) {
                    let new = self.from_expr(BlockId(b), &result.expression, &atoms, &mut HashMap::new())?;
                    // 只替换此处返回值，避免将块末定义放到原定义之前的使用点。
                    if let Some(Terminator::Return { value, .. }) = &mut self.blocks[b].terminator {
                        *value = new;
                    }
                    mba_proofs += 1;
                }
            }
        }
        Ok(mba_proofs)
    }
    // 只从实际的全宽使用出发。按边配对，不能按 Phi 参数排列顺序拼接。
    fn recover_whole_phis(&mut self) -> usize {
        enum Source {
            Same,
            Whole(ValueId),
            Constant(BitConst),
        }
        let mut changes = 0;
        let mut joins = HashMap::new();
        for id in 0..self.insts.len() {
            let Some(inst) = &self.insts[id] else { continue };
            if !matches!(inst.kind, InstKind::Pure { op: PureOp::Concat, .. }) {
                continue;
            }
            let result = inst.results[0];
            let mut parts = Vec::new();
            let mut todo = vec![result];
            while let Some(v) = todo.pop() {
                if let Some((PureOp::Concat, args)) = self.pure(v) {
                    todo.extend(args);
                } else {
                    parts.push(v);
                }
            }
            if let Some(&whole) = joins.get(&parts) {
                self.replace_uses(result, whole);
                changes += 1;
                continue;
            }
            let inputs = |v: ValueId| {
                let ValueDef::Instruction { inst, .. } = self.values[v.0].def else { return None };
                let InstKind::Phi { incoming } = &self.insts[inst.0].as_ref()?.kind else { return None };
                Some(incoming)
            };
            let Some(first) = inputs(parts[0]) else { continue };
            let Some(&(edge, _)) = first.first() else { continue };
            let block = self.edges[edge.0].to;
            let width = self.bits(result);
            let source = |edge| {
                let values = parts.iter().map(|&v| inputs(v)?.iter().find(|(e, _)| *e == edge).map(|x| x.1)).collect::<Option<Vec<_>>>()?;
                if values == parts {
                    return Some(Source::Same);
                }
                if values.iter().all(|&v| self.constant_value(v).is_some()) {
                    let mut c = BitConst::zero(width);
                    let mut offset = 0;
                    for v in values {
                        let part = self.constant_value(v)?;
                        for i in 0..part.width {
                            c.set(offset + i, part.bit(i));
                        }
                        offset += part.width;
                    }
                    return Some(Source::Constant(c));
                }
                let mut base = None;
                let mut at = 0;
                for v in values {
                    let (PureOp::Extract { offset, bits }, args) = self.pure(v)? else { return None };
                    if *offset != at || self.bits(args[0]) != width || base.is_some_and(|x| x != args[0]) {
                        return None;
                    }
                    at += bits;
                    base = Some(args[0]);
                }
                Some(Source::Whole(base?))
            };
            let Some(incoming) = first.iter().map(|&(e, _)| Some((e, source(e)?))).collect::<Option<Vec<_>>>() else { continue };
            if incoming.iter().all(|(_, v)| matches!(v, Source::Same)) {
                continue;
            }
            let mut origins = inst.origins.clone();
            for v in &parts {
                let ValueDef::Instruction { inst, .. } = self.values[v.0].def else { unreachable!() };
                origins.extend_from_slice(&self.insts[inst.0].as_ref().unwrap().origins);
            }
            origins.sort_unstable();
            origins.dedup();
            let whole = self.phi(block, self.values[result.0].ty.clone());
            let ValueDef::Instruction { inst, .. } = self.values[whole.0].def else { unreachable!() };
            self.insts[inst.0].as_mut().unwrap().origins = origins;
            let mut args = Vec::new();
            for (edge, source) in incoming {
                let v = match source {
                    Source::Same => whole,
                    Source::Whole(v) => v,
                    Source::Constant(c) => self.constant(c),
                };
                args.push((edge, v));
            }
            self.set_phi(whole, args);
            self.replace_uses(result, whole);
            joins.insert(parts, whole);
            changes += 1;
        }
        changes
    }

    pub(crate) fn pure(&self, v: ValueId) -> Option<(&PureOp, &[ValueId])> {
        let ValueDef::Instruction { inst, .. } = self.values[v.0].def else {
            return None;
        };
        if let InstKind::Pure { op, args } = &self.insts[inst.0].as_ref()?.kind { Some((op, args)) } else { None }
    }
    fn narrow(&mut self, b: BlockId, v: ValueId, n: u32) -> Result<ValueId> {
        if self.bits(v) == n { Ok(v) } else { self.emit(b, PureOp::Extract { offset: 0, bits: n }, vec![v]) }
    }
    fn simplify(&mut self, b: BlockId, op: &PureOp, args: &[ValueId]) -> Result<Option<ValueId>> {
        use PureOp::*;
        if let Some(constants) = args.iter().map(|v| self.constant_value(*v).cloned()).collect::<Option<Vec<_>>>() {
            return Ok(Some(self.constant(op.evaluate(&constants)?)));
        }
        let x = args[0];
        let width = self.bits(x);
        match op {
            Copy => return Ok(Some(x)),
            // 状态写的两臂为不同的常量时，直接恢复原始谓词。
            ICmp(pred @ (Predicate::Eq | Predicate::Ne)) => {
                for (test, reference) in [(x, args[1]), (args[1], x)] {
                    if let Some((Select, a)) = self.pure(test)
                        && let (Some(k), Some(left), Some(right)) =
                            (self.constant_value(reference), self.constant_value(a[1]), self.constant_value(a[2]))
                        && left != right
                        && (k == left || k == right)
                    {
                        let cond = a[0];
                        return Ok(Some(if (k == left) == (*pred == Predicate::Eq) { cond } else { self.emit(b, Not, vec![cond])? }));
                    }
                    if self.constant_value(reference).is_some_and(BitConst::is_zero)
                        && let Some((Sub, a)) = self.pure(test)
                    {
                        return Ok(Some(self.emit(b, op.clone(), a.to_vec())?));
                    }
                }
                if *pred == Predicate::Ne
                    && self.constant_value(args[1]).is_some_and(BitConst::is_zero)
                    && let Some((ZExt(_), source)) = self.pure(x)
                    && self.bits(source[0]) == 1
                {
                    return Ok(Some(source[0]));
                }
            }
            Shl | LShr | AShr if self.constant_value(args[1]).is_some_and(BitConst::is_zero) => return Ok(Some(x)),
            Sub if self.constant_value(args[1]).is_some_and(BitConst::is_zero) => return Ok(Some(x)),
            ZExt(n) | SExt(n) if *n == width => return Ok(Some(x)),
            Not | Neg => {
                if let Some((inner, a)) = self.pure(x) {
                    if inner == op {
                        return Ok(Some(a[0]));
                    }
                }
                // NAND 实现 XOR：~(~(a & ~b) & ~(~a & b))。只匹配值身份相同的互补项。
                if *op == Not
                    && let Some((And, pair)) = self.pure(x)
                {
                    if let (Some((Not, l)), Some((Not, r))) = (self.pure(pair[0]), self.pure(pair[1])) {
                        if let Some((a, bv)) = self.xor_products(l[0], r[0]) {
                            return Ok(Some(self.emit(b, Xor, vec![a, bv])?));
                        }
                    }
                }
                // ARM64 的 NOR 链：~(~(a | b) | ~(~a | ~b)) = a ^ b。
                // 两个输入必须分别互补，不能仅根据操作序列替换。
                if *op == Not
                    && let Some((Or, pair)) = self.pure(x)
                {
                    for (plain, inverted) in [(pair[0], pair[1]), (pair[1], pair[0])] {
                        if let (Some((Not, p)), Some((Not, q))) = (self.pure(plain), self.pure(inverted))
                            && let (Some((Or, ab)), Some((Or, inv))) = (self.pure(p[0]), self.pure(q[0]))
                            && let (Some((Not, a)), Some((Not, b_inv))) = (self.pure(inv[0]), self.pure(inv[1]))
                            && (ab == [a[0], b_inv[0]] || ab == [b_inv[0], a[0]])
                        {
                            return Ok(Some(self.emit(b, Xor, ab.to_vec())?));
                        }
                    }
                }
            }
            Select if args[1] == args[2] => return Ok(Some(args[1])),
            Select => {
                if let Some(c) = self.constant_value(x) {
                    return Ok(Some(args[if c.is_zero() { 2 } else { 1 }]));
                }
            }
            Extract { offset, bits } => {
                if *offset == 0 && *bits == width {
                    return Ok(Some(x));
                }
                if let Some((inner, a)) = self.pure(x).map(|(p, a)| (p.clone(), a.to_vec())) {
                    match inner {
                        Extract { offset: start, .. } => {
                            return Ok(Some(self.emit(b, Extract { offset: start + offset, bits: *bits }, vec![a[0]])?));
                        }
                        ZExt(_) if *offset == 0 && *bits > self.bits(a[0]) => return Ok(Some(self.emit(b, ZExt(*bits), vec![a[0]])?)),
                        ZExt(_) | SExt(_) if offset + bits <= self.bits(a[0]) => return Ok(Some(self.emit(b, op.clone(), vec![a[0]])?)),
                        ZExt(_) if *offset >= self.bits(a[0]) => return Ok(Some(self.constant(BitConst::zero(*bits)))),
                        Concat => {
                            let low = self.bits(a[1]);
                            if offset + bits <= low {
                                return Ok(Some(self.emit(b, op.clone(), vec![a[1]])?));
                            }
                            if *offset >= low {
                                return Ok(Some(self.emit(b, Extract { offset: offset - low, bits: *bits }, vec![a[0]])?));
                            }
                        }
                        Add | Sub | Mul | And | Or | Xor | Not | Neg if *offset == 0 => {
                            let mut narrow = Vec::new();
                            for v in a {
                                narrow.push(self.narrow(b, v, *bits)?);
                            }
                            return Ok(Some(self.emit(b, inner, narrow)?));
                        }
                        Shl if *offset == 0 => {
                            let v = self.narrow(b, a[0], *bits)?;
                            return Ok(Some(self.emit(b, Shl, vec![v, a[1]])?));
                        }
                        _ => {}
                    }
                }
            }
            Concat => {
                if let (Some((Extract { offset: h, .. }, hi)), Some((Extract { offset: l, bits: n }, lo))) =
                    (self.pure(args[0]), self.pure(args[1]))
                {
                    if hi[0] == lo[0] && *h == l + n {
                        let src = hi[0];
                        let at = *l;
                        let bits = self.bits(args[0]) + self.bits(args[1]);
                        return Ok(Some(self.emit(b, Extract { offset: at, bits }, vec![src])?));
                    }
                }
            }
            _ => {}
        }
        if args.len() == 2 {
            let y = args[1];
            // A64 位域移位常被提升成 rotate + mask。保留已有的 SSA 左移值，
            // 即使它同时被其他地方引用也能消去旋转，而不重复计算。
            if *op==And {
                let constant=|v|self.constant_value(v).and_then(BitConst::as_u128);
                for (rot,mask) in [(x,y),(y,x)] {
                    let Some((Or,pair))=self.pure(rot) else{continue};
                    for (l,r) in [(pair[0],pair[1]),(pair[1],pair[0])] {
                        if let (Some((Shl,left)),Some((LShr,right)))=(self.pure(l),self.pure(r))
                            && left[0]==right[0]
                            && let (Some(lo),Some(hi))=(constant(left[1]),constant(right[1]))
                            && lo<width as u128 && lo.checked_add(hi)==Some(width as u128)
                            && self.constant_value(mask).is_some_and(|v|*v==BitConst::zero(width).not().shl(lo as u32)){
                            return Ok(Some(l))
                        }
                    }
                }
            }
            if *op == Or
                && let Some((a, c)) = self.xor_products(x, y)
            {
                return Ok(Some(self.emit(b, Xor, vec![a, c])?));
            }
            if *op == Add {
                for (shift, other) in [(x, y), (y, x)] {
                    if let Some((Shl, a)) = self.pure(shift)
                        && a[0] == other
                    {
                        if let Some(n) = self.constant_value(a[1]).and_then(|v| v.as_u128())
                            && n < width as u128
                        {
                            let factor = BitConst::new(width, 1).shl(n as u32).add(&BitConst::new(width, 1));
                            let c = self.constant(factor);
                            return Ok(Some(self.emit(b, Mul, vec![other, c])?));
                        }
                    }
                }
            }
            if x == y {
                match op {
                    And | Or => return Ok(Some(x)),
                    Xor | Sub => return Ok(Some(self.constant(BitConst::zero(width)))),
                    _ => {}
                }
            }
            for (a, c) in [(x, y), (y, x)] {
                if let Some(k) = self.constant_value(c) {
                    if k.is_zero() {
                        match op {
                            Add | Or | Xor => return Ok(Some(a)),
                            Mul | And => return Ok(Some(c)),
                            _ => {}
                        }
                    }
                    if k.as_u128() == Some(1) && *op == Mul {
                        return Ok(Some(a));
                    }
                    if k.not().is_zero() {
                        match op {
                            And => return Ok(Some(a)),
                            Or => return Ok(Some(c)),
                            Xor => return Ok(Some(self.emit(b, Not, vec![a])?)),
                            _ => {}
                        }
                    }
                }
            }
        }
        Ok(None)
    }
    fn xor_products(&self, left: ValueId, right: ValueId) -> Option<(ValueId, ValueId)> {
        let (PureOp::And, l) = self.pure(left)? else {
            return None;
        };
        let (PureOp::And, r) = self.pure(right)? else {
            return None;
        };
        for (a, nb) in [(l[0], l[1]), (l[1], l[0])] {
            let Some((PureOp::Not, b)) = self.pure(nb) else {
                continue;
            };
            for (na, other) in [(r[0], r[1]), (r[1], r[0])] {
                if other == b[0]
                    && let Some((PureOp::Not, x)) = self.pure(na)
                    && x[0] == a
                {
                    return Some((a, b[0]));
                }
            }
        }
        None
    }
    pub(crate) fn cleanup(&mut self) -> Result<()> {
        let mut live = HashSet::new();
        let mut todo: Vec<_> = self.blocks.iter().flat_map(|b| b.terminator.as_ref().unwrap().values()).collect();
        // State Phi 即便不改变内存也保留，遵循中层状态链约定。
        while let Some(v) = todo.pop() {
            if let ValueDef::Instruction { inst, .. } = self.values[v.0].def {
                if live.insert(inst) {
                    let i = self.insts[inst.0].as_ref().ok_or("使用已删除定义")?;
                    match &i.kind {
                        InstKind::Pure { args, .. } => todo.extend(args),
                        InstKind::Effect { state, args, .. } => {
                            todo.push(*state);
                            todo.extend(args);
                        }
                        InstKind::Phi { incoming } => todo.extend(incoming.iter().map(|(_, v)| v)),
                    }
                }
            }
        }
        for (i, inst) in self.insts.iter_mut().enumerate() {
            if !live.contains(&InstId(i)) {
                *inst = None;
            }
        }
        for b in 0..self.blocks.len() {
            self.blocks[b].phis.retain(|id| live.contains(id));
            self.blocks[b].body.retain(|id| live.contains(id));
            let old = self.blocks[b].body.clone();
            let members: HashSet<_> = old.iter().copied().collect();
            let mut emitted = HashSet::new();
            let mut sorted = Vec::new();
            fn visit(
                f: &MirFunction,
                id: InstId,
                members: &HashSet<InstId>,
                emitted: &mut HashSet<InstId>,
                active: &mut HashSet<InstId>,
                out: &mut Vec<InstId>,
            ) -> Result<()> {
                if emitted.contains(&id) {
                    return Ok(());
                }
                if !active.insert(id) {
                    return Err("纯值依赖成环".into());
                }
                let deps = match &f.insts[id.0].as_ref().unwrap().kind {
                    InstKind::Pure { args, .. } => args.clone(),
                    InstKind::Effect { args, state, .. } => std::iter::once(*state).chain(args.iter().copied()).collect(),
                    InstKind::Phi { .. } => unreachable!(),
                };
                {
                    for v in deps {
                        if let ValueDef::Instruction { inst, .. } = f.values[v.0].def {
                            if members.contains(&inst) {
                                visit(f, inst, members, emitted, active, out)?;
                            }
                        }
                    }
                }
                active.remove(&id);
                emitted.insert(id);
                out.push(id);
                Ok(())
            }
            for id in old {
                visit(self, id, &members, &mut emitted, &mut HashSet::new(), &mut sorted)?;
            }
            self.blocks[b].body = sorted;
        }
        Ok(())
    }
    pub(super) fn to_expr(&self, v: ValueId, atoms: &mut HashMap<u64, ValueId>, memo: &mut HashMap<ValueId, Rc<Expr>>) -> Option<Rc<Expr>> {
        if let Some(e) = memo.get(&v) {
            return Some(e.clone());
        }
        let width = self.bits(v);
        if width % 8 != 0 || width > 64 {
            return None;
        }
        let size = (width / 8) as usize;
        let e = if let Some(c) = self.constant_value(v) {
            Expr::constant(c.as_u128()?, size)
        } else if let Some((op, args)) = self.pure(v) {
            let mut a = Vec::new();
            for x in args {
                a.push(self.to_expr(*x, atoms, memo)?);
            }
            match op {
                PureOp::Extract { offset, bits } if offset % 8 == 0 && bits % 8 == 0 => {
                    Expr::extract(&a[0], (*offset / 8) as usize, (*bits / 8) as usize)
                }
                PureOp::Concat => Expr::concat(a[0].clone(), a[1].clone()),
                _ => Expr::op(to_opcode(op)?, a, size).ok()?,
            }
        } else {
            atoms.insert(v.0 as u64, v);
            Rc::new(Expr::Input(Varnode::new(0usize.into(), v.0 as u64, size)))
        };
        memo.insert(v, e.clone());
        Some(e)
    }
    fn from_expr(
        &mut self,
        b: BlockId,
        e: &Rc<Expr>,
        atoms: &HashMap<u64, ValueId>,
        memo: &mut HashMap<*const Expr, ValueId>,
    ) -> Result<ValueId> {
        let ptr = Rc::as_ptr(e);
        if let Some(v) = memo.get(&ptr) {
            return Ok(*v);
        }
        let bits = e.size() as u32 * 8;
        let v = match e.as_ref() {
            Expr::Const { value, .. } => self.constant(BitConst::new(bits, *value)),
            Expr::Input(v) => *atoms.get(&v.offset).ok_or("MBA 返回了未绑定原子")?,
            Expr::Extract { value, offset, .. } => {
                let v = self.from_expr(b, value, atoms, memo)?;
                self.emit(b, PureOp::Extract { offset: *offset as u32 * 8, bits }, vec![v])?
            }
            Expr::Concat { high, low } => {
                let h = self.from_expr(b, high, atoms, memo)?;
                let l = self.from_expr(b, low, atoms, memo)?;
                self.emit(b, PureOp::Concat, vec![h, l])?
            }
            Expr::Op { opcode, args, .. } => {
                let mut a = Vec::new();
                for e in args {
                    a.push(self.from_expr(b, e, atoms, memo)?);
                }
                self.emit(b, from_opcode(*opcode, bits).ok_or("MBA 输出不支持的纯运算")?, a)?
            }
            _ => return Err("MBA 输出不支持的表达式".into()),
        };
        memo.insert(ptr, v);
        Ok(v)
    }
}
fn to_opcode(op: &PureOp) -> Option<Opcode> {
    Some(match op {
        PureOp::Copy => return None,
        PureOp::Add => IntAdd,
        PureOp::Sub => IntSub,
        PureOp::Mul => IntMult,
        PureOp::Neg => Int2Comp,
        PureOp::Not => IntNegate,
        PureOp::And => IntAnd,
        PureOp::Or => IntOr,
        PureOp::Xor => IntXor,
        PureOp::ZExt(_) => IntZext,
        PureOp::SExt(_) => IntSext,
        PureOp::Shl => IntLeft,
        PureOp::LShr => IntRight,
        PureOp::AShr => IntSRight,
        PureOp::PopCount => PopCount,
        PureOp::Clz => LzCount,
        _ => return None,
    })
}
fn from_opcode(op: Opcode, bits: u32) -> Option<PureOp> {
    Some(match op {
        IntAdd => PureOp::Add,
        IntSub => PureOp::Sub,
        IntMult => PureOp::Mul,
        Int2Comp => PureOp::Neg,
        IntNegate => PureOp::Not,
        IntAnd => PureOp::And,
        IntOr => PureOp::Or,
        IntXor => PureOp::Xor,
        IntZext => PureOp::ZExt(bits),
        IntSext => PureOp::SExt(bits),
        IntLeft => PureOp::Shl,
        IntRight => PureOp::LShr,
        IntSRight => PureOp::AShr,
        PopCount => PureOp::PopCount,
        LzCount => PureOp::Clz,
        _ => return None,
    })
}
