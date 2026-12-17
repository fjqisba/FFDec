//! 每个函数级 Pass 只消费本轮 SSA。跨阶段只保留 MIR 和变更统计。
use super::*;
use std::collections::HashMap;

impl MirFunction {
    // 同一减法的 N xor V 等价于带符号小于，单独判断 N 在 INT_MIN 处不成立。
    pub(super) fn recover_compare(&mut self) -> usize {
        use PureOp::*;
        let mut changed = 0;
        for i in 0..self.insts.len() {
            let Some(Inst { kind: InstKind::Pure { op: ICmp(p @ (Predicate::Eq | Predicate::Ne)), args }, .. }) = &self.insts[i] else {
                continue;
            };
            let strip = |v| match self.pure(v) {
                Some((ZExt(_), a)) if self.bits(a[0]) == 1 => a[0],
                _ => v,
            };
            let [a, b] = [strip(args[0]), strip(args[1])];
            for (n, v) in [(a, b), (b, a)] {
                let Some((ICmp(Predicate::Slt), test)) = self.pure(n) else { continue };
                if !self.constant_value(test[1]).is_some_and(BitConst::is_zero) {
                    continue;
                }
                let d = test[0];
                let Some((Sub, xy)) = self.pure(d) else { continue };
                let Some((Extract { offset, bits: 1 }, src)) = self.pure(v) else { continue };
                if *offset + 1 != self.bits(d) {
                    continue;
                }
                let Some((And, parts)) = self.pure(src[0]) else { continue };
                let xor = |val, x, y| matches!(self.pure(val),Some((Xor,vs)) if vs==[x,y] || vs==[y,x]);
                let (x, y) = (xy[0], xy[1]);
                if ![(parts[0], parts[1]), (parts[1], parts[0])].iter().any(|&(l, r)| xor(l, d, x) && xor(r, x, y)) {
                    continue;
                }
                let (pred, args) = if *p == Predicate::Ne { (Predicate::Slt, vec![x, y]) } else { (Predicate::Sle, vec![y, x]) };
                self.insts[i].as_mut().unwrap().kind = InstKind::Pure { op: ICmp(pred), args };
                changed += 1;
                break;
            }
        }
        if changed != 0 {
            self.revision += 1;
        }
        changed
    }

    // 位掩码 (已知 0, 已知 1)，以此给出无符号上下界。超过宿主宽度仍由 BitConst 处理。
    pub(super) fn known_bits(&mut self) -> Result<usize> {
        use PureOp::*;
        let mask = |w: u32| u128::MAX >> (128 - w);
        let mut facts = vec![(0u128, 0u128); self.values.len()];
        for (i, v) in self.values.iter().enumerate() {
            if let ValueDef::Constant(c) = &v.def
                && c.width <= 128
            {
                let k = c.as_u128().unwrap();
                facts[i] = (!k & mask(c.width), k);
            }
        }
        let mut replace = vec![];
        for block in &self.blocks {
            for id in &block.body {
                let ins = self.insts[id.0].as_ref().unwrap();
                let InstKind::Pure { op, args } = &ins.kind else { continue };
                let v = ins.results[0];
                let bits = self.bits(v);
                if bits > 128 || args.iter().any(|&x| self.bits(x) > 128) {
                    continue;
                }
                let all = mask(bits);
                let (z, o) = facts[args[0].0];
                let (z2, o2) = args.get(1).map_or((0, 0), |x| facts[x.0]);
                let (zero, one) = match op {
                    ZExt(_) => (z | (all ^ mask(self.bits(args[0]))), o),
                    Extract { offset, .. } => (z >> offset, o >> offset),
                    And => (z | z2, o & o2),
                    Or => (z & z2, o | o2),
                    Xor => ((z & z2) | (o & o2), (o & z2) | (z & o2)),
                    Not => (o, z),
                    Select => {
                        let (a, b) = facts[args[2].0];
                        (a & z2, b & o2)
                    }
                    ICmp(p) => {
                        let m = mask(self.bits(args[0]));
                        let ne = (z & o2 | o & z2) != 0;
                        let result = match p {
                            Predicate::Eq | Predicate::Ne if ne => *p == Predicate::Ne,
                            Predicate::Ult if m ^ z < o2 => true,
                            Predicate::Ult if o >= m ^ z2 => false,
                            Predicate::Ule if m ^ z <= o2 => true,
                            Predicate::Ule if o > m ^ z2 => false,
                            _ => continue,
                        };
                        ((!result) as u128, result as u128)
                    }
                    _ => continue,
                };
                facts[v.0] = (zero & all, one & all);
                if (zero | one) & all == all {
                    replace.push((v, BitConst::new(bits, one)))
                }
            }
        }
        for (v, c) in &replace {
            let k = self.constant(c.clone());
            self.replace_uses(*v, k);
        }
        Ok(replace.len())
    }

    pub(super) fn global_values(&mut self) -> usize {
        let mut incoming = vec![vec![]; self.blocks.len()];
        for (i, e) in self.edges.iter().enumerate() {
            incoming[e.to.0].push(EdgeId(i));
        }
        let dom = self.dominators(&incoming);
        let mut order: Vec<_> = (0..self.blocks.len()).collect();
        order.sort_by_key(|&i| dom[i].len());
        let mut known: HashMap<_, Vec<(BlockId, ValueId)>> = HashMap::new();
        let mut n = 0;
        for b in order {
            for id in self.blocks[b].body.clone() {
                let ins = self.insts[id.0].as_ref().unwrap();
                let InstKind::Pure { op, args } = &ins.kind else { continue };
                let mut operands = args.clone();
                if matches!(op, PureOp::Add | PureOp::And | PureOp::Or | PureOp::Xor | PureOp::Mul) {
                    operands.sort();
                }
                let defs = known.entry((op.clone(), operands)).or_default();
                let v = ins.results[0];
                if let Some(&(_, old)) = defs.iter().find(|(owner, _)| dom[b].contains(owner)) {
                    self.replace_uses(v, old);
                    n += 1;
                } else {
                    defs.push((BlockId(b), v))
                }
            }
        }
        n
    }

    // SCCP：不可达边不参加 Phi 汇合，未知调用和访存结果始终为 Top。
    pub(super) fn sparse_constants(&mut self) -> Result<usize> {
        use Lattice::*;
        #[derive(Clone, PartialEq, Eq)]
        enum Lattice {
            Bottom,
            Const(BitConst),
            Top,
        }
        fn join(a: Lattice, b: &Lattice) -> Lattice {
            if a == Bottom {
                b.clone()
            } else if *b == Bottom || a == *b {
                a
            } else {
                Top
            }
        }
        let mut values: Vec<_> = self
            .values
            .iter()
            .map(|v| match &v.def {
                ValueDef::Constant(k) => Const(k.clone()),
                ValueDef::Parameter(_) => Top,
                _ => Bottom,
            })
            .collect();
        let mut live = vec![false; self.blocks.len()];
        live[self.entry.0] = true;
        let mut taken = vec![false; self.edges.len()];
        loop {
            let mut changed = false;
            for (b, block) in self.blocks.iter().enumerate() {
                if !live[b] {
                    continue;
                }
                for id in block.phis.iter().chain(&block.body) {
                    let ins = self.insts[id.0].as_ref().unwrap();
                    let result = match &ins.kind {
                        InstKind::Effect { .. } => Top,
                        InstKind::Phi { incoming } => {
                            incoming.iter().filter(|(e, _)| taken[e.0]).fold(Bottom, |a, (_, v)| join(a, &values[v.0]))
                        }
                        InstKind::Pure { op: PureOp::Select, args } => match &values[args[0].0] {
                            Bottom => Bottom,
                            Top => join(values[args[1].0].clone(), &values[args[2].0]),
                            Const(c) => values[args[if c.is_zero() { 2 } else { 1 }].0].clone(),
                        },
                        InstKind::Pure { op, args } => {
                            if args.iter().any(|v| values[v.0] == Top) {
                                Top
                            } else if args.iter().any(|v| values[v.0] == Bottom) {
                                Bottom
                            } else {
                                let a = args
                                    .iter()
                                    .map(|v| match &values[v.0] {
                                        Const(c) => c.clone(),
                                        _ => unreachable!(),
                                    })
                                    .collect::<Vec<_>>();
                                Const(op.evaluate(&a)?)
                            }
                        }
                    };
                    for v in &ins.results {
                        let new = join(result.clone(), &values[v.0]);
                        if new != values[v.0] {
                            changed = true;
                            values[v.0] = new;
                        }
                    }
                }
                let t = block.terminator.as_ref().unwrap();
                let outs = match t {
                    Terminator::Branch { condition, yes, no, .. } => match &values[condition.0] {
                        Const(c) => vec![if c.is_zero() { *no } else { *yes }],
                        Bottom => vec![],
                        Top => t.edges(),
                    },
                    Terminator::Switch { index, cases, default, .. } => match &values[index.0] {
                        Const(c) => vec![cases.iter().find(|p| p.0 == *c).map_or(*default, |p| p.1)],
                        Bottom => vec![],
                        Top => t.edges(),
                    },
                    _ => t.edges(),
                };
                for e in outs {
                    if !taken[e.0] {
                        taken[e.0] = true;
                        live[self.edges[e.0].to.0] = true;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut n = 0;
        for (i, x) in values.into_iter().enumerate() {
            if let Const(c) = x
                && matches!(self.values[i].def, ValueDef::Instruction { .. })
            {
                let k = self.constant(c);
                self.replace_uses(ValueId(i), k);
                n += 1;
            }
        }
        if taken.iter().all(|x| *x) {
            return Ok(n);
        }
        // 无定义的循环条件不构成删边证据。
        for (i, b) in self.blocks.iter().enumerate() {
            let edges = b.terminator.as_ref().unwrap().edges();
            if live[i] && !edges.is_empty() && edges.iter().all(|e| !taken[e.0]) {
                return Err("可达块的条件无 SSA 定义".into());
            }
        }
        let mut block_ids = vec![BlockId(0); live.len()];
        let mut edge_ids = vec![EdgeId(0); taken.len()];
        let mut blocks = vec![];
        for (i, b) in std::mem::take(&mut self.blocks).into_iter().enumerate() {
            if live[i] {
                block_ids[i] = BlockId(blocks.len());
                blocks.push(b)
            } else {
                for id in b.body.iter().chain(&b.phis) {
                    self.insts[id.0] = None;
                }
            }
        }
        self.entry = block_ids[self.entry.0];
        for (i, e) in std::mem::take(&mut self.edges).into_iter().enumerate() {
            if taken[i] {
                edge_ids[i] = EdgeId(self.edges.len());
                self.edge(block_ids[e.from.0], block_ids[e.to.0]);
            } else {
                n += 1;
            }
        }
        for b in &mut blocks {
            for id in &b.phis {
                let InstKind::Phi { incoming } = &mut self.insts[id.0].as_mut().unwrap().kind else { unreachable!() };
                incoming.retain(|(e, _)| taken[e.0]);
                for (e, _) in incoming {
                    *e = edge_ids[e.0];
                }
            }
            let term = b.terminator.as_mut().unwrap();
            let keep: Vec<_> = term.edges().into_iter().filter(|e| taken[e.0]).map(|e| edge_ids[e.0]).collect();
            if let [edge] = keep[..] {
                *term = Terminator::Jump { edge, state: term.state() };
            } else {
                match term {
                    Terminator::Branch { yes, no, .. } => {
                        *yes = edge_ids[yes.0];
                        *no = edge_ids[no.0];
                    }
                    Terminator::Switch { cases, default, .. } => {
                        for (_, e) in cases {
                            *e = edge_ids[e.0];
                        }
                        *default = edge_ids[default.0];
                    }
                    _ => {}
                }
            }
        }
        self.blocks = blocks;
        self.revision += 1;
        Ok(n)
    }
}
