//! 仅在生成 HIR 时计算变量分组。SSA 定义不随变量名合并。
use super::*;
use std::collections::HashMap;

impl MirFunction {
    // 同块内单次使用的纯值就地展开。Phi 的输入在边上消费，不跨边内联。
    pub(super) fn variables(&self, order: &[BlockId]) -> (Vec<bool>, Vec<String>) {
        let n = self.values.len();
        let mut uses = vec![Vec::new(); n];
        let mut edge_uses = vec![Vec::new(); self.edges.len()];
        let mut copies = Vec::new();
        for &b in order {
            let block = &self.blocks[b.0];
            for id in block.phis.iter().chain(&block.body) {
                let inst = self.insts[id.0].as_ref().unwrap();
                if let InstKind::Effect { args, .. } = &inst.kind {
                    for v in args {
                        uses[v.0].push(None);
                    }
                    continue;
                }
                let dst = inst.results[0];
                if self.values[dst.0].ty == Type::State {
                    continue;
                }
                match &inst.kind {
                    InstKind::Effect { .. } => unreachable!(),
                    InstKind::Phi { incoming } => {
                        for &(e, v) in incoming {
                            uses[v.0].push(None);
                            edge_uses[e.0].push(v);
                            copies.push((dst, v));
                        }
                    }
                    InstKind::Pure { op, args } => {
                        for v in args {
                            uses[v.0].push(Some(b));
                        }
                        if *op == PureOp::Copy {
                            copies.push((dst, args[0]));
                        }
                    }
                }
            }
            for v in block.terminator.as_ref().unwrap().values() {
                uses[v.0].push(Some(b));
            }
        }
        let mut inline = vec![false; n];
        let mut operands = vec![Vec::new(); n];
        let mut term_uses = vec![Vec::new(); self.blocks.len()];
        for &b in order {
            let block = &self.blocks[b.0];
            // 延迟求值也延长了参数生命期。按最终求值点展开叶操作数，再判断能否复用名字。
            let expanded = |mut todo: Vec<ValueId>, inline: &[bool]| {
                let mut leaves = Vec::new();
                while let Some(v) = todo.pop() {
                    if let ValueDef::Instruction { inst, .. } = self.values[v.0].def {
                        if inline[v.0] {
                            let InstKind::Pure { args, .. } = &self.insts[inst.0].as_ref().unwrap().kind else { unreachable!() };
                            todo.extend(args);
                        } else if self.values[v.0].ty != Type::State {
                            leaves.push(v);
                        }
                    }
                }
                leaves
            };
            for id in &block.body {
                let inst = self.insts[id.0].as_ref().unwrap();
                let v = inst.results[0];
                if let InstKind::Effect { args, .. } = &inst.kind {
                    operands[v.0] = expanded(args.clone(), &inline);
                    continue;
                }
                let InstKind::Pure { args, .. } = &inst.kind else { unreachable!() };
                inline[v.0] = uses[v.0] == [Some(b)];
                if !inline[v.0] {
                    operands[v.0] = expanded(args.clone(), &inline);
                }
            }
            term_uses[b.0] = expanded(block.terminator.as_ref().unwrap().values(), &inline);
        }

        let mut conflicts = vec![HashSet::new(); n];
        let mut live_in = vec![HashSet::new(); self.blocks.len()];
        loop {
            let mut changed = false;
            for &b in order.iter().rev() {
                let block = &self.blocks[b.0];
                let mut live: HashSet<_> = term_uses[b.0].iter().copied().collect();
                for edge in block.terminator.as_ref().unwrap().edges() {
                    live.extend(&live_in[self.edges[edge.0].to.0]);
                    live.extend(&edge_uses[edge.0]);
                }
                let mut interfere = |v: ValueId, live: &HashSet<ValueId>| {
                    for &other in live {
                        if v != other {
                            conflicts[v.0].insert(other);
                            conflicts[other.0].insert(v);
                        }
                    }
                };
                for id in block.body.iter().rev() {
                    let inst = self.insts[id.0].as_ref().unwrap();
                    let v = inst.results[0];
                    if inline[v.0] {
                        continue;
                    }
                    for &dst in &inst.results {
                        interfere(dst, &live);
                    }
                    for dst in &inst.results {
                        live.remove(dst);
                    }
                    live.extend(&operands[v.0]);
                }
                // 所有 Phi 同时定义，不能在考察后一个结果前先杀掉前一个结果。
                for id in &block.phis {
                    let v = self.insts[id.0].as_ref().unwrap().results[0];
                    if self.values[v.0].ty != Type::State {
                        interfere(v, &live);
                    }
                }
                for id in &block.phis {
                    live.remove(&self.insts[id.0].as_ref().unwrap().results[0]);
                }
                if live_in[b.0] != live {
                    live_in[b.0] = live;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut group: Vec<_> = (0..n).collect();
        let mut members: Vec<_> = (0..n).map(|i| vec![ValueId(i)]).collect();
        for (dst, src) in copies {
            if inline[dst.0] || inline[src.0] || !matches!(self.values[src.0].def, ValueDef::Instruction { .. }) {
                continue;
            }
            let (a, b) = (group[dst.0], group[src.0]);
            if a == b || members[a].iter().any(|v| members[b].iter().any(|w| conflicts[v.0].contains(w))) {
                continue;
            }
            for v in std::mem::take(&mut members[b]) {
                group[v.0] = a;
                members[a].push(v);
            }
        }

        let mut names = vec![String::new(); n];
        let mut taken = HashSet::new();
        for p in &self.parameters {
            let name = &p.name;
            let mut safe = name.clone();
            if name.is_empty() || name.starts_with(|c: char| c.is_ascii_digit()) || name.starts_with('_')
                || name.starts_with("ff_") || name.starts_with("UINT") || name.ends_with("_t")
                || "auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while bool true false NULL".split_whitespace().any(|kw| kw == name) {
                safe = format!("arg_{name}");
            }
            safe = safe.replace(|c: char| !c.is_ascii_alphanumeric() && c != '_', "_");
            while !taken.insert(safe.clone()) {
                safe.push('_');
            }
            names[p.value.0] = safe;
        }
        let mut hints = HashMap::new();
        for &b in order {
            let block = &self.blocks[b.0];
            for id in &block.phis {
                let inst = self.insts[id.0].as_ref().unwrap();
                let dst = inst.results[0];
                let InstKind::Phi { incoming } = &inst.kind else { unreachable!() };
                if incoming.len() < 2 {
                    continue;
                }
                for &(_, v) in incoming {
                    let ValueDef::Instruction { inst, .. } = self.values[v.0].def else { continue };
                    let InstKind::Pure { op, args } = &self.insts[inst.0].as_ref().unwrap().kind else { continue };
                    if !matches!(op, PureOp::Add | PureOp::Sub) || !args.contains(&dst) {
                        continue;
                    }
                    let other = if args[0] == dst { args[1] } else { args[0] };
                    let tested = self.blocks.iter().any(|block| {
                        let Some(Terminator::Branch { condition, .. }) = block.terminator else { return false };
                        let ValueDef::Instruction { inst, .. } = self.values[condition.0].def else { return false };
                        matches!(&self.insts[inst.0].as_ref().unwrap().kind, InstKind::Pure { op: PureOp::ICmp(_), args }
                            if args.contains(&dst) || args.contains(&v))
                    });
                    if tested
                        && let Some(step) = self.constant_value(other)
                        && !step.is_zero()
                        && (*op == PureOp::Add || args[0] == dst)
                    {
                        let down = (*op == PureOp::Sub) ^ step.bit(step.width - 1);
                        hints.insert(group[dst.0], if down { "remaining" } else { "index" });
                    } else if *op == PureOp::Add
                        && self.blocks.iter().any(
                            |block| matches!(block.terminator, Some(Terminator::Return { value, .. }) if value == dst || value == v),
                        )
                    {
                        hints.insert(group[dst.0], "acc");
                    }
                }
            }
        }
        let mut next = 0;
        for &b in order {
            let block = &self.blocks[b.0];
            for id in block.phis.iter().chain(&block.body) {
                let inst = self.insts[id.0].as_ref().unwrap();
                let v = inst.results[0];
                if inline[v.0] || !names[v.0].is_empty() || self.values[v.0].ty == Type::State {
                    continue;
                }
                let g = group[v.0];
                let base = if let Some(hint) = hints.get(&g) {
                    hint.to_string()
                } else if let InstKind::Pure { op: PureOp::Extract { offset: 0, .. }, args } = &inst.kind
                    && matches!(self.values[args[0].0].def, ValueDef::Parameter(_))
                {
                    format!("{}_lo", names[args[0].0])
                } else {
                    next += 1;
                    format!("v{next}")
                };
                let mut name = base.clone();
                let mut suffix = 1;
                while !taken.insert(name.clone()) {
                    name = format!("{base}_{suffix}");
                    suffix += 1;
                }
                for m in &members[g] {
                    names[m.0] = name.clone();
                }
            }
        }
        for inst in self.insts.iter().flatten() {
            if let InstKind::Effect { .. } = inst.kind {
                for v in &inst.results {
                    if self.values[v.0].ty != Type::State && names[v.0].is_empty() {
                        let mut name = format!("out_{}", v.0);
                        while !taken.insert(name.clone()) {
                            name.push('_');
                        }
                        names[v.0] = name;
                    }
                }
            }
        }
        (inline, names)
    }
}
