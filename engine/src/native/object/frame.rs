//! 对象阅读投影的私有栈槽提升。原始访存版 MIR 独立导出，不作为只读映像折叠。
use super::*;

fn offset(f: &MirFunction, mut v: ValueId) -> Option<i64> {
    let mut d = 0i64;
    while let Some((op, args)) = f.pure(v) {
        if !matches!(op, PureOp::Add | PureOp::Sub) {
            return None;
        }
        let (base, k) = if let Some(c) = f.constant_value(args[1]) {
            (args[0], c)
        } else if *op == PureOp::Add {
            (args[1], f.constant_value(args[0])?)
        } else {
            return None;
        };
        let k = k.as_u128()? as i64;
        d = if *op == PureOp::Add { d.checked_add(k)? } else { d.checked_sub(k)? };
        v = base;
    }
    let ValueDef::Parameter(i) = f.values[v.0].def else { return None };
    (f.parameters[i].name == "sp").then_some(d)
}

// 不跨越未初始化的路径。只在实际读到该槽的块入口补 Phi；循环回边在第二遍填充。
pub(super) fn promote(f: &mut MirFunction) -> Result<(usize, HashSet<InstId>)> {
    let mut hidden = HashSet::new();
    let mut uses = BTreeMap::<i64, Vec<(usize, InstId, u32, bool)>>::new();
    let mut escaped = BTreeSet::new();
    for (b, block) in f.blocks.iter().enumerate() {
        for &id in &block.body {
            let ins = f.insts[id.0].as_ref().unwrap();
            let InstKind::Effect { op, args, .. } = &ins.kind else { continue };
            if matches!(op, EffectOp::Call { .. }) {
                for &v in &args[1..args.len().saturating_sub(1).max(1)] {
                    if let Some(d) = offset(f, v) {
                        escaped.insert(d);
                    }
                }
                continue;
            }
            if matches!(op, EffectOp::Store)
                && let Some(d) = offset(f, args[1])
            {
                escaped.insert(d);
            }
            if let Some(d) = offset(f, args[0])
                && d < 0
            {
                let (w, write) = match op {
                    EffectOp::Load { bits } => (*bits, false),
                    _ => (f.bits(args[1]), true),
                };
                uses.entry(d).or_default().push((b, id, w, write));
            }
        }
    }
    let mut preds = vec![vec![]; f.blocks.len()];
    for (i, e) in f.edges.iter().enumerate() {
        preds[e.to.0].push((EdgeId(i), e.from.0));
    }
    let mut count = 0;
    // 字节扫描循环的合流值可能通过游标再次观察。保留循环携带的字节写，不把它们当作普通副本。
    let byte_scan = f.insts.iter().flatten().any(|i| {
        matches!(&i.kind,
        InstKind::Effect{op:EffectOp::Load{bits:8},args,..} if offset(f,args[0]).is_none() && f.constant_value(args[0]).is_none())
    }) && !escaped.is_empty();
    for (&d, access) in &uses {
        let width = access.iter().map(|p| p.2).max().unwrap();
        let end = d + width.div_ceil(8) as i64;
        if end > 0
            || width > 64
            || escaped.range(d..end).next().is_some()
            || access.iter().any(|a| a.3 && a.2 != width)
            || uses.iter().any(|(&other, refs)| other != d && other < end && refs.iter().any(|a| other + a.2.div_ceil(8) as i64 > d))
        {
            continue;
        }
        // 传给调用的地址可能指向整个结构体，后续连续写入不能单独当死槽删除。
        let spill=access.iter().any(|&(b,id,_,write)|{
            if !write || b!=f.entry.0{return false}
            let InstKind::Effect{args,..}=&f.insts[id.0].as_ref().unwrap().kind else{return false};
            matches!(f.values[args[1].0].def,ValueDef::Parameter(i) if f.parameters[i].name.strip_prefix('x').and_then(|n|n.parse::<u8>().ok()).is_some_and(|n|(19..=30).contains(&n)))
        });
        if !spill && let Some(&base) = escaped.range(..d).next_back() {
            let mut cursor = base;
            while cursor < d {
                let Some(group) = uses.get(&cursor) else { break };
                cursor += group.iter().map(|a| a.2.div_ceil(8) as i64).max().unwrap();
            }
            if cursor >= d {
                continue;
            }
        }
        let mut last = HashMap::<usize, InstId>::new();
        let mut reads = vec![];
        let mut needed = BTreeSet::new();
        let mut work = vec![];
        for &(b, id, w, write) in access {
            if write {
                last.insert(b, id);
            } else {
                let local = last.get(&b).copied();
                if local.is_none() {
                    work.push(b);
                }
                reads.push((b, id, w, local));
            }
        }
        while let Some(b) = work.pop() {
            if needed.insert(b) {
                work.extend(preds[b].iter().map(|p| p.1).filter(|p| !last.contains_key(p)));
            }
        }
        if needed.contains(&f.entry.0) || last.is_empty() {
            continue;
        }
        let mut phis = HashMap::new();
        for &b in &needed {
            phis.insert(b, f.phi(BlockId(b), Type::Bits(width)));
        }
        let stored = |f: &MirFunction, id: InstId| {
            let InstKind::Effect { args, .. } = &f.insts[id.0].as_ref().unwrap().kind else { unreachable!() };
            args[1]
        };
        for &b in &needed {
            let incoming =
                preds[b].iter().map(|&(e, p)| (e, if let Some(&id) = last.get(&p) { stored(f, id) } else { phis[&p] })).collect();
            f.set_phi(phis[&b], incoming);
        }
        for (b, id, w, local) in reads {
            let src = if let Some(store) = local { stored(f, store) } else { phis[&b] };
            let src = if w == width { src } else { f.emit(BlockId(b), PureOp::Extract { offset: 0, bits: w }, vec![src])? };
            f.replace_uses(f.insts[id.0].as_ref().unwrap().results[0], src);
        }
        // 保留 State 链和访存事件。非固定下标可能读到相邻槽，不能因为只剩间接观察者而把 Store 删除。
        for &(_, id, _, _) in access {
            hidden.insert(id);
        }
        count += 1;
    }
    if byte_scan {
        hidden.retain(|id| {
            let ins = f.insts[id.0].as_ref().unwrap();
            if let InstKind::Effect { op: EffectOp::Store, args, .. } = &ins.kind
                && f.bits(args[1]) == 8
                && let ValueDef::Instruction { inst, .. } = f.values[args[1].0].def
                && matches!(f.insts[inst.0].as_ref().unwrap().kind, InstKind::Phi { .. })
            {
                return false;
            }
            true
        });
    }
    for block in &mut f.blocks {
        block.body.retain(|id| f.insts[id.0].is_some())
    }
    f.cleanup()?;
    f.verify()?;
    Ok((count, hidden))
}
