//! 自包含对象的阅读投影。字节初始化、重复调用和循环都从有类型的表达式识别。
use super::*;
impl SourceView<'_> {
    pub(super) fn combine_tests(&self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>) {
        use Stmt::*;
        let mut uses = HashMap::new();
        for body in blocks.values() {
            regions::visit(body, &mut |s| s.uses(|e| e.walk(&mut |x| *uses.entry(x).or_insert(0) += 1)));
        }
        for body in blocks.values_mut() {
            regions::rewrite(body, &mut |arm| {
                if let [.., Copy(vars), If(Expr::Contains(base, _), _, _)] = arm.as_slice()
                    && let [(dst, src)] = vars.as_slice()
                    && **base == Expr::Value(*dst)
                    && uses.get(dst) == Some(&1)
                    && matches!(src, Expr::Stack(_) | Expr::Value(_))
                {
                    let src = src.clone();
                    let n = arm.len();
                    arm.remove(n - 2);
                    if let Some(If(Expr::Contains(base, _), _, _)) = arm.last_mut() {
                        **base = src;
                    }
                }
                // 完全相同的出口才可合并；&& 和 || 必须按原求值顺序短路。
                let Some(If(test, yes, no)) = arm.last_mut() else { return };
                if !matches!(test, Expr::Contains(..)) {
                    return;
                }
                if let [If(next, accept, reject)] = yes.as_slice()
                    && reject == no
                {
                    *test = Expr::Op(PureOp::And, vec![test.clone(), next.clone()], 1);
                    *yes = accept.clone();
                } else if let [If(next, accept, reject)] = no.as_slice()
                    && accept == yes
                {
                    *test = Expr::Op(PureOp::Or, vec![test.clone(), next.clone()], 1);
                    *no = reject.clone();
                }
            });
        }
    }
    pub(crate) fn object_calls(
        &mut self,
        locals: &BTreeMap<u64, usize>,
        bytes: &[u8],
        hidden: HashSet<InstId>,
        report: &mut String,
    ) -> Result<()> {
        self.locals = locals.clone();
        self.frame.hidden = hidden;
        let f = self.f;
        let number = |v| f.constant_value(v).and_then(BitConst::as_u128).and_then(|x| u64::try_from(x).ok());
        let mut count = vec![0; f.values.len()];
        for b in &f.blocks {
            for id in b.phis.iter().chain(&b.body) {
                match &f.insts[id.0].as_ref().unwrap().kind {
                    InstKind::Effect { args, .. } | InstKind::Pure { args, .. } => {
                        for x in args {
                            count[x.0] += 1
                        }
                    }
                    InstKind::Phi { incoming } => {
                        for (_, x) in incoming {
                            count[x.0] += 1
                        }
                    }
                }
            }
            for v in b.terminator.as_ref().unwrap().values() {
                count[v.0] += 1;
            }
        }
        for b in &f.blocks {
            let mut writes = BTreeMap::new();
            let mut sources = BTreeSet::new();
            let mut valid = true;
            for &id in &b.body {
                if self.frame.hidden.contains(&id) {
                    continue;
                }
                let ins = f.insts[id.0].as_ref().unwrap();
                let InstKind::Effect { op, args, .. } = &ins.kind else { continue };
                if matches!(op, EffectOp::Load { bits: 8 }) {
                    continue;
                }
                let Some((addr, src, load, k)) = (|| {
                    if !matches!(op, EffectOp::Store) || f.bits(args[1]) != 8 {
                        return None;
                    }
                    let addr = number(args[0])?;
                    let (PureOp::Xor, a) = f.pure(args[1])? else { return None };
                    let (val, k) = if let Some(c) = number(a[1]) { (a[0], c) } else { (a[1], number(a[0])?) };
                    let ValueDef::Instruction { inst: load, result: 0 } = f.values[val.0].def else { return None };
                    let InstKind::Effect { op: EffectOp::Load { bits: 8 }, args, .. } = &f.insts[load.0].as_ref()?.kind else {
                        return None;
                    };
                    let src = number(args[0])?;
                    if addr >= bytes.len() as u64 || src >= bytes.len() as u64 || !b.body.contains(&load) {
                        return None;
                    }
                    Some((addr, src, load, k as u8))
                })() else {
                    valid = false;
                    break;
                };
                sources.insert(src);
                if writes.insert(addr, (bytes[src as usize] ^ k, id, load)).is_some() {
                    valid = false;
                    break;
                }
            }
            if !valid || writes.keys().any(|a| sources.contains(a)) {
                continue;
            }
            let mut group = vec![];
            let mut start = 0;
            for (addr, (byte, id, load)) in writes {
                if start + group.len() as u64 != addr {
                    group.clear()
                }
                if group.is_empty() {
                    start = addr
                }
                group.push((byte, id, load));
                if byte != 0 {
                    continue;
                }
                let data = group.iter().map(|x| x.0).take(group.len() - 1).collect::<Vec<_>>();
                if !data.is_empty() && data.iter().all(|c| c.is_ascii_graphic() || *c == b' ') && !self.literals.contains_key(&start) {
                    let text = String::from_utf8(data)?;
                    writeln!(report, "  LiteralPool: {start:#x} = {text:?}")?;
                    self.literals.insert(start, text);
                    self.initializers.insert(group[0].1, start);
                    for &(_, store, load) in &group {
                        self.frame.hidden.insert(store);
                        let source = f.insts[load.0].as_ref().unwrap().results[0];
                        let InstKind::Effect { args, .. } = &f.insts[store.0].as_ref().unwrap().kind else { unreachable!() };
                        if count[source.0] == 1 && count[args[1].0] == 1 {
                            self.frame.hidden.insert(load);
                        }
                    }
                }
                group.clear()
            }
        }
        Ok(())
    }

    fn member(&self, addr: &Expr) -> Option<String> {
        let types = self.types?;
        let (base, disp) = match addr {
            Expr::Op(PureOp::Add, args, _) if let Expr::Number(n, _) = args[1] => (&args[0], n as u64),
            _ => (addr, 0),
        };
        match base {
            Expr::Value(v) if self.param(*v) == Some("x0") => Some(format!("{}->{}", types.arg, types.members.get(&vec![disp])?)),
            Expr::Field(path) => {
                for (key, field) in &types.members {
                    if key.len() == 1 && *path == format!("{}->{field}", types.arg) {
                        return Some(format!("{}->{}", types.arg, types.members.get(&vec![key[0], disp])?));
                    }
                }
                None
            }
            _ => None,
        }
    }

    // 只把连续的、单次使用的读移入同一消费点，不跨越写入、调用或控制边界。
    pub(super) fn compact(&self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>, report: &mut String) -> Result<()> {
        use Stmt::*;
        let mut uses = HashMap::<ValueId, usize>::new();
        for body in blocks.values() {
            regions::visit(body, &mut |stmt| stmt.uses(|v| v.walk(&mut |v| *uses.entry(v).or_default() += 1)));
        }
        let mut folded = 0;
        for body in blocks.values_mut() {
            regions::rewrite(body, &mut |body| {
                let mut i = 0;
                while i < body.len() {
                    if let Write(Expr::Number(base, _), Expr::Number(0, _), w) = body[i] {
                        let mut parts = vec![(base, w / 8)];
                        for stmt in &body[i + 1..] {
                            let Write(Expr::Number(a, _), Expr::Number(0, _), n) = stmt else { break };
                            parts.push((*a, *n / 8))
                        }
                        parts.sort();
                        if parts.len() > 1 && parts.windows(2).all(|p| p[0].0.checked_add(p[0].1 as u128) == Some(p[1].0)) {
                            let len = parts.iter().map(|p| p.1 as u128).sum();
                            body.splice(i..i + parts.len(), [Clear(parts[0].0, len)]);
                        }
                    }
                    if !matches!(body[i], Read(..)) {
                        i += 1;
                        continue;
                    }
                    let start = i;
                    while i < body.len() && matches!(body[i], Read(..)) {
                        i += 1
                    }
                    if i == body.len() {
                        break;
                    }
                    let mut values = vec![];
                    for s in &body[start..i] {
                        let Read(v, addr, w) = s else { unreachable!() };
                        if uses.get(v) != Some(&1) {
                            break;
                        }
                        let mut addr = addr.clone();
                        addr.substitute(&values);
                        let expr = if *w == 64
                            && let Some(path) = self.member(&addr)
                        {
                            Expr::Field(path)
                        } else {
                            Expr::Load(Box::new(addr), *w)
                        };
                        values.push((*v, expr));
                    }
                    if values.len() != i - start {
                        continue;
                    }
                    // 如果有任何读被后续语句消费，整组留在原处。
                    let mut refs = BTreeSet::new();
                    for s in &body[start..=i] {
                        s.uses(|v| {
                            v.walk(&mut |x| {
                                refs.insert(x);
                            })
                        });
                    }
                    if values.iter().any(|p| !refs.contains(&p.0)) {
                        continue;
                    }
                    match &mut body[i] {
                        Call { target, args, .. } => {
                            target.substitute(&values);
                            for x in args {
                                x.substitute(&values)
                            }
                        }
                        If(c, ..) | Return(c) => c.substitute(&values),
                        Write(a, b, _) => {
                            a.substitute(&values);
                            b.substitute(&values)
                        }
                        Copy(pairs) => {
                            for (_, src) in pairs {
                                src.substitute(&values)
                            }
                        }
                        _ => continue,
                    }
                    folded += i - start;
                    body.drain(start..i);
                    i = start + 1;
                }
            })
        }
        for body in blocks.values_mut() {
            regions::rewrite(body, &mut |stmts| {
                let mut i = 0;
                while i < stmts.len() {
                    if let Some((len, n, pattern)) = repeat_calls(&stmts[i..]) {
                        stmts.splice(i..i + len * n, [Repeat(n, pattern)]);
                    }
                    i += 1;
                }
            });
        }
        writeln!(report, "InlineReadGroups: {folded}")?;
        Ok(())
    }
}
// 对单字节的纯谓词，穷举完整定义域，按真值集合恢复字符测试。不能跨 Load 或 Call 取样。
impl SourceView<'_> {
    pub(super) fn byte_test(&self, e: &Expr) -> Option<String> {
        if !matches!(e, Expr::Op(PureOp::Select | PureOp::Not | PureOp::ICmp(_) | PureOp::Or, _, 1)) {
            return None;
        }
        let mut values = BTreeSet::new();
        e.walk(&mut |v| {
            values.insert(v);
        });
        if values.len() != 1 {
            return None;
        }
        let v = *values.first()?;
        if self.f.bits(v) != 8 {
            return None;
        }
        fn eval(e: &Expr, x: u128) -> Option<BitConst> {
            match e {
                Expr::Value(_) => Some(BitConst::new(8, x)),
                Expr::Number(n, w) => Some(BitConst::new(*w, *n)),
                Expr::Op(op, a, _) => op.evaluate(&a.iter().map(|v| eval(v, x)).collect::<Option<Vec<_>>>()?).ok(),
                _ => None,
            }
        }
        let name = &self.names[&v];
        let mut set = Vec::new();
        for i in 0..=255 {
            if !eval(e, i)?.is_zero() {
                set.push(i as u8)
            }
        }
        let space = vec![9, 10, 11, 12, 13, 32];
        for (test, reverse) in [(set.clone(), false), ((0..=255).filter(|x| !set.contains(x)).collect(), true)] {
            let cond = if test == space {
                format!("ascii_space({name})")
            } else if test == [0, 9, 10, 11, 12, 13, 32] {
                format!("({name} == 0 || ascii_space({name}))")
            } else if test.len() == 2 && test[0].is_ascii_uppercase() && test[1] == test[0].to_ascii_lowercase() {
                format!("({name} == '{}' || {name} == '{}')", test[0] as char, test[1] as char)
            } else if test.len() > 1
                && test.iter().all(|x| x.is_ascii_alphanumeric())
                && test.len() == (test.last()? - test[0]) as usize + 1
            {
                format!("({name} >= '{}' && {name} <= '{}')", test[0] as char, *test.last()? as char)
            } else {
                continue;
            };
            return Some(if reverse { format!("!{cond}") } else { cond });
        }
        None
    }
}
// 识别双归纳变量的逐字节归约。以 α 重命名后的表达式作为循环身份，不能只看轮数或操作码集合。
fn byte_fold(init: &Stmt, body: &Stmt, f: &MirFunction, uses: &HashMap<ValueId, usize>) -> Option<(Expr, Stmt)> {
    use Expr::*;
    use Stmt::*;
    let (Copy(init), Loop(body)) = (init, body) else { return None };
    let [(acc, Number(0, 32)), (index, Number(0, 64))] = init.as_slice() else { return None };
    let [
        Read(octet, Op(PureOp::Add, address, _), 8),
        Copy(update),
        If(Op(PureOp::ICmp(Predicate::Eq), test, _), exit, otherwise),
        Copy(step),
    ] = body.as_slice()
    else {
        return None;
    };
    let [Stack(base), Value(idx)] = address.as_slice() else { return None };
    let [(next, rhs)] = update.as_slice() else { return None };
    if idx != index || !otherwise.is_empty() || f.bits(*next) != 32 {
        return None;
    }
    let inc = Op(PureOp::Add, vec![Value(*index), Number(1, 64)], 64);
    if test[0] != inc || step != &[(*acc, Value(*next)), (*index, inc)] {
        return None;
    }
    let dst = match exit.as_slice() {
        [Break] => *next,
        [Copy(save), Break] if save.len() == 1 && save[0].1 == Value(*next) && uses.get(next) == Some(&2) => save[0].0,
        _ => return None,
    };
    let mut inner = HashMap::<ValueId, usize>::new();
    regions::visit(body, &mut |s| s.uses(|v| v.walk(&mut |x| *inner.entry(x).or_default() += 1)));
    if [acc, index, octet].iter().any(|v| inner.get(v) != uses.get(v)) {
        return None;
    }
    let mut value = rhs.clone();
    value.substitute(&[(*acc, Field("acc".into())), (*index, Field("i".into())), (*octet, Field("octet".into()))]);
    fn pure(e: &Expr) -> bool {
        match e {
            Expr::Field(_) | Expr::Number(..) => true,
            Expr::Op(_, args, _) => args.iter().all(pure),
            _ => false,
        }
    }
    let mut local = false;
    test[1].walk(&mut |v| local |= [*acc, *index, *octet, *next].contains(&v));
    if !pure(&value) || local || !matches!(test[1], Number(..) | Value(_) | Op(PureOp::ZExt(_), _, _)) {
        return None;
    }
    Some((value, Copy(vec![(dst, Fold(*base, Box::new(test[1].clone())))])))
}

impl SourceView<'_> {
    pub(super) fn outline_folds(&mut self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>, log: &mut String) -> Result<()> {
        let mut uses = HashMap::new();
        for body in blocks.values() {
            regions::visit(body, &mut |s| s.uses(|e| e.walk(&mut |x| *uses.entry(x).or_default() += 1usize)));
        }
        let mut groups = Vec::<(Expr, usize)>::new();
        for body in blocks.values_mut() {
            regions::rewrite(body, &mut |v| {
                for pair in v.windows(2) {
                    if let Some((formula, _)) = byte_fold(&pair[0], &pair[1], self.f, &uses) {
                        if let Some(g) = groups.iter_mut().find(|g| g.0 == formula) { g.1 += 1 } else { groups.push((formula, 1)) }
                    }
                }
            })
        }
        let Some((formula, n)) = groups.into_iter().max_by_key(|g| g.1).filter(|g| g.1 > 1) else { return Ok(()) };
        for body in blocks.values_mut() {
            regions::rewrite(body, &mut |v| {
                let mut i = 0;
                while i + 1 < v.len() {
                    if let Some((expr, stmt)) = byte_fold(&v[i], &v[i + 1], self.f, &uses)
                        && expr == formula
                    {
                        v.splice(i..i + 2, [stmt]);
                    }
                    i += 1
                }
            })
        }
        self.fold = Some(formula); // 只在结构化输出中复用
        writeln!(log, "OutlineByteFold: {n} loops")?;
        Ok(())
    }
}

// 同一个回调按固定步长读取多个数组。仅当每次的目标、参数、宽度、步长完全吻合时提取循环。
fn report_item(s: &Stmt) -> Option<(&str, &Expr, u128, u32, &Expr)> {
    let Stmt::Call { target: Expr::Field(name), args, dst: None, .. } = s else { return None };
    let [first, data, last] = args.as_slice() else { return None };
    let data = if let Expr::Op(PureOp::ZExt(64), v, _) = data { &v[0] } else { data };
    let Expr::Load(base, w) = data else { return None };
    let Expr::Number(n, _) = base.as_ref() else { return None };
    Some((name, first, *n, *w, last))
}
fn repeat_calls(stmts: &[Stmt]) -> Option<(usize, usize, Vec<Stmt>)> {
    report_item(&stmts[0])?;
    let count = stmts.iter().take_while(|s| report_item(s).is_some()).count();
    let mut best = None;
    for len in 1..=count / 3 {
        let mut deltas = vec![];
        for i in 0..len {
            let (_, _, addr, _, _) = report_item(&stmts[i])?;
            let (_, _, next, _, _) = report_item(&stmts[i + len])?;
            if next <= addr {
                break;
            }
            deltas.push(next - addr);
        }
        if deltas.len() != len {
            continue;
        }
        let mut times = 1;
        while (times + 1) * len <= count
            && (0..len).all(|i| {
                let (name, a, addr, w, b) = report_item(&stmts[i]).unwrap();
                let expected = addr + deltas[i] * times as u128;
                report_item(&stmts[times * len + i]) == Some((name, a, expected, w, b))
            })
        {
            times += 1;
        }
        if times < 3 || best.as_ref().is_some_and(|(l, n, _)| l * n >= len * times) {
            continue;
        }
        let mut pattern = stmts[..len].to_vec();
        for (s, delta) in pattern.iter_mut().zip(deltas) {
            let Stmt::Call { args, .. } = s else { unreachable!() };
            let mut v = &mut args[1];
            if let Expr::Op(PureOp::ZExt(64), a, _) = v {
                v = &mut a[0]
            }
            let Expr::Load(base, _) = v else { unreachable!() };
            let Expr::Number(start, _) = **base else { unreachable!() };
            **base = Expr::Field(format!("{start:#x} + i * {delta}"));
        }
        best = Some((len, times, pattern));
    }
    best
}
// 逐字节比较的内循环：不等时保存 needle 当前字节，haystack 先结束时保存 needle 的下一字节。
// 外层仅当该字节非零才推进 haystack。严格校验所有复制和出口，不按函数地址套模板。
fn search(body: &[Stmt], head: BlockId, literals: &BTreeMap<u64, String>) -> Option<(Stmt, Vec<ValueId>)> {
    use Expr::*;
    use Stmt::*;
    let [Read(first, Value(cursor), 8), If(empty, miss, attempt)] = body else { return None };
    let eq0 = |test: &Expr, v| {
        matches!(test,Op(PureOp::ICmp(Predicate::Eq),args,_) if matches!(args[1],Number(0,_))
        && (args[0]==Value(v) || matches!(&args[0],Op(PureOp::ZExt(_),a,_) if a[0]==Value(v))))
    };
    let plus = |v| Op(PureOp::Add, vec![Value(v), Number(1, 64)], 64);
    if !eq0(empty, *first) {
        return None;
    }
    let [Copy(init), Loop(inner), If(done, hit, advance)] = attempt.as_slice() else { return None };
    let [(ch, Value(f)), (p, Value(src)), (q, Number(address, 64))] = init.as_slice() else { return None };
    if f != first || src != cursor {
        return None;
    }
    let literal = literals.get(&u64::try_from(*address).ok()?)?;
    let [Read(other, Value(needle), 8), If(ne, unequal, a), Read(next, addr, 8), If(zero, eos, b), Copy(step)] = inner.as_slice() else {
        return None;
    };
    if !a.is_empty() || !b.is_empty() || q != needle || *addr != plus(*p) || !eq0(zero, *next) {
        return None;
    }
    let widen = |v| Op(PureOp::ZExt(32), vec![Value(v)], 32);
    if *ne != Op(PureOp::ICmp(Predicate::Ne), vec![widen(*ch), widen(*other)], 1) {
        return None;
    }
    let [Copy(save), Break] = unequal.as_slice() else { return None };
    let [(flag, Value(value))] = save.as_slice() else { return None };
    if value != other || !eq0(done, *flag) || eos != &[Copy(vec![(*flag, Load(Box::new(plus(*q)), 8))]), Break] {
        return None;
    }
    if step != &[(*ch, Value(*next)), (*p, plus(*p)), (*q, plus(*q))] || advance != &[Copy(vec![(*cursor, plus(*cursor))]), Goto(head)] {
        return None;
    }
    Some((
        If(Contains(Box::new(Value(*cursor)), literal.clone()), hit.clone(), miss.clone()),
        vec![*first, *other, *next, *p, *q, *ch, *flag],
    ))
}

impl SourceView<'_> {
    pub(super) fn fold_searches(&self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>, log: &mut String) -> Result<bool> {
        let mut changed = 0;
        let mut users = HashMap::<ValueId, BTreeSet<BlockId>>::new();
        for (&b, stmts) in blocks.iter() {
            regions::visit(stmts, &mut |s| {
                s.uses(|e| {
                    e.walk(&mut |v| {
                        users.entry(v).or_default().insert(b);
                    })
                })
            })
        }
        for (&head, body) in blocks.iter_mut() {
            let Some((new, temps)) = search(body, head, &self.literals) else { continue };
            let mut live = false;
            regions::visit(std::slice::from_ref(&new), &mut |s| s.uses(|e| e.walk(&mut |v| live |= temps.contains(&v))));
            if live || temps.iter().any(|v| users.get(v).is_some_and(|b| b.len() != 1)) {
                continue;
            }
            *body = vec![new];
            changed += 1;
        }
        writeln!(log, "RecoverSubstring: {changed}")?;
        Ok(changed != 0)
    }
}
