//! 在边复制已经落位后合并剩余的共享后继。仅移动语句，不复制有副作用的块。
use super::*;
use Stmt::*;

fn terminal(body: &[Stmt]) -> bool {
    match body.last() {
        Some(If(_, a, b)) => terminal(a) && terminal(b),
        Some(Loop(inner)) => !has_break(inner),
        Some(Goto(_) | Return(_) | Residual(_) | Break | Continue) => true,
        _ => false,
    }
}

fn has_break(body: &[Stmt]) -> bool {
    body.iter().any(|s| match s {
        Break => true,
        If(_, a, b) => has_break(a) || has_break(b),
        _ => false,
    })
}

// 没有本层 break 的循环不能自然落出。把所有通向同一后继的出边变成 break。
fn loop_follow(body: &mut Vec<Stmt>) -> bool {
    let Some(Loop(inner)) = body.last_mut() else { return false };
    if has_break(inner) {
        return false;
    }
    let outs = transfers(inner);
    if outs.len() != 1 {
        return false;
    }
    let (&out, &n) = outs.first_key_value().unwrap();
    fn replace(body: &mut [Stmt], dst: BlockId, apply: bool) -> usize {
        let mut count = 0;
        for stmt in body {
            match stmt {
                If(_, a, b) => count += replace(a, dst, apply) + replace(b, dst, apply),
                Goto(t) if *t == dst => {
                    if apply {
                        *stmt = Break;
                    }
                    count += 1
                }
                _ => {}
            }
        }
        count
    }
    if replace(inner, out, false) != n {
        return false;
    }
    replace(inner, out, true);
    body.push(Goto(out));
    true
}

// 共享后继之前可能已经有一条出边。只把剩余语句移到仍会落下的那一臂。
fn nest_tail(body: &mut Vec<Stmt>) {
    while let Some(i) = (0..body.len().saturating_sub(1))
        .find(|&i| matches!(&body[i],If(_,a,b) if terminal(a)!=terminal(b) && (!transfers(a).is_empty()||!transfers(b).is_empty())))
    {
        let rest = body.split_off(i + 1);
        let If(_, a, b) = &mut body[i] else { unreachable!() };
        let fallthrough = if terminal(a) { b } else { a };
        fallthrough.extend(rest);
        nest_tail(fallthrough);
    }
}

// 某一臂在共享写入前有提前退出。把相同的写入分别放到两个互斥的正常尾端，
// 原先跳过写入的路径仍直接去后继；不复制调用、循环或其他后继块。
fn sink_join_write(body: &mut Vec<Stmt>) -> bool {
    let [.., If(_, a, b), Write(_, _, _), Goto(to)] = body.as_slice() else { return false };
    if terminal(a) || terminal(b) || (!transfers(a).contains_key(to) && !transfers(b).contains_key(to)) {
        return false;
    }
    let tail = body.split_off(body.len() - 2);
    let Some(If(_, a, b)) = body.last_mut() else { unreachable!() };
    a.extend_from_slice(&tail);
    b.extend(tail);
    true
}

fn pure(v: &Expr) -> bool {
    match v {
        Expr::Number(..) | Expr::Stack(_) | Expr::Value(_) => true,
        Expr::Op(_, args, _) => args.iter().all(pure),
        _ => false,
    }
}

// 仅对同一对操作数恢复严格比较。若操作数中还有访存，则必须保留求值次数。
fn normalize(e: &mut Expr) {
    use Expr::*;
    use PureOp::{And, ICmp, Not, Select, ZExt};
    let Op(op, a, w) = e else { return };
    for x in a.iter_mut() {
        normalize(x)
    }
    // 同一条件在 false 臂再次出现时，第二个选择只能取 false 值。
    if *op == Select
        && let Op(Select, inner, _) = &a[2]
        && a[0] == inner[0]
        && pure(&a[0])
    {
        a[2] = inner[2].clone();
    }
    if *w != 1 {
        return;
    }
    match op {
        Not if matches!(&a[0], Op(Not, _, 1)) => {
            let Op(_, inner, _) = a.remove(0) else { unreachable!() };
            *e = inner.into_iter().next().unwrap();
        }
        Not if matches!(&a[0], Op(ICmp(_), _, 1)) => *e = a.remove(0).invert(),
        Not if matches!(&a[0], Op(And | PureOp::Or, _, 1)) => {
            // 德摩根变换不交换两臂。右臂可能读取由左臂保护的地址。
            let Op(inner, terms, _) = a.remove(0) else { unreachable!() };
            let op = if inner == And { PureOp::Or } else { And };
            let terms = terms
                .into_iter()
                .map(|t| {
                    let mut inverted = t.invert();
                    normalize(&mut inverted);
                    inverted
                })
                .collect();
            *e = Op(op, terms, 1);
        }
        ICmp(Predicate::Eq | Predicate::Ne) if matches!(a[1], Number(0, _)) => {
            let mut x = &a[0];
            while let Op(ZExt(_), src, _) = x {
                x = &src[0];
            }
            if matches!(x, Op(_, _, 1)) {
                *e = if *op == ICmp(Predicate::Eq) { x.clone().invert() } else { x.clone() };
            } else if let Op(Select, parts, _) = x
                && matches!(parts[1], Number(1, _))
                && let Op(ZExt(_), wide, _) = &parts[2]
                && matches!(wide[0], Op(_, _, 1))
            {
                let cond = Op(PureOp::Or, vec![parts[0].clone(), wide[0].clone()], 1);
                *e = if *op == ICmp(Predicate::Eq) { cond.invert() } else { cond };
            }
        }
        And => {
            for i in 0..2 {
                let (l, r) = (&a[i], &a[1 - i]);
                if let (Op(ICmp(p @ (Predicate::Ule | Predicate::Sle)), cmp, _), Op(ICmp(Predicate::Ne), ne, _)) = (l, r)
                    && (cmp == ne || cmp[0] == ne[1] && cmp[1] == ne[0])
                    && cmp.iter().all(pure)
                {
                    *e = Op(ICmp(if *p == Predicate::Ule { Predicate::Ult } else { Predicate::Slt }), cmp.clone(), 1);
                    return;
                }
            }
        }
        Select if pure(&a[0]) && a[1] == a[2] => *e = a.remove(1),
        Select if matches!(a[1], Number(1, 1)) => *e = Op(PureOp::Or, vec![a[0].clone(), a[2].clone()], 1),
        Select if matches!(a[2], Number(0, 1)) => *e = Op(And, vec![a[0].clone(), a[1].clone()], 1),
        _ => {}
    }
}

// while { ...; if (c) continue; tail; break; } 的 tail 不参与回边。
// 只有前缀没有提前 break、尾部没有属于该循环的控制语句才可外提。
fn split_latch(body: &mut Vec<Stmt>) {
    let mut i = 0;
    while i < body.len() {
        if let Loop(inner) = &mut body[i]
            && matches!(inner.last(), Some(Break))
        {
            let mut latch = None;
            for (j, s) in inner[..inner.len() - 1].iter().enumerate() {
                if let If(_, yes, no) = s
                    && yes.last() == Some(&Continue)
                    && no.is_empty()
                {
                    latch = Some(j);
                }
            }
            if let Some(j) = latch
                && j + 2 < inner.len()
                && !has_break(&inner[..=j])
                && !inner[j + 1..inner.len() - 1].iter().any(|s| {
                    matches!(s, Continue | Break | Switch(..))
                        || matches!(s,If(_,a,b) if has_break(a)||has_break(b)||has_continue(a)||has_continue(b))
                })
            {
                inner.pop();
                let tail = inner.split_off(j + 1);
                inner.push(Break);
                body.splice(i + 1..i + 1, tail);
            }
        }
        i += 1;
    }
}

fn has_continue(body: &[Stmt]) -> bool {
    body.iter().any(|s| match s {
        Continue => true,
        If(_, a, b) => has_continue(a) || has_continue(b),
        Switch(_, arms) => arms.iter().any(|(_, a)| has_continue(a)),
        _ => false,
    })
}

// 两臂有相同的栈写时，仅当判断不读内存才可以把写提到判断之前。
fn merge_choices(body: &mut Vec<Stmt>) {
    let mut i = 0;
    while i < body.len() {
        let If(cond, a, b) = &mut body[i] else {
            i += 1;
            continue;
        };
        if matches!(a.first(),Some(Write(Expr::Stack(_),src,_)) if pure(src)) && a.first() == b.first() && pure(cond) {
            let write = a.remove(0);
            b.remove(0);
            body.insert(i, write);
            i += 1;
            continue;
        }
        if let ([If(x, t, f)], [If(y, u, v)]) = (a.as_slice(), b.as_slice())
            && t == u
            && f == v
        {
            body[i] = If(Expr::Op(PureOp::Select, vec![cond.clone(), x.clone(), y.clone()], 1), t.clone(), f.clone());
            continue;
        }
        if let [If(x, t, f)] = b.as_slice()
            && t == a
        {
            *cond = Expr::Op(PureOp::Or, vec![cond.clone(), x.clone()], 1);
            *b = f.clone();
            continue;
        }
        i += 1;
    }
}

fn tails(body: &[Stmt], dest: BlockId) -> usize {
    match body.last() {
        Some(If(_, a, b)) => tails(a, dest) + tails(b, dest),
        Some(Goto(t)) if *t == dest => 1,
        _ => 0,
    }
}

// 只能改写外层尾位置。嵌套循环中的跳转不能替换成外层 break。
fn replace_tail(body: &mut Vec<Stmt>, dest: BlockId, replacement: Option<Stmt>) {
    match body.last_mut() {
        Some(If(_, a, b)) => {
            replace_tail(a, dest, replacement.clone());
            replace_tail(b, dest, replacement);
        }
        Some(Goto(t)) if *t == dest => {
            body.pop();
            body.extend(replacement);
        }
        _ => {}
    }
}

fn transfers(body: &[Stmt]) -> BTreeMap<BlockId, usize> {
    let mut counts = BTreeMap::new();
    regions::visit(body, &mut |stmt| {
        if let Goto(t) = stmt {
            *counts.entry(*t).or_default() += 1
        }
    });
    counts
}

// 为唯一来源的多条入边找最近的共同尾位置。不能让原先会继续执行的路径误入后继。
fn attach(body: &mut Vec<Stmt>, dest: BlockId, count: usize, next: &mut Vec<Stmt>) -> bool {
    for stmt in body.iter_mut() {
        if let If(_, a, b) = stmt {
            for arm in [a, b] {
                if transfers(arm).get(&dest) == Some(&count) && attach(arm, dest, count, next) {
                    return true;
                }
            }
        }
    }
    if !terminal(body) || tails(body, dest) != count {
        return false;
    }
    replace_tail(body, dest, None);
    body.append(next);
    true
}

// 多条早退边共享循环尾部时，用一次执行的作用域承接这些早退。
// 只在最后一次结构化时使用，且不能捕获内层循环、switch 的 break 或 continue。
fn close_scope(body: &mut Vec<Stmt>, dest: BlockId, count: usize) -> bool {
    let Some(Goto(last)) = body.last() else { return false };
    if *last != dest || count < 2 || has_break(body) || has_continue(body) {
        return false;
    }
    fn at_level(stmts: &[Stmt], dest: BlockId) -> usize {
        stmts
            .iter()
            .map(|s| match s {
                Goto(t) if *t == dest => 1,
                If(_, a, b) => at_level(a, dest) + at_level(b, dest),
                _ => 0,
            })
            .sum()
    }
    if at_level(body, dest) != count {
        return false;
    }
    let first = body.iter().position(|s| at_level(std::slice::from_ref(s), dest) > 0).unwrap();
    let mut scope = body.split_off(first);
    regions::rewrite(&mut scope, &mut |stmts| {
        for s in stmts {
            if matches!(s,Goto(t) if *t==dest) {
                *s = Break;
            }
        }
    });
    body.extend([Loop(scope), Goto(dest)]);
    true
}

pub(super) fn single_iteration(body: &[Stmt]) -> bool {
    terminal(body) && !has_continue(body)
}

fn clean(body: &mut Vec<Stmt>) {
    for stmt in body.iter_mut() {
        match stmt {
            If(_, a, b) => {
                clean(a);
                clean(b);
            }
            Loop(inner) => {
                clean(inner);
                if matches!(inner.last(), Some(Continue)) {
                    inner.pop();
                }
            }
            _ => {}
        }
    }
    let mut i = 0;
    while i < body.len() {
        if let If(test, yes, no) = &mut body[i] {
            if yes.is_empty() && !no.is_empty() {
                *test = test.clone().invert();
                std::mem::swap(yes, no);
            }
            // 两个条件指向完全相同的动作。用短路或保持第二个条件的求值时机。
            if let [If(other, then, otherwise)] = no.as_slice()
                && then == yes
            {
                *test = Expr::Op(PureOp::Or, vec![test.clone(), other.clone()], 1);
                *no = otherwise.clone();
                continue;
            }
            if !no.is_empty() && terminal(no) && (!terminal(yes) || no.len() < yes.len()) {
                *test = test.clone().invert();
                std::mem::swap(yes, no);
            }
            if terminal(yes) && !no.is_empty() {
                let rest = std::mem::take(no);
                body.splice(i + 1..i + 1, rest);
            }
        }
        i += 1;
    }
}

// 回边之后的直线尾部只在循环退出时执行。不要把后续循环或共享出口包进循环体。
fn prefix_loop(body: &mut Vec<Stmt>, head: BlockId, expected: usize) -> bool {
    let mut count = 0;
    for (i, stmt) in body.iter().enumerate() {
        let part = std::slice::from_ref(stmt);
        let n = transfers(part).get(&head).copied().unwrap_or(0);
        if n != tails(part, head) {
            return false;
        }
        count += n;
        if count != expected {
            continue;
        }
        if terminal(part) || i + 1 == body.len() {
            return false;
        }
        let mut inner = body.drain(..=i).collect::<Vec<_>>();
        for s in &mut inner {
            if let If(_, a, b) = s {
                replace_tail(a, head, Some(Continue));
                replace_tail(b, head, Some(Continue));
            }
        }
        inner.push(Break);
        body.insert(0, Loop(inner));
        return true;
    }
    false
}

impl SourceView<'_> {
    // 将内部含字段解析、按记录归约的区域提到函数开头。只能移出封闭区域：
    // 机器函数返回、未解析出口、指向外部的跳转都不能变成局部返回。
    pub(super) fn outline_regions(&self, body: &mut [Stmt], helpers: &mut Vec<(String, Vec<Stmt>)>) {
        fn leave(body: &mut [Stmt]) {
            for stmt in body {
                match stmt {
                    Break => *stmt = LeaveLocal,
                    If(_, a, b) => {
                        leave(a);
                        leave(b);
                    }
                    _ => {} // 子循环的 break 必须仍属于子循环
                }
            }
        }
        fn closed(stmts: &[Stmt]) -> bool {
            let mut ok = true;
            regions::visit(stmts, &mut |stmt| ok &= !matches!(stmt, Return(_) | Goto(_) | Residual(_) | LeaveLocal));
            ok
        }
        let extract = |name: &str, section, helpers: &mut Vec<(String, Vec<Stmt>)>| {
            let mut label = name.to_string();
            while self.names.values().any(|v| v == &label) || helpers.iter().any(|(v, _)| v == &label) {
                label.push('_');
            }
            helpers.push((label.clone(), section));
            InvokeLocal(label)
        };
        for stmt in body {
            let (name, section) = match stmt {
                If(_, yes, no) => {
                    self.outline_regions(yes, helpers);
                    self.outline_regions(no, helpers);
                    if !no.is_empty() || !closed(yes) || has_break(yes) || has_continue(yes) {
                        continue;
                    }
                    let name = if yes.iter().any(|s| matches!(s, Repeat(..))) && yes.iter().any(|s| matches!(s, Loop(..))) {
                        "parse_fields"
                    } else if let [If(_, left, a), If(_, right, b)] = yes.as_slice()
                        && a.is_empty()
                        && b.is_empty()
                        && [left, right].iter().all(|arm| {
                            let mut found = false;
                            regions::visit(arm, &mut |s| s.uses(|v| found |= matches!(v, Expr::Fold(..))));
                            found
                        })
                    {
                        "collect_digests"
                    } else {
                        continue;
                    };
                    let section = std::mem::take(yes);
                    yes.push(extract(name, section, helpers));
                    continue;
                }
                Loop(inner) => {
                    if !closed(inner) {
                        continue;
                    }
                    let mut fold = false;
                    let mut fields = false;
                    let byte_write = inner.iter().any(|s| matches!(s, Write(_, _, 8)));
                    regions::visit(inner, &mut |s| {
                        fields |= matches!(s, Repeat(..));
                        s.uses(|v| fold |= matches!(v, Expr::Fold(..)));
                    });
                    self.outline_regions(inner, helpers);
                    if single_iteration(inner) && matches!(inner.last(), Some(Break)) && inner.iter().any(|s| matches!(s, If(..))) {
                        let mut section = std::mem::take(inner);
                        section.pop();
                        leave(&mut section);
                        ("process_chunk", section)
                    } else if fold && fields && byte_write {
                        ("process_records", vec![Loop(std::mem::take(inner))])
                    } else {
                        continue;
                    }
                }
                _ => continue,
            };
            *stmt = extract(name, section, helpers);
        }
    }
    // 循环旋转后，入口测试用当前值，回边测试用下一轮的值。
    // 退出和回边必须更新完全相同的绑定，否则最后一轮对外可见的值会变。
    fn restore_while(&self, stmt: &mut Stmt) -> bool {
        let If(enter, yes, no) = stmt else { return false };
        let [Loop(inner)] = yes.as_mut_slice() else { return false };
        let [prefix @ .., If(stop, exit, other), Copy(step)] = inner.as_slice() else { return false };
        let [Copy(last), Break] = exit.as_slice() else { return false };
        if !no.is_empty() || !other.is_empty() || has_continue(prefix) || !pure(enter) || !pure(stop) || last.len() != step.len() {
            return false;
        }
        // 两条边上的并行复制可以排列不同。先按合并后的名字对齐，再同时代入入口条件。
        let mut updates = BTreeMap::new();
        for (v, rhs) in step {
            if !pure(rhs) || self.widths.contains_key(v) || updates.insert(&self.names[v], rhs).is_some() {
                return false;
            }
        }
        let exits: BTreeMap<_, _> = last.iter().map(|(v, rhs)| (&self.names[v], rhs)).collect();
        if exits != updates {
            return false;
        }
        let mut vars = Vec::new();
        enter.walk(&mut |v| {
            if let Some(&rhs) = updates.get(&self.names[&v]) {
                vars.push((v, rhs.clone()));
            }
        });
        let guard = enter.clone().invert();
        let mut expected = guard.clone();
        expected.substitute(&vars);
        normalize(&mut expected);
        // 字节扫描等循环会在前缀中直接重写条件变量，不再有显式的 Phi 复制。
        // 此时测试的 SSA 编号不同，表达式的位宽、运算和最终绑定仍须逐项一致。
        fn same(view: &SourceView<'_>, a: &Expr, b: &Expr) -> bool {
            match (a, b) {
                (Expr::Value(x), Expr::Value(y)) => view.names[x] == view.names[y] && view.f.bits(*x) == view.f.bits(*y),
                (Expr::Op(op, xs, n), Expr::Op(other, ys, m)) => {
                    op == other && n == m && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(view, x, y))
                }
                _ => a == b,
            }
        }
        if !same(self, &expected, stop) {
            return false;
        }
        let i = prefix.len();
        inner.remove(i);
        inner.insert(0, If(guard, vec![Break], vec![]));
        *stmt = yes.pop().unwrap();
        true
    }

    // 在变量合并后按实际绑定比较，不能只比较 SSA 编号。仅外提相同且不改写条件的纯赋值。
    fn simplify_guards(&self, body: &mut Vec<Stmt>) {
        let mut i = 0;
        while i < body.len() {
            if self.restore_while(&mut body[i]) {
                i += 1;
                continue;
            }
            let If(test, yes, no) = &mut body[i] else {
                i += 1;
                continue;
            };
            normalize(test);
            if no.is_empty() && matches!(yes.as_slice(),[If(_,_,other)] if other.is_empty()) {
                let If(right, then, _) = yes.pop().unwrap() else { unreachable!() };
                *test = Expr::Op(PureOp::And, vec![test.clone(), right], 1);
                *yes = then;
                continue;
            }
            // 在两个正常出口赋相同的常量，可以合并为条件后的单一赋值。
            if let (Some(Copy(a)), Some(Copy(b))) = (yes.last(), no.last())
                && a.len() == b.len()
                && a.iter().zip(b).all(|((v, x), (w, y))| self.names[v] == self.names[w] && x == y && matches!(x, Expr::Number(..)))
            {
                let copy = yes.pop().unwrap();
                no.pop();
                body.insert(i + 1, copy);
                continue;
            }
            if let (Some(Copy(a)), Some(Copy(b))) = (yes.first(), no.first())
                && a.len() == b.len()
                && pure(test)
                && a.iter().zip(b).all(|((x, l), (y, r))| self.names[x] == self.names[y] && l == r && pure(l))
            {
                let mut conflict = false;
                test.walk(&mut |v| conflict |= a.iter().any(|(d, _)| self.names[d] == self.names[&v]));
                if !conflict {
                    let assignment = yes.remove(0);
                    no.remove(0);
                    body.insert(i, assignment);
                    i += 1;
                    continue;
                }
            }
            if yes.is_empty() && !no.is_empty() {
                *test = test.clone().invert();
                std::mem::swap(yes, no);
                continue;
            }
            if yes.is_empty() && no.is_empty() && pure(test) {
                body.remove(i);
                continue;
            }
            i += 1;
        }
    }
    // 合并扫描循环的两个结束测试。第二个测试的落下路径已知 ch == k，
    // 因此对同一绑定的 ch = k 是冗余的。保留第一次测试之前的所有访存。
    fn combine_byte_exits(&self, inner: &mut Vec<Stmt>) {
        use Expr::*;
        let [.., If(Op(PureOp::Not, outer, 1), yes, no), Break] = inner.as_slice() else { return };
        let [If(Op(PureOp::ICmp(Predicate::Ne), args, 1), advance, otherwise), Copy(set)] = yes.as_slice() else { return };
        let [(dst, Number(k, 8))] = set.as_slice() else { return };
        let [Op(PureOp::ZExt(_), src, _), Number(other, _)] = args.as_slice() else { return };
        let Value(ch) = src[0] else { return };
        if !no.is_empty()
            || !otherwise.is_empty()
            || advance.last() != Some(&Continue)
            || k != other
            || self.f.bits(ch) != 8
            || self.names[&ch] != self.names[dst]
            || !pure(&outer[0])
        {
            return;
        }
        let mut first = outer[0].clone();
        let mut substitutions = vec![];
        first.walk(&mut |v| {
            if self.names[&v] == self.names[&ch] && self.f.bits(v) == 8 {
                substitutions.push((v, Value(ch)));
            }
        });
        first.substitute(&substitutions);
        let last = Op(PureOp::ICmp(Predicate::Eq), args.clone(), 1);
        let combined = Op(PureOp::Or, vec![first, last], 1);
        if self.byte_test(&combined).is_none() {
            return;
        }
        let mut next = advance.clone();
        next.pop();
        inner.truncate(inner.len() - 2);
        inner.push(If(combined, vec![Break], vec![]));
        inner.append(&mut next);
    }

    // 在最终名字上统计使用次数，不能把合并后的循环变量当作临时量。
    // 限于相邻语句；内存读只允许移入无其他效果、必定求值的表达式。
    fn propagate_once(&self, body: &mut Vec<Stmt>) -> usize {
        let mut uses = HashMap::<&str, usize>::new();
        regions::visit(body, &mut |s| s.uses(|e| e.walk(&mut |v| *uses.entry(&self.names[&v]).or_default() += 1)));
        let inline = self.declarations(body);
        fn eager(e: &Expr) -> bool {
            match e {
                Expr::Op(PureOp::Select, _, _) | Expr::Op(PureOp::And | PureOp::Or, _, 1) => false,
                Expr::Op(_, args, _) => args.iter().all(eager),
                _ => pure(e),
            }
        }
        let mut changed = 0;
        regions::rewrite(body, &mut |arm| {
            for i in (0..arm.len().saturating_sub(1)).rev() {
                let (def, consumer) = arm.split_at_mut(i + 1);
                let (dst, expr) = match &def[i] {
                    Read(v, a, bits) if pure(a) => (*v, Expr::Load(Box::new(a.clone()), *bits)),
                    Copy(p) if p.len() == 1 && pure(&p[0].1) => (p[0].0, p[0].1.clone()),
                    _ => continue,
                };
                if uses.get(self.names[&dst].as_str()) != Some(&1) || !inline.contains(&dst) || self.widths.contains_key(&dst) {
                    continue;
                }
                let target = match &mut consumer[0] {
                    If(x, ..) | Return(x) => x,
                    Copy(p) if p.len() == 1 => &mut p[0].1,
                    Write(a, v, _) if pure(a) => v,
                    _ => continue,
                };
                let mut found = false;
                target.walk(&mut |id| found |= id == dst);
                if !found || (matches!(expr, Expr::Load(..)) && !eager(target)) {
                    continue;
                }
                target.substitute(&[(dst, expr)]);
                arm.remove(i);
                changed += 1;
            }
        });
        changed
    }

    // 检查计数变量的全部用途。若归纳变量在循环外活跃，或者还有跳过增量的 continue，
    // 就不能把末次退出前的 i+1 测试改为定次循环。
    fn counted_loops(&self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>) -> usize {
        let mut uses = HashMap::<&str, usize>::new();
        for body in blocks.values() {
            regions::visit(body, &mut |s| s.uses(|e| e.walk(&mut |v| *uses.entry(&self.names[&v]).or_default() += 1)));
        }
        let mut changed = 0;
        for body in blocks.values_mut() {
            regions::rewrite(body, &mut |arm| {
                for i in 1..arm.len() {
                    let (before, after) = arm.split_at_mut(i);
                    let Loop(inner) = &mut after[0] else { continue };
                    let [work @ .., If(Expr::Op(PureOp::ICmp(Predicate::Ne), args, 1), step, no), Break] = inner.as_slice() else {
                        continue;
                    };
                    let [Copy(update), Continue] = step.as_slice() else { continue };
                    let [(dst, inc)] = update.as_slice() else { continue };
                    let Expr::Op(PureOp::Add, pair, w) = inc else { continue };
                    let [Expr::Value(index), Expr::Number(1, _)] = pair.as_slice() else { continue };
                    let [test, Expr::Number(limit, _)] = args.as_slice() else { continue };
                    let name = &self.names[dst];
                    if *limit == 0
                        || *limit > usize::MAX as u128
                        || *w != self.f.bits(*index)
                        || test != inc
                        || name != &self.names[index]
                        || uses.get(name.as_str()) != Some(&2)
                        || !no.is_empty()
                        || has_continue(work)
                        || has_break(work)
                        || !transfers(work).is_empty()
                    {
                        continue;
                    }
                    let writes_index = |s: &Stmt| match s {
                        Copy(pairs) => pairs.iter().any(|(v, _)| &self.names[v] == name),
                        Read(v, ..) | Call { dst: Some(v), .. } => &self.names[v] == name,
                        _ => false,
                    };
                    let mut modified = false;
                    regions::visit(work, &mut |s| modified |= writes_index(s));
                    if modified {
                        continue;
                    }
                    let zero =
                        |s: &Stmt| matches!(s,Copy(pairs) if matches!(pairs.as_slice(),[(v,Expr::Number(0,_))] if &self.names[v]==name));
                    let init = before.last_mut().unwrap();
                    if zero(init) {
                        *init = Copy(vec![]);
                    } else if let Loop(prev) = init {
                        // 前一个扫描循环唯一的正常出口执行初始化。
                        let Some(j) =
                            prev.iter().position(|s| matches!(s,If(_,a,b) if b.is_empty() && matches!(a.as_slice(),[z,Break] if zero(z))))
                        else {
                            continue;
                        };
                        if has_break(&prev[..j]) || has_break(&prev[j + 1..]) {
                            continue;
                        }
                        let If(_, a, _) = &mut prev[j] else { unreachable!() };
                        a.remove(0);
                    } else {
                        continue;
                    }
                    let n = *limit as usize;
                    inner.truncate(work.len());
                    after[0] = Repeat(n, std::mem::take(inner));
                    changed += 1;
                }
                arm.retain(|stmt| !matches!(stmt,Copy(p) if p.is_empty()));
            });
        }
        changed
    }
    // 扫描循环有两个出口：命中分隔字节和遇到终止字节。两者比较同一个
    // 已合并的变量，且值互斥时，出循环后可以用现存字节判别，无需再读内存。
    fn lift_search_exits(&self, body: &mut Vec<Stmt>) {
        use Expr::*;
        let equal_byte = |cond: &Expr| -> Option<(ValueId, u128)> {
            let Op(PureOp::ICmp(Predicate::Eq), args, _) = cond else { return None };
            let Number(k, _) = args[1] else { return None };
            let mut input = &args[0];
            while let Op(PureOp::ZExt(_), parts, _) = input {
                input = &parts[0]
            }
            let Value(v) = input else { return None };
            (self.f.bits(*v) == 8 && k <= 255).then_some((*v, k))
        };
        let mut i = 0;
        while i < body.len() {
            let at = i;
            i += 1;
            let Loop(inner) = &mut body[at] else { continue };
            let [If(hit, on_hit, no), Read(read, _, 8), If(end, on_end, more), Copy(step)] = inner.as_slice() else { continue };
            let (Some((a, k)), Some((b, z))) = (equal_byte(hit), equal_byte(end)) else { continue };
            if !no.is_empty()
                || !more.is_empty()
                || read != &b
                || k == z
                || self.names[&a] != self.names[&b]
                || step.iter().any(|(v, _)| self.names[v] == self.names[&a])
                || on_end.last() != Some(&Break)
            {
                continue;
            }
            let [If(filter, yes, otherwise), rest @ ..] = on_hit.as_slice() else { continue };
            if !otherwise.is_empty() || !pure(filter) {
                continue;
            }
            let (test, success) = if yes == on_end {
                (filter.clone().invert(), rest)
            } else if rest == on_end {
                (filter.clone(), yes.as_slice())
            } else {
                continue;
            };
            if !matches!(success.last(), Some(Goto(_)))
                || !success[..success.len() - 1].iter().all(|s| matches!(s, Copy(_)))
                || !on_end[..on_end.len() - 1].iter().all(|s| matches!(s, Copy(_)))
            {
                continue;
            }
            let mut post = vec![If(Op(PureOp::And, vec![hit.clone(), test], 1), success.to_vec(), vec![])];
            post.extend_from_slice(&on_end[..on_end.len() - 1]);
            if let If(_, yes, _) = &mut inner[0] {
                *yes = vec![Break]
            }
            if let If(_, yes, _) = &mut inner[2] {
                *yes = vec![Break]
            }
            body.splice(i..i, post);
        }
    }
    // 优先按无条件后继排版，再按首次使用顺序排其余分支。只有直接顺延的边可以省略。
    pub(super) fn layout(&self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>) -> Vec<BlockId> {
        let mut order = Vec::new();
        let mut seen = BTreeSet::new();
        let mut todo = vec![self.f.entry];
        while let Some(b) = todo.pop() {
            if !seen.insert(b) {
                continue;
            }
            order.push(b);
            regions::visit(&blocks[&b], &mut |s| {
                if let Goto(t) = s {
                    todo.push(*t)
                }
            });
        }
        order.extend(blocks.keys().filter(|b| !seen.contains(b)).copied());
        for pair in order.windows(2) {
            let body = blocks.get_mut(&pair[0]).unwrap();
            if matches!(body.last(),Some(Goto(t)) if *t==pair[1]) {
                body.pop();
            }
        }
        order
    }
    pub(super) fn remove_copies(&self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>, log: &mut String) -> Result<()> {
        for body in blocks.values_mut() {
            regions::rewrite(body, &mut |arm| {
                split_latch(arm);
                arm.retain_mut(|stmt| match stmt {
                    Copy(vars) => {
                        vars.retain(|(dst, src)| !matches!(src,Expr::Value(v) if self.names[dst]==self.names[v]));
                        !vars.is_empty()
                    }
                    If(cond, a, b) if a.is_empty() && b.is_empty() => !pure(cond),
                    _ => true,
                });
            });
        }
        // 变量合并后空块仅转发控制流，直接将所有来源重定向。自环仍是真实的无限循环。
        while let Some((from, to)) = blocks.iter().find_map(|(&b, body)| match body.as_slice() {
            [Goto(t)] if b != self.f.entry && *t != b => Some((b, *t)),
            _ => None,
        }) {
            blocks.remove(&from);
            for body in blocks.values_mut() {
                regions::rewrite(body, &mut |arm| {
                    for s in arm {
                        if let Goto(dest) = s
                            && *dest == from
                        {
                            *dest = to
                        }
                    }
                })
            }
        }
        for body in blocks.values_mut() {
            regions::rewrite(body, &mut |arm| {
                for s in arm {
                    if let If(test, ..) = s {
                        normalize(test)
                    }
                }
            });
        }
        if blocks.len() > 1 {
            for body in blocks.values_mut() {
                regions::rewrite(body, &mut |arm| self.lift_search_exits(arm));
            }
            self.reduce_flow(blocks, log)?;
            let mut closed = false;
            for body in blocks.values_mut() {
                if let Some(Goto(to)) = body.last() {
                    let dest = *to;
                    closed |= close_scope(body, dest, transfers(body)[&dest]);
                }
            }
            if closed {
                self.reduce_flow(blocks, log)?;
            }
        }
        if blocks.len() == 1 {
            writeln!(log, "CountedLoops: {}", self.counted_loops(blocks))?;
            if let Some(body) = blocks.get_mut(&self.f.entry)
                && transfers(body).is_empty()
            {
                regions::rewrite(body, &mut |arm| {
                    for s in arm {
                        if let Loop(inner) = s {
                            self.combine_byte_exits(inner)
                        }
                    }
                });
                writeln!(log, "PropagateOnce: {}", self.propagate_once(body))?;
                // 控制区域收缩之后还会产生新的否定、公共前缀和串联判断。
                regions::rewrite(body, &mut |arm| self.simplify_guards(arm));
            }
        }
        Ok(())
    }
    pub(super) fn reduce_flow(&self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>, log: &mut String) -> Result<()> {
        let before = blocks.len();
        let mut loops = 0;
        loop {
            let mut changed = false;
            for (&head, body) in blocks.iter_mut() {
                if let Some(&n) = transfers(body).get(&head)
                    && prefix_loop(body, head, n)
                {
                    loops += 1;
                    changed = true;
                }
            }
            for body in blocks.values_mut() {
                regions::rewrite(body, &mut |arm| {
                    merge_choices(arm);
                    nest_tail(arm);
                    changed |= sink_join_write(arm);
                    loop_follow(arm);
                });
            }
            let mut incoming = BTreeMap::<BlockId, BTreeMap<BlockId, usize>>::new();
            for (&b, body) in blocks.iter() {
                for (dest, n) in transfers(body) {
                    incoming.entry(dest).or_default().insert(b, n);
                }
            }
            for (&dest, preds) in &incoming {
                if dest == self.f.entry || preds.len() != 1 || preds.contains_key(&dest) {
                    continue;
                }
                let (&src, &count) = preds.first_key_value().unwrap();
                let mut next = blocks.remove(&dest).ok_or("结构化时后继丢失")?;
                if attach(blocks.get_mut(&src).unwrap(), dest, count, &mut next) {
                    changed = true;
                    break;
                }
                blocks.insert(dest, next);
            }
            if changed {
                continue;
            }
            for (&head, body) in blocks.iter_mut() {
                let mut outs = transfers(body);
                let Some(n) = outs.remove(&head) else { continue };
                if !terminal(body) || tails(body, head) != n {
                    continue;
                }
                let follow = outs.into_iter().filter(|&(to, n)| tails(body, to) == n).max_by_key(|p| p.1).map(|p| p.0);
                replace_tail(body, head, Some(Continue));
                if let Some(to) = follow {
                    replace_tail(body, to, Some(Break));
                }
                let inner = std::mem::take(body);
                body.push(Loop(inner));
                body.extend(follow.map(Goto));
                loops += 1;
                changed = true;
                break;
            }
            if !changed {
                break;
            }
        }
        for body in blocks.values_mut() {
            clean(body);
        }
        writeln!(log, "MergeContinuations: {before} -> {} regions, {loops} loops", blocks.len())?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Expr::*;
    #[test]
    fn a_read_must_not_become_conditional() {
        let f = MirFunction::new("guard".into(), 32);
        let mut view = SourceView::new(&f, None);
        let v = ValueId(0);
        let cond = ValueId(1);
        view.names.insert(v, "data".into());
        view.names.insert(cond, "flag".into());
        let read = Read(v, Number(0x1000, 64), 32);
        let mut lazy = vec![read.clone(), Return(Op(PureOp::Select, vec![Value(cond), Value(v), Number(0, 32)], 32))];
        assert_eq!(view.propagate_once(&mut lazy), 0);
        let mut eager = vec![read, Return(Value(v))];
        assert_eq!(view.propagate_once(&mut eager), 1);
        assert_eq!(eager, vec![Return(Load(Box::new(Number(0x1000, 64)), 32))]);
    }
    #[test]
    fn shared_store_is_not_executed_after_early_exit() {
        let target = BlockId(1);
        let early = If(Value(ValueId(1)), vec![Goto(target)], vec![]);
        let write = Write(Stack(-8), Number(11, 32), 32);
        let branch = If(Value(ValueId(0)), vec![], vec![early.clone()]);
        let mut body = vec![branch, write.clone(), Goto(target)];
        assert!(sink_join_write(&mut body));
        let [If(_, yes, no)] = body.as_slice() else { panic!() };
        assert_eq!(yes, &[write.clone(), Goto(target)]);
        assert_eq!(no, &[early, write, Goto(target)]);
    }
    #[test]
    fn rotated_loop_requires_the_same_final_update_and_test() {
        let mut f = MirFunction::new("rotate".into(), 32);
        let b = f.block(vec![]);
        let n = f.phi(b, Type::Bits(32));
        let mut view = SourceView::new(&f, None);
        view.names.insert(n, "remaining".into());
        let dec = Op(PureOp::Sub, vec![Value(n), Number(8, 32)], 32);
        let enter = Op(PureOp::ICmp(Predicate::Ult), vec![Number(7, 32), Value(n)], 1);
        let update = Copy(vec![(n, dec.clone())]);
        let make = |limit, last, prefix| {
            let stop = Op(PureOp::ICmp(Predicate::Ule), vec![dec.clone(), Number(limit, 32)], 1);
            let body = vec![prefix, If(stop, vec![last, Break], vec![]), update.clone()];
            If(enter.clone(), vec![Loop(body)], vec![])
        };
        let store = Write(Stack(-4), Value(n), 32);
        for mut original in [
            make(6, update.clone(), store.clone()),
            make(7, Copy(vec![(n, Number(0, 32))]), store.clone()),
            make(7, update.clone(), If(Value(n), vec![Continue], vec![])),
        ] {
            let before = original.clone();
            assert!(!view.restore_while(&mut original));
            assert_eq!(original, before);
        }
        let mut valid = make(7, update.clone(), store.clone());
        assert!(view.restore_while(&mut valid));
        assert_eq!(valid, Loop(vec![If(enter.invert(), vec![Break], vec![]), store, update]));
    }
    #[test]
    fn local_helper_keeps_values_carried_between_calls() {
        let mut f = MirFunction::new("locals".into(), 32);
        let b = f.block(vec![]);
        let old = f.phi(b, Type::Bits(32));
        let next = f.phi(b, Type::Bits(32));
        let mut view = SourceView::new(&f, None);
        view.names.insert(old, "ch".into());
        view.names.insert(next, "ch".into());
        let read = Read(next, Stack(-4), 32);
        let use_old = Write(Stack(-8), Value(old), 32);
        let conditional = If(Number(1, 1), vec![read.clone()], vec![]);
        assert!(!view.local_bindings(&[conditional, use_old.clone()]).contains("ch"));
        assert!(!view.local_bindings(&[Loop(vec![use_old.clone(), read.clone(), Break])]).contains("ch"));
        assert!(view.local_bindings(&[Repeat(3, vec![read]), use_old]).contains("ch"));
    }
    #[test]
    fn counted_loop_keeps_an_observed_final_counter() {
        let mut f = MirFunction::new("count".into(), 32);
        let b = f.block(vec![]);
        let index = f.phi(b, Type::Bits(32));
        let mut view = SourceView::new(&f, None);
        view.names.insert(index, "n".into());
        let update = Op(PureOp::Add, vec![Value(index), Number(1, 32)], 32);
        let step = If(
            Op(PureOp::ICmp(Predicate::Ne), vec![update.clone(), Number(4, 32)], 1),
            vec![Copy(vec![(index, update)]), Continue],
            vec![],
        );
        let effect = Write(Number(128, 64), Number(1, 32), 32);
        let mut blocks =
            BTreeMap::from([(b, vec![Copy(vec![(index, Number(0, 32))]), Loop(vec![effect.clone(), step, Break]), Return(Value(index))])]);
        assert_eq!(view.counted_loops(&mut blocks), 0);
        blocks.get_mut(&b).unwrap().pop();
        assert_eq!(view.counted_loops(&mut blocks), 1);
        assert_eq!(blocks[&b], vec![Repeat(4, vec![effect])]);
    }

    #[test]
    fn matched_byte_must_survive_the_last_iteration() {
        let mut f = MirFunction::new("find".into(), 32);
        let b = f.block(vec![]);
        let first = f.phi(b, Type::Bits(8));
        let next = f.phi(b, Type::Bits(8));
        let mut view = SourceView::new(&f, None);
        let eq = |x, c| Op(PureOp::ICmp(Predicate::Eq), vec![Value(x), Number(c, 8)], 1);
        let mut body = vec![Loop(vec![
            If(eq(first, 42), vec![If(Number(1, 1), vec![Goto(BlockId(1))], vec![]), Break], vec![]),
            Read(next, Number(12, 64), 8),
            If(eq(next, 0), vec![Break], vec![]),
            Copy(vec![(ValueId(42), Number(2, 32))]),
        ])];
        view.names.insert(first, "a".into());
        view.names.insert(next, "b".into());
        view.names.insert(ValueId(42), "i".into());
        view.lift_search_exits(&mut body);
        assert_eq!(body.len(), 1);
        view.names.insert(next, "a".into());
        view.lift_search_exits(&mut body);
        assert!(matches!(body.as_slice(), [Loop(_), If(_, _, _)]));
        assert_eq!(transfers(&body)[&BlockId(1)], 1);
    }
    #[test]
    fn ranges_survive_condition_normalization() {
        let mut f = MirFunction::new("range".into(), 32);
        let ch = f.parameter("ch".into(), Type::Bits(8));
        let mut view = SourceView::new(&f, None);
        view.names.insert(ch, "ch".into());
        let extended = Op(PureOp::ZExt(32), vec![Value(ch)], 32);
        let delta = Op(PureOp::Sub, vec![extended, Number(48, 32)], 32);
        let cmp = Op(PureOp::ICmp(Predicate::Ule), vec![Number(10, 32), delta], 1);
        let mut test = Op(PureOp::Not, vec![cmp], 1);
        normalize(&mut test);
        assert_eq!(view.byte_test(&test).as_deref(), Some("(ch >= '0' && ch <= '9')"));
    }
    #[test]
    fn two_live_targets_of_a_parallel_copy_never_share_storage() {
        let mut f = MirFunction::new("swap".into(), 32);
        let b = f.block(vec![]);
        let x = f.phi(b, Type::Bits(32));
        let y = f.phi(b, Type::Bits(32));
        let mut view = SourceView::new(&f, None);
        view.names.insert(x, "x".into());
        view.names.insert(y, "y".into());
        let body = vec![Copy(vec![(x, Value(y)), (y, Value(x))]), Write(Number(128, 64), Value(x), 32), Return(Value(y))];
        view.coalesce(&BTreeMap::from([(b, body)]), &mut String::new()).unwrap();
        assert_ne!(view.names[&x], view.names[&y]);
    }
    #[test]
    fn join_keeps_arm_assignments_before_one_shared_effect() {
        let f = MirFunction::new("join".into(), 32);
        let view = SourceView::new(&f, None);
        let flag = Value(ValueId(0));
        let out = ValueId(1);
        let edge = |n| vec![Copy(vec![(out, Number(n, 32))]), Goto(BlockId(1))];
        let mut blocks = BTreeMap::from([
            (BlockId(0), vec![If(flag, edge(7), edge(11))]),
            (BlockId(1), vec![Write(Number(1024, 64), Value(out), 32), Return(Value(out))]),
        ]);
        view.reduce_flow(&mut blocks, &mut String::new()).unwrap();
        assert_eq!(blocks.len(), 1);
        let [If(_, yes, no), Write(_, Value(v), 32), Return(_)] = blocks[&BlockId(0)].as_slice() else { panic!("{blocks:?}") };
        assert_eq!(*v, out);
        assert_eq!(yes, &edge(7)[..1]);
        assert_eq!(no, &edge(11)[..1]);
    }
    #[test]
    fn inner_break_cannot_replace_outer_exit() {
        let target = BlockId(2);
        let mut body = vec![Loop(vec![If(Value(ValueId(0)), vec![Goto(target)], vec![Break])])];
        assert!(!loop_follow(&mut body));
        assert_eq!(transfers(&body)[&target], 1);
    }
    #[test]
    fn loop_exit_and_back_edge_keep_values_distinct() {
        let mut f = MirFunction::new("pair".into(), 32);
        let b = f.block(vec![]);
        let v = f.phi(b, Type::Bits(32));
        let w = f.phi(b, Type::Bits(32));
        let mut view = SourceView::new(&f, None);
        view.names.insert(v, "left".into());
        view.names.insert(w, "right".into());
        let blocks =
            BTreeMap::from([(b, vec![Loop(vec![Copy(vec![(v, Value(w))]), If(Value(v), vec![Break], vec![Continue])]), Return(Value(w))])]);
        view.coalesce(&blocks, &mut String::new()).unwrap();
        assert_ne!(view.names[&v], view.names[&w]);
    }
}
