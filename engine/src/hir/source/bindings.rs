//! 在最终语句上检查活跃性。此时 Phi 已被放到各自的入边，循环和提前退出已可见。
use super::*;
use Stmt::*;
type Live = BTreeSet<ValueId>;

fn backwards(
    body: &[Stmt],
    mut live: Live,
    entries: &BTreeMap<BlockId, Live>,
    brk: &Live,
    again: &Live,
    conflict: &mut BTreeMap<ValueId, Live>,
) -> Live {
    for stmt in body.iter().rev() {
        let mut defs = Live::new();
        match stmt {
            Goto(to) => live = entries[to].clone(),
            Return(_) | Residual(_) => live.clear(),
            Break => live = brk.clone(),
            Continue => live = again.clone(),
            Loop(inner) | Repeat(_, inner) => {
                let mut header = Live::new();
                loop {
                    let mut before = backwards(inner, header.clone(), entries, &live, &header, conflict);
                    if matches!(stmt, Repeat(..)) {
                        before.extend(&live)
                    }
                    if before == header {
                        break;
                    }
                    header = before;
                }
                live = header;
            }
            If(_, yes, no) => {
                let other = backwards(no, live.clone(), entries, brk, again, conflict);
                live = backwards(yes, live, entries, brk, again, conflict);
                live.extend(other);
            }
            Switch(_, arms) => {
                let mut union = Live::new();
                for (_, arm) in arms {
                    union.extend(backwards(arm, live.clone(), entries, &live, again, conflict));
                }
                live = union;
            }
            Call { dst: Some(v), .. } | Read(v, ..) => {
                defs.insert(*v);
            }
            Copy(vars) => defs.extend(vars.iter().map(|p| p.0)),
            _ => {}
        }
        // 并行复制先读再写。两个目标不能同名，源与目标在拷贝后不再重叠才可共用名字。
        for &dst in &defs {
            for &other in live.union(&defs) {
                if other != dst {
                    conflict.entry(dst).or_default().insert(other);
                    conflict.entry(other).or_default().insert(dst);
                }
            }
        }
        for dst in defs {
            live.remove(&dst);
        }
        stmt.uses(|e| {
            e.walk(&mut |v| {
                live.insert(v);
            })
        });
    }
    live
}

impl SourceView<'_> {
    pub(super) fn local_bindings(&self, body: &[Stmt]) -> BTreeSet<String> {
        // 反向遍历时按最终绑定求活跃集。前面已经删除了同名的 Phi 复制，
        // 因此这里不能再把同一变量的不同 SSA 版本视为相互独立。
        fn scan(
            view: &SourceView<'_>,
            body: &[Stmt],
            mut live: BTreeSet<String>,
            exit: &BTreeSet<String>,
            again: &BTreeSet<String>,
        ) -> BTreeSet<String> {
            for s in body.iter().rev() {
                match s {
                    If(_, a, b) => {
                        let right = scan(view, b, live.clone(), exit, again);
                        live = scan(view, a, live, exit, again);
                        live.extend(right);
                    }
                    Repeat(0, _) => continue,
                    Loop(inner) | Repeat(_, inner) => {
                        // 已知至少一次的定次循环，出口活跃值只需传给循环尾部。
                        // 例如每轮都先读入一个字节，循环后使用的是末次读入值。
                        let mut header = BTreeSet::new();
                        loop {
                            let mut tail = header.clone();
                            if matches!(s, Repeat(..)) {
                                tail.extend(live.iter().cloned())
                            }
                            let next = scan(view, inner, tail.clone(), &live, &tail);
                            if next == header {
                                break;
                            }
                            header = next;
                        }
                        live = header;
                    }
                    Break => live = exit.clone(),
                    Continue => live = again.clone(),
                    LeaveLocal => live.clear(),
                    Read(v, ..) | Call { dst: Some(v), .. } => {
                        live.remove(&view.names[v]);
                    }
                    Copy(vars) => {
                        for (v, _) in vars {
                            live.remove(&view.names[v]);
                        }
                    }
                    _ => {}
                }
                s.uses(|e| {
                    e.walk(&mut |v| {
                        live.insert(view.names[&v].clone());
                    })
                });
            }
            live
        }
        let mut has_switch = false;
        regions::visit(body, &mut |s| has_switch |= matches!(s, Switch(..)));
        if has_switch {
            return BTreeSet::new();
        }
        let incoming = scan(self, body, BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new());
        self.names.values().filter(|&name| !incoming.contains(name)).cloned().collect()
    }
    // 仅声明一次、且所有读都在定义之后的同一作用域内，才把声明移到赋值点。
    // 以合并后的名字而非 SSA 编号计数，避免把循环携带的旧值当作新局部变量。
    pub(super) fn declarations(&self, body: &[Stmt]) -> BTreeSet<ValueId> {
        let mut writes = HashMap::<&str, usize>::new();
        let mut uses = HashMap::<&str, usize>::new();
        regions::visit(body, &mut |s| {
            s.uses(|e| e.walk(&mut |v| *uses.entry(&self.names[&v]).or_default() += 1));
            let mut def = |v: &ValueId| *writes.entry(&self.names[v]).or_default() += 1;
            match s {
                Read(v, ..) | Call { dst: Some(v), .. } => def(v),
                Copy(pairs) => {
                    for (v, _) in pairs {
                        def(v)
                    }
                }
                _ => {}
            }
        });
        fn scope(
            view: &SourceView<'_>,
            body: &[Stmt],
            writes: &HashMap<&str, usize>,
            uses: &HashMap<&str, usize>,
            out: &mut BTreeSet<ValueId>,
        ) {
            let mut later = HashMap::<&str, usize>::new();
            for s in body.iter().rev() {
                let dst = match s {
                    Read(v, ..) | Call { dst: Some(v), .. } => Some(*v),
                    Copy(p) if p.len() == 1 => Some(p[0].0),
                    If(_, a, b) => {
                        scope(view, a, writes, uses, out);
                        scope(view, b, writes, uses, out);
                        None
                    }
                    Loop(inner) | Repeat(_, inner) => {
                        scope(view, inner, writes, uses, out);
                        None
                    }
                    _ => None,
                };
                if let Some(v) = dst {
                    let name = view.names[&v].as_str();
                    if writes[name] == 1 && uses.get(name) == later.get(name) {
                        out.insert(v);
                    }
                }
                regions::visit(std::slice::from_ref(s), &mut |stmt| {
                    stmt.uses(|e| e.walk(&mut |v| *later.entry(&view.names[&v]).or_default() += 1))
                });
            }
        }
        let mut out = BTreeSet::new();
        scope(self, body, &writes, &uses, &mut out);
        out
    }

    // 地址别名仍引用原始栈；不能擅自分配新数组，否则跨槽读取和取地址传参会改变。
    pub(super) fn name_addresses(&mut self, blocks: &BTreeMap<BlockId, Vec<Stmt>>, out: &mut String) -> Result<()> {
        let mut names = BTreeMap::new();
        let mut sizes = BTreeMap::<i64, u128>::new();
        let mut hints = Vec::new();
        let mut accesses = BTreeMap::<i64, Vec<u32>>::new();
        let mut indexed = BTreeSet::new();
        let mut functions = BTreeMap::new();
        let mut resolved = BTreeMap::new();
        let mut substrings = BTreeMap::<i64, usize>::new();
        fn literals(e: &Expr, groups: &mut BTreeMap<i64, usize>) {
            match e {
                Expr::Contains(buf, s) if let Expr::Stack(d) = **buf => {
                    let longest = groups.entry(d).or_default();
                    *longest = (*longest).max(s.len());
                }
                Expr::Op(_, a, _) => {
                    for x in a {
                        literals(x, groups)
                    }
                }
                _ => {}
            }
        }
        for body in blocks.values() {
            regions::visit(body, &mut |s| match s {
                If(cond, ..) => literals(cond, &mut substrings),
                Call { dst: Some(v), target: Expr::Field(field), args, .. }
                    if field.ends_with("->GetProcAddress")
                        && args.len() >= 2
                        && let Expr::Number(addr, 64) = args[1]
                        && let Some(symbol) = self.literals.get(&(addr as u64))
                        && symbol.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') =>
                {
                    functions.insert(self.names[v].clone(), format!("fn_{symbol}"));
                }
                Write(Expr::Number(a, 64), Expr::Value(v), 64) => {
                    if let Some(name) = functions.get(&self.names[v]) {
                        resolved.insert(*a, name.clone());
                    }
                }
                Call { dst, args, target: Expr::Number(addr, _), .. } => {
                    let Some(name) = self.symbols.and_then(|m| m.get(&(*addr as u64))) else { return };
                    match (name.rsplit_once('_').map(|p| p.0), args.as_slice()) {
                        // 已确认是 AArch64 系统调用转发器。仅根据传参模式命名，不替换调用或错误判断。
                        (Some("svc"), [Expr::Number(56, _), _, Expr::Number(path, _), ..])
                            if self.literals.contains_key(&(*path as u64)) =>
                        {
                            if let Some(v) = dst {
                                hints.push((*v, "open_result"));
                            }
                        }
                        (Some("svc"), [Expr::Number(63, _), Expr::Value(fd), Expr::Op(PureOp::Add, a, _), ..])
                            if let [Expr::Stack(d), Expr::Value(offset)] = a.as_slice() =>
                        {
                            names.insert(*d, "input");
                            hints.extend([(*fd, "fd"), (*offset, "used")]);
                            if let Some(v) = dst {
                                hints.push((*v, "read_count"));
                            }
                        }
                        (Some("svc"), [Expr::Number(_, _), _, _, Expr::Number(0, _), ..]) if let Some(v) = dst => {
                            hints.push((*v, "status"));
                        }
                        (Some("fill_bytes"), [Expr::Stack(d), _, Expr::Number(n, _)]) if *n > 0 => {
                            names.entry(*d).or_insert("buffer");
                            sizes.entry(*d).and_modify(|x| *x = (*x).max(*n)).or_insert(*n);
                        }
                        (Some("parse_hex"), [input, Expr::Stack(d)]) => {
                            names.insert(*d, "end_ptr");
                            if let Expr::Value(v) = input
                                && self.param(*v).is_none()
                            {
                                hints.push((*v, "text"));
                            }
                            if let Some(result) = dst {
                                hints.push((*result, "parsed"));
                            }
                        }
                        (Some("read_region"), [_, Expr::Stack(d), _]) => {
                            names.insert(*d, "read_buffer");
                            if let Some(result) = dst {
                                hints.push((*result, "bytes_read"));
                            }
                        }
                        _ => {}
                    }
                }
                Read(_, Expr::Stack(d), w) | Write(Expr::Stack(d), _, w) => accesses.entry(*d).or_default().push(*w),
                Read(_, Expr::Op(PureOp::Add, args, 64), 8) | Write(Expr::Op(PureOp::Add, args, 64), _, 8)
                    if let Expr::Stack(base) = args[0] =>
                {
                    indexed.insert(base);
                    let mut index = &args[1];
                    while let Expr::Op(PureOp::ZExt(_) | PureOp::Extract { offset: 0, .. }, parts, _) = index {
                        index = &parts[0];
                    }
                    if let Expr::Value(v) = index
                        && self.param(*v).is_none()
                    {
                        hints.push((*v, "index"));
                    }
                }
                Write(Expr::Value(_), Expr::Value(v), 64) if self.f.name.starts_with("parse_hex_") => hints.push((*v, "end")),
                Return(Expr::Value(v)) if self.f.name.starts_with("parse_hex_") => hints.push((*v, "value")),
                Copy(vars) => {
                    for (dst, e) in vars {
                        if let Expr::Op(PureOp::Shl, args, _) = e
                            && matches!(args[0], Expr::Op(PureOp::SExt(_), _, _))
                        {
                            hints.push((*dst, "scaled_size"));
                        }
                        if let Expr::Op(PureOp::Add, args, _) = e
                            && let [Expr::Value(src), Expr::Number(1, _)] = args.as_slice()
                            && self.names[src] == self.names[dst]
                        {
                            hints.push((*dst, if self.f.bits(*src) == 32 { "counter" } else { "position" }));
                        }
                        if let Expr::Fold(d, len) = e {
                            hints.push((*dst, "digest"));
                            names.entry(*d).or_insert("fold_input");
                            if let Expr::Number(n, _) = **len {
                                sizes.insert(*d, n);
                            }
                            if let Expr::Op(PureOp::ZExt(_), a, _) = len.as_ref()
                                && let Expr::Value(v) = a[0]
                            {
                                hints.push((v, "byte_count"));
                            }
                        }
                        if let Expr::Value(src) = e
                            && let Some(name) = self.param(*src)
                        {
                            if let Some((kind, _)) = self.f.name.rsplit_once('_') {
                                let base = match (kind, name) {
                                    ("parse_hex", "x0") => "cursor",
                                    ("copy_bytes" | "move_bytes", "x0") => "write_ptr",
                                    ("copy_bytes" | "move_bytes", "x1") => "read_ptr",
                                    ("copy_bytes" | "move_bytes", "x2") => "remaining",
                                    _ => continue,
                                };
                                hints.push((*dst, base));
                            }
                        }
                    }
                }
                _ => {}
            });
        }
        for (d, n) in substrings {
            if names.get(&d) == Some(&"buffer") {
                names.insert(d, if n == 1 { "token" } else { "string_buf" });
            }
        }
        for body in blocks.values() {
            regions::visit(body, &mut |s| {
                if let Read(v, Expr::Number(addr, _), 64) = s
                    && let Some(label) = resolved.get(addr)
                {
                    functions.insert(self.names[v].clone(), format!("cached_{label}"));
                }
                if let Read(v, Expr::Stack(d), 64) = s
                    && names.get(d) == Some(&"end_ptr")
                {
                    hints.push((*v, "cursor"));
                }
            });
        }
        let mut renamed = HashMap::new();
        let mut used: HashSet<_> = self.names.values().cloned().collect();
        for (old, base) in functions {
            let mut name = base.clone();
            let mut i = 1;
            while !used.insert(name.clone()) {
                i += 1;
                name = format!("{base}_{i}");
            }
            renamed.insert(old, name);
        }
        // 优先使用来自调用契约的提示，其次才是循环读写模式。
        hints.sort_by_key(|(_, name)| matches!(*name, "position" | "counter" | "index"));
        for (v, base) in hints {
            if self.param(v).is_some() {
                continue;
            }
            let Some(old) = self.names.get(&v) else { continue };
            if renamed.contains_key(old) {
                continue;
            }
            let mut label = base.to_owned();
            let mut i = 1;
            while !used.insert(label.clone()) {
                i += 1;
                label = format!("{base}_{i}")
            }
            renamed.insert(old.clone(), label);
        }
        for name in self.names.values_mut() {
            if let Some(new) = renamed.get(name) {
                *name = new.clone();
            }
        }
        for (d, base) in names {
            let mut name = base.to_string();
            if used.contains(&name) {
                name = format!("{base}_{:x}", d.unsigned_abs());
            }
            while !used.insert(name.clone()) {
                name.push('_');
            }
            write!(out, "    const uint64_t {name} = entry_sp {} {:#x};", if d < 0 { "-" } else { "+" }, d.unsigned_abs())?;
            if let Some(n) = sizes.get(&d) {
                write!(out, "  /* {n} bytes */")?;
            }
            writeln!(out)?;
            // 固定地址用于 ABI 传参，字节视图用于下标访问。两者指向同一段 mem，不重新分配数组。
            if indexed.contains(&d)
                && let Some(&n) = sizes.get(&d)
                && n <= u64::MAX as u128
                && used.insert(format!("{name}_bytes"))
            {
                self.frame.buffers.insert(d, n as u64);
                writeln!(out, "    uint8_t* const {name}_bytes = &mem[{name}];")?;
            }
            self.frame.addresses.insert(d, name);
        }
        // 仅在整个访问范围都落在某个已知对象内时，才以该对象的内部偏移显示。
        for (d, widths) in accesses {
            if self.frame.addresses.contains_key(&d) {
                continue;
            }
            if let Some((&start, &size)) = sizes.range(..d).next_back()
                && let Some(base) = self.frame.addresses.get(&start)
                && widths.iter().all(|w| d.abs_diff(start) as u128 + w.div_ceil(8) as u128 <= size)
            {
                self.frame.addresses.insert(d, format!("({base} + {})", d.abs_diff(start)));
            } else if widths.len() > 1 {
                let name = format!("slot_{:x}_addr", d.unsigned_abs());
                if used.insert(name.clone()) {
                    writeln!(out, "    const uint64_t {name} = entry_sp {} {:#x};", if d < 0 { "-" } else { "+" }, d.unsigned_abs())?;
                    self.frame.addresses.insert(d, name);
                }
            }
        }
        Ok(())
    }
    pub(super) fn coalesce(&mut self, blocks: &BTreeMap<BlockId, Vec<Stmt>>, log: &mut String) -> Result<()> {
        let mut entries: BTreeMap<_, _> = blocks.keys().map(|&k| (k, Live::new())).collect();
        let mut conflict = BTreeMap::new();
        loop {
            let mut changed = false;
            for (&key, body) in blocks.iter().rev() {
                let set = backwards(body, Live::new(), &entries, &Live::new(), &Live::new(), &mut conflict);
                if entries[&key] != set {
                    entries.insert(key, set);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut pairs = vec![];
        for body in blocks.values() {
            regions::visit(body, &mut |s| {
                if let Copy(vars) = s {
                    for (dst, src) in vars {
                        if let Expr::Value(v) = src {
                            pairs.push((*dst, *v));
                        }
                    }
                }
            });
        }
        let mut merged = 0;
        for (dst, src) in pairs {
            if self.param(src).is_some()
                || self.param(dst).is_some()
                || self.ty(dst) != self.ty(src)
                || self.names[&dst] == self.names[&src]
            {
                continue;
            }
            let from = self.names[&dst].clone();
            let to = self.names[&src].clone();
            if self
                .names
                .iter()
                .filter(|(_, n)| **n == from)
                .any(|(v, _)| conflict.get(v).is_some_and(|set| set.iter().any(|x| self.names.get(x) == Some(&to))))
            {
                continue;
            }
            for name in self.names.values_mut() {
                if *name == from {
                    *name = to.clone();
                }
            }
            merged += 1;
        }
        writeln!(log, "CoalesceCopies: {merged} non-overlapping bindings")?;
        Ok(())
    }
}
