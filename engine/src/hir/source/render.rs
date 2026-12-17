use super::regions::visit;
use super::*;
use Expr::*;
use Stmt::*;

// 对无副作用的归约表达式，若多个 Select 共用同一谓词，拆成一次判断再分臂折叠。
fn split_fold(e: &Expr) -> Option<(&Expr, Expr, Expr)> {
    use PureOp::Select;
    fn find(e: &Expr) -> Option<&Expr> {
        match e {
            Op(Select, a, _) => Some(&a[0]),
            Op(_, a, _) => a.iter().find_map(find),
            _ => None,
        }
    }
    fn arm(e: &Expr, cond: &Expr, yes: bool, n: &mut usize) -> Expr {
        let Op(op, a, w) = e else { return e.clone() };
        if *op == Select && a[0] == *cond {
            *n += 1;
            return arm(&a[if yes { 1 } else { 2 }], cond, yes, n);
        }
        let args: Vec<_> = a.iter().map(|x| arm(x, cond, yes, n)).collect();
        if let Some(constants) = args
            .iter()
            .map(|x| match x {
                Number(k, width) => Some(BitConst::new(*width, *k)),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
            && let Ok(c) = op.evaluate(&constants)
            && let Some(v) = c.as_u128()
        {
            return Number(v, c.width);
        }
        Op(op.clone(), args, *w)
    }
    let cond = find(e)?;
    let mut count = 0;
    let yes = arm(e, cond, true, &mut count);
    if count < 2 {
        return None;
    }
    Some((cond, yes, arm(e, cond, false, &mut 0)))
}

impl SourceView<'_> {
    fn recover_names(&mut self, blocks: &BTreeMap<BlockId, Vec<Stmt>>) {
        let mut used = BTreeSet::new();
        let mut results = 0;
        let mut reads = 0;
        let mut pointers = HashSet::new();
        for body in blocks.values() {
            visit(body, &mut |s| {
                s.uses(|v| {
                    v.walk(&mut |x| {
                        used.insert(x);
                    })
                });
                match s {
                    Call { id, dst: Some(v), .. } => {
                        let name = match self.import(*id) {
                            Some("getpid" | "getppid") => "pid",
                            Some("fork") => "fork_result",
                            _ => "result",
                        };
                        if name != "result" {
                            self.widths.insert(*v, 32);
                            self.signed.insert(*v);
                        }
                        if self.names.get(v).is_none_or(|s| s.starts_with("result")) {
                            let mut label = name.to_string();
                            if self.names.values().any(|s| s == name) {
                                label = format!("{name}_{}", results + 1);
                            }
                            self.names.insert(*v, label);
                            results += 1;
                        }
                    }
                    Read(v, addr, w) => {
                        reads += 1;
                        let name = if *w == 8 { "byte" } else { "load" };
                        self.names.insert(*v, format!("{name}_{reads}"));
                        if let Op(PureOp::Add, args, _) = addr
                            && matches!(args[1], Number(..))
                            && let Value(p) = args[0]
                        {
                            pointers.insert(p);
                        }
                    }
                    _ => {}
                }
            });
        }
        for v in used {
            let name = if let Some(param) = self.param(v) {
                if param == "x0" && pointers.contains(&v) { "obj".to_owned() } else { param.to_owned() }
            } else {
                format!("v{}", v.0)
            };
            self.names.entry(v).or_insert(name);
        }
    }
    pub(super) fn ty(&self, v: ValueId) -> String {
        if let Some(t) = self.types
            && self.param(v) == Some("x0")
        {
            return format!("{}*", t.structure);
        }
        let w = self.widths.get(&v).copied().unwrap_or_else(|| self.f.bits(v));
        if self.names[&v] == "obj" {
            return "uint8_t*".into();
        }
        format!("{}int{}_t", if self.signed.contains(&v) { "" } else { "u" }, w.max(8))
    }
    fn number(n: u128) -> String {
        if n < 256 { format!("{n}") } else { format!("{n:#x}") }
    }
    fn byte_access(&self, address: &Expr) -> String {
        if let Op(PureOp::Add, args, 64) = address
            && let Stack(d) = args[0]
            && self.frame.buffers.contains_key(&d)
            && let Some(base) = self.frame.addresses.get(&d)
        {
            return format!("{base}_bytes[{}]", self.fmt_expr(&args[1]));
        }
        if let Stack(d) = address
            && self.frame.buffers.contains_key(d)
            && let Some(base) = self.frame.addresses.get(d)
        {
            return format!("{base}_bytes[0]");
        }
        format!("mem[{}]", self.fmt_expr(address))
    }
    fn fmt_expr(&self, e: &Expr) -> String {
        if !self.locals.is_empty()
            && let Some(test) = self.byte_test(e)
        {
            return test;
        }
        match e {
            Field(name) => name.clone(),
            Fold(d, n) => format!("{}_fold_bytes({}, {})", self.f.name, self.fmt_expr(&Stack(*d)), self.fmt_expr(n)),
            Contains(base, s) => format!("contains({}, {s:?})", self.fmt_expr(base)),
            Load(addr, 8) if !self.locals.is_empty() => self.byte_access(addr),
            Load(addr, w) => format!("load{w}({})", self.fmt_expr(addr)),
            Value(v) => self.names[v].clone(),
            Number(n, _) => Self::number(*n),
            Stack(d) => {
                if let Some(name) = self.frame.addresses.get(d) {
                    name.clone()
                } else if self.frame.buffers.contains_key(d) {
                    self.buffer_name(*d)
                } else if self.frame.slots.contains_key(d) {
                    format!("&slot_{:x}", d.unsigned_abs())
                } else {
                    format!("(entry_sp {} {:#x})", if *d < 0 { "-" } else { "+" }, d.unsigned_abs())
                }
            }
            Op(op, args, w) => {
                use PureOp::*;
                let a = self.fmt_expr(&args[0]);
                let b = || self.fmt_expr(&args[1]);
                match op {
                    ICmp(p) => {
                        if !self.locals.is_empty()
                            && matches!(p, Predicate::Eq | Predicate::Ne)
                            && let Op(ZExt(_), src, _) = &args[0]
                            && let Number(n, _) = args[1]
                            && matches!(&src[0], Load(_, 8) | Value(_))
                            && !matches!(&src[0],Value(v) if self.f.bits(*v)!=8)
                            && n <= 255
                        {
                            let literal = match n as u8 {
                                b'\n' => "'\\n'".to_string(),
                                b'\t' => "'\\t'".to_string(),
                                c if c.is_ascii_graphic() && c != 39 && c != 92 => format!("'{}'", c as char),
                                _ => n.to_string(),
                            };
                            return format!("{} {} {literal}", self.fmt_expr(&src[0]), if *p == Predicate::Eq { "==" } else { "!=" });
                        }
                        if matches!(p, Predicate::Eq | Predicate::Ne)
                            && matches!(args[1], Number(0, _))
                            && let Op(ZExt(_), src, _) = &args[0]
                        {
                            return format!("{} {} 0", self.fmt_expr(&src[0]), if *p == Predicate::Eq { "==" } else { "!=" });
                        }
                        let signed = matches!(p, Predicate::Slt | Predicate::Sle);
                        let sym = match p {
                            Predicate::Eq => "==",
                            Predicate::Ne => "!=",
                            Predicate::Slt | Predicate::Ult => "<",
                            _ => "<=",
                        };
                        let bits = match &args[0] {
                            Value(v) => self.f.bits(*v),
                            Op(_, _, n) | Number(_, n) | Load(_, n) => *n,
                            _ => 64,
                        };
                        let typed = |v: &Expr, s: String| {
                            if signed
                                && let Op(Extract { offset: 0, bits: n }, src, _) = v
                                && *n == bits
                                && matches!(bits, 8 | 16 | 32 | 64)
                            {
                                return format!("(int{bits}_t){}", self.fmt_expr(&src[0]));
                            }
                            if signed && !matches!(v,Value(x) if self.signed.contains(x)) { format!("(int{bits}_t){s}") } else { s }
                        };
                        if !self.locals.is_empty()
                            && let Number(n, _) = args[0]
                            && !matches!(args[1], Number(..))
                            && (!signed || (bits <= 128 && n >> (bits - 1) == 0))
                            && matches!(p, Predicate::Slt | Predicate::Sle | Predicate::Ult | Predicate::Ule)
                        {
                            let relation = if matches!(p, Predicate::Slt | Predicate::Ult) { ">" } else { ">=" };
                            let rhs = typed(&args[1], b());
                            return format!("{rhs} {relation} {a}");
                        }
                        let left = typed(&args[0], a);
                        if *p == Predicate::Slt && bits > 1 && matches!(args[1], Number(1, _)) {
                            return format!("{left} <= 0");
                        }
                        let right = match &args[1] {
                            Number(n, _) if signed && bits <= 128 && *n >> (bits - 1) == 0 => b(),
                            v => typed(v, b()),
                        };
                        let wrap = |v: &Expr, s: String| if matches!(v, Op(ICmp(_), _, _)) { format!("({s})") } else { s };
                        format!("{} {sym} {}", wrap(&args[0], left), wrap(&args[1], right))
                    }
                    ZExt(_) | Extract { offset: 0, .. } if matches!(args[0],Value(v) if self.widths.get(&v)==Some(w)) => a,
                    ZExt(64) if matches!(&args[0],Op(Extract{offset:0,bits:32},src,_) if matches!(src[0],Value(v) if self.widths.get(&v)==Some(&32))) => {
                        a
                    }
                    Extract { offset: 0, .. } | ZExt(_) => format!("(uint{w}_t){a}"),
                    Extract { offset, .. } => format!("bits({a}, {offset}, {w})"),
                    SExt(_) => format!("sext{w}({a})"),
                    Select if let Op(Not, inner, 1) = &args[0] => {
                        format!("({} ? {} : {})", self.fmt_expr(&inner[0]), self.fmt_expr(&args[2]), b())
                    }
                    Select => format!("({a} ? {} : {})", b(), self.fmt_expr(&args[2])),
                    Copy => a,
                    Neg => format!("(-{a})"),
                    Not if *w == 1 => format!("!({a})"),
                    And | Or if *w == 1 => format!("({a} {} {})", if *op == And { "&&" } else { "||" }, b()),
                    Add if matches!(args[1],Number(n,64) if n<=u64::MAX as u128 && (n as i64)<0) => {
                        let Number(n, _) = args[1] else { unreachable!() };
                        format!("({a} - {})", Self::number((n as i64).unsigned_abs() as u128))
                    }
                    Not => format!("(~{a})"),
                    Concat => format!("concat({a}, {})", b()),
                    Clz | PopCount => format!("{op:?}({a})"),
                    _ => {
                        let op = match op {
                            Add => "+",
                            Sub => "-",
                            Mul => "*",
                            And => "&",
                            Or => "|",
                            Xor => "^",
                            Shl => "<<",
                            LShr => ">>",
                            AShr => ">>s",
                            _ => unreachable!(),
                        };
                        format!("({a} {op} {})", b())
                    }
                }
            }
        }
    }

    // 仅摊平相同的短路运算。混合的 && / ||、已识别的字符测试仍保留各自的分组。
    fn condition(&self, test: &Expr, indent: &str) -> String {
        let Op(op @ (PureOp::And | PureOp::Or), _, 1) = test else { return self.fmt_expr(test) };
        if self.locals.is_empty() {
            return self.fmt_expr(test);
        }
        fn terms(view: &SourceView<'_>, e: &Expr, op: &PureOp, out: &mut Vec<String>) {
            if let Op(kind, args, 1) = e
                && kind == op
            {
                if let Some(s) = view.byte_test(e) {
                    out.push(s);
                    return;
                }
                for x in args {
                    terms(view, x, op, out);
                }
            } else {
                out.push(view.fmt_expr(e));
            }
        }
        let mut parts = Vec::new();
        terms(self, test, op, &mut parts);
        let symbol = if *op == PureOp::And { "&&" } else { "||" };
        let line = parts.join(&format!(" {symbol} "));
        if indent.len() + line.len() + 7 > 120 { parts.join(&format!(" {symbol}\n{indent}    ")) } else { line }
    }

    fn buffer_name(&self, d: i64) -> String {
        if self.frame.buffers.len() == 1 { "buffer".into() } else { format!("buf_{:x}", d.unsigned_abs()) }
    }
    fn emit(&self, body: &[Stmt], depth: usize, text: &mut String, inline: &BTreeSet<ValueId>) -> Result<()> {
        let pad = "    ".repeat(depth);
        let expr = |v| self.fmt_expr(v);
        let mut stmts = body.iter().peekable();
        while let Some(s) = stmts.next() {
            write!(text, "{pad}")?;
            let dst = match s {
                Call { dst, .. } => *dst,
                Read(v, ..) => Some(*v),
                Copy(p) if p.len() == 1 => Some(p[0].0),
                _ => None,
            };
            // 只有独占返回值的局部绑定才可合并，防止跳过隐式的截断或符号扩展。
            let return_call = matches!(s,Call{dst:Some(v),..} if inline.contains(v)
                && matches!(stmts.peek(),Some(Return(Value(out))) if v==out)
                && self.f.bits(*v)==self.f.return_bits && !self.widths.contains_key(v));
            if return_call {
                stmts.next();
                write!(text, "return ")?;
            } else if let Some(v) = dst
                && inline.contains(&v)
            {
                write!(text, "{} ", self.ty(v))?;
            }
            match s {
                InvokeLocal(name) => writeln!(text, "{name}();")?,
                LeaveLocal => writeln!(text, "return;")?,
                Repeat(n, inner) => {
                    writeln!(text, "for (size_t i = 0; i < {n}; ++i) {{")?;
                    self.emit(inner, depth + 1, text, inline)?;
                    writeln!(text, "{pad}}}")?;
                }
                Clear(base, len) => writeln!(text, "memset({base:#x}, 0, {len});")?,
                Init(addr, value) => writeln!(text, "init_string({addr:#x}, {value:?});")?,
                Call { id, dst, target, args } => {
                    if let Some(v) = dst
                        && !return_call
                    {
                        write!(text, "{} = ", self.names[v])?;
                    }
                    let callee = if let Some(name) = self.imports.get(id) {
                        name.to_string()
                    } else if let Number(pc, _) = target {
                        self.symbols.and_then(|names| names.get(&(*pc as u64))).cloned().unwrap_or_else(|| format!("sub_{pc:X}"))
                    } else if let Field(name) = target {
                        name.clone()
                    } else {
                        format!("(*{})", expr(target))
                    };
                    let mut params = args
                        .iter()
                        .map(|arg| {
                            if let Number(n, 64) = arg
                                && let Some(lit) = self.literals.get(&(*n as u64))
                            {
                                format!("{lit:?}")
                            } else {
                                expr(arg)
                            }
                        })
                        .collect::<Vec<_>>();
                    if self.import(*id) == Some("memset")
                        && let [Stack(d), _, Number(n, _)] = args.as_slice()
                        && self.frame.buffers.get(d).is_some_and(|len| *len as u128 == *n)
                    {
                        params[2] = format!("sizeof({})", params[0]);
                    }
                    if self.import(*id).is_none() && !matches!(target,Number(pc,_) if self.locals.contains_key(&(*pc as u64))) {
                        params.push("...".into())
                    }
                    writeln!(text, "{callee}({});", params.join(", "))?;
                }
                Read(v, addr, w) => {
                    let name = &self.names[v];
                    if *w == 8 && !self.locals.is_empty() {
                        writeln!(text, "{name} = {};", self.byte_access(addr))?;
                    } else if let Op(PureOp::Add, a, _) = addr
                        && *w == 8
                        && let Value(base) = a[0]
                        && self.names[&base] == "obj"
                    {
                        writeln!(text, "{name} = obj[{}];", expr(&a[1]))?;
                    } else {
                        writeln!(text, "{name} = load{w}({});", expr(addr))?;
                    }
                }
                Write(addr, val, 8) if !self.locals.is_empty() => writeln!(text, "{} = {};", self.byte_access(addr), expr(val))?,
                Write(addr, val, w) => writeln!(text, "store{w}({}, {});", expr(addr), expr(val))?,
                Copy(vars) => {
                    // 只有每项都独立更新自身时才可顺序显示。交换、交叉读取仍须并行赋值。
                    if !self.locals.is_empty()
                        && let Some(steps) = vars
                            .iter()
                            .map(|(dst, rhs)| {
                                let Op(op @ (PureOp::Add | PureOp::Sub), args, _) = rhs else { return None };
                                let [Value(v), Number(n, _)] = args.as_slice() else { return None };
                                let name = &self.names[dst];
                                if self.names[v] != *name || inline.contains(dst) {
                                    return None;
                                }
                                let sign = if *op == PureOp::Add { '+' } else { '-' };
                                Some(if *n == 1 { format!("{sign}{sign}{name};") } else { format!("{name} {sign}= {};", Self::number(*n)) })
                            })
                            .collect::<Option<Vec<_>>>()
                    {
                        writeln!(text, "{}", steps.join(" "))?;
                        continue;
                    }
                    let lhs = vars.iter().map(|p| self.names[&p.0].clone()).collect::<Vec<_>>().join(", ");
                    let rhs = vars.iter().map(|p| expr(&p.1)).collect::<Vec<_>>().join(", ");
                    if vars.len() == 1 { writeln!(text, "{lhs} = {rhs};")? } else { writeln!(text, "({lhs}) = ({rhs});")? }
                }
                If(cond, yes, no) => {
                    writeln!(text, "if ({}) {{", self.condition(cond, &pad))?;
                    self.emit(yes, depth + 1, text, inline)?;
                    if !no.is_empty() {
                        writeln!(text, "{pad}}} else {{")?;
                        self.emit(no, depth + 1, text, inline)?;
                    }
                    writeln!(text, "{pad}}}")?;
                }
                Loop(inner) => {
                    if !self.locals.is_empty()
                        && super::flow::single_iteration(inner)
                        && let [rest @ .., Break] = inner.as_slice()
                    {
                        writeln!(text, "do {{")?;
                        self.emit(rest, depth + 1, text, inline)?;
                        writeln!(text, "{pad}}} while (false);")?;
                        continue;
                    } else if let [If(cond, yes, no), rest @ ..] = inner.as_slice()
                        && yes == &[Break]
                        && no.is_empty()
                    {
                        writeln!(text, "while ({}) {{", self.condition(&cond.clone().invert(), &pad))?;
                        self.emit(rest, depth + 1, text, inline)?;
                    } else {
                        writeln!(text, "while (true) {{")?;
                        self.emit(inner, depth + 1, text, inline)?;
                    }
                    writeln!(text, "{pad}}}")?;
                }
                Switch(selector, arms) => {
                    writeln!(text, "switch ({}) {{", expr(selector))?;
                    for (key, arm) in arms {
                        if let Some(k) = key {
                            writeln!(text, "{pad}case {}:", k.hex())?
                        } else {
                            writeln!(text, "{pad}default:")?
                        }
                        self.emit(arm, depth + 1, text, inline)?;
                        if !matches!(arm.last(), Some(Goto(_) | Return(_) | Residual(_) | Break)) {
                            writeln!(text, "{pad}    break;")?;
                        }
                    }
                    writeln!(text, "{pad}}}")?;
                }
                Goto(t) => writeln!(text, "goto bb{};", t.0)?,
                Break => writeln!(text, "break;")?,
                Continue => writeln!(text, "continue;")?,
                Return(v) => writeln!(text, "return {};", expr(v))?,
                Residual(v) => writeln!(text, "residual_exit({});", expr(v))?,
            }
        }
        Ok(())
    }
    pub(super) fn render(&mut self, blocks: &mut BTreeMap<BlockId, Vec<Stmt>>, log: &mut String) -> Result<String> {
        self.recover_names(blocks);
        if let Some(t) = self.types
            && let Some(arg) = self.f.parameters.iter().find(|p| p.name == "x0")
        {
            self.names.insert(arg.value, t.arg.clone());
        }
        if !self.locals.is_empty() {
            let args = match self.f.name.rsplit_once('_').map(|p| p.0) {
                Some("copy_bytes" | "move_bytes") => &["dst", "src", "len"][..],
                Some("fill_bytes") => &["dst", "byte_value", "len"][..],
                Some("parse_hex") => &["text", "end_ptr"][..],
                Some("read_region") => &["source", "dst", "len"][..],
                _ => &[][..],
            };
            for p in &self.f.parameters {
                if let Some(&name) = p.name.strip_prefix('x').and_then(|n| n.parse::<usize>().ok()).and_then(|n| args.get(n))
                    && self.names.contains_key(&p.value)
                {
                    self.names.insert(p.value, name.to_owned());
                }
            }
            let mut local = 0;
            for name in self.names.values_mut() {
                if name.strip_prefix('v').is_some_and(|s| s.parse::<usize>().is_ok()) {
                    local += 1;
                    *name = format!("v{local}");
                }
            }
        }
        if !self.locals.is_empty() {
            self.coalesce(blocks, log)?;
            self.remove_copies(blocks, log)?;
        }
        let mut text = String::from("/* 阅读视图：按常规 ABI、导入原型及私有栈对象边界解释；... 表示未知参数。\n");
        if !self.guards.is_empty() {
            writeln!(text, " * {} 处间接分派假设表项保持 RELA 初值；完整校验见 function.diagnostic.c。", self.guards.len())?;
        }
        text.push_str(" */\n");
        if let Some(update) = &self.fold {
            writeln!(
                text,
                "// 同构循环提取；不是独立的机器函数。\nstatic uint32_t {}_fold_bytes(uint64_t base, uint64_t count) {{",
                self.f.name
            )?;
            writeln!(text, "    uint32_t acc = 0;\n    uint64_t i = 0;\n    do {{\n        uint8_t octet = load8(base + i);")?;
            if let Some((cond, yes, no)) = split_fold(update) {
                writeln!(text, "        if ({}) {{", self.fmt_expr(cond))?;
                writeln!(text, "            acc = {};", self.fmt_expr(&yes))?;
                writeln!(text, "        }} else {{")?;
                writeln!(text, "            acc = {};", self.fmt_expr(&no))?;
                writeln!(text, "        }}")?;
            } else {
                writeln!(text, "        acc = {};", self.fmt_expr(update))?;
            }
            writeln!(text, "    }} while (++i != count);\n    return acc;\n}}\n")?;
        }
        let args = self
            .f
            .parameters
            .iter()
            .filter(|p| self.names.contains_key(&p.value) && (self.locals.is_empty() || !p.name.starts_with('z')))
            .map(|p| format!("{} {}", self.ty(p.value), self.names[&p.value]))
            .collect::<Vec<_>>();
        writeln!(text, "uint{}_t {}({}) {{", self.f.return_bits, self.f.name, args.join(", "))?;
        if !self.locals.is_empty() {
            self.name_addresses(blocks, &mut text)?;
        }
        for p in &self.f.parameters {
            if !self.locals.is_empty() && p.name.starts_with('z') && self.names.contains_key(&p.value) {
                writeln!(text, "    {} {} = incoming_register(\"{}\");", self.ty(p.value), self.names[&p.value], p.name)?;
            }
        }
        for (&d, len) in &self.frame.buffers {
            if self.frame.addresses.contains_key(&d) {
                continue;
            }
            writeln!(text, "    uint8_t {}[{len}];", self.buffer_name(d))?
        }
        let order = if self.locals.is_empty() {
            std::iter::once(self.f.entry).chain(blocks.keys().copied().filter(|&b| b != self.f.entry)).collect::<Vec<_>>()
        } else {
            self.layout(blocks)
        };
        let mut used_slots = BTreeSet::new();
        let mut targets = HashSet::new();
        fn slots(v: &Expr, set: &mut BTreeSet<i64>) {
            match v {
                Stack(d) => {
                    set.insert(*d);
                }
                Op(_, a, _) => {
                    for x in a {
                        slots(x, set)
                    }
                }
                _ => {}
            }
        }
        for body in blocks.values() {
            visit(body, &mut |s| {
                if let Goto(t) = s {
                    targets.insert(*t);
                }
                s.uses(|v| slots(v, &mut used_slots));
            })
        }
        for d in used_slots {
            if let Some(w) = self.frame.slots.get(&d) {
                writeln!(text, "    uint{w}_t slot_{:x};", d.unsigned_abs())?;
            }
        }
        let mut inline = if !self.locals.is_empty() && blocks.len() == 1 && targets.is_empty() {
            self.declarations(&blocks[&self.f.entry])
        } else {
            BTreeSet::new()
        };
        let mut helpers = Vec::new();
        if !self.locals.is_empty() && blocks.len() == 1 && targets.is_empty() {
            self.outline_regions(blocks.get_mut(&self.f.entry).unwrap(), &mut helpers);
        }
        // 合并后的名字是作用域单位。只有读写全在同一片段、且每次调用都先定义再使用的
        // 变量可以局部化；跨片段变量必须在任何捕获之前声明。
        let mut scopes = BTreeMap::<&str, BTreeSet<usize>>::new();
        for (index, body) in helpers.iter().map(|p| &p.1).chain(blocks.values()).enumerate() {
            visit(body, &mut |s| {
                let mut touch = |v: ValueId| {
                    scopes.entry(&self.names[&v]).or_default().insert(index);
                };
                s.uses(|e| e.walk(&mut touch));
                match s {
                    Read(v, ..) | Call { dst: Some(v), .. } => touch(*v),
                    Copy(vars) => {
                        for (v, _) in vars {
                            touch(*v);
                        }
                    }
                    _ => {}
                }
            });
        }
        inline.retain(|v| scopes[self.names[v].as_str()].len() == 1);
        let local = helpers.iter().map(|(_, body)| self.local_bindings(body)).collect::<Vec<_>>();
        let mut groups = vec![Vec::new(); helpers.len()];
        writeln!(log, "OutlineRegions: {} local helpers", helpers.len())?;
        writeln!(log, "LocalDeclarations: {} at definition", inline.len())?;
        let mut declared: HashSet<_> = inline.iter().map(|v| &self.names[v]).collect();
        for (&v, name) in &self.names {
            if self.param(v).is_some() || !declared.insert(name) {
                continue;
            }
            let Some(owners) = scopes.get(name.as_str()) else { continue };
            let index = *owners.first().unwrap();
            if owners.len() == 1 && index < helpers.len() && local[index].contains(name) {
                groups[index].push(v);
            } else {
                writeln!(text, "    {} {name};", self.ty(v))?;
            }
        }
        writeln!(text)?;
        for ((name, body), bindings) in helpers.into_iter().zip(groups) {
            writeln!(text, "    // 阅读辅助片段：按引用共享当前栈与局部变量。")?;
            writeln!(text, "    auto {name} = [&]() {{")?;
            for v in bindings {
                writeln!(text, "        {} {};", self.ty(v), self.names[&v])?;
            }
            self.emit(&body, 2, &mut text, &inline)?;
            writeln!(text, "    }};\n")?;
        }
        for b in order {
            if targets.contains(&b) {
                writeln!(text, "bb{}:", b.0)?;
            }
            self.emit(&blocks[&b], 1, &mut text, &inline)?;
        }
        text.push_str("}\n");
        Ok(text)
    }
}
