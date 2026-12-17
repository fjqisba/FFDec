use super::regions::visit;
use super::*;
use Expr::*;
use Stmt::*;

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
    fn ty(&self, v: ValueId) -> String {
        let w = self.widths.get(&v).copied().unwrap_or_else(|| self.f.bits(v));
        if self.names[&v] == "obj" {
            return "uint8_t*".into();
        }
        format!("{}int{}_t", if self.signed.contains(&v) { "" } else { "u" }, w.max(8))
    }
    fn number(n: u128) -> String {
        if n < 256 { format!("{n}") } else { format!("{n:#x}") }
    }
    fn fmt_expr(&self, e: &Expr) -> String {
        match e {
            Value(v) => self.names[v].clone(),
            Number(n, _) => Self::number(*n),
            Stack(d) => {
                if self.frame.buffers.contains_key(d) {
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
                            Op(_, _, n) | Number(_, n) => *n,
                            _ => 64,
                        };
                        let typed = |v: &Expr, s: String| {
                            if signed && !matches!(v,Value(x) if self.signed.contains(x)) { format!("(int{bits}_t){s}") } else { s }
                        };
                        let left = typed(&args[0], a);
                        if *p == Predicate::Slt && bits > 1 && matches!(args[1], Number(1, _)) {
                            return format!("{left} <= 0");
                        }
                        let right = match &args[1] {
                            Number(n, _) if signed && bits <= 128 && *n >> (bits - 1) == 0 => b(),
                            v => typed(v, b()),
                        };
                        format!("{left} {sym} {right}")
                    }
                    ZExt(_) | Extract { offset: 0, .. } if matches!(args[0],Value(v) if self.widths.get(&v)==Some(w)) => a,
                    ZExt(64) if matches!(&args[0],Op(Extract{offset:0,bits:32},src,_) if matches!(src[0],Value(v) if self.widths.get(&v)==Some(&32))) => {
                        a
                    }
                    Extract { offset: 0, .. } | ZExt(_) => format!("(uint{w}_t){a}"),
                    Extract { offset, .. } => format!("bits({a}, {offset}, {w})"),
                    SExt(_) => format!("sext{w}({a})"),
                    Select => format!("({a} ? {} : {})", b(), self.fmt_expr(&args[2])),
                    Copy => a,
                    Neg => format!("(-{a})"),
                    Not if *w == 1 => format!("!({a})"),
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

    fn buffer_name(&self, d: i64) -> String {
        if self.frame.buffers.len() == 1 { "buffer".into() } else { format!("buf_{:x}", d.unsigned_abs()) }
    }
    fn emit(&self, body: &[Stmt], depth: usize, text: &mut String) -> Result<()> {
        let pad = "    ".repeat(depth);
        let expr = |v| self.fmt_expr(v);
        for s in body {
            write!(text, "{pad}")?;
            match s {
                Call { id, dst, target, args } => {
                    if let Some(v) = dst {
                        write!(text, "{} = ", self.names[v])?;
                    }
                    let callee = if let Some(name) = self.imports.get(id) {
                        name.to_string()
                    } else if let Number(pc, _) = target {
                        format!("sub_{pc:X}")
                    } else {
                        format!("(*{})", expr(target))
                    };
                    let mut params = args.iter().map(expr).collect::<Vec<_>>();
                    if self.import(*id) == Some("memset")
                        && let [Stack(d), _, Number(n, _)] = args.as_slice()
                        && self.frame.buffers.get(d).is_some_and(|len| *len as u128 == *n)
                    {
                        params[2] = format!("sizeof({})", params[0]);
                    }
                    if self.import(*id).is_none() {
                        params.push("...".into())
                    }
                    writeln!(text, "{callee}({});", params.join(", "))?;
                }
                Read(v, addr, w) => {
                    let name = &self.names[v];
                    if let Op(PureOp::Add, a, _) = addr
                        && *w == 8
                        && let Value(base) = a[0]
                        && self.names[&base] == "obj"
                    {
                        writeln!(text, "{name} = obj[{}];", expr(&a[1]))?;
                    } else {
                        writeln!(text, "{name} = load{w}({});", expr(addr))?;
                    }
                }
                Write(addr, val, w) => writeln!(text, "store{w}({}, {});", expr(addr), expr(val))?,
                Copy(vars) => {
                    let lhs = vars.iter().map(|p| self.names[&p.0].clone()).collect::<Vec<_>>().join(", ");
                    let rhs = vars.iter().map(|p| expr(&p.1)).collect::<Vec<_>>().join(", ");
                    if vars.len() == 1 { writeln!(text, "{lhs} = {rhs};")? } else { writeln!(text, "({lhs}) = ({rhs});")? }
                }
                If(cond, yes, no) => {
                    writeln!(text, "if ({}) {{", expr(cond))?;
                    self.emit(yes, depth + 1, text)?;
                    if !no.is_empty() {
                        writeln!(text, "{pad}}} else {{")?;
                        self.emit(no, depth + 1, text)?;
                    }
                    writeln!(text, "{pad}}}")?;
                }
                Loop(inner) => {
                    writeln!(text, "while (true) {{")?;
                    self.emit(inner, depth + 1, text)?;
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
                        self.emit(arm, depth + 1, text)?;
                        if !matches!(arm.last(), Some(Goto(_) | Return(_) | Residual(_) | Break)) {
                            writeln!(text, "{pad}    break;")?;
                        }
                    }
                    writeln!(text, "{pad}}}")?;
                }
                Goto(t) => writeln!(text, "goto bb{};", t.0)?,
                Break => writeln!(text, "break;")?,
                Return(v) => writeln!(text, "return {};", expr(v))?,
                Residual(v) => writeln!(text, "residual_exit({});", expr(v))?,
            }
        }
        Ok(())
    }
    pub(super) fn render(&mut self, blocks: &BTreeMap<BlockId, Vec<Stmt>>) -> Result<String> {
        self.recover_names(blocks);
        let mut text = String::from("/* 阅读视图：按常规 ABI、导入原型及私有栈对象边界解释；... 表示未知参数。\n");
        if !self.guards.is_empty() {
            writeln!(text, " * {} 处间接分派假设表项保持 RELA 初值；完整校验见 function.diagnostic.c。", self.guards.len())?;
        }
        text.push_str(" */\n");
        let args = self
            .f
            .parameters
            .iter()
            .filter(|p| self.names.contains_key(&p.value))
            .map(|p| format!("{} {}", self.ty(p.value), self.names[&p.value]))
            .collect::<Vec<_>>();
        writeln!(text, "uint{}_t {}({}) {{", self.f.return_bits, self.f.name, args.join(", "))?;
        for (&d, len) in &self.frame.buffers {
            writeln!(text, "    uint8_t {}[{len}];", self.buffer_name(d))?
        }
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
        for (&v, name) in &self.names {
            if self.param(v).is_none() {
                writeln!(text, "    {} {name};", self.ty(v))?;
            }
        }
        writeln!(text)?;
        for b in std::iter::once(self.f.entry).chain(blocks.keys().copied().filter(|&b| b != self.f.entry)) {
            if targets.contains(&b) {
                writeln!(text, "bb{}:", b.0)?;
            }
            self.emit(&blocks[&b], 1, &mut text)?;
        }
        text.push_str("}\n");
        Ok(text)
    }
}
