//! 面向展示的语句层；按边调度并行复制，保留定宽表达式。
mod variables;
pub(crate) mod source;
use crate::{
    mir::{BitConst, BlockId, EdgeId, InstKind, MirFunction, Predicate, PureOp, Terminator, Type, ValueDef, ValueId},
    pcode::Result,
};
use std::{collections::HashSet, fmt::Write};

pub enum Statement {
    Label(usize),
    Assign { name: String, ty: u32, expression: String },
    Copy { name: String, expression: String },
    Goto(usize),
    Return(String),
    If { condition: String, yes: Vec<Statement>, no: Vec<Statement> },
    Switch { index: String, cases: Vec<(BitConst, Vec<Statement>)>, default: Vec<Statement> },
    Unresolved(String),
    Effect { pc: u64, text: String, call: bool },
}
pub struct HirFunction {
    pub name: String,
    pub parameters: Vec<(String, u32)>,
    pub return_bits: u32,
    pub variables: Vec<(String, u32)>,
    pub body: Vec<Statement>,
    helpers: HashSet<(String, u32)>,
}
fn ctype(bits: u32) -> Result<String> {
    Ok(match bits {
        1..=8 => "uint8_t",
        9..=16 => "uint16_t",
        17..=32 => "uint32_t",
        33..=64 => "uint64_t",
        _ => return Err(format!("C 输出尚不支持 b{bits}，不截断该值").into()),
    }
    .into())
}
fn mask(bits: u32) -> u64 {
    u64::MAX >> (64 - bits)
}
fn literal(c: &BitConst) -> Result<String> {
    if c.width > 64 {
        return Err("C 输出不截断宽常量".into());
    }
    if c.width <= 32 {
        let v = c.as_u128().unwrap();
        return Ok(if v < 10 { format!("{v}u") } else { format!("{v:#x}u") });
    }
    let v = c.as_u128().unwrap();
    Ok(if v < 10 { format!("{v}ULL") } else { format!("{v:#x}ULL") })
}

impl MirFunction {
    pub fn lower_hir(&self) -> Result<HirFunction> {
        self.verify()?;
        let mut order = Vec::new();
        let mut todo = vec![self.entry];
        let mut seen = HashSet::new();
        while let Some(b) = todo.pop() {
            if !seen.insert(b) {
                continue;
            }
            order.push(b);
            for e in self.blocks[b.0].terminator.as_ref().unwrap().edges().into_iter().rev() {
                todo.push(self.edges[e.0].to);
            }
        }
        // 直接落到下一个块的 Jump 只需执行边复制。其他入边仍需要显式标签。
        let mut labels = HashSet::new();
        for (i, &b) in order.iter().enumerate() {
            let term = self.blocks[b.0].terminator.as_ref().unwrap();
            for e in term.edges() {
                let dst = self.edges[e.0].to;
                if !matches!(term, Terminator::Jump { .. }) || order.get(i + 1) != Some(&dst) {
                    labels.insert(dst);
                }
            }
        }
        let (inline, mut names) = self.variables(&order);
        let mut h = HirFunction {
            name: self.name.clone(),
            parameters: self
                .parameters
                .iter()
                .filter_map(|p| match self.values[p.value.0].ty {
                    Type::Bits(n) => Some((names[p.value.0].clone(), n)),
                    Type::State => None,
                })
                .collect(),
            return_bits: self.return_bits,
            variables: vec![],
            body: vec![],
            helpers: HashSet::new(),
        };
        let mut declared = HashSet::new();
        let mut used = HashSet::new();
        for b in &self.blocks {
            used.extend(b.terminator.as_ref().unwrap().values());
            for id in b.phis.iter().chain(&b.body) {
                match &self.insts[id.0].as_ref().unwrap().kind {
                    InstKind::Phi { incoming } => used.extend(incoming.iter().map(|a| a.1)),
                    InstKind::Pure { args, .. } | InstKind::Effect { args, .. } => used.extend(args),
                }
            }
        }
        for &b in &order {
            let block = &self.blocks[b.0];
            for id in block.phis.iter().chain(&block.body) {
                for &v in &self.insts[id.0].as_ref().unwrap().results {
                    if let Type::Bits(n) = self.values[v.0].ty
                        && used.contains(&v)
                        && !inline[v.0]
                        && declared.insert(names[v.0].clone())
                    {
                        h.variables.push((names[v.0].clone(), n));
                    }
                }
            }
        }
        for (pos, &b) in order.iter().enumerate() {
            if labels.contains(&b) {
                h.body.push(Statement::Label(b.0));
            }
            for id in &self.blocks[b.0].body {
                let i = self.insts[id.0].as_ref().unwrap();
                if let InstKind::Effect { op, args, .. } = &i.kind {
                    use crate::mir::EffectOp::*;
                    let a = args.iter().map(|v| self.c_value(*v, &names)).collect::<Result<Vec<_>>>()?;
                    let outputs = i
                        .results
                        .iter()
                        .enumerate()
                        .filter(|(_, v)| used.contains(v) && self.values[v.0].ty != Type::State)
                        .map(|(k, v)| match op {
                            Call { clobbers, .. } => format!("{}:{}", names[v.0], clobbers[k].0),
                            _ => names[v.0].clone(),
                        })
                        .collect::<Vec<_>>();
                    let lhs = if outputs.is_empty() { String::new() } else { format!("{} = ", outputs.join(", ")) };
                    let text = match op {
                        Load { bits } => {
                            ctype(*bits)?;
                            h.helpers.insert(("load".into(), *bits));
                            format!("{lhs}ff_load{bits}({})", a[0])
                        }
                        Store => {
                            let bits = self.bits(args[1]);
                            ctype(bits)?;
                            h.helpers.insert(("store".into(), bits));
                            format!("ff_store{bits}({}, {})", a[0], a[1])
                        }
                        Call { indirect, .. } => {
                            format!("{lhs}{}({}, [{}])", if *indirect { "call_indirect" } else { "call" }, a[0], a[1..].join(", "))
                        }
                    };
                    h.body.push(Statement::Effect { pc: i.origins.first().map_or(0, |o| o.0), text, call: matches!(op, Call { .. }) });
                    continue;
                }
                let InstKind::Pure { op, args } = &i.kind else { unreachable!() };
                let v = i.results[0];
                let ty = self.bits(v);
                let a = args
                    .iter()
                    .map(|&arg| {
                        ctype(self.bits(arg))?;
                        if inline[arg.0] { Ok(format!("({})", std::mem::take(&mut names[arg.0]))) } else { self.c_value(arg, &names) }
                    })
                    .collect::<Result<Vec<_>>>()?;
                let expression = self.c_expression(op, args, &a, ty, &mut h.helpers)?;
                if inline[v.0] {
                    names[v.0] = expression;
                } else {
                    let name = names[v.0].clone();
                    if name != expression {
                        h.body.push(Statement::Copy { name, expression });
                    }
                }
            }
            let edge = |e| self.edge_statements(e, true, &names);
            match self.blocks[b.0].terminator.as_ref().unwrap() {
                Terminator::Return { value, .. } => h.body.push(Statement::Return(self.c_value(*value, &names)?)),
                Terminator::Jump { edge: e, .. } => {
                    let jump = order.get(pos + 1) != Some(&self.edges[e.0].to);
                    h.body.extend(self.edge_statements(*e, jump, &names)?);
                }
                Terminator::Branch { condition, yes, no, .. } => {
                    h.body.push(Statement::If { condition: self.c_value(*condition, &names)?, yes: edge(*yes)?, no: edge(*no)? })
                }
                Terminator::Switch { index, cases, default, .. } => h.body.push(Statement::Switch {
                    index: self.c_value(*index, &names)?,
                    cases: cases.iter().map(|(c, e)| Ok((c.clone(), edge(*e)?))).collect::<Result<_>>()?,
                    default: edge(*default)?,
                }),
                Terminator::ResidualExit { selector, .. } => h.body.push(Statement::Unresolved(self.c_value(*selector, &names)?)),
            }
        }
        Ok(h)
    }

    fn c_value(&self, v: ValueId, names: &[String]) -> Result<String> {
        match &self.values[v.0].def {
            ValueDef::Constant(c) => literal(c),
            ValueDef::Parameter(_) if !matches!(self.bits(v), 8 | 16 | 32 | 64) => {
                Ok(format!("(({})({} & {:#x}ULL))", ctype(self.bits(v))?, names[v.0], mask(self.bits(v))))
            }
            _ => Ok(names[v.0].clone()),
        }
    }

    fn edge_statements(&self, e: EdgeId, goto: bool, names: &[String]) -> Result<Vec<Statement>> {
        let mut out = Vec::new();
        let mut copies = Vec::new();
        for id in &self.blocks[self.edges[e.0].to.0].phis {
            let i = self.insts[id.0].as_ref().unwrap();
            let v = i.results[0];
            let Type::Bits(n) = self.values[v.0].ty else { continue };
            let InstKind::Phi { incoming } = &i.kind else { unreachable!() };
            let source = incoming.iter().find(|(x, _)| *x == e).unwrap().1;
            let (dst, src) = (names[v.0].clone(), self.c_value(source, names)?);
            if dst != src {
                copies.push((dst, src, n));
            }
        }
        // 优先覆盖不再被读取的目的；仅在复制环内保存一个旧值。
        while !copies.is_empty() {
            if let Some(i) = copies.iter().position(|(dst, _, _)| !copies.iter().any(|(_, src, _)| src == dst)) {
                let (name, expression, _) = copies.remove(i);
                out.push(Statement::Copy { name, expression });
            } else {
                let (old, _, ty) = copies[0].clone();
                let mut temp = format!("swap{}_{}", e.0, out.len());
                while names.contains(&temp) {
                    temp.push('_');
                }
                out.push(Statement::Assign { name: temp.clone(), ty, expression: old.clone() });
                for (_, src, _) in &mut copies {
                    if *src == old {
                        *src = temp.clone();
                    }
                }
            }
        }
        if goto {
            out.push(Statement::Goto(self.edges[e.0].to.0));
        }
        Ok(out)
    }

    fn c_expression(
        &self,
        op: &PureOp,
        args: &[ValueId],
        a: &[String],
        ty: u32,
        helpers: &mut HashSet<(String, u32)>,
    ) -> Result<String> {
        use PureOp::*;
        let to = ctype(ty)?;
        let width = self.bits(args[0]);
        // 小于 32 位的操作数会被 C 提升到 signed int；先扩成无符号再计算。
        let unsigned = |i: usize| if width < 32 { format!("(uint32_t){}", a[i]) } else { a[i].clone() };
        let expr = match op {
            Copy => a[0].clone(),
            ZExt(_) => format!("({to}){}", a[0]),
            Add if self.constant_value(args[1]).is_some_and(|c| c.not().is_zero()) => format!("{} - 1", unsigned(0)),
            Add | Sub | Mul | And | Or | Xor => {
                let sign = match op {
                    Add => "+",
                    Sub => "-",
                    Mul => "*",
                    And => "&",
                    Or => "|",
                    _ => "^",
                };
                format!("{} {sign} {}", unsigned(0), unsigned(1))
            }
            Neg => format!("-{}", unsigned(0)),
            Not => format!("~{}", unsigned(0)),
            Extract { offset, .. } => {
                let shifted = if *offset == 0 { a[0].clone() } else { format!("({} >> {offset})", unsigned(0)) };
                format!("({to}){shifted}")
            }
            Concat => {
                let n = self.bits(args[1]);
                format!("({to})(((uint64_t){} << {n}) | {})", a[0], a[1])
            }
            SExt(_) => {
                let sign = 1u64 << (width - 1);
                format!("({to})(({} ^ UINT64_C({sign:#x})) - UINT64_C({sign:#x}))", a[0])
            }
            Select => format!("{} ? {} : {}", a[0], a[1], a[2]),
            ICmp(p) => {
                let symbol = match p {
                    Predicate::Eq => "==",
                    Predicate::Ne => "!=",
                    Predicate::Ult | Predicate::Slt => "<",
                    _ => "<=",
                };
                if matches!(p, Predicate::Slt | Predicate::Sle) {
                    let sign = 1u64 << (width - 1);
                    format!("({} ^ UINT64_C({sign:#x})) {symbol} ({} ^ UINT64_C({sign:#x}))", a[0], a[1])
                } else {
                    format!("{} {symbol} {}", a[0], a[1])
                }
            }
            Shl | LShr | AShr => {
                let name = match op {
                    Shl => "shl",
                    LShr => "lshr",
                    _ => "ashr",
                };
                if let Some(n) = self.constant_value(args[1]).and_then(|c| c.as_u128())
                    && n < width as u128
                    && *op != AShr
                {
                    format!("{} {} {n}", unsigned(0), if *op == Shl { "<<" } else { ">>" })
                } else {
                    helpers.insert((name.into(), width));
                    format!("({to})ff_{name}{width}({}, {})", a[0], a[1])
                }
            }
            PopCount | Clz => {
                let name = if *op == PopCount { "popcount" } else { "clz" };
                helpers.insert((name.into(), width));
                format!("({to})ff_{name}{width}({})", a[0])
            }
        };
        // 内联也必须在每个运算的原始截断点回绕，不能等到外层赋值时才截断。
        Ok(match ty {
            32 | 64 => expr,
            8 | 16 if matches!(op, Extract { .. } | ZExt(_) | SExt(_) | Concat) => expr,
            8 | 16 => format!("({to})({expr})"),
            1 if matches!(op, ICmp(_)) => expr,
            _ => format!("({to})(({expr}) & UINT64_C({:#x}))", mask(ty)),
        })
    }
}
impl HirFunction {
    pub fn to_c(&self) -> Result<String> {
        self.render(false)
    }
    pub fn pseudocode(&self) -> Result<String> {
        self.render(true)
    }
    fn render(&self, diagnostic: bool) -> Result<String> {
        let mut out = String::from("/* FFDec: integer-return contract. */\n#include <stdint.h>\n#include <stdlib.h>\n\n");
        let mut helpers: Vec<_> = self.helpers.iter().collect();
        helpers.sort();
        for (name, n) in helpers {
            let body = match name.as_str() {
                "load" => {
                    writeln!(out, "extern {} ff_load{n}(uint64_t address);", ctype(*n)?).unwrap();
                    continue;
                }
                "store" => {
                    writeln!(out, "extern void ff_store{n}(uint64_t address, {} value);", ctype(*n)?).unwrap();
                    continue;
                }
                "shl" => format!("return c >= {n} ? 0 : (x << c) & UINT64_C({:#x});", mask(*n)),
                "lshr" => format!("return c >= {n} ? 0 : x >> c;"),
                "ashr" => format!(
                    "uint64_t sign = x >> {}; if (c >= {n}) return sign ? UINT64_C({:#x}) : 0; if (!c) return x; return (x >> c) | (sign ? (UINT64_C({:#x}) << ({n} - c)) & UINT64_C({:#x}) : 0);",
                    n - 1,
                    mask(*n),
                    mask(*n),
                    mask(*n)
                ),
                "popcount" => "uint64_t r = 0; while (x) { r += x & 1; x >>= 1; } return r;".into(),
                "clz" => format!("uint64_t r = 0; for (unsigned i = {n}; i > 0 && !((x >> (i-1)) & 1); --i) ++r; return r;"),
                _ => unreachable!(),
            };
            writeln!(
                out,
                "static uint64_t ff_{name}{n}(uint64_t x{}) {{ {body} }}",
                if matches!(name.as_str(), "shl" | "lshr" | "ashr") { ", uint64_t c" } else { "" }
            )
            .unwrap();
        }
        let parameters = self.parameters.iter().map(|(n, b)| Ok(format!("{} {n}", ctype(*b)?))).collect::<Result<Vec<_>>>()?;
        writeln!(
            out,
            "{} {}({})\n{{",
            ctype(self.return_bits)?,
            self.name,
            if parameters.is_empty() { "void".into() } else { parameters.join(", ") }
        )
        .unwrap();
        for (name, bits) in &self.variables {
            writeln!(out, "  {} {name};", ctype(*bits)?).unwrap();
        }
        if !self.variables.is_empty() {
            out.push('\n');
        }
        fn emit(out: &mut String, body: &[Statement], depth: usize, diagnostic: bool) -> Result<()> {
            let pad = "  ".repeat(depth);
            for (pos, s) in body.iter().enumerate() {
                match s {
                    Statement::Effect { pc, text, call } if diagnostic || !call => {
                        writeln!(out, "{pad}{text};  /* {pc:#x} */").unwrap()
                    }
                    Statement::Effect { pc, .. } => return Err(format!("Incomplete: {pc:#x} 的机器调用尚不能输出为可直接编译的 C").into()),
                    Statement::Unresolved(e) if diagnostic => writeln!(out, "{pad}residual_exit({e});").unwrap(),
                    Statement::Label(n) => {
                        // C11 中标签不能直接修饰变量声明。
                        let empty = if matches!(body.get(pos + 1), Some(Statement::Assign { .. })) { " ;" } else { "" };
                        writeln!(out, "LABEL_{n}:{empty}").unwrap();
                    }
                    Statement::Assign { name, ty, expression } => {
                        writeln!(out, "{pad}{} {name} = {expression};", ctype(*ty)?).unwrap();
                    }
                    Statement::Copy { name, expression } => writeln!(out, "{pad}{name} = {expression};").unwrap(),
                    Statement::Goto(n) => writeln!(out, "{pad}goto LABEL_{n};").unwrap(),
                    Statement::Return(e) => writeln!(out, "{pad}return {e};").unwrap(),
                    Statement::Unresolved(e) => return Err(format!("伪代码包含未解析目标 {e}，不能输出为可执行 C").into()),
                    Statement::If { condition, yes, no } => {
                        writeln!(out, "{pad}if ({condition})\n{pad}{{").unwrap();
                        emit(out, yes, depth + 1, diagnostic)?;
                        writeln!(out, "{pad}}}\n{pad}else\n{pad}{{").unwrap();
                        emit(out, no, depth + 1, diagnostic)?;
                        writeln!(out, "{pad}}}").unwrap();
                    }
                    Statement::Switch { index, cases, default } => {
                        writeln!(out, "{pad}switch ({index})\n{pad}{{").unwrap();
                        for (c, body) in cases {
                            writeln!(out, "{pad}  case {}: {{", literal(c)?).unwrap();
                            emit(out, body, depth + 2, diagnostic)?;
                            writeln!(out, "{pad}  }}").unwrap();
                        }
                        writeln!(out, "{pad}  default: {{").unwrap();
                        emit(out, default, depth + 2, diagnostic)?;
                        writeln!(out, "{pad}  }}\n{pad}}}").unwrap();
                    }
                }
            }
            Ok(())
        }
        emit(&mut out, &self.body, 1, diagnostic)?;
        if diagnostic {
            out.insert_str(0, "/* Diagnostic pseudocode only. Calls list ABI live-ins, not inferred signatures. */\n");
        }
        out.push_str("}\n");
        Ok(out)
    }
}
