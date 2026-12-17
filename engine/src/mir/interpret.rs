use super::*;

impl MirFunction {
    /// 不调用 Expr 化简器。每次入块先取全部 Phi 输入，再同时提交。
    pub fn evaluate(&self, inputs: &[BitConst]) -> Result<BitConst> {
        self.verify()?;
        let mut values = vec![None; self.values.len()];
        let mut args = inputs.iter();
        for p in &self.parameters {
            if let Type::Bits(n) = self.values[p.value.0].ty {
                let x = args.next().ok_or("MIR 参数不足")?;
                if x.width != n {
                    return Err("MIR 参数位宽错误".into());
                }
                values[p.value.0] = Some(x.clone());
            }
        }
        if args.next().is_some() {
            return Err("MIR 参数过多".into());
        }
        for (i, v) in self.values.iter().enumerate() {
            if let ValueDef::Constant(c) = &v.def {
                values[i] = Some(c.clone());
            }
        }
        let mut block = self.entry;
        let mut edge = None;
        loop {
            let b = &self.blocks[block.0];
            let mut phis = Vec::new();
            for id in &b.phis {
                let inst = self.insts[id.0].as_ref().unwrap();
                if self.values[inst.results[0].0].ty == Type::State {
                    continue;
                }
                let InstKind::Phi { incoming } = &inst.kind else { unreachable!() };
                let source = incoming.iter().find(|(e, _)| Some(*e) == edge).ok_or("没有匹配 Phi 边")?.1;
                phis.push((inst.results[0], values[source.0].clone().ok_or("未定义的 Phi 输入")?));
            }
            for (v, x) in phis {
                values[v.0] = Some(x);
            }
            for id in &b.body {
                let inst = self.insts[id.0].as_ref().unwrap();
                let InstKind::Pure { op, args } = &inst.kind else { unreachable!() };
                let a = args
                    .iter()
                    .map(|v| values[v.0].clone().ok_or_else(|| format!("未定义值 {}", v.0).into()))
                    .collect::<Result<Vec<_>>>()?;
                values[inst.results[0].0] = Some(op.evaluate(&a)?);
            }
            let next = match b.terminator.as_ref().unwrap() {
                Terminator::Return { value, .. } => return values[value.0].clone().ok_or_else(|| "缺失返回值".into()),
                Terminator::Jump { edge, .. } => *edge,
                Terminator::Branch { condition, yes, no, .. } => {
                    if values[condition.0].as_ref().unwrap().is_zero() {
                        *no
                    } else {
                        *yes
                    }
                }
                Terminator::Switch { index, cases, default, .. } => {
                    cases.iter().find(|(c, _)| Some(c) == values[index.0].as_ref()).map_or(*default, |(_, e)| *e)
                }
                Terminator::ResidualExit { selector, .. } => {
                    return Err(format!("Incomplete: 未解析目标 {}", values[selector.0].as_ref().unwrap().hex()).into());
                }
            };
            edge = Some(next);
            block = self.edges[next.0].to;
        }
    }
}
