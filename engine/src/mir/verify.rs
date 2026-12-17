use super::*;
use std::collections::{HashMap, HashSet};

impl MirFunction {
    pub(super) fn dominators(&self, incoming: &[Vec<EdgeId>]) -> Vec<HashSet<BlockId>> {
        let reachable: HashSet<_> = (0..self.blocks.len()).map(BlockId).collect();
        let mut dom = vec![reachable.clone(); self.blocks.len()];
        dom[self.entry.0] = HashSet::from([self.entry]);
        loop {
            let mut changed = false;
            for i in 0..self.blocks.len() {
                if i == self.entry.0 {
                    continue;
                }
                let mut d = reachable.clone();
                for e in &incoming[i] {
                    d.retain(|b| dom[self.edges[e.0].from.0].contains(b));
                }
                d.insert(BlockId(i));
                if d != dom[i] {
                    dom[i] = d;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        dom
    }
    pub fn verify(&self) -> Result<()> {
        let fail = |s: &str| -> Result<()> { Err(format!("MIR 校验失败：{s}").into()) };
        if self.entry.0 >= self.blocks.len() || self.return_bits == 0 {
            return fail("非法入口/返回位宽");
        }
        for value in &self.values {
            if value.ty == Type::Bits(0) {
                return fail("零位宽值");
            }
            if let ValueDef::Constant(c) = &value.def {
                if c.width == 0 || value.ty != Type::Bits(c.width) || c.words.len() != (c.width as usize).div_ceil(64) {
                    return fail("非法常量布局");
                }
                if c.width % 64 != 0 && c.words.last().unwrap() >> (c.width % 64) != 0 {
                    return fail("常量高位未规范化");
                }
            }
        }
        let state_params: Vec<_> =
            self.parameters.iter().filter(|p| self.values.get(p.value.0).is_some_and(|v| v.ty == Type::State)).collect();
        if state_params.len() != 1 {
            return fail("入口必须恰有一个 State");
        }
        for (i, p) in self.parameters.iter().enumerate() {
            if !matches!(self.values.get(p.value.0).map(|v|&v.def),Some(ValueDef::Parameter(n)) if *n==i) {
                return fail("参数反向索引");
            }
        }
        let mut owners = HashMap::new();
        let mut incoming = vec![Vec::new(); self.blocks.len()];
        let mut used_edges = HashSet::new();
        for (i, b) in self.blocks.iter().enumerate() {
            for (pos, id) in b.phis.iter().chain(&b.body).enumerate() {
                if owners.insert(*id, (BlockId(i), pos)).is_some() {
                    return fail("指令属于多个位置");
                }
                let inst = self.insts.get(id.0).and_then(|v| v.as_ref()).ok_or("MIR 引用了已删除指令")?;
                if inst.results.is_empty() || !matches!(inst.kind, InstKind::Effect { .. }) && inst.results.len() != 1 {
                    return fail("指令结果数量错误");
                }
                for (k, v) in inst.results.iter().enumerate() {
                    let result = self.values.get(v.0).ok_or("MIR 结果越界")?;
                    if !matches!(result.def,ValueDef::Instruction{inst:owner,result} if owner==*id && result==k) {
                        return fail("结果反向索引");
                    }
                }
                if pos < b.phis.len() {
                    if !matches!(inst.kind, InstKind::Phi { .. }) {
                        return fail("Phi 区域包含普通操作");
                    }
                } else if matches!(inst.kind, InstKind::Phi { .. }) {
                    return fail("Phi 不在块入口");
                }
            }
            let t = b.terminator.as_ref().ok_or("MIR 块没有终结指令")?;
            for id in t.edges() {
                let e = self.edges.get(id.0).ok_or("MIR 边越界")?;
                if e.from != BlockId(i) || e.to.0 >= self.blocks.len() || !used_edges.insert(id) {
                    return fail("边身份/归属错误");
                }
                incoming[e.to.0].push(id);
            }
        }
        if used_edges.len() != self.edges.len()
            || self.insts.iter().enumerate().any(|(i, v)| v.is_some() && !owners.contains_key(&InstId(i)))
        {
            return fail("悬空边或指令");
        }
        if !incoming[self.entry.0].is_empty() {
            return fail("入口存在回边");
        }
        let mut reachable = HashSet::new();
        let mut todo = vec![self.entry];
        while let Some(b) = todo.pop() {
            if reachable.insert(b) {
                todo.extend(self.blocks[b.0].terminator.as_ref().unwrap().edges().into_iter().map(|e| self.edges[e.0].to));
            }
        }
        if reachable.len() != self.blocks.len() {
            return fail("存在未清理的不可达块");
        }
        let dom = self.dominators(&incoming);
        let available = |v: ValueId, b: BlockId, pos: usize| -> Result<()> {
            let value = self.values.get(v.0).ok_or("MIR use 越界")?;
            if let ValueDef::Parameter(i) = value.def
                && self.parameters.get(i).is_none_or(|p| p.value != v)
            {
                return Err("使用已移除的入口参数".into());
            }
            if let ValueDef::Instruction { inst, result } = value.def {
                let (def, p) = owners.get(&inst).ok_or("MIR 使用已删除定义")?;
                if self.insts[inst.0].as_ref().unwrap().results.get(result) != Some(&v) {
                    return Err("MIR 使用错误的结果索引".into());
                }
                if !dom[b.0].contains(def) || (*def == b && *p >= pos) {
                    return Err(format!("MIR 定义不支配使用 v{} bb{}", v.0, b.0).into());
                }
            }
            Ok(())
        };
        for (i, b) in self.blocks.iter().enumerate() {
            let mut states = Vec::new();
            let mut latest = if i == self.entry.0 { Some(state_params[0].value) } else { None };
            for (pos, id) in b.phis.iter().chain(&b.body).enumerate() {
                let inst = self.insts[id.0].as_ref().unwrap();
                let ty = &self.values[inst.results[0].0].ty;
                match &inst.kind {
                    InstKind::Phi { incoming: args } => {
                        let ids: HashSet<_> = args.iter().map(|(e, _)| *e).collect();
                        if ids.len() != args.len() || ids != incoming[i].iter().copied().collect() {
                            return fail("Phi 前驱边不完整或重复");
                        }
                        for (e, v) in args {
                            available(*v, self.edges[e.0].from, usize::MAX)?;
                            if &self.values[v.0].ty != ty {
                                return fail("Phi 位宽不一致");
                            }
                        }
                        if *ty == Type::State {
                            states.push(inst.results[0]);
                            latest = Some(inst.results[0]);
                        }
                    }
                    InstKind::Effect { op, state, args } => {
                        if Some(*state) != latest {
                            return fail("效果读取旧 State");
                        }
                        available(*state, BlockId(i), pos)?;
                        for &v in args {
                            available(v, BlockId(i), pos)?;
                        }
                        let types = op.types(&args.iter().map(|v| self.values[v.0].ty.clone()).collect::<Vec<_>>())?;
                        if !types.iter().eq(inst.results.iter().map(|v| &self.values[v.0].ty)) {
                            return fail("效果结果类型或数量不一致");
                        }
                        latest = inst.results.last().copied();
                    }
                    InstKind::Pure { op, args } => {
                        for v in args {
                            available(*v, BlockId(i), pos)?;
                        }
                        if op.result_type(&args.iter().map(|v| self.values[v.0].ty.clone()).collect::<Vec<_>>())? != *ty {
                            return fail("操作结果类型不一致");
                        }
                    }
                }
            }
            let expected_state = if i == self.entry.0 {
                if !states.is_empty() {
                    return fail("入口不应有 State Phi");
                }
                state_params[0].value
            } else {
                if states.len() != 1 {
                    return fail("非入口块缺少唯一 State Phi");
                }
                states[0]
            };
            let t = b.terminator.as_ref().unwrap();
            for v in t.values() {
                available(v, BlockId(i), usize::MAX)?;
            }
            if t.state() != latest.unwrap_or(expected_state) {
                return fail("终结指令使用错误的 State");
            }
            for id in &b.phis {
                let inst = self.insts[id.0].as_ref().unwrap();
                if self.values[inst.results[0].0].ty == Type::State {
                    let InstKind::Phi { incoming: args } = &inst.kind else { unreachable!() };
                    for (e, v) in args {
                        if *v != self.blocks[self.edges[e.0].from.0].terminator.as_ref().unwrap().state() {
                            return fail("State Phi 读取旧状态");
                        }
                    }
                }
            }
            match t {
                Terminator::Branch { condition, .. } if self.values[condition.0].ty != Type::Bits(1) => {
                    return fail("分支条件不是 b1");
                }
                Terminator::Return { value, .. } if self.values[value.0].ty != Type::Bits(self.return_bits) => {
                    return fail("返回契约不一致");
                }
                Terminator::Switch { index, cases, .. } => {
                    let Type::Bits(n) = self.values[index.0].ty else {
                        return fail("Switch 非数据索引");
                    };
                    let mut seen = HashSet::new();
                    for (c, _) in cases {
                        if c.width != n || !seen.insert(c) {
                            return fail("Switch 常量错误/重复");
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
