//! 分派表的指针来自 ELF 重定位。恢复的是带运行时校验的候选边，不能将可写段当常量。
use super::*;
use crate::image::ElfImage;
use std::{
    collections::{HashMap, HashSet},
    fmt::Write,
};

#[derive(Debug)]
pub(crate) struct TableChoice {
    pub condition: Option<ValueId>,
    pub slots: [u64; 2],
    pub targets: [u64; 2],
}

// 只接受无歧义的 SSA 切片。Phi 的所有来源必须相同；Select 只对给定条件取值。
fn value(f: &MirFunction, v: ValueId, arm: Option<(ValueId, bool)>, memo: &mut HashMap<ValueId, Option<BitConst>>) -> Option<BitConst> {
    if let Some(c) = memo.get(&v) {
        return c.clone();
    }
    memo.insert(v, None);
    let result = match &f.values[v.0].def {
        ValueDef::Constant(c) => c.clone(),
        ValueDef::Parameter(_) => return None,
        ValueDef::Instruction { inst, .. } => match &f.insts[inst.0].as_ref()?.kind {
            InstKind::Phi { incoming } => {
                let mut input = incoming.iter().map(|&(_, x)| x).filter(|&x| x != v);
                let c = value(f, input.next()?, arm, memo)?;
                for x in input {
                    if value(f, x, arm, memo)? != c {
                        return None;
                    }
                }
                c
            }
            InstKind::Pure { op: PureOp::Select, args } => {
                let yes = match arm {
                    Some((cond, t)) if cond == args[0] => t,
                    _ => !value(f, args[0], arm, memo)?.is_zero(),
                };
                value(f, args[if yes { 1 } else { 2 }], arm, memo)?
            }
            InstKind::Pure { op, args } => {
                let a = args.iter().map(|&x| value(f, x, arm, memo)).collect::<Option<Vec<_>>>()?;
                op.evaluate(&a).ok()?
            }
            InstKind::Effect { .. } => return None,
        },
    };
    memo.insert(v, Some(result.clone()));
    Some(result)
}

impl MirFunction {
    // 结构化前在最终 SSA 上重新核对：保护条件、跳表加载和两条快边必须一致。
    // 返回快路径的真实块和加载指令；Phi 仍以快路径 EdgeId 为准。
    pub(crate) fn table_region(&self, b: BlockId, image: &ElfImage) -> Option<(BlockId, InstId)> {
        let Terminator::Branch { condition: guard, yes, no, .. } = self.blocks[b.0].terminator.as_ref()? else { return None };
        let fast = self.edges[yes.0].to;
        let slow = self.edges[no.0].to;
        let Terminator::Branch { condition, yes, no, .. } = self.blocks[fast.0].terminator.as_ref()? else { return None };
        let Terminator::Switch { index, cases, .. } = self.blocks[slow.0].terminator.as_ref()? else { return None };
        let choice = self.table_choice(*index, image)?;
        let (PureOp::ICmp(Predicate::Eq), args) = self.pure(*guard)? else { return None };
        let expected = if args[0] == *index {
            args[1]
        } else if args[1] == *index {
            args[0]
        } else {
            return None;
        };
        let (PureOp::Select, select) = self.pure(expected)? else { return None };
        if select[0] != *condition || choice.condition != Some(*condition) || !self.blocks[fast.0].body.is_empty() {
            return None;
        }
        for (i, e) in [yes, no].into_iter().enumerate() {
            let target = self.constant_value(select[i + 1])?;
            if target.as_u128() != Some(choice.targets[i] as u128)
                || !cases.iter().any(|(k, edge)| k == target && self.edges[edge.0].to == self.edges[e.0].to)
            {
                return None;
            }
        }
        let ValueDef::Instruction { inst, .. } = self.values[index.0].def else { return None };
        self.blocks[b.0].body.contains(&inst).then_some((fast, inst))
    }
    fn table_choice(&self, index: ValueId, image: &ElfImage) -> Option<TableChoice> {
        let ValueDef::Instruction { inst, result: 0 } = self.values[index.0].def else { return None };
        let InstKind::Effect { op: EffectOp::Load { bits: 64 }, args, .. } = &self.insts[inst.0].as_ref()?.kind else { return None };
        let addr = args[0];
        let mut stack = vec![addr];
        let mut seen = HashSet::new();
        let mut condition = None;
        while let Some(v) = stack.pop() {
            if !seen.insert(v) {
                continue;
            }
            if let ValueDef::Instruction { inst, .. } = self.values[v.0].def {
                match &self.insts[inst.0].as_ref()?.kind {
                    InstKind::Pure { op: PureOp::Select, args } => {
                        if condition.is_some_and(|c| c != args[0]) {
                            return None;
                        }
                        condition = Some(args[0]);
                        stack.extend(&args[1..]);
                    }
                    InstKind::Pure { args, .. } => stack.extend(args),
                    InstKind::Phi { incoming } => stack.extend(incoming.iter().map(|p| p.1)),
                    InstKind::Effect { .. } => return None,
                }
            }
        }
        let slot = |yes| u64::try_from(value(self, addr, condition.map(|c| (c, yes)), &mut HashMap::new())?.as_u128()?).ok();
        let slots = [slot(true)?, slot(false)?];
        let targets = [image.relative_target(slots[0])?, image.relative_target(slots[1])?];
        Some(TableChoice { condition, slots, targets })
    }

    pub(crate) fn indirect_edges(&self, image: &ElfImage) -> impl Iterator<Item = (u64, TableChoice)> {
        self.blocks.iter().filter_map(move |block| {
            let Terminator::ResidualExit { selector, .. } = block.terminator.as_ref()? else { return None };
            let pc = block.origins.first()?.0;
            Some((pc, self.table_choice(*selector, image)?))
        })
    }

    // 只将“真实读到的指针与重定位目标相等”的路径变为条件跳转。
    // 不匹配时仍使用完整的原 Switch，运行时改写为另一个已知目标同样正确。
    pub(crate) fn guard_tables(&mut self, image: &ElfImage, report: &mut String) -> Result<usize> {
        let mut changed = 0;
        for i in 0..self.blocks.len() {
            let b = BlockId(i);
            let Some(Terminator::Switch { index, cases, default, state }) = self.blocks[i].terminator.clone() else { continue };
            if cases.len() != 2 || !matches!(self.blocks[self.edges[default.0].to.0].terminator, Some(Terminator::ResidualExit { .. })) {
                continue;
            }
            let Some(choice) = self.table_choice(index, image) else { continue };
            let Some(condition) = choice.condition else { continue };
            // 条件必须在此块可用。不能把前驱某一臂私有的表达式带过汇合点。
            if let ValueDef::Instruction { inst, .. } = self.values[condition.0].def
                && !self.blocks[i].body.contains(&inst)
                && !self.blocks[i].phis.contains(&inst)
            {
                continue;
            }
            let [a, c] = choice.targets;
            if a == c {
                continue;
            }
            let find = |target: u64| cases.iter().find(|(v, _)| v.as_u128() == Some(target as u128)).map(|p| p.1);
            let (Some(yes), Some(no)) = (find(a), find(c)) else { continue };
            if changed == 0 {
                writeln!(report, "\n\n## 间接分派恢复\n\n仅当实际读取值匹配 RELA 初值时走条件分支，否则按实际地址分派。\n")?;
                writeln!(report, "| 块入口 | 条件 (重建 MIR) | true 槽 → 目标 | false 槽 → 目标 |\n|---|---|---|---|")?;
            }
            let pc = self.blocks[i].origins.last().map_or(0, |o| o.0);
            writeln!(report, "| {pc:#x} | %{} | {:#x} → {a:#x} | {:#x} → {c:#x} |", condition.0, choice.slots[0], choice.slots[1])?;
            let a = self.constant(BitConst::new(64, a as u128));
            let c = self.constant(BitConst::new(64, c as u128));
            let expected = self.emit(b, PureOp::Select, vec![condition, a, c])?;
            let valid = self.emit(b, PureOp::ICmp(Predicate::Eq), vec![index, expected])?;
            let fast = self.block(self.blocks[i].origins.clone());
            let slow = self.block(self.blocks[i].origins.clone());
            let hit = self.edge(b, fast);
            let miss = self.edge(b, slow);
            let good_state = self.phi(fast, Type::State);
            let bad_state = self.phi(slow, Type::State);
            self.set_phi(good_state, vec![(hit, state)]);
            self.set_phi(bad_state, vec![(miss, state)]);
            self.blocks[i].terminator = Some(Terminator::Branch { condition: valid, yes: hit, no: miss, state });
            self.blocks[fast.0].terminator = Some(Terminator::Branch { condition, yes, no, state: good_state });
            let mut alternate = vec![];
            for (key, e) in cases {
                self.edges[e.0].from = fast;
                let dst = self.edges[e.0].to;
                let other = self.edge(slow, dst);
                alternate.push((key, other));
                for id in &self.blocks[dst.0].phis {
                    let inst = self.insts[id.0].as_mut().unwrap();
                    let InstKind::Phi { incoming } = &mut inst.kind else { unreachable!() };
                    let (_, v) = incoming.iter_mut().find(|p| p.0 == e).ok_or("表项边缺少 Phi")?;
                    let is_state = self.values[inst.results[0].0].ty == Type::State;
                    let copied = if is_state {
                        *v = good_state;
                        bad_state
                    } else {
                        *v
                    };
                    incoming.push((other, copied));
                }
            }
            self.edges[default.0].from = slow;
            let dst = self.edges[default.0].to;
            for id in &self.blocks[dst.0].phis {
                let inst = self.insts[id.0].as_mut().unwrap();
                if self.values[inst.results[0].0].ty == Type::State
                    && let InstKind::Phi { incoming } = &mut inst.kind
                {
                    for (e, v) in incoming {
                        if *e == default {
                            *v = bad_state;
                        }
                    }
                }
            }
            self.blocks[slow.0].terminator = Some(Terminator::Switch { index, cases: alternate, default, state: bad_state });
            changed += 1;
        }
        if changed != 0 {
            self.verify()?;
        }
        Ok(changed)
    }
}

#[test]
fn mutable_rela_table_preserves_the_loaded_target() {
    use crate::{image::BinaryImage, native::NativeFunction};
    // ELF64，一个 PT_LOAD 和两条 R_AARCH64_RELATIVE，VA = 文件偏移 + 0x2000。
    let mut bytes = vec![0u8; 0x240];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (offset, n, x) in [
        (16, 2, 3u64),
        (18, 2, 183),
        (32, 8, 64),
        (40, 8, 0x180),
        (54, 2, 56),
        (56, 2, 1),
        (58, 2, 64),
        (60, 2, 2),
        (64, 4, 1),
        (68, 4, 7),
        (80, 8, 0x2000),
        (96, 8, 0x240),
        (104, 8, 0x240),
        (0x1c4, 4, 4),
        (0x1c8, 8, 2),
        (0x1d8, 8, 0x200),
        (0x1e0, 8, 48),
        (0x1f8, 8, 24),
        (0x200, 8, 0x2130),
        (0x208, 8, 1027),
        (0x210, 8, 0x2118),
        (0x218, 8, 0x2138),
        (0x220, 8, 1027),
        (0x228, 8, 0x2120),
    ] {
        bytes[offset..offset + n].copy_from_slice(&x.to_le_bytes()[..n]);
    }
    // cmp w0,0; adr x1,slot0; adr x2,slot1; csel x1,x1,x2,eq; ldr x1,[x1]; br x1; return 7 / return 3
    let words = [0x7100001fu32, 0x10000161, 0x10000182, 0x9a820021, 0xf9400021, 0xd61f0020, 0x528000e0, 0xd65f03c0, 0x52800060, 0xd65f03c0];
    for (word, out) in words.iter().zip(bytes[0x100..].chunks_exact_mut(4)) {
        out.copy_from_slice(&word.to_le_bytes());
    }
    let image = BinaryImage::Elf(ElfImage::parse(bytes).unwrap());
    let code = NativeFunction::decode(&image, 0x2100, Some(0x2128)).unwrap();
    assert_eq!(code.counts(), (3, 2));
    let raw = code.lift_mir(32).unwrap();
    let (mut opt, mut report) = raw.recover_dispatch().unwrap();
    let BinaryImage::Elf(elf) = &image else { unreachable!() };
    assert_eq!(opt.guard_tables(elf, &mut report).unwrap(), 1);
    opt.optimize().unwrap();
    let view = crate::hir::source::SourceView::new(&opt, Some(elf)).decompile(&mut report).unwrap();
    assert!(view.contains("if (") && view.contains("return 7;") && view.contains("return 3;"), "{view}");
    assert!(!view.contains("switch (") && !view.contains("goto ") && !view.contains("residual_exit("), "{view}");
    for f in [&raw, &opt] {
        for (arg, target, expected) in [(0, 0x2118, 7), (1, 0x2120, 3), (0, 0x2120, 3), (1, 0x2118, 7), (0, 0x9990, 0)] {
            let mut reads = 0;
            let result = f.evaluate_with(&[BitConst::new(64, arg)], |pc, op, args| {
                reads += 1;
                assert_eq!(pc, 0x2110);
                assert!(matches!(op, EffectOp::Load { bits: 64 }));
                assert_eq!(args[0].as_u128(), Some(0x2130 + 8 * arg));
                Ok(vec![BitConst::new(64, target)])
            });
            if expected == 0 {
                assert!(result.unwrap_err().to_string().contains("0x9990"));
            } else {
                assert_eq!(result.unwrap().as_u128(), Some(expected));
            }
            assert_eq!(reads, 1);
        }
    }
}
