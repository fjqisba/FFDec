//! 直接解释完成特殊 Lift 的 raw P-code。路径选择由 explore_cfg 决定。
mod expr;
mod structural;
mod branch;
pub mod mba;
mod liveness;
mod dag;
mod storage;

pub use expr::Expr;
pub(crate) use storage::{aligned_address, distance};
use crate::{StateKey, pe::Pe, pcode::{LiftedInstruction, Opcode, Result, Varnode}};
use sleigh::{SpaceId, SpaceType};
use std::{collections::HashMap, rc::Rc};
use storage::join_bytes;

pub struct PcodeSymbolicExecutor {
    pub image: Rc<Pe>,
}

impl PcodeSymbolicExecutor {
    /// 只读展示当前路径的符号绑定，复合表达式用 eN 引用，后附完整节点定义。
    pub fn format_state(&self, state_map: &HashMap<StateKey, Rc<Expr>>, spec: &sleigh::CompiledSpec) -> String {
        self.format_bindings(state_map.iter(), spec, None)
    }

    /// 传入 state_map.iter() 查看全部绑定，也可用 filter 选择目标。None 保留完整定义。
    pub fn format_bindings<'a>(&self, bindings: impl Iterator<Item = (&'a StateKey, &'a Rc<Expr>)> + Clone,
        spec: &sleigh::CompiledSpec, display_depth: Option<usize>) -> String {
        // 只在本次打印中按指针识别共享节点，避免调用 Expr 的递归 Hash / Eq。
        let mut ids = HashMap::new();
        let mut nodes = Vec::new();
        let mut pending = Vec::new();
        for (key, value) in bindings.clone() {
            pending.push(value.as_ref());
            if let StateKey::Memory { address, .. } = key { pending.push(address.as_ref()); }
        }
        // 迭代遍历整个表达式图，不截断内容，也不递归展开共享子表达式。
        while let Some(node) = pending.pop() {
            if matches!(node, Expr::Const { .. } | Expr::Input(_) | Expr::FlagInput(_)) { continue; }
            let std::collections::hash_map::Entry::Vacant(entry) = ids.entry(node as *const Expr) else { continue };
            entry.insert(nodes.len());
            nodes.push(node);
            node.children(|child| pending.push(child));
        }
        let reference = |node: &Expr| match node {
            Expr::Const { .. } | Expr::Input(_) | Expr::FlagInput(_) => node.format(spec),
            _ => format!("e{}", ids[&(node as *const Expr)]),
        };
        let mut depths = HashMap::new();
        let mut visible = vec![display_depth.is_none(); nodes.len()];
        let mut summaries = HashMap::new();
        let mut describe = |root: &'a Expr| {
            let Some(limit) = display_depth else { return reference(root) };
            let Some(&id) = ids.get(&(root as *const Expr)) else { return reference(root) };
            let depth = root.depth_in(&mut depths);
            let count = summaries.entry(id).or_insert_with(|| {
                // 只统计可达的不同复合节点，折叠的根不妨碍其他绑定显示其共享子图。
                let mut seen = std::collections::HashSet::new();
                pending.push(root);
                while let Some(node) = pending.pop() {
                    let Some(&index) = ids.get(&(node as *const Expr)) else { continue };
                    if !seen.insert(index) { continue; }
                    if depth <= limit { visible[index] = true; }
                    node.children(|child| pending.push(child));
                }
                seen.len()
            });
            let kind = match root {
                Expr::Op { opcode, .. } => format!("{opcode:?}"),
                Expr::Memory { .. } => "Memory".into(),
                Expr::Extract { .. } => "Extract".into(),
                Expr::Concat { .. } => "Concat".into(),
                Expr::Ite { .. } => "Ite".into(),
                _ => unreachable!(),
            };
            let folded = if depth > limit { ", folded" } else { "" };
            format!("e{id} [{kind}, depth={depth}, nodes={count}{folded}]")
        };
        let mut lines = Vec::new();
        for (key, value) in bindings {
            let name = match key {
                StateKey::Register(node) => expr::register_name(spec, *node),
                StateKey::Memory { space, address, size } => format!("{}[{}]", expr::memory_name(spec, *space, *size), describe(address)),
            };
            lines.push(format!("{name} = {}", describe(value)));
        }
        lines.sort_unstable();
        if let Some(limit) = display_depth {
            lines.push(format!("复合节点 {}，显示 {}，显示深度 {limit}，最大深度 {}", nodes.len(),
                visible.iter().filter(|&&show| show).count(), depths.values().max().copied().unwrap_or(0)));
        }
        if visible.contains(&true) { lines.push("\n表达式定义（eN 引用下列节点，运算名后的数字为位宽）：".into()); }
        for (id, node) in nodes.into_iter().enumerate() {
            if !visible[id] { continue; }
            let text = match node {
                Expr::Memory { space, address, size } => format!("{}_init[{}]", expr::memory_name(spec, *space, *size), reference(address)),
                Expr::Op { opcode, args, size } => format!("{opcode:?}{}({})", size * 8, args.iter().map(|arg| reference(arg)).collect::<Vec<_>>().join(", ")),
                Expr::Extract { value, offset, size } => format!("{}[{}:{}]", reference(value), (offset + size) * 8 - 1, offset * 8),
                Expr::Concat { high, low } => format!("concat({}, {})", reference(high), reference(low)),
                Expr::Ite { condition, yes, no } => format!("ite({}, {}, {})", reference(condition), reference(yes), reference(no)),
                _ => unreachable!(),
            };
            lines.push(format!("e{id} = {text}"));
        }
        lines.join("\n")
    }

    /// 每次消费一条机器指令。只返回本条显式产生的目标，顺序执行返回 None。
    /// P-code 执行失败直接 panic；状态是就地更新的，不能捕获异常后继续复用。
    #[allow(non_snake_case)]
    pub fn updateIns(&self, state_map: &mut HashMap<StateKey, Rc<Expr>>, ins: &LiftedInstruction<'_, '_>) -> Result<Option<Rc<Expr>>> {
        use Opcode::*;
        let spec = ins.decoded.spec();
        let ops = &ins.pcode.ops;
        self.eliminate_dead_state(state_map, spec, ops);
        // 直接 ram 操作数、LOAD、条件 STORE 的旧值统一按同一规则读取。
        let load = |state: &HashMap<StateKey, Rc<Expr>>, space: SpaceId, address: Rc<Expr>, size: usize| -> Result<Rc<Expr>> {
            if space == spec.default_space()
                && let Some(va) = address.as_const().and_then(|a| u64::try_from(a).ok())
                && let Some(bytes) = self.image.readonly_data_at_va(va, size)? {
                // 只读映像不与符号栈做别名展开；已明确写入的字节仍优先于文件内容。
                let mut overrides = Vec::new();
                for (key, value) in state {
                    let StateKey::Memory { space: s, address: base, size: len } = key else { continue };
                    if *s != space { continue; }
                    let Some(start) = base.as_const() else { continue };
                    let first = start.max(va as u128);
                    let end = start.saturating_add(*len as u128).min(va as u128 + size as u128);
                    if first >= end { continue; }
                    if overrides.is_empty() { overrides.resize(size, None); }
                    for at in first..end {
                        overrides[(at - va as u128) as usize] = Some(Expr::extract(value, (at - start) as usize, 1));
                    }
                }
                if overrides.is_empty() && size <= 16 {
                    let mut raw = [0; 16];
                    raw[..size].copy_from_slice(bytes);
                    return Ok(Expr::constant(u128::from_le_bytes(raw), size));
                }
                return Ok(join_bytes(bytes.iter().enumerate().map(|(i, &byte)| {
                    overrides.get_mut(i).and_then(Option::take).unwrap_or_else(|| Expr::constant(byte as u128, 1))
                })));
            }
            Ok(self.read_memory(state, space, address, size))
        };
        let pc_size = spec.spaces().find(|s| s.id == spec.default_space()).unwrap().address_size();
        let rip = spec.register("RIP").and_then(|r| spec.register_varnode(r.id));
        let fallthrough = Expr::constant(ins.decoded.next_address() as u128, pc_size);
        let mut target = None;
        // unique 按字节覆盖，生命周期限于这条机器指令，不污染下一条的同名临时量。
        // 每个字节记录定义条件、原值及字节位置。连续读直接返回原值，局部覆盖时才拆分。
        let mut unique: HashMap<u64, (Rc<Expr>, Rc<Expr>, usize)> = HashMap::new();
        let mut index = 0;
        let mut active = Expr::constant(1, 1);
        // 向前跳到某个 P-code 索引的条件在该索引处汇合，不复制整份 VM 状态。
        let mut incoming = Vec::new();
        while index < ops.len() {
            let op = &ops[index];
            if let Some(condition) = incoming.get_mut(index).and_then(Option::take) {
                active = Expr::op(BoolOr, vec![active, condition], 1)?;
            }
            if active.as_const() == Some(0) {
                index += 1;
                continue;
            }
            let mut next = index + 1;
            let result = (|| -> Result<()> {
                let read = |v: Varnode| -> Result<Rc<Expr>> {
                    if v.is_constant() { return Ok(Expr::constant(v.offset as u128, v.size)); }
                    let space = spec.spaces().find(|s| s.id == v.space).ok_or("未知的地址空间")?;
                    match space.space().ty {
                        SpaceType::Register => Ok(self.read_register(state_map, spec, v)),
                        SpaceType::Unique => {
                            let mut result = None;
                            let mut start = 0;
                            while start < v.size {
                                let i = start;
                                let offset = v.offset + i as u64;
                                let (defined, value, from) = unique.get(&offset).ok_or_else(|| format!("读取未定义的 unique 字节 {offset:#x}"))?;
                                if !active.implies(defined) { return Err(format!("unique 字节 {offset:#x} 并非在所有可达分支上都已定义").into()); }
                                start += 1;
                                while start < v.size && unique.get(&(v.offset + start as u64)).is_some_and(|(c, x, j)| {
                                    Rc::ptr_eq(defined, c) && Rc::ptr_eq(value, x) && *j == from + (start - i)
                                }) { start += 1; }
                                let part = Expr::extract(value, *from, start - i);
                                result = Some(match result { None => part, Some(low) => Expr::concat(part, low) });
                            }
                            Ok(result.expect("零宽度 unique"))
                        }
                        SpaceType::Ram | SpaceType::Rom => {
                            let address = Expr::constant(v.offset as u128, space.address_size());
                            load(state_map, v.space, address, v.size)
                        }
                    }
                };
                let input = |i: usize| read(op.inputs[i]);
                match op.opcode {
                    Branch | CBranch | Call | BranchInd | CallInd | Return => {
                        let dest = op.inputs[0];
                        // 间接目标在分支发生前读取，此时输入仍受原路径条件约束。
                        if matches!(op.opcode, BranchInd | CallInd | Return) {
                            let dest = input(0)?;
                            target = Some(Expr::ite(active.clone(), dest, target.take().unwrap_or_else(|| fallthrough.clone())));
                            active = Expr::constant(0, 1);
                            return Ok(());
                        }
                        let taken = if op.opcode == CBranch {
                            let condition = input(1)?;
                            let test = Expr::op(IntNotEqual, vec![condition.clone(), Expr::constant(0, condition.size())], 1)?;
                            let taken = Expr::op(BoolAnd, vec![active.clone(), test.clone()], 1)?;
                            active = Expr::op(BoolAnd, vec![active.clone(), Expr::op(BoolNegate, vec![test], 1)?], 1)?;
                            taken
                        } else {
                            std::mem::replace(&mut active, Expr::constant(0, 1))
                        };
                        if taken.as_const() == Some(0) { return Ok(()); }
                        if matches!(op.opcode, Branch | CBranch) && dest.is_constant() {
                            // 相对跳转的单位是 P-code 操作，基准为当前索引。
                            let shift = 64 - dest.size * 8;
                            let delta = ((dest.offset << shift) as i64) >> shift;
                            let to = index.checked_add_signed(delta as isize).filter(|&i| i <= ops.len()).ok_or("指令内跳转越界")?;
                            if to <= index {
                                if taken.as_const() != Some(1) { return Err("无法确定指令内符号循环的出口".into()); }
                                next = to;
                                active = taken;
                            } else {
                                if incoming.is_empty() { incoming.resize(ops.len() + 1, None); }
                                incoming[to] = Some(match incoming[to].take() {
                                    Some(prev) => Expr::op(BoolOr, vec![prev, taken], 1)?,
                                    None => taken,
                                });
                            }
                        } else {
                            let dest = Expr::constant(dest.offset as u128, pc_size);
                            target = Some(Expr::ite(taken, dest, target.take().unwrap_or_else(|| fallthrough.clone())));
                        }
                        return Ok(());
                    }
                    CallOther => {
                        let id = op.inputs[0].offset as usize;
                        let name = spec.pcode_ops().nth(id).unwrap_or("未知 userop");
                        return Err(format!("未建模的 CALLOTHER {name} ({id})").into());
                    }
                    MultiEqual | Indirect | CpoolRef | New | SegmentOp => return Err("缺少执行该操作所需的外部语义".into()),
                    _ => {}
                }

                let value = if matches!(op.opcode, Load | Store) {
                    let space_id = SpaceId::from(usize::try_from(op.inputs[0].offset)?);
                    let space = spec.spaces().find(|s| s.id == space_id).ok_or("未知的内存空间")?;
                    let mut address = input(1)?;
                    if address.size() != space.address_size() { return Err("内存地址宽度与地址空间不符".into()); }
                    if space.word_size() != 1 {
                        address = Expr::op(IntMult, vec![address, Expr::constant(space.word_size() as u128, space.address_size())], space.address_size())?;
                    }
                    if !matches!(space.space().ty, SpaceType::Ram | SpaceType::Rom) {
                        return Err("间接访问非内存地址空间尚未建模".into());
                    }
                    if op.opcode == Store {
                        let mut value = input(2)?;
                        if active.as_const() != Some(1) {
                            let old = load(state_map, space_id, address.clone(), value.size())?;
                            value = Expr::ite(active.clone(), value, old);
                        }
                        self.write_memory(state_map, space_id, address, value);
                        return Ok(());
                    }
                    load(state_map, space_id, address, op.output.ok_or("LOAD 缺少输出")?.size)?
                } else {
                    let args = op.inputs.iter().copied().map(read).collect::<Result<Vec<_>>>()?;
                    Expr::op(op.opcode, args, op.output.ok_or("运算缺少输出")?.size)?
                };
                let dst = op.output.unwrap();
                if dst.size != value.size() { return Err("结果宽度与输出不符".into()); }
                let space = spec.spaces().find(|s| s.id == dst.space).ok_or("未知的输出空间")?;
                if matches!(space.space().ty, SpaceType::Unique) {
                    for i in 0..dst.size {
                        let offset = dst.offset + i as u64;
                        if active.as_const() != Some(1) && let Some((old_condition, old, pos)) = unique.get(&offset) {
                            let defined = Expr::op(BoolOr, vec![active.clone(), old_condition.clone()], 1)?;
                            let byte = Expr::ite(active.clone(), Expr::extract(&value, i, 1), Expr::extract(old, *pos, 1));
                            unique.insert(offset, (defined, byte, 0));
                        } else {
                            unique.insert(offset, (active.clone(), value.clone(), i));
                        }
                    }
                    return Ok(());
                }
                if Some(dst) == rip {
                    target = Some(Expr::ite(active.clone(), value.clone(), target.take().unwrap_or_else(|| fallthrough.clone())));
                }
                let value = if active.as_const() == Some(1) { value } else { Expr::ite(active.clone(), value, read(dst)?) };
                match space.space().ty {
                    SpaceType::Register => self.write_register(state_map, spec, dst, value),
                    SpaceType::Ram | SpaceType::Rom => self.write_memory(state_map, dst.space, Expr::constant(dst.offset as u128, space.address_size()), value),
                    SpaceType::Unique => unreachable!(),
                }
                Ok(())
            })();
            result.unwrap_or_else(|e| panic!("{:#x}:{index:x} {:?} 执行失败，{e}", ins.decoded.address(), op.opcode));
            index = next;
        }
        if let Some(rip) = rip && ops.iter().any(|op| op.opcode == CBranch && !op.inputs[0].is_constant()) {
            // 机器级条件跳转必须更新 RIP：条件为假时写顺序地址，未知时保留条件表达式。
            // constant-space 目标是指令内部跳转，不改变机器 RIP。
            self.write_register(state_map, spec, rip, target.clone().unwrap_or(fallthrough));
        }
        Ok(target)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{disasm::Architecture, pcode::{PcodeLifter, PcodeOp}};

    #[test]
    fn unique_overwrite_preserves_unmodified_slices_and_conditions() {
        let lifter = PcodeLifter::new(Architecture::X64).unwrap();
        let spec = lifter.specification();
        let exec = PcodeSymbolicExecutor { image: Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap()) };
        let mut ins = lifter.lift(&[0x90], 0x1000, &spec.new_context()).unwrap().remove(0);
        let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
        let tmp = Varnode::new(spec.space("unique").unwrap().id, 10, 8);
        let mid = Varnode::new(tmp.space, 12, 2);
        ins.pcode.ops = vec![
            PcodeOp::new(Opcode::Copy, Some(tmp), vec![reg("RAX")]),
            PcodeOp::new(Opcode::CBranch, None, vec![Varnode::constant(2, 8), reg("ZF")]),
            PcodeOp::new(Opcode::Copy, Some(mid), vec![Varnode::constant(0xbbaa, 2)]),
            PcodeOp::new(Opcode::Copy, Some(reg("RBX")), vec![tmp]),
        ];
        let mut state = HashMap::new();
        let rax = exec.read_register(&state, spec, reg("RAX"));
        let flag = exec.read_register(&state, spec, reg("ZF"));
        exec.updateIns(&mut state, &ins).unwrap();
        let result = exec.read_register(&state, spec, reg("RBX"));
        for i in 0..8 {
            let old = Expr::extract(&rax, i, 1);
            let expected = match i {
                2 | 3 => Expr::ite(flag.clone(), old, Expr::constant(if i == 2 { 0xaa } else { 0xbb }, 1)),
                _ => old,
            };
            assert_eq!(Expr::extract(&result, i, 1), expected);
        }
    }
}
