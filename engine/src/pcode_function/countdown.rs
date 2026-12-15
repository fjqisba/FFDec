//! 已被常量折叠的 POP_VIP：只恢复由本轮计数减一决定的两路局部转移。
use super::{
    HandlerSemantic::{self, *},
    PcodeFunction,
};
use crate::{
    Expr, PcodeSymbolicExecutor, StateKey, VM_CONTEXT,
    pcode::{Opcode, Varnode},
    symbolic::mba::Verdict,
};
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

type Value = Option<Rc<Expr>>;
type Replay = (Rc<Expr>, Vec<Value>, HashMap<u64, Value>);

impl PcodeFunction {
    /// 仅为已证实的局部倒计数选择创建另一份任务，不重新执行或重新入队循环体。
    pub(super) fn countdown_exit(
        &self,
        source: (u64, u64),
        vm: &VM_CONTEXT,
        frame: &Rc<Expr>,
        observed: u64,
    ) -> Option<(u64, u64, VM_CONTEXT)> {
        let mut parents = HashMap::new();
        for (&key, h) in &self.handler_cfg {
            for &next in &h.successors {
                let single = h.successors.len() == 1 && h.successor_conditions.is_empty();
                parents.entry(next).and_modify(|p| *p = None).or_insert(single.then_some(key));
            }
        }
        let mut chain = Vec::new();
        let mut seen = HashSet::new();
        let mut key = source;
        while let Some(&Some(prev)) = parents.get(&key) {
            if !seen.insert(prev) {
                return None;
            }
            let h = &self.handler_cfg[&prev];
            if matches!(h.semantic, Dispatch | PopVip | Exit) {
                break;
            }
            chain.push(h.semantic);
            if h.is_entry {
                break;
            }
            key = prev;
        }
        let &PushSlot { offset: target, size: 8 } = chain.first()? else { return None };
        chain.reverse();
        let spec = self.lifter.specification();
        let executor = PcodeSymbolicExecutor { image: self.image.clone() };
        let ram = spec.default_space();
        let slot = |offset: u64| executor.read_memory(&vm.state_map, ram, frame.add_offset(offset as u128), 8).as_const();
        if slot(target)? != observed as u128 {
            return None;
        }
        let vsp = vm.state_map.get(&StateKey::Register(vm.vsp_reg?))?;

        // 找到从工作槽复制出的本轮计数。后续必须真正消费减一结果，且不能覆盖计数槽。
        for (i, pair) in chain.windows(2).enumerate() {
            let PushSlot { offset: input, size: 8 } = pair[0] else { continue };
            let PopSlot { offset: counter, size: 8 } = pair[1] else { continue };
            if input == counter || counter == target {
                continue;
            }
            let tail = &chain[i + 2..];
            let read = PushSlot { offset: counter, size: 8 };
            if !tail.starts_with(&[read, read, Nor(8), Add(8)]) {
                continue;
            }
            if tail.iter().any(|&op| matches!(op, PopSlot { offset, size } if offset < counter+8 && offset+size as u64 > counter)) {
                continue;
            }
            let Some(n) = slot(counter) else { continue };
            if n <= 1 {
                continue;
            }
            let Some(start) = chain[..i].iter().rposition(|&op| op == PushImm { value: 1, size: 8 }) else { continue };
            // 计数来自本段入口栈，不能把段内立即数装载误当成循环变量。
            let Some(origin) =
                chain[..i].iter().rposition(|&op| matches!(op, PopSlot {offset, size} if offset < input+8 && offset+size as u64 > input))
            else {
                continue;
            };
            if chain[origin] != (PopSlot { offset: input, size: 8 })
                || chain[..=origin].iter().any(|op| !matches!(op, PopSlot { size: 8, .. }))
            {
                continue;
            }
            let ops = &chain[start..];
            let var = Varnode::new(spec.space("unique")?.id, counter, 8);
            let symbolic = Rc::new(Expr::Input(var));
            let run = |arg| replay(ops, i + 1 - start, arg, &slot);
            let Some((value, carried, slots)) = run(symbolic.clone()) else { continue };
            let Some((zero, terminal, final_slots)) = run(Expr::constant(1, 8)) else { continue };
            let Some(zero) = zero.as_const().map(|v| v as u64) else { continue };
            if zero == observed {
                continue;
            }
            // VIP 可指向正向字段首字节，也可指向逆向字段末尾的下一字节。
            if self.image.readonly_data_at_va(zero, 4).ok()?.is_none()
                && !zero.checked_sub(4).is_some_and(|a| self.image.readonly_data_at_va(a, 4).is_ok_and(|v| v.is_some()))
            {
                continue;
            }
            let dec = symbolic.add_offset(u64::MAX as u128);
            let is_zero = Expr::op(Opcode::IntEqual, vec![dec.clone(), Expr::constant(0, 8)], 1).ok()?;
            let choice = Expr::ite(is_zero, Expr::constant(zero as u128, 8), Expr::constant(observed as u128, 8));
            // 试代仅用于生成候选。栈上需保留 n-1，且所有 n 都必须满足本轮的二选一公式。
            let Some(index) = carried.iter().position(|v| {
                v.as_ref().is_some_and(|v| {
                    v.as_const().is_none() && matches!(v.verify_mba(&dec, None, Default::default()), Verdict::Equivalent(_))
                })
            }) else {
                continue;
            };
            let actual = executor.read_memory(&vm.state_map, ram, vsp.add_offset((index * 8) as u128), 8);
            if actual.as_const() != Some(n - 1) || !matches!(value.verify_mba(&choice, None, Default::default()), Verdict::Equivalent(_))
            {
                continue;
            }

            // 只投影依赖本轮计数的栈值与槽值，独立的输入和分派状态沿用现有 VM_CONTEXT。
            let mut exit = vm.clone();
            for (i, (old, new)) in carried.iter().zip(terminal).enumerate() {
                if old.as_ref().is_some_and(|v| v.as_const().is_none()) {
                    executor.write_memory(&mut exit.state_map, ram, vsp.add_offset((i * 8) as u128), new?);
                }
            }
            for (offset, old) in slots {
                if old.is_some_and(|v| v.as_const().is_none()) {
                    executor.write_memory(&mut exit.state_map, ram, frame.add_offset(offset as u128), final_slots[&offset].clone()?);
                }
            }
            executor.write_memory(&mut exit.state_map, ram, vsp.add_offset((-8i64) as u128), Expr::constant(zero as u128, 8));
            executor.write_register(&mut exit.state_map, spec, vm.vip_reg?, Expr::constant(zero as u128, 8));
            return Some((counter, zero, exit));
        }
        None
    }
}

// 只解释已识别的栈操作。按字节拆装，保留 POP_SLOT.32 取走低半部后剩下的高半部。
// None 表示这段指令之前的未知输入；未知值参与目标计算时不能给出证明。
fn replay(ops: &[HandlerSemantic], inject: usize, input: Rc<Expr>, slot: &impl Fn(u64) -> Option<u128>) -> Option<Replay> {
    fn join(bytes: &[Value]) -> Value {
        let mut iter = bytes.iter();
        let low = iter.next()?.clone()?;
        iter.try_fold(low, |low, high| Some(Expr::concat(high.clone()?, low)))
    }
    fn pop(stack: &mut Vec<Value>, size: usize) -> Value {
        let mut bytes = Vec::new();
        for _ in 0..size.max(2) {
            bytes.push(stack.pop().flatten());
        }
        join(&bytes[..size])
    }
    let mut stack = Vec::new();
    let mut frame: HashMap<u64, Value> = HashMap::new();
    let mut iter = ops.iter().copied().enumerate();
    while let Some((i, h)) = iter.next() {
        let (size, value) = match h {
            PushImm { value, size } => (size, Some(Expr::constant(value as u128, size))),
            PushSlot { offset, size } => {
                let v = match frame.get(&offset) {
                    Some(v) => v.clone(),
                    None => {
                        // 只对后续从未写入的完整槽使用出口值，禁止将末态倒灌为入口值。
                        let stable = !ops.iter().any(|&op| {
                            matches!(op, PopSlot { offset: at, size: len }
                            if at < offset+8 && at+len as u64 > offset)
                        });
                        if stable { slot(offset).map(|v| Expr::constant(v, 8)) } else { None }
                    }
                };
                (size, v.filter(|v| v.size() >= size).map(|v| Expr::extract(&v, 0, size)))
            }
            PopSlot { offset, size } => {
                let v = pop(&mut stack, size);
                frame.retain(|&at, _| at >= offset + size as u64 || at + 8 <= offset);
                frame.insert(offset, if i == inject { Some(input.clone()) } else { v });
                continue;
            }
            PushVsp => {
                // PUSH_VSP; LOAD.n 复制原栈顶的 n 个字节，并不消耗原值。
                let (_, load) = iter.next()?;
                let Load(size) = load else { return None };
                let bytes: Vec<_> = stack.iter().rev().take(size).cloned().collect();
                (size, if bytes.len() == size { join(&bytes) } else { None })
            }
            Add(size) | Nor(size) | Nand(size) | Shl(size) | Shr(size) => {
                let op = match h {
                    Add(_) => Opcode::IntAdd,
                    Nor(_) => Opcode::IntOr,
                    Nand(_) => Opcode::IntAnd,
                    Shl(_) => Opcode::IntLeft,
                    Shr(_) => Opcode::IntRight,
                    _ => unreachable!(),
                };
                let a = pop(&mut stack, size);
                let shift = matches!(h, Shl(_) | Shr(_));
                let b = pop(&mut stack, if shift { 1 } else { size });
                let result = if let (Some(a), Some(mut b)) = (a, b) {
                    if shift {
                        b = Expr::op(Opcode::IntAnd, vec![b, Expr::constant(if size == 8 { 63 } else { 31 }, 1)], 1).ok()?;
                    }
                    let v = Expr::op(op, vec![a, b], size).ok()?;
                    if matches!(h, Nor(_) | Nand(_)) { Some(Expr::op(Opcode::IntNegate, vec![v], size).ok()?) } else { Some(v) }
                } else {
                    None
                };
                (size, result)
            }
            _ => return None,
        };
        if size == 1 {
            stack.push(Some(Expr::constant(0, 1)));
        }
        stack.extend((0..size).rev().map(|j| value.as_ref().map(|v| Expr::extract(v, j, 1))));
    }
    let target = pop(&mut stack, 8)?;
    stack.reverse();
    let carried = stack.chunks_exact(8).map(join).collect();
    Some((target, carried, frame))
}
