//! 从只读 RVA 表的完整取址条件与 POP_VIP 恢复按整数索引分派的 switch。
use super::{Bytes, HandlerIr, Key, LiftedBlock, Terminator, Value, bytes, reads};
use crate::{Expr, pcode::Opcode::*};
use std::collections::{HashMap, HashSet};

impl HandlerIr<'_> {
    pub(super) fn recover_switches(&mut self, parents: &HashMap<Key, Option<Key>>, live: &HashMap<Key, Bytes>) {
        for (&key, &parent) in parents {
            let Some(parent) = parent else { continue };
            if key == self.entry { continue; }
            let table = &self.blocks[&key];
            let Terminator::Switch { vip, targets } = &table.terminator else { continue };
            let [guard] = table.guards.as_slice() else { continue };
            let bounds = &self.blocks[&parent];
            let Terminator::Branch { condition, yes, no } = &bounds.terminator else { continue };
            let default = *no;
            if *yes != key || default == key { continue; }

            // 原来越界直接跳 default。改为经过读表块时，只允许无额外检查的槽搬运，
            // 且不能覆盖 default 及其后继仍需读取的任何字节。
            if table.writes.iter().any(|(slot, v)| {
                !matches!(v.as_ref(), Expr::Memory { .. } | Expr::Const { .. } | Expr::Input(_) | Expr::FlagInput(_))
                    || bytes(*slot).any(|byte| live[&default].contains(&byte))
            }) { continue; }
            let Some((index, cases)) = decode_table(vip, targets, guard, condition, bounds) else { continue };
            self.blocks.get_mut(&parent).unwrap().terminator = Terminator::Jump(key);
            let block = self.blocks.get_mut(&key).unwrap();
            block.guards.clear();
            block.terminator = Terminator::IndexedSwitch { index, cases, default };
        }
    }
}

fn decode_table(vip: &Value, targets: &[Key], guard: &Value, condition: &Value, bounds: &LiftedBlock) -> Option<(Value, Vec<Key>)> {
    // 范围检查必须覆盖且仅覆盖所有表项，不假设不同 case 的 VIP 互异。
    let Expr::Op { opcode, args, .. } = condition.as_ref() else { return None };
    let limit = args.get(1)?.as_const()?;
    let count = usize::try_from(match opcode {
        IntLess => limit,
        IntLessEqual => limit.checked_add(1)?,
        _ => return None,
    }).ok()?;
    if count < targets.len() { return None; }
    let tested = &args[0];

    // 仅匹配 access 构造的 base + zext(ite(addr == VA, rva, ...))。
    let Expr::Op { opcode: IntAdd, args, size: 8 } = vip.as_ref() else { return None };
    let base = u64::try_from(args[1].as_const()?).ok()?;
    let Expr::Op { opcode: IntZext, args, .. } = args[0].as_ref() else { return None };
    let mut value = &args[0];
    let Expr::Ite { condition, .. } = value.as_ref() else { return None };
    let Expr::Op { opcode: IntEqual, args, .. } = condition.as_ref() else { return None };
    let addr = &args[0];
    let Expr::Op { opcode: IntAdd, args, size: 8 } = addr.as_ref() else { return None };
    let start = args[1].as_const()?;
    let Expr::Op { opcode: IntLeft, args, size: 8 } = args[0].as_ref() else { return None };
    if args[1].as_const()? != 2 { return None; }
    let Expr::Op { opcode: IntZext, args, size: 8 } = args[0].as_ref() else { return None };
    let index = &args[0];
    if !matches!(index.size(), 1 | 2 | 4) || index.size() != tested.size() { return None; }

    // 读表块的索引可能是前驱写入槽的低 32 位。必须证明它就是参与比较的值。
    let source = if let Expr::Memory { space, address, size } = index.as_ref() {
        let offset = address.as_const()? as u64;
        let (slot, v) = bounds.writes.iter().find(|(slot, _)| {
            slot.space == *space && offset.wrapping_sub(slot.offset) < slot.size as u64
        })?;
        let delta = offset.wrapping_sub(slot.offset) as usize;
        if delta + size > slot.size { return None; }
        Expr::extract(v, delta, *size)
    } else {
        // 两块中同形的槽表达式可能读到不同版本，不能仅按结构相等合并。
        let mut slots = Bytes::new();
        reads(index, &mut slots);
        if !slots.is_empty() { return None; }
        index.clone()
    };
    if source != *tested { return None; }

    // ITE 从最后一个表项往前嵌套，guard 也必须恰好为同一组地址的析取。
    let by_vip: HashMap<_, _> = targets.iter().map(|&k| (k.0, k)).collect();
    let mut cases = Vec::new();
    let mut valid = guard;
    for i in (0..count).rev() {
        let Expr::Ite { condition, yes, no } = value.as_ref() else { return None };
        let Expr::Op { opcode: IntEqual, args, .. } = condition.as_ref() else { return None };
        if &args[0] != addr || args[1].as_const()? != start + 4 * i as u128 { return None; }
        if i == 0 {
            if valid != condition { return None; }
        } else {
            let Expr::Op { opcode: BoolOr, args, .. } = valid.as_ref() else { return None };
            if &args[1] != condition { return None; }
            valid = &args[0];
        }
        let rva = u32::try_from(yes.as_const()?).ok()?;
        cases.push(*by_vip.get(&base.checked_add(u64::from(rva))?)?);
        value = no;
    }
    if value.as_const() != Some(0) || cases.iter().collect::<HashSet<_>>().len() != targets.len() { return None; }
    cases.reverse();
    Some((index.clone(), cases))
}
