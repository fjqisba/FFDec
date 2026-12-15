use super::{Expr, PcodeSymbolicExecutor, storage::{disjoint, distance}};
use crate::{StateKey, pcode::{Opcode, PcodeOp, Varnode}};
use sleigh::{CompiledSpec, SpaceId, SpaceType};
use std::{collections::HashMap, rc::Rc};

fn overlaps(a: Varnode, b: Varnode) -> bool {
    a.space == b.space && (a.offset.wrapping_sub(b.offset) < b.size as u64
        || b.offset.wrapping_sub(a.offset) < a.size as u64)
}

impl PcodeSymbolicExecutor {
    /// 在执行前反向证明入口旧值必然先被完整覆盖。未知出口全部视为活跃。
    /// 仅检查已 Lift 的操作，不预取机器指令，也不跨过调用或未知后继。
    pub fn eliminate_dead_state(&self, state: &mut HashMap<StateKey, Rc<Expr>>, spec: &CompiledSpec, ops: &[PcodeOp]) {
        use Opcode::*;
        if state.is_empty() || ops.is_empty() { return; }
        // 这些操作可能有隐式读写，不能按普通赋值推断它们的副作用。
        if ops.iter().any(|op| matches!(op.opcode, CallOther | MultiEqual | Indirect | CpoolRef | New | SegmentOp)) { return; }
        let has_store = ops.iter().any(|op| op.opcode == Store || op.output.is_some_and(|out|
            spec.spaces().any(|s| s.id == out.space && matches!(s.space().ty, SpaceType::Ram | SpaceType::Rom))));
        // 无分支、无内存写时，只有本条指令的输出寄存器可能失活，不必遍历整张状态表。
        // 先确认输出没有跨越多个根寄存器，遇到跨根写入仍走下面的逐键分析。
        if !has_store && !ops.iter().any(|op| matches!(op.opcode, Branch | CBranch | BranchInd | Call | CallInd | Return)) {
            let mut spanning = false;
            for (i, op) in ops.iter().enumerate() {
                let Some(out) = op.output else { continue };
                if !spec.spaces().any(|s| s.id == out.space && matches!(s.space().ty, SpaceType::Register)) { continue; }
                if out.size > 1 && spec.enclosing_register(out).is_none() {
                    spanning = true;
                    break;
                }
                // state 只保存根寄存器。首次接触就完整写入、且写入本身不读取旧值才可删除。
                if op.inputs.iter().any(|&v| overlaps(v, out)) || ops[..i].iter().any(|prev|
                    prev.output.is_some_and(|v| overlaps(v, out)) || prev.inputs.iter().any(|&v| overlaps(v, out))) {
                    continue;
                }
                state.remove(&StateKey::Register(out));
            }
            if !spanning { return; }
        }
        // 只有常量或尚未改写的寄存器能在执行前确定地址。其余访问留给实际执行。
        let mut accesses = HashMap::new();
        for (i, op) in ops.iter().enumerate() {
            if !has_store || !matches!(op.opcode, Load | Store) { continue; }
            let space = SpaceId::from(op.inputs[0].offset as usize);
            let Some(info) = spec.spaces().find(|s| s.id == space) else { continue };
            let ptr = op.inputs[1];
            if ptr.size != info.address_size() || info.word_size() != 1 { continue; }
            let address = if ptr.is_constant() {
                Expr::constant(ptr.offset as u128, ptr.size)
            } else if spec.enclosing_register(ptr).is_some()
                && !ops[..i].iter().any(|prev| prev.output.is_some_and(|out| overlaps(out, ptr))) {
                self.read_register(state, spec, ptr)
            } else { continue };
            let len = if op.opcode == Store { op.inputs[2].size } else { op.output.unwrap().size };
            accesses.insert(i, (address, len));
        }

        // dead[i] 为真表示从 i 出发，每条路径都在读取旧值之前覆盖整个绑定。
        let mut dead = vec![false; ops.len() + 1];
        state.retain(|key, _| {
            if !has_store && matches!(key, StateKey::Memory { .. }) { return true; }
            for (i, op) in ops.iter().enumerate().rev() {
                let mut killed = dead[i + 1];
                match op.opcode {
                    Branch | CBranch if op.inputs[0].is_constant() => {
                        let dest = op.inputs[0];
                        let shift = 64 - dest.size * 8;
                        let delta = ((dest.offset << shift) as i64) >> shift;
                        let taken = i.checked_add_signed(delta as isize).is_some_and(|j| j > i && j <= ops.len() && dead[j]);
                        killed = taken && (op.opcode == Branch || killed);
                    }
                    Branch | CBranch | BranchInd | Call | CallInd | Return => killed = false,
                    _ => {}
                }
                match key {
                    StateKey::Register(reg) => {
                        // EAX/AL 等部分写仍可能用到根寄存器的其他位，不能删除整个根。
                        if let Some(out) = op.output && overlaps(out, *reg) {
                            killed = out.offset <= reg.offset && reg.offset - out.offset + reg.size as u64 <= out.size as u64;
                        }
                        if op.inputs.iter().any(|&v| overlaps(v, *reg)) { killed = false; }
                    }
                    StateKey::Memory { space, address, size } => {
                        if matches!(op.opcode, Load | Store) && op.inputs[0].offset == usize::from(*space) as u64 {
                            if let Some((ptr, len)) = accesses.get(&i) {
                                if !disjoint(address, *size, ptr, *len) {
                                    killed = op.opcode == Store && *len >= *size
                                        && distance(address, ptr).is_some_and(|delta| delta <= (*len - *size) as u128);
                                }
                            } else { killed = false; }
                        }
                        // 直接 ram Varnode 和间接 LOAD/STORE 访问同一内存。
                        if let Some(out) = op.output && out.space == *space {
                            let ptr = Expr::constant(out.offset as u128, address.size());
                            if !disjoint(address, *size, &ptr, out.size) {
                                killed = out.size >= *size && distance(address, &ptr).is_some_and(|d| d <= (out.size - *size) as u128);
                            }
                        }
                        if killed && op.inputs.iter().any(|v| v.space == *space &&
                            !disjoint(address, *size, &Expr::constant(v.offset as u128, address.size()), v.size)) {
                            killed = false;
                        }
                    }
                }
                dead[i] = killed;
            }
            !dead[0]
        });
    }
}
