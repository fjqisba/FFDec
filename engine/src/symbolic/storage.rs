use super::{Expr, PcodeSymbolicExecutor};
use crate::{StateKey, pcode::{Opcode, Varnode}};
use sleigh::{CompiledSpec, SpaceId};
use std::{collections::HashMap, rc::Rc};

/// 项目当前所有 SLEIGH 目标均为小端。低地址对应值的低字节。
pub(super) fn join_bytes(bytes: impl Iterator<Item = Rc<Expr>>) -> Rc<Expr> {
    bytes.reduce(|low, high| Expr::concat(high, low)).expect("零宽度读写")
}

fn register_root(spec: &CompiledSpec, node: Varnode) -> Varnode {
    spec.enclosing_register(node).map(|slice| spec.register_varnode(slice.register).unwrap()).unwrap_or(node)
}

/// 按当前 SLEIGH 规范识别单比特标志，不能仅凭存储宽度判断，IOPL 和普通字节寄存器除外。
fn is_flag(spec: &CompiledSpec, node: Varnode) -> bool {
    node.size == 1 && spec.register_at(node).is_some_and(|id| {
        let reg = spec.registers().nth(usize::from(id)).unwrap();
        matches!(reg.name(),
            "CF" | "PF" | "AF" | "ZF" | "SF" | "TF" | "IF" | "DF" | "OF" | "NT" | "RF" | "VM" | "AC" | "VIF" | "VIP" | "ID"
            | "NG" | "ZR" | "CY" | "OV" | "Q" | "GE1" | "GE2" | "GE3" | "GE4")
    })
}

impl PcodeSymbolicExecutor {
    pub fn read_register(&self, state: &HashMap<StateKey, Rc<Expr>>, spec: &CompiledSpec, node: Varnode) -> Rc<Expr> {
        let root = register_root(spec, node);
        if root == node && spec.enclosing_register(node).is_none() && node.size > 1 {
            // 横跨多个根寄存器时仍按各字节所在的根读取。
            return join_bytes((0..node.size).map(|i| self.read_register(state, spec, Varnode::new(node.space, node.offset + i as u64, 1))));
        }
        let value = state.get(&StateKey::Register(root)).cloned().unwrap_or_else(|| {
            Rc::new(if is_flag(spec, root) { Expr::FlagInput(root) } else { Expr::Input(root) })
        });
        Expr::extract(&value, (node.offset - root.offset) as usize, node.size)
    }

    pub fn write_register(&self, state: &mut HashMap<StateKey, Rc<Expr>>, spec: &CompiledSpec, node: Varnode, mut value: Rc<Expr>) {
        assert_eq!(node.size, value.size());
        let root = register_root(spec, node);
        if root == node && spec.enclosing_register(node).is_none() && node.size > 1 {
            for i in 0..node.size {
                self.write_register(state, spec, Varnode::new(node.space, node.offset + i as u64, 1), Expr::extract(&value, i, 1));
            }
            return;
        }
        let key = StateKey::Register(root);
        if root != node {
            // 只替换本次写入的字节。EAX 写入后的清高位由 SLEIGH 的 ZEXT 完成。
            let old = self.read_register(state, spec, root);
            let start = (node.offset - root.offset) as usize;
            let end = start + node.size;
            if start > 0 { value = Expr::concat(value, Expr::extract(&old, 0, start)); }
            if end < root.size { value = Expr::concat(Expr::extract(&old, end, root.size - end), value); }
        }
        // 对任意写入只保留最低位。布尔表达式和标志入口值的掩码由化简器直接消去。
        if is_flag(spec, root) {
            value = Expr::op(Opcode::IntAnd, vec![value, Expr::constant(1, 1)], 1).unwrap();
        }
        if matches!(value.as_ref(), Expr::Input(v) | Expr::FlagInput(v) if *v == root) { state.remove(&key); }
        else { state.insert(key, value); }
    }

    /// 查询不创建状态项。不同基址可能别名，只有同基址偏移可直接判断覆盖范围。
    pub fn read_memory(&self, state: &HashMap<StateKey, Rc<Expr>>, space: SpaceId, address: Rc<Expr>, size: usize) -> Rc<Expr> {
        let key = StateKey::Memory { space, address: address.clone(), size };
        if let Some(value) = state.get(&key) { return value.clone(); }
        let initial = Rc::new(Expr::Memory { space, address: address.clone(), size });
        join_bytes((0..size).map(|i| {
            let at = address.add_offset(i as u128);
            let mut byte = Expr::extract(&initial, i, 1);
            for (key, value) in state {
                let StateKey::Memory { space: s, address: base, size: len } = key else { continue };
                if *s != space { continue; }
                if let Some(offset) = distance(&at, base) {
                    if offset < *len as u128 { return Expr::extract(value, offset as usize, 1); }
                } else if !disjoint(&at, 1, base, *len) {
                    byte = select_alias(&at, base, value, byte);
                }
            }
            byte
        }))
    }

    /// 每个键保存该范围的当前值。已知覆盖时分割旧区间，可能别名时更新旧值的条件表达式。
    pub fn write_memory(&self, state: &mut HashMap<StateKey, Rc<Expr>>, space: SpaceId, address: Rc<Expr>, value: Rc<Expr>) {
        let size = value.size();
        let mut pieces = Vec::new();
        state.retain(|key, old| {
            let StateKey::Memory { space: s, address: base, size: len } = key else { return true };
            if *s != space { return true; }
            if let Some(delta) = distance(&address, base) {
                let reverse = distance(base, &address).unwrap();
                if delta >= *len as u128 && reverse >= size as u128 { return true; }
                let start = if delta < *len as u128 { delta as usize } else { 0 };
                let end = if reverse < size as u128 { size - reverse as usize } else { start + size };
                for (from, to) in [(0, start), (end, *len)] {
                    if from < to {
                        let key = StateKey::Memory { space, address: base.add_offset(from as u128), size: to - from };
                        pieces.push((key, Expr::extract(old, from, to - from)));
                    }
                }
                false
            } else if disjoint(base, *len, &address, size) {
                true
            } else {
                // 若 P == Q，旧键 P 的读取也必须看到后写入 Q 的值，与 HashMap 的遍历顺序无关。
                *old = join_bytes((0..*len).map(|i| select_alias(&base.add_offset(i as u128), &address, &value, Expr::extract(old, i, 1))));
                true
            }
        });
        state.extend(pieces);
        state.insert(StateKey::Memory { space, address, size }, value);
    }
}

// 地址运算按目标位宽回绕，包括跨地址空间末尾的部分读写。
pub(super) fn distance(address: &Rc<Expr>, base: &Rc<Expr>) -> Option<u128> {
    let (a, x) = address.base_offset();
    let (b, y) = base.base_offset();
    assert_eq!(address.size(), base.size());
    if a != b { return None; }
    Some(x.wrapping_sub(y) & (u128::MAX >> (128 - address.size() * 8)))
}

// 将 (base + inner) & -align 再加 outer 表示为 (base, inner, align-1, outer)。
// 对齐前的低位未知，不假定入口 RSP 已经对齐。常量的所有低位均已知。
pub(crate) fn aligned_address(address: &Rc<Expr>) -> (Option<&Rc<Expr>>, u128, u128, u128) {
    let (base, outer) = address.base_offset();
    let Some(node) = base else { return (None, 0, u128::MAX, outer); };
    let plain = (base, 0, 0, outer);
    let (input, cleared) = match node.as_ref() {
        Expr::Op { opcode: Opcode::IntAnd, args, size } => {
            let Some(k) = args[1].as_const() else { return plain };
            (&args[0], !k & (u128::MAX >> (128 - size * 8)))
        }
        // 写栈指针低字节时，SLEIGH 产生 concat(x[63:8], x[7:0] & 0xf0)。
        Expr::Concat { high, low } => {
            let Expr::Extract { value, offset, size } = high.as_ref() else { return plain };
            let Expr::Op { opcode: Opcode::IntAnd, args, size: low_size } = low.as_ref() else { return plain };
            let Expr::Extract { value: src, offset: 0, size: n } = args[0].as_ref() else { return plain };
            if n != low_size || offset != n || size + n != value.size() || src != value { return plain; }
            let Some(k) = args[1].as_const() else { return plain };
            (value, !k & (u128::MAX >> (128 - n * 8)))
        }
        _ => return plain,
    };
    if !cleared.wrapping_add(1).is_power_of_two() { return plain; }
    let (root, inner) = input.base_offset();
    (root, inner, cleared, outer)
}

/// 只有证明两个半开区间完全不交才返回 true。差值按目标地址宽度回绕。
pub(super) fn disjoint(a: &Rc<Expr>, len_a: usize, b: &Rc<Expr>, len_b: usize) -> bool {
    let mask = u128::MAX >> (128 - a.size() * 8);
    let (root_a, inner_a, align_a, outer_a) = aligned_address(a);
    let (root_b, inner_b, align_b, outer_b) = aligned_address(b);
    let (na, nb) = (len_a as u128, len_b as u128);
    // 两边共同已知的低位必须能重合。也覆盖对齐地址和绝对地址的比较。
    let common = align_a & align_b & mask;
    if (outer_a.wrapping_sub(outer_b) & common) >= nb && (outer_b.wrapping_sub(outer_a) & common) >= na {
        return true;
    }
    if root_a.is_none() || root_a != root_b { return false; }
    // 同一基址下，对齐最多让起点后退 align-1 字节。比较包含所有余数的两个区间。
    let x = inner_a.wrapping_add(outer_a);
    let y = inner_b.wrapping_add(outer_b);
    (x.wrapping_sub(y) & mask) >= align_a.saturating_add(nb)
        && (y.wrapping_sub(x) & mask) >= align_b.saturating_add(na)
}

fn select_alias(at: &Rc<Expr>, base: &Rc<Expr>, value: &Rc<Expr>, mut byte: Rc<Expr>) -> Rc<Expr> {
    for i in 0..value.size() {
        let address = base.add_offset(i as u128);
        if disjoint(at, 1, &address, 1) { continue; }
        let equal = Expr::op(Opcode::IntEqual, vec![at.clone(), address], 1).unwrap();
        byte = Expr::ite(equal, Expr::extract(value, i, 1), byte);
    }
    byte
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aligned_ranges_match_all_stack_residues() {
        // 在 8 位环形地址空间上枚举原始地址，独立检查区间判据，包括越过 0xff。
        let sp = Rc::new(Expr::Input(Varnode::new(SpaceId::from(2usize), 0, 1)));
        let aligned = Expr::op(Opcode::IntAnd, vec![sp.add_offset(0xf8), Expr::constant(0xf0, 1)], 1).unwrap();
        for (na, nb) in [(1, 1), (4, 8), (8, 1), (8, 8)] {
            for offset in 0..=255u8 {
                let slot = aligned.add_offset(offset as u128);
                let overlap = (0..=255u8).any(|s| {
                    let start = (s.wrapping_sub(8) & 0xf0).wrapping_add(offset);
                    (0..na).any(|i| (0..nb).any(|j| s.wrapping_add(i as u8) == start.wrapping_add(j as u8)))
                });
                assert_eq!(disjoint(&sp, na, &slot, nb), !overlap, "offset={offset}, na={na}, nb={nb}");
                assert_eq!(disjoint(&slot, nb, &sp, na), !overlap);
            }
        }
        let end = aligned.add_offset(0xfc);
        assert!(disjoint(&end, 4, &Expr::constant(0, 1), 1));
        assert!(!disjoint(&end, 5, &Expr::constant(0, 1), 1));
    }
}
