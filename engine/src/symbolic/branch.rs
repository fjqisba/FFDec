//! 在 Handler 分派处把位向量转为有序二元决策图。同一个输入位总是同一个变量，
//! 因而掩码、进位和 ITE 中对同一条件的多次引用不会产生不可能的组合。
use super::Expr;
use crate::{
    pcode::{Opcode, Varnode},
    pe::Pe,
};
use std::{collections::HashMap, rc::Rc};

// 0/1 为布尔常量；其它编号仅在一次求解中有效。按位交错排列不同输入，便于处理加减进位。
#[derive(Default)]
pub(super) struct Bits<'a> {
    // 纯位向量证明不依赖 PE；只有原来的分派分析允许读映像。
    image: Option<(&'a Pe, Varnode, sleigh::SpaceId)>,
    budget: Option<usize>,
    exhausted: bool,
    guard: usize,
    inputs: Vec<Varnode>,
    nodes: Vec<(usize, usize, usize)>,
    unique: HashMap<(usize, usize, usize), usize>,
    choices: HashMap<(usize, usize, usize), usize>,
    values: HashMap<*const Expr, Vec<usize>>,
}

impl Bits<'_> {
    pub(super) fn for_mba(budget: usize) -> Self {
        Self { guard: 1, budget: Some(budget), ..Self::default() }
    }

    // 仅 MBA 请求有预算。耗尽时整个实例失效，所有面向 MBA 的查询都必须返回 None。
    fn spend(&mut self) -> bool {
        if let Some(left) = &mut self.budget {
            if *left == 0 {
                self.exhausted = true;
                return false;
            }
            *left -= 1;
        }
        true
    }

    fn node(&mut self, var: usize, lo: usize, hi: usize) -> usize {
        if lo == hi {
            return lo;
        }
        let key = (var, lo, hi);
        if self.budget.is_some() && !self.unique.contains_key(&key) && !self.spend() { return 0; }
        *self.unique.entry(key).or_insert_with(|| {
            self.nodes.push(key);
            self.nodes.len() + 1
        })
    }

    fn select(&mut self, c: usize, t: usize, f: usize) -> usize {
        if c == 0 || t == f {
            return f;
        }
        if c == 1 {
            return t;
        }
        if t == 1 && f == 0 {
            return c;
        }
        if let Some(&result) = self.choices.get(&(c, t, f)) {
            return result;
        }
        if !self.spend() { return 0; }
        let parts = [c, t, f].map(|i| if i < 2 { (usize::MAX, i, i) } else { self.nodes[i - 2] });
        let var = parts.iter().map(|p| p.0).min().unwrap();
        let [a, b, d] = std::array::from_fn(|i| {
            let (v, lo, hi) = parts[i];
            if v == var {
                (lo, hi)
            } else {
                let id = [c, t, f][i];
                (id, id)
            }
        });
        let lo = self.select(a.0, b.0, d.0);
        let hi = self.select(a.1, b.1, d.1);
        let result = self.node(var, lo, hi);
        self.choices.insert((c, t, f), result);
        result
    }

    fn not(&mut self, x: usize) -> usize {
        self.select(x, 0, 1)
    }

    fn xor(&mut self, a: usize, b: usize) -> usize {
        let inv = self.not(b);
        self.select(a, inv, b)
    }

    // ITE、路径条件和布尔 P-code 都以整个值非零为真，而非只取最低位。
    fn nonzero(&mut self, bits: &[usize]) -> usize {
        bits.iter().fold(0, |acc, &bit| self.select(bit, 1, acc))
    }

    fn add(&mut self, a: &[usize], b: &[usize], sub: bool) -> (Vec<usize>, usize) {
        let mut carry = sub as usize;
        let result = a
            .iter()
            .zip(b)
            .map(|(&x, &y)| {
                let y = if sub { self.not(y) } else { y };
                let diff = self.xor(x, y);
                let bit = self.xor(diff, carry);
                carry = self.select(diff, carry, x);
                bit
            })
            .collect();
        (result, carry)
    }

    fn conditional_negate(&mut self, bits: Vec<usize>, sign: usize) -> Vec<usize> {
        if sign == 0 { return bits; }
        let (neg, _) = self.add(&vec![0; bits.len()], &bits, true);
        bits.iter().zip(neg).map(|(&x, y)| self.select(sign, y, x)).collect()
    }

    // 从最高位向下做恢复余数除法。多保留一位，避免比较前左移溢出。
    fn div_rem(&mut self, a: Vec<usize>, b: Vec<usize>, signed: bool, remainder: bool) -> Vec<usize> {
        let width = a.len();
        assert_eq!(width, b.len());
        let nonzero = self.nonzero(&b);
        let invalid = self.select(nonzero, 0, self.guard);
        if self.exhausted { return vec![0; width]; }
        assert_eq!(invalid, 0, "可行路径上存在除数为零");
        if self.image.is_none() && a==b {
            let mut result=vec![0; width];
            result[0]=usize::from(!remainder);
            return result;
        }
        let sa = if signed { a[width - 1] } else { 0 };
        let sb = if signed { b[width - 1] } else { 0 };
        let dividend = self.conditional_negate(a, sa);
        let mut divisor = self.conditional_negate(b, sb);
        divisor.push(0);
        let mut quotient = vec![0; width];
        let mut rem = vec![0; width + 1];
        for i in (0..width).rev() {
            rem.rotate_right(1);
            rem[0] = dividend[i];
            let (diff, no_borrow) = self.add(&rem, &divisor, true);
            quotient[i] = no_borrow;
            for (bit, sub) in rem.iter_mut().zip(diff) {
                *bit = self.select(no_borrow, sub, *bit);
            }
        }
        if remainder {
            rem.pop();
            self.conditional_negate(rem, sa)
        } else {
            let sign = self.xor(sa, sb);
            self.conditional_negate(quotient, sign)
        }
    }

    // updateIns 对符号地址可能生成数百层逐字节栈别名。这里只处理形如
    // ite(addr == stack_slot, ..., MEM_init[addr]) 的链，且必须证明每个可达地址只读。
    fn table(&mut self, value: &Expr) -> Option<Vec<usize>> {
        let (image, rsp, ram) = self.image?;
        let mut tail = value;
        let mut at = None;
        while let Expr::Ite { condition, no, .. } = tail {
            let Expr::Op { opcode: Opcode::IntEqual, args, .. } = condition.as_ref() else { return None };
            if at.is_some_and(|prev: &Rc<Expr>| prev != &args[0]) {
                return None;
            }
            let (root, _, _, _) = super::aligned_address(&args[1]);
            if !matches!(root.map(Rc::as_ref), Some(Expr::Input(reg)) if *reg == rsp) {
                return None;
            }
            at = Some(&args[0]);
            tail = no;
        }
        let Expr::Memory { address, size, space } = tail else { return None };
        if *space != ram || at.is_some_and(|prev| prev != address) {
            return None;
        }
        let bits = self.bits(address);
        let mut result = vec![0; size * 8];
        for (va, g) in self.split(&bits, self.guard) {
            let bytes = image
                .readonly_data_at_va(va, *size)
                .unwrap()
                .unwrap_or_else(|| panic!("分派读表地址 {va:#x} 不在只读映像内"));
            for (i, bit) in result.iter_mut().enumerate() {
                if bytes[i / 8] & (1 << (i % 8)) != 0 {
                    *bit = self.select(g, 1, *bit);
                }
            }
        }
        Some(result)
    }

    fn bits(&mut self, value: &Expr) -> Vec<usize> {
        use Opcode::*;
        if let Some(v) = self.values.get(&(value as *const Expr)) {
            return v.clone();
        }
        let n = value.size() * 8;
        let result = match value {
            Expr::Const { value, .. } => (0..n).map(|i| if i < 128 { ((value >> i) & 1) as usize } else { 0 }).collect(),
            Expr::Input(reg) | Expr::FlagInput(reg) => {
                let input = self.inputs.iter().position(|r| r == reg).unwrap_or_else(|| {
                    self.inputs.push(*reg);
                    self.inputs.len() - 1
                });
                (0..n)
                    .map(|i| if i > 0 && matches!(value, Expr::FlagInput(_)) { 0 } else { self.node((i << 32) | input, 0, 1) })
                    .collect()
            }
            Expr::Extract { value, offset, .. } => self.bits(value)[offset * 8..offset * 8 + n].to_vec(),
            Expr::Concat { high, low } => {
                let mut bits = self.bits(low);
                bits.extend(self.bits(high));
                bits
            }
            Expr::Ite { .. } | Expr::Memory { .. } if let Some(table) = self.table(value) => table,
            Expr::Ite { condition, yes, no } => {
                let condition = self.bits(condition);
                let c = self.nonzero(&condition);
                if c < 2 { return self.bits(if c == 1 { yes } else { no }); }
                let (t, f) = (self.bits(yes), self.bits(no));
                (0..n).map(|i| self.select(c, t[i], f[i])).collect()
            }
            Expr::Memory { .. } => panic!("分派表达式依赖尚未解析的内存"),
            // 对乘积只取最低位时无需构建整个乘法器。模 2 的乘法即与运算。
            Expr::Op { opcode: IntAnd, args, .. } if self.image.is_none() && args[1].as_const() == Some(1)
                && let Expr::Op { opcode: IntMult, args: factors, .. } = args[0].as_ref() => {
                let x = self.bits(&factors[0])[0];
                let y = self.bits(&factors[1])[0];
                let mut out = vec![0; n];
                out[0] = self.select(x, y, 0);
                out
            }
            Expr::Op { opcode, args, .. } => {
                let mut a = self.bits(&args[0]);
                let b = args.get(1).map(|v| self.bits(v)).unwrap_or_default();
                let flag = |v| {
                    let mut out = vec![0; n];
                    out[0] = v;
                    out
                };
                match opcode {
                    IntZext | IntSext => {
                        a.resize(n, if *opcode == IntSext { *a.last().unwrap() } else { 0 });
                        a
                    }
                    IntNegate => a.into_iter().map(|v| self.not(v)).collect(),
                    BoolNegate => {
                        let bit = self.nonzero(&a);
                        flag(self.not(bit))
                    }
                    BoolAnd | BoolOr | BoolXor => {
                        let (x, y) = (self.nonzero(&a), self.nonzero(&b));
                        flag(match opcode {
                            BoolAnd => self.select(x, y, 0),
                            BoolOr => self.select(x, 1, y),
                            _ => self.xor(x, y),
                        })
                    }
                    Int2Comp => self.add(&vec![0; n], &a, true).0,
                    IntAnd => (0..n).map(|i| self.select(a[i], b[i], 0)).collect(),
                    IntOr => (0..n).map(|i| self.select(a[i], 1, b[i])).collect(),
                    IntXor => (0..n).map(|i| self.xor(a[i], b[i])).collect(),
                    IntAdd | IntSub => self.add(&a, &b, *opcode == IntSub).0,
                    IntDiv | IntSDiv | IntRem | IntSRem => {
                        self.div_rem(a, b, matches!(opcode, IntSDiv | IntSRem), matches!(opcode, IntRem | IntSRem))
                    }
                    PopCount | LzCount => {
                        let mut count = vec![0; n];
                        let mut leading = 1;
                        for bit in a.into_iter().rev() {
                            let mut carry = if *opcode == LzCount {
                                leading = self.select(bit, 0, leading);
                                leading
                            } else { bit };
                            for out in &mut count {
                                if carry == 0 { break; }
                                let old = *out;
                                *out = self.xor(old, carry);
                                carry = self.select(old, carry, 0);
                            }
                        }
                        count
                    }
                    IntMult => {
                        let mut product = vec![0; n];
                        for (i, &bit) in b.iter().enumerate() {
                            if bit == 0 {
                                continue;
                            }
                            let mut row = vec![0; n];
                            for j in i..n {
                                row[j] = self.select(bit, a[j - i], 0);
                            }
                            product = self.add(&product, &row, false).0;
                        }
                        product
                    }
                    IntLeft | IntRight | IntSRight => {
                        let fill = if *opcode == IntSRight { a[n - 1] } else { 0 };
                        let mut shift = 1;
                        for bit in b {
                            if bit != 0 {
                                for j in 0..n {
                                    let i = if *opcode == IntLeft { n - 1 - j } else { j };
                                    let src = if *opcode == IntLeft { i.wrapping_sub(shift) } else { i + shift };
                                    a[i] = self.select(bit, a.get(src).copied().unwrap_or(fill), a[i]);
                                }
                            }
                            shift = (shift * 2).min(n);
                        }
                        a
                    }
                    IntEqual | IntNotEqual => {
                        let mut equal = 1;
                        for (&x, &y) in a.iter().zip(&b) {
                            let diff = self.xor(x, y);
                            equal = self.select(diff, 0, equal);
                        }
                        flag(if *opcode == IntEqual { equal } else { self.not(equal) })
                    }
                    IntLess | IntLessEqual | IntSLess | IntSLessEqual => {
                        let mut less = matches!(opcode, IntLessEqual | IntSLessEqual) as usize;
                        for (i, (&x, &y)) in a.iter().zip(&b).enumerate() {
                            let diff = self.xor(x, y);
                            let signed = i + 1 == a.len() && matches!(opcode, IntSLess | IntSLessEqual);
                            less = self.select(diff, if signed { x } else { y }, less);
                        }
                        flag(less)
                    }
                    IntCarry => flag(self.add(&a, &b, false).1),
                    IntSCarry | IntSBorrow => {
                        let (sum, _) = self.add(&a, &b, *opcode == IntSBorrow);
                        let i = a.len() - 1;
                        let diff = self.xor(a[i], b[i]);
                        let changed = self.xor(sum[i], a[i]);
                        flag(if *opcode == IntSBorrow { self.select(diff, changed, 0) } else { self.select(diff, 0, changed) })
                    }
                    _ => panic!("分派条件暂不支持 {opcode:?}"),
                }
            }
        };
        self.values.insert(value, result.clone());
        result
    }

    // 以下操作只在一次 MBA 请求内共享 BDD 变量序。临时候选释放前清除指针索引。
    pub(super) fn mba_guard(&mut self, condition: &Expr) -> Option<bool> {
        let bits = self.bits(condition);
        self.guard = self.nonzero(&bits);
        self.values.clear();
        (!self.exhausted).then_some(self.guard != 0)
    }

    pub(super) fn mba_nonzero(&mut self, value: &Expr) -> Option<bool> {
        let bits = self.bits(value);
        self.values.clear();
        let nonzero = self.nonzero(&bits);
        let invalid = self.select(nonzero, 0, self.guard);
        (!self.exhausted).then_some(invalid == 0)
    }

    pub(super) fn mba_value(&mut self, expr: &Expr) -> Option<Vec<usize>> {
        if self.exhausted { return None; }
        let bits = self.bits(expr);
        self.values.clear();
        let result = bits.into_iter().map(|b| self.select(self.guard, b, 0)).collect();
        (!self.exhausted).then_some(result)
    }

    // 至多两种输出：所有非常量位必须是同一谓词或其补集。返回条件及其两个实际字值。
    pub(super) fn mba_choice(&mut self, bits: &[usize]) -> Option<(usize, u64, u64)> {
        let p = *bits.iter().find(|&&b| b != 0 && b != self.guard).unwrap_or(&0);
        let inv = self.select(p, 0, self.guard);
        let (mut yes, mut no) = (0, 0);
        for (i, &b) in bits.iter().enumerate() {
            if b == 0 { continue; }
            if b != self.guard && b != p && b != inv { return None; }
            if b == self.guard || b == p { yes |= 1 << i; }
            if b == self.guard || b == inv { no |= 1 << i; }
        }
        (!self.exhausted).then_some((p, yes, no))
    }

    // 从高位到低位逐个求可行边界，直接推导比较阈值，不枚举整个输入域。
    pub(super) fn mba_bounds(&mut self, atom: &[usize], pred: usize) -> Option<[u64; 4]> {
        let inv = self.select(pred, 0, self.guard);
        let mut bounds = [0; 4];
        for (out, (mut g, high)) in bounds.iter_mut().zip([(pred,false),(pred,true),(inv,false),(inv,true)]) {
            for (i, &bit) in atom.iter().enumerate().rev() {
                let preferred = if high { self.select(bit, g, 0) } else { self.select(bit, 0, g) };
                if preferred != 0 { g = preferred; }
                if high == (preferred != 0) { *out |= 1 << i; }
            }
        }
        (!self.exhausted).then_some(bounds)
    }

    // 按输出位划分可行路径，不枚举输入空间。相同结果对应的输入自动归入同一组。
    fn split(&mut self, bits: &[usize], guard: usize) -> Vec<(u64, usize)> {
        // 在展开前证明地址落在镜像内，未约束的寄存器不能当作跳转表索引枚举。
        assert_eq!(bits.len(), 64);
        let h = self.image.unwrap().0.header().unwrap();
        let mut below = |bound: u64| {
            let mut less = 0;
            for (i, &b) in bits.iter().enumerate() {
                less = if bound & (1 << i) == 0 { self.select(b, 0, less) } else { self.select(b, less, 1) };
            }
            less
        };
        let (lo, hi) = (below(h.image_base), below(h.image_base + u64::from(h.size_of_image)));
        let inside = self.select(lo, 0, hi);
        assert_eq!(self.select(inside, 0, guard), 0, "路径条件无法约束分派地址到镜像内");
        let mut values = vec![(0, guard)];
        for (i, &bit) in bits.iter().enumerate().rev() {
            let mut next = Vec::new();
            for (v, g) in values {
                let lo = self.select(bit, 0, g);
                let hi = self.select(bit, g, 0);
                if lo != 0 {
                    next.push((v, lo));
                }
                if hi != 0 {
                    next.push((v | 1u64 << i, hi));
                }
            }
            values = next;
        }
        values
    }

    // 将可达输入集合还原为原始寄存器上的谓词，避免后续 Handler 再解析读表别名。
    fn predicate(&self, id: usize, memo: &mut HashMap<usize, Rc<Expr>>) -> Rc<Expr> {
        if id < 2 {
            return Expr::constant(id as u128, 1);
        }
        if let Some(expr) = memo.get(&id) {
            return expr.clone();
        }
        let (var, lo, hi) = self.nodes[id - 2];
        let reg = self.inputs[var & 0xffff_ffff];
        let mask = Expr::constant(1 << (var >> 32), reg.size);
        let bit = Expr::op(Opcode::IntAnd, vec![Rc::new(Expr::Input(reg)), mask], reg.size).unwrap();
        let test = Expr::op(Opcode::IntNotEqual, vec![bit, Expr::constant(0, reg.size)], 1).unwrap();
        let expr = Expr::ite(test, self.predicate(hi, memo), self.predicate(lo, memo));
        memo.insert(id, expr.clone());
        expr
    }
}

impl Expr {
    /// 输出条件已经包含父路径约束。相同目标的多个 case 共用一个谓词。
    pub(crate) fn branch_targets(
        &self,
        path: Option<&Rc<Self>>,
        image: &Pe,
        rsp: Varnode,
        ram: sleigh::SpaceId,
    ) -> Vec<(u64, Rc<Self>)> {
        let mut solver = Bits {
            image: Some((image, rsp, ram)),
            guard: 1,
            ..Bits::default()
        };
        if let Some(path) = path {
            let bits = solver.bits(path);
            solver.guard = solver.nonzero(&bits);
            if solver.guard == 0 { return Vec::new(); }
        }
        let value = solver.bits(self);
        let mut memo = HashMap::new();
        solver.split(&value, solver.guard).into_iter().map(|(v, g)| (v, solver.predicate(g, &mut memo))).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitwise_rewrites_preserve_wrapping_sums() {
        use Opcode::*;
        let image = Pe::new(std::env::current_exe().unwrap()).unwrap();
        let space = sleigh::SpaceId::from(2usize);
        let mut solver = Bits {
            image: Some((&image, Varnode::new(space, 24, 8), sleigh::SpaceId::from(1usize))), guard: 1,
            ..Bits::default()
        };
        let x = Rc::new(Expr::Input(Varnode::new(space, 0, 1)));
        let y = Rc::new(Expr::Input(Varnode::new(space, 1, 1)));
        let op = |opcode, a: &Rc<Expr>, b: &Rc<Expr>| Expr::op(opcode, vec![a.clone(), b.clone()], 1).unwrap();
        let not_y = Expr::op(IntNegate, vec![y.clone()], 1).unwrap();
        let and = op(IntAnd, &y, &x);
        let or = op(IntOr, &x, &y);
        let xor = op(IntXor, &x, &y);
        let sum = op(IntAdd, &x, &y);
        let doubled = op(IntLeft, &and, &Expr::constant(1,1));
        let cases = [
            (IntAdd, &or, and.clone(), &sum),
            (IntAdd, &xor, doubled, &sum),
            (IntOr, &and, op(IntAnd, &x, &not_y), &x),
            (IntAnd, &or, op(IntOr, &not_y, &x), &x),
            (IntXor, &xor, y.clone(), &x),
        ];
        // 原式绕过化简器构造，逐位比较决策图，覆盖所有输入以及溢出。
        for (opcode, a, b, expected) in cases {
            let raw = Expr::Op { opcode, args: vec![a.clone(), b.clone()], size: 1 };
            let reduced = op(opcode, a, &b);
            assert_eq!(&reduced, expected);
            assert_eq!(op(opcode, &b, a), reduced);
            solver.values.clear();
            assert_eq!(solver.bits(&raw), solver.bits(&reduced));
        }
        // 互补的变量不一致时不允许消项。
        assert_ne!(op(IntOr, &and, &op(IntAnd, &y, &not_y)), x);
    }

    #[test]
    fn byte_operations_match_native_arithmetic() {
        use Opcode::*;
        let image = Pe::new(std::env::current_exe().unwrap()).unwrap();
        let reg = |offset| Varnode::new(sleigh::SpaceId::from(2usize), offset, 1);
        let x = Rc::new(Expr::Input(reg(0)));
        let y = Rc::new(Expr::Input(reg(1)));
        let mut solver = Bits {
            image: Some((&image, reg(2), sleigh::SpaceId::from(1usize))), guard: 1,
            ..Bits::default()
        };
        solver.bits(&x);
        let divisor = solver.bits(&y);
        solver.guard = solver.nonzero(&divisor);
        // 同时持有所有被求值的节点，保证求解器记录的 DAG 地址在本次测试中一直有效。
        let expressions = [IntDiv, IntRem, IntSDiv, IntSRem, PopCount, LzCount].map(|op| {
            let args = if matches!(op, PopCount | LzCount) { vec![x.clone()] } else { vec![x.clone(), y.clone()] };
            Expr::op(op, args, 1).unwrap()
        });
        let results = expressions.each_ref().map(|e| solver.bits(e));
        for a in 0..=255u8 {
            for b in 1..=255u8 {
                let expected = [a / b, a % b, (a as i8).wrapping_div(b as i8) as u8, (a as i8).wrapping_rem(b as i8) as u8,
                    a.count_ones() as u8, a.leading_zeros() as u8];
                let actual = results.each_ref().map(|bits| {
                    let mut value = 0u8;
                    for (i, &root) in bits.iter().enumerate() {
                        let mut id = root;
                        while id >= 2 {
                            let (var, lo, hi) = solver.nodes[id-2];
                            let input = [a,b][var & 0xffff_ffff];
                            id = if input & (1 << (var >> 32)) != 0 { hi } else { lo };
                        }
                        value |= (id as u8) << i;
                    }
                    value
                });
                assert_eq!(actual, expected, "a={a}, b={b}");
            }
        }
    }
}
