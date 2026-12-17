use crate::pcode::{Opcode, Result, Varnode};
use sleigh::{CompiledSpec, SpaceId};
use std::{collections::HashMap, rc::Rc};

/// 与 Varnode 一致，宽度和切片偏移都按字节计。所有节点表示求值时的值。
#[derive(Debug, Eq)]
pub enum Expr {
    Const { value: u128, size: usize },
    Input(Varnode),
    /// 单比特标志的入口值。存储仍占一个字节，取值只能是 0 或 1。
    FlagInput(Varnode),
    /// 从未被本路径写过的初始内存读取。
    Memory { space: SpaceId, address: Rc<Expr>, size: usize },
    Op { opcode: Opcode, args: Vec<Rc<Expr>>, size: usize },
    Extract { value: Rc<Expr>, offset: usize, size: usize },
    Concat { high: Rc<Expr>, low: Rc<Expr> },
    Ite { condition: Rc<Expr>, yes: Rc<Expr>, no: Rc<Expr> },
}

fn mask(size: usize) -> u128 {
    if size >= 16 { u128::MAX } else { (1u128 << (8 * size)) - 1 }
}

fn signed(value: u128, size: usize) -> i128 {
    let shift = 128 - size * 8;
    ((value << shift) as i128) >> shift
}

impl Expr {
    /// 叶子深度为 0，共享节点只计算一次。深度不参与符号求值。
    pub fn depth(&self) -> usize {
        self.depth_in(&mut HashMap::new())
    }

    pub(crate) fn children<'a>(&'a self, mut visit: impl FnMut(&'a Expr)) {
        match self {
            Self::Const { .. } | Self::Input(_) | Self::FlagInput(_) => {}
            Self::Memory { address, .. } => visit(address),
            Self::Op { args, .. } => { for arg in args { visit(arg); } }
            Self::Extract { value, .. } => visit(value),
            Self::Concat { high, low } => { visit(high); visit(low); }
            Self::Ite { condition, yes, no } => { visit(condition); visit(yes); visit(no); }
        }
    }

    /// 显式后序遍历。指针仅在本次遍历中用作标识，不对整棵表达式递归求哈希。
    pub(super) fn depth_in(&self, depths: &mut HashMap<*const Expr, usize>) -> usize {
        let mut stack = vec![(self, false)];
        while let Some((node, visited)) = stack.pop() {
            let ptr = node as *const Expr;
            if depths.contains_key(&ptr) { continue; }
            if visited {
                let mut depth = 0;
                node.children(|child| depth = depth.max(depths[&(child as *const Expr)] + 1));
                depths.insert(ptr, depth);
            } else {
                stack.push((node, true));
                node.children(|child| stack.push((child, false)));
            }
        }
        depths[&(self as *const Expr)]
    }

    /// 错误消息不展开复杂子图。单个输入和内存等浅层目标仍直接显示。
    pub(crate) fn summary(&self, spec: &CompiledSpec) -> String {
        let depth = self.depth();
        if depth <= 1 { return self.format(spec); }
        let root = match self {
            Self::Op { opcode, .. } => format!("{opcode:?}"),
            Self::Ite { .. } => "ite".into(),
            Self::Memory { .. } => "memory".into(),
            Self::Concat { .. } => "concat".into(),
            Self::Extract { .. } => "extract".into(),
            _ => unreachable!(),
        };
        format!("{root} [depth={depth}]")
    }

    /// 共享子图只定义一次；非共享的小表达式仍以内联形式显示。
    pub fn format(&self, spec: &CompiledSpec) -> String {
        use std::{collections::HashSet, ptr};
        if matches!(self, Self::Input(_) | Self::FlagInput(_) | Self::Const { .. }) {
            return self.format_node(spec, |_| unreachable!());
        }
        let mut stack = vec![(self, false)];
        let mut refs = HashSet::new();
        let mut order = Vec::new();
        let mut seen = HashSet::new();
        while let Some((node, done)) = stack.pop() {
            if done {
                order.push(node);
            } else if !seen.insert(ptr::from_ref(node)) {
                if !matches!(node, Self::Input(_) | Self::FlagInput(_) | Self::Const { .. }) {
                    refs.insert(ptr::from_ref(node));
                }
            } else {
                stack.push((node, true));
                node.children(|child| stack.push((child, false)));
            }
        }
        let mut names: HashMap<*const Self, String> = HashMap::new();
        let mut lines = Vec::new();
        for node in order {
            let id = ptr::from_ref(node);
            let text = node.format_node(spec, |child| {
                let key = ptr::from_ref(child);
                if refs.contains(&key) || matches!(child, Self::Input(_) | Self::FlagInput(_) | Self::Const { .. }) {
                    names[&key].clone()
                } else {
                    names.remove(&key).unwrap()
                }
            });
            if refs.contains(&id) {
                let name = format!("e{}", lines.len());
                lines.push(format!("{name} = {text}"));
                names.insert(id, name);
            } else {
                names.insert(id, text);
            }
        }
        lines.insert(0, names.remove(&ptr::from_ref(self)).unwrap());
        lines.join("\n")
    }

    fn format_node(&self, spec: &CompiledSpec, mut show: impl FnMut(&Self) -> String) -> String {
        use Opcode::*;
        match self {
            Self::Const { value, .. } => format!("{value:#x}"),
            Self::Input(v) | Self::FlagInput(v) => format!("{}_init", register_name(spec, *v)),
            Self::Memory { space, address, size } => format!("{}_init[{}]", memory_name(spec, *space, *size), show(address)),
            Self::Extract { value, offset, size } => format!("{}[{}:{}]", show(value), (offset + size) * 8 - 1, offset * 8),
            Self::Concat { high, low } => format!("concat({}, {})", show(high), show(low)),
            Self::Ite { condition, yes, no } => format!("ite({}, {}, {})", show(condition), show(yes), show(no)),
            Self::Op { opcode: BoolNegate, args, .. } => format!("!{}", show(&args[0])),
            Self::Op { opcode, args, size } => {
                if *opcode == IntAdd && *size <= 16 && let Some(k) = args[1].as_const() && signed(k, *size) < 0 {
                    return format!("({} - {:#x})", show(&args[0]), signed(k, *size).unsigned_abs());
                }
                let symbol = match opcode {
                    IntAdd => "+", IntSub => "-", IntMult => "*", IntAnd => "&", IntOr => "|", IntXor => "^",
                    IntLeft => "<<", IntRight => ">>", IntSRight => "s>>", IntEqual => "==", IntNotEqual => "!=",
                    IntLess => "<", IntLessEqual => "<=", IntSLess => "s<", IntSLessEqual => "s<=",
                    BoolAnd => "&&", BoolOr => "||", BoolXor => "^^",
                    _ => {
                        let operands = args.iter().map(|a| show(a)).collect::<Vec<_>>().join(", ");
                        return format!("{opcode:?}{}({operands})", size * 8);
                    }
                };
                format!("({} {symbol} {})", show(&args[0]), show(&args[1]))
            }
        }
    }

    pub fn size(&self) -> usize {
        match self {
            Self::Input(v) | Self::FlagInput(v) => v.size,
            Self::Const { size, .. } | Self::Memory { size, .. } | Self::Op { size, .. } | Self::Extract { size, .. } => *size,
            Self::Concat { high, low } => high.size() + low.size(),
            Self::Ite { yes, .. } => yes.size(),
        }
    }

    pub fn constant(value: u128, size: usize) -> Rc<Self> {
        Rc::new(Self::Const { value: value & mask(size), size })
    }

    pub fn as_const(&self) -> Option<u128> {
        if let Self::Const { value, .. } = self { Some(*value) } else { None }
    }

    pub fn extract(value: &Rc<Self>, offset: usize, size: usize) -> Rc<Self> {
        assert!(size > 0 && offset + size <= value.size());
        if offset == 0 && size == value.size() { return value.clone(); }
        match value.as_ref() {
            Self::Const { value, .. } => Self::constant(if offset >= 16 { 0 } else { value >> (offset * 8) }, size),
            Self::Memory { space, address, .. } => Rc::new(Self::Memory { space: *space, address: address.add_offset(offset as u128), size }),
            Self::Extract { value, offset: start, .. } => Self::extract(value, start + offset, size),
            Self::Concat { high, low } => {
                if offset >= low.size() { return Self::extract(high, offset - low.size(), size); }
                if offset + size <= low.size() { return Self::extract(low, offset, size); }
                let n = low.size() - offset;
                Self::concat(Self::extract(high, 0, size - n), Self::extract(low, offset, n))
            }
            Self::Op { opcode: Opcode::IntZext | Opcode::IntSext, args, .. } if offset + size <= args[0].size() => {
                Self::extract(&args[0], offset, size)
            }
            Self::Op { opcode: Opcode::IntZext, args, .. } if offset >= args[0].size() => Self::constant(0, size),
            _ => Rc::new(Self::Extract { value: value.clone(), offset, size }),
        }
    }

    pub fn concat(high: Rc<Self>, low: Rc<Self>) -> Rc<Self> {
        let size = high.size() + low.size();
        if size <= 16 && let (Some(h), Some(l)) = (high.as_const(), low.as_const()) {
            return Self::constant((h << (8 * low.size())) | l, size);
        }
        // unique 按字节读回时，把连续的高位零合并为一次零扩展。
        if high.as_const() == Some(0) {
            let input = match low.as_ref() {
                Self::Op { opcode: Opcode::IntZext, args, .. } => args[0].clone(),
                _ => low,
            };
            return Rc::new(Self::Op { opcode: Opcode::IntZext, args: vec![input], size });
        }
        if let (Self::Memory { space: a, address: h, .. }, Self::Memory { space: b, address: l, .. }) = (high.as_ref(), low.as_ref())
            && a == b && *h == l.add_offset(low.size() as u128) {
            return Rc::new(Self::Memory { space: *a, address: l.clone(), size });
        }
        // 连续取出的几个字节还原成同一个输入，避免寄存器和栈值被拆碎。
        if let (Self::Extract { value: h, offset: a, .. }, Self::Extract { value: l, offset: b, .. }) = (high.as_ref(), low.as_ref())
            && a == &(b + low.size()) && h == l {
            return Self::extract(l, *b, size);
        }
        // 低字节被单独修改后，只合并其上方来自同一值的连续切片，保留低位运算。
        if let Self::Extract { value, offset, size: n } = high.as_ref()
            && let Self::Concat { high: prev, low: tail } = low.as_ref()
            && let Self::Extract { value: src, offset: start, size: len } = prev.as_ref()
            && *offset == start + len && value == src {
            return Self::concat(Self::extract(src, *start, len + n), tail.clone());
        }
        Rc::new(Self::Concat { high, low })
    }

    pub fn ite(condition: Rc<Self>, yes: Rc<Self>, no: Rc<Self>) -> Rc<Self> {
        assert_eq!(yes.size(), no.size());
        if let Some(c) = condition.as_const() { return if c == 0 { no } else { yes }; }
        if yes == no { return yes; }
        if let Self::Op { opcode: Opcode::BoolNegate, args, .. } = condition.as_ref() {
            return Self::ite(args[0].clone(), no, yes);
        }
        Rc::new(Self::Ite { condition, yes, no })
    }

    /// 判断当前路径是否包含临时量的定义条件。无法证明时不把临时量视为可用。
    pub(super) fn implies(&self, required: &Self) -> bool {
        if required.as_const() == Some(1) || self == required { return true; }
        if let Self::Op { opcode: Opcode::BoolAnd, args, .. } = self
            && args.iter().any(|arg| arg.implies(required)) { return true; }
        matches!(required, Self::Op { opcode: Opcode::BoolOr, args, .. } if args.iter().any(|arg| self.implies(arg)))
    }

    /// 把同一符号基址上的连续加减归一为 base + 固定位宽偏移。
    pub(super) fn base_offset(self: &Rc<Self>) -> (Option<&Rc<Self>>, u128) {
        match self.as_ref() {
            Self::Const { value, .. } => (None, *value),
            Self::Op { opcode: Opcode::IntAdd, args, .. } if args[1].as_const().is_some() => (Some(&args[0]), args[1].as_const().unwrap()),
            _ => (Some(self), 0),
        }
    }

    pub fn add_offset(self: &Rc<Self>, delta: u128) -> Rc<Self> {
        let size = self.size();
        let (base, old) = self.base_offset();
        let offset = old.wrapping_add(delta) & mask(size);
        let Some(base) = base else { return Self::constant(offset, size); };
        if offset == 0 { return base.clone(); }
        Rc::new(Self::Op { opcode: Opcode::IntAdd, args: vec![base.clone(), Self::constant(offset, size)], size })
    }

    /// 返回可能为 1 的位，只有掩码外的位才能断定为零。未知运算保守地保留全部位。
    fn possible_ones(&self) -> u128 {
        use Opcode::*;
        // 只访问影响掩码的输入。例如 ITE 无需追溯条件，比较结果也无需展开操作数。
        let mut masks = HashMap::new();
        let mut stack = Vec::new();
        let mut node = self;
        loop {
            let inputs = match node {
                Self::Ite { yes, no, .. } => [Some(yes), Some(no)],
                Self::Op { opcode: IntOr, args, .. } => [Some(&args[0]), Some(&args[1])],
                Self::Op { opcode: IntAnd | IntZext, args, .. } => [Some(&args[0]), None],
                Self::Op { opcode: IntLeft, args, .. } if args[1].as_const().is_some() => [Some(&args[0]), None],
                _ => [None, None],
            };
            if let Some(child) = inputs.into_iter().flatten().find(|v| !masks.contains_key(&Rc::as_ptr(v))) {
                stack.push(node);
                node = child;
                continue;
            }
            let bits = |v: &Rc<Self>| masks[&Rc::as_ptr(v)];
            let result = match node {
                Self::Const { value, .. } => *value,
                Self::FlagInput(_) => 1,
                Self::Op { opcode: IntEqual | IntNotEqual | IntLess | IntLessEqual | IntSLess | IntSLessEqual
                    | IntCarry | IntSCarry | IntSBorrow | BoolNegate | BoolAnd | BoolOr | BoolXor
                    | FloatEqual | FloatNotEqual | FloatLess | FloatLessEqual | FloatNan, .. } => 1,
                Self::Ite { yes, no, .. } => bits(yes) | bits(no),
                Self::Op { opcode: IntAnd, args, size } => args[1].as_const().unwrap_or_else(|| mask(*size)) & bits(&args[0]),
                Self::Op { opcode: IntOr, args, .. } => bits(&args[0]) | bits(&args[1]),
                Self::Op { opcode: IntZext, args, .. } => bits(&args[0]),
                Self::Op { opcode: IntLeft, args, size } if let Some(n) = args[1].as_const() => {
                    if n >= 128 { 0 } else { (bits(&args[0]) << n) & mask(*size) }
                }
                _ => mask(node.size()),
            };
            let Some(parent) = stack.pop() else { return result };
            masks.insert(std::ptr::from_ref(node), result);
            node = parent;
        }
    }

    /// 只折叠确实能按位求值的节点。超出原生整数宽度的运算保留原始 opcode 和宽度。
    pub fn op(opcode: Opcode, mut args: Vec<Rc<Self>>, size: usize) -> Result<Rc<Self>> {
        use Opcode::*;
        // 布尔运算先把一般字节归一到 0/1，再应用 x && 1 == x 等化简。
        if matches!(opcode, BoolNegate | BoolAnd | BoolOr | BoolXor) {
            for arg in &mut args {
                if arg.size() != 1 || arg.possible_ones() > 1 {
                    *arg = Self::op(IntNotEqual, vec![arg.clone(), Self::constant(0, arg.size())], 1)?;
                }
            }
        }
        let x = &args[0];
        let width = x.size();
        let bits = width * 8;
        match opcode {
            // POP_VSP 会将原栈指针写成 ~(~base + k)。同宽回绕下等价于 base - k。
            IntNegate if width == size && size <= 16
                && let Self::Op { opcode: IntAdd, args, .. } = x.as_ref()
                && let Some(k) = args[1].as_const()
                && let Self::Op { opcode: IntNegate, args: inner, size: n } = args[0].as_ref()
                && *n == size && inner[0].size() == size => return Ok(inner[0].add_offset(k.wrapping_neg())),
            IntNegate | Int2Comp | BoolNegate if let Self::Op { opcode: inner, args, size: inner_size } = x.as_ref()
                && *inner == opcode && *inner_size == size && args[0].size() == size => return Ok(args[0].clone()),
            Copy | Cast if size == width => return Ok(x.clone()),
            Copy | Cast => return Err("赋值两端宽度不同".into()),
            Piece => return Ok(Self::concat(x.clone(), args[1].clone())),
            SubPiece if let Some(offset) = args[1].as_const() => {
                let offset = usize::try_from(offset)?;
                if offset > width || size > width - offset { return Err("SUBPIECE 越界".into()); }
                return Ok(Self::extract(x, offset, size));
            }
            IntZext | IntSext if size == width => return Ok(x.clone()),
            _ => {}
        }
        if args.len() == 2 {
            if matches!(opcode, IntAdd | IntMult | IntXor | IntAnd | IntOr | BoolAnd | BoolOr | BoolXor | IntEqual | IntNotEqual)
                && args[0].as_const().is_some() && args[1].as_const().is_none() {
                args.swap(0, 1);
            }
            let (x, y) = (&args[0], &args[1]);
            // 仅对同宽整数应用恒等式。所有加减都按原位宽回绕，不引入额外的进位。
            if width == size && y.size() == size && size <= 16 {
                for (left, right) in [(x, y), (y, x)] {
                    let Self::Op { opcode: op, args: inner, .. } = left.as_ref() else { continue };
                    match (opcode, *op) {
                        (IntAdd | IntXor | IntOr, IntNegate) if inner[0] == *right => return Ok(Self::constant(mask(size), size)),
                        (IntAnd, IntNegate) | (IntAdd, Int2Comp) if inner[0] == *right => return Ok(Self::constant(0, size)),
                        (IntXor, IntXor) if inner[0] == *right => return Ok(inner[1].clone()),
                        (IntXor, IntXor) if inner[1] == *right => return Ok(inner[0].clone()),
                        (IntAdd, IntOr | IntXor) => {
                            // (a|b)+(a&b) 以及 (a^b)+2*(a&b) 均等于 a+b。
                            let and = if *op == IntOr { right } else {
                                match right.as_ref() {
                                    Self::Op { opcode: IntMult, args, .. } if args[1].as_const() == Some(2) => &args[0],
                                    Self::Op { opcode: IntLeft, args, .. } if args[1].as_const() == Some(1) => &args[0],
                                    _ => continue,
                                }
                            };
                            if let Self::Op { opcode: IntAnd, args: parts, .. } = and.as_ref()
                                && (inner == parts || (inner[0] == parts[1] && inner[1] == parts[0])) {
                                return Self::op(IntAdd, inner.clone(), size);
                            }
                        }
                        (IntOr, IntAnd) | (IntAnd, IntOr) => {
                            if inner.contains(right) { return Ok(right.clone()); }
                            // (x & y) | (x & ~y) = x，及其对偶式。
                            if let Self::Op { opcode: other, args: parts, .. } = right.as_ref() && other == op {
                                for i in 0..2 {
                                    if let Self::Op { opcode: IntNegate, args: inv, .. } = inner[i].as_ref()
                                        && ((inv[0] == parts[0] && inner[1-i] == parts[1]) ||
                                            (inv[0] == parts[1] && inner[1-i] == parts[0])) {
                                        return Ok(inner[1-i].clone());
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if matches!(opcode, BoolOr | BoolAnd)
                && (matches!(x.as_ref(), Self::Op { opcode: BoolNegate, args, .. } if args[0] == *y)
                || matches!(y.as_ref(), Self::Op { opcode: BoolNegate, args, .. } if args[0] == *x)) {
                return Ok(Self::constant((opcode == BoolOr) as u128, size));
            }
            // 仅在可以消去相同操作数时才比较整个表达式。
            match opcode {
                IntEqual | IntLessEqual | IntSLessEqual if x == y => return Ok(Self::constant(1, size)),
                IntXor | IntSub | BoolXor | IntNotEqual | IntLess | IntSLess | IntSBorrow if x == y => return Ok(Self::constant(0, size)),
                IntAnd | IntOr | BoolAnd | BoolOr if x == y => return Ok(x.clone()),
                _ => {}
            }
            if let Some(k) = y.as_const() {
                // 单比特值仍使用 P-code 的字节宽度，只有等宽时才能直接返回操作数。
                if width == 1 && size == 1 && matches!(opcode, IntEqual | IntNotEqual | IntXor | IntOr | IntLess)
                    && x.as_const().is_none() && x.possible_ones() == 1 {
                    match (opcode, k) {
                        (IntEqual, 1) | (IntNotEqual, 0) => return Ok(x.clone()),
                        (IntXor, 1) | (IntEqual, 0) | (IntNotEqual, 1) => return Self::op(BoolNegate, vec![x.clone()], 1),
                        (IntOr, 1) | (IntLess, 2..) => return Ok(Self::constant(1, 1)),
                        _ => {}
                    }
                }
                match opcode {
                    IntAdd | IntSub if size <= 16 => return Ok(x.add_offset(if opcode == IntSub { k.wrapping_neg() } else { k })),
                    IntMult | IntAnd | BoolAnd if k == 0 => return Ok(Self::constant(0, size)),
                    BoolAnd if k == 1 => return Ok(x.clone()),
                    BoolOr if k == 1 => return Ok(Self::constant(1, size)),
                    IntOr | IntXor | BoolOr | BoolXor | IntLeft | IntRight | IntSRight if k == 0 => return Ok(x.clone()),
                    IntMult | IntDiv | IntSDiv if k == 1 => return Ok(x.clone()),
                    IntAnd if size <= 16 && k == mask(size) => return Ok(x.clone()),
                    IntAnd if size <= 16 => {
                        // 掩码只命中 OR 的一侧时，另一侧与结果无关。
                        let possible = x.possible_ones();
                        if possible & k == 0 { return Ok(Self::constant(0, size)); }
                        if possible & !k == 0 { return Ok(x.clone()); }
                        if let Self::Op { opcode: IntOr, args, .. } = x.as_ref() {
                            for i in 0..2 {
                                if args[i].possible_ones() & k == 0 {
                                    return Self::op(IntAnd, vec![args[1 - i].clone(), y.clone()], size);
                                }
                            }
                        }
                    }
                    IntNotEqual | IntEqual if k == 0 && width <= 16 => {
                        // 与零比较时，只能消去不会移出有效位的左移。
                        if let Self::Op { opcode: op, args, .. } = x.as_ref()
                            && (*op == IntZext || (*op == IntLeft && args[1].as_const().is_some_and(|n|
                                n < bits as u128 && args[0].possible_ones() <= mask(width) >> n))) {
                            return Self::op(opcode, vec![args[0].clone(), Self::constant(0, args[0].size())], size);
                        }
                        if opcode == IntNotEqual && x.size() == size && x.possible_ones() <= 1 { return Ok(x.clone()); }
                    }
                    IntDiv | IntSDiv | IntRem | IntSRem if k == 0 => return Err("除数为零".into()),
                    _ => {}
                }
            }
        }

        if size <= 16 && args.iter().all(|a| a.size() <= 16 && a.as_const().is_some()) {
            let a = args[0].as_const().unwrap();
            let b = args.get(1).map_or(0, |arg| arg.as_const().unwrap());
            let sign = 1u128 << (bits - 1);
            let value = match opcode {
                IntZext => a,
                IntSext => signed(a, width) as u128,
                IntEqual => (a == b) as u128,
                IntNotEqual => (a != b) as u128,
                IntLess => (a < b) as u128,
                IntLessEqual => (a <= b) as u128,
                IntSLess => (signed(a, width) < signed(b, width)) as u128,
                IntSLessEqual => (signed(a, width) <= signed(b, width)) as u128,
                IntCarry => (a > mask(width) - b) as u128,
                IntSCarry => ((!(a ^ b) & (a ^ a.wrapping_add(b)) & sign) != 0) as u128,
                IntSBorrow => (((a ^ b) & (a ^ a.wrapping_sub(b)) & sign) != 0) as u128,
                Int2Comp => a.wrapping_neg(),
                IntNegate => !a,
                IntXor | BoolXor => a ^ b,
                IntAnd | BoolAnd => a & b,
                IntOr | BoolOr => a | b,
                BoolNegate => (a == 0) as u128,
                IntLeft => if b >= bits as u128 { 0 } else { a << b },
                IntRight => if b >= bits as u128 { 0 } else { a >> b },
                IntSRight => (signed(a, width) >> b.min(bits as u128 - 1)) as u128,
                IntMult => a.wrapping_mul(b),
                IntDiv => a / b,
                IntRem => a % b,
                IntSDiv => signed(a, width).wrapping_div(signed(b, width)) as u128,
                IntSRem => signed(a, width).wrapping_rem(signed(b, width)) as u128,
                PopCount => a.count_ones() as u128,
                LzCount => (a.leading_zeros() as usize - (128 - bits)) as u128,
                _ => return Ok(Rc::new(Self::Op { opcode, args, size })),
            };
            return Ok(Self::constant(value, size));
        }
        Ok(Rc::new(Self::Op { opcode, args, size }))
    }
}

pub(super) fn register_name(spec: &CompiledSpec, v: Varnode) -> String {
    if let Some(id) = spec.register_at(v) {
        return spec.registers().nth(usize::from(id)).unwrap().name().to_owned();
    }
    format!("reg[{}:{:#x}:{}]", usize::from(v.space), v.offset, v.size)
}

pub(super) fn memory_name(spec: &CompiledSpec, space: SpaceId, size: usize) -> String {
    if space == spec.default_space() { return format!("MEM{}", size * 8); }
    let name = spec.spaces().find(|s| s.id == space).unwrap();
    format!("{}{}", name.name().unwrap(), size * 8)
}
