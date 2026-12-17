//! 从单个 Handler 的局部数据流和路径上的实际地址识别虚拟指令，不参与路径选择。
use super::PcodeFunction;
use crate::{Expr, StateKey, VM_CONTEXT, PcodeSymbolicExecutor, pcode::{Opcode, Varnode}, symbolic::distance};
use capstone::arch::{DetailsArchInsn, x86::{X86Insn, X86InsnDetail, X86OperandType, X86OpMem, X86Reg}};
use std::{collections::{HashMap, HashSet}, fmt, rc::Rc};

/// size 是数据字节数；例如 PUSH_SLOT.8 读取 1 字节，但占用 2 字节虚拟栈。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum HandlerSemantic {
    #[default]
    Unknown,
    PushSlot { offset: u64, size: usize },
    PopSlot { offset: u64, size: usize },
    PushImm { value: u64, size: usize },
    PushVsp,
    PopVsp,
    Add(usize),
    Mul(usize),
    IMul(usize),
    Div(usize),
    IDiv(usize),
    Nand(usize),
    Nor(usize),
    Shl(usize),
    Shr(usize),
    Shld(usize),
    Shrd(usize),
    Load(usize),
    Store(usize),
    PopVip,
    Dispatch,
    Exit,
}

impl fmt::Display for HandlerSemantic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use HandlerSemantic::*;
        let (op, size) = match *self {
            Unknown => return f.write_str("UNKNOWN"),
            Exit => return f.write_str("EXIT"),
            Dispatch => return f.write_str("DISPATCH"),
            PopVip => return f.write_str("POP_VIP"),
            PushVsp => return f.write_str("PUSH_VSP"),
            PopVsp => return f.write_str("POP_VSP"),
            PushSlot { offset, size } => return write!(f, "PUSH_SLOT.{} [frame+0x{offset:X}]", size * 8),
            PopSlot { offset, size } => return write!(f, "POP_SLOT.{} [frame+0x{offset:X}]", size * 8),
            PushImm { value, size } => return write!(f, "PUSH_IMM.{} 0x{value:X}", size * 8),
            Add(n) => ("ADD", n), Nand(n) => ("NAND", n), Nor(n) => ("NOR", n),
            Mul(n) => ("MUL", n), IMul(n) => ("IMUL", n),
            Div(n) => ("DIV", n), IDiv(n) => ("IDIV", n),
            Shl(n) => ("SHL", n), Shr(n) => ("SHR", n),
            Shld(n) => ("SHLD", n), Shrd(n) => ("SHRD", n),
            Load(n) => ("LOAD", n), Store(n) => ("STORE", n),
        };
        write!(f, "{op}.{}", size * 8)
    }
}

/// 识别 frame + 已解码的偏移。工作栈下方的 CALL 返回地址和临时写入不属于工作槽。
fn frame_offset(mem: X86OpMem, vm: &VM_CONTEXT, frame: &Rc<Expr>, cs: &capstone::Capstone, spec: &sleigh::CompiledSpec) -> Option<u64> {
    if mem.segment().0 == X86Reg::X86_REG_FS as u16 || mem.segment().0 == X86Reg::X86_REG_GS as u16 { return None; }
    let mut offset = mem.disp() as u64;
    let mut found = false;
    for (reg, scale) in [(mem.base(), 1), (mem.index(), mem.scale() as u64)] {
        if reg == capstone::RegId::INVALID_REG || reg.0 == X86Reg::X86_REG_RIZ as u16 || reg.0 == X86Reg::X86_REG_EIZ as u16 { continue; }
        let name = cs.reg_name(reg)?.to_ascii_uppercase();
        let node = spec.register_varnode(spec.register(&name)?.id)?;
        let value = vm.state_map.get(&StateKey::Register(node))?;
        if let Some(k) = value.as_const() {
            offset = offset.wrapping_add((k as u64).wrapping_mul(scale));
        } else {
            if found || scale != 1 || value.size() != frame.size() { return None; }
            offset = offset.wrapping_add(distance(value, frame)? as u64);
            found = true;
        }
    }
    let offset = if frame.size() == 4 { offset as i32 as i64 } else { offset as i64 };
    (found && offset >= 0).then_some(offset as u64)
}

impl PcodeFunction {
    /// 工作槽偏移来自实际路径，写入值的来源来自入口内存为空的局部符号执行。
    pub(super) fn memory_effect(&self, id: capstone::InsnId, x86: &X86InsnDetail, vm: &VM_CONTEXT,
        local: &HashMap<StateKey, Rc<Expr>>, (frame, vsp): (&Rc<Expr>, &Rc<Expr>), executor: &PcodeSymbolicExecutor) -> Option<HandlerSemantic> {
        use HandlerSemantic::*;
        if id.0 == X86Insn::X86_INS_LEA as u32 { return None; }
        let op = x86.operands().find(|op| matches!(op.op_type, X86OperandType::Mem(_)))?;
        let X86OperandType::Mem(mem) = op.op_type else { return None };
        let spec = self.lifter.specification();
        let size = usize::from(op.size);
        // 未对齐的 x86 工作栈与 VSP 共用 ESP_init 基址，栈顶读及压栈写不属于工作槽。
        let slot = frame_offset(mem, vm, frame, &self.disassembler, spec)
            .filter(|&off| distance(vsp, frame).is_none_or(|limit| {
                let end = off as u128 + size as u128;
                end < limit || end == limit && !op.access.is_some_and(|a| a.is_writable())
            }));
        if !op.access.is_some_and(|access| access.is_writable()) {
            return slot.map(|offset| PushSlot { offset, size });
        }
        if id.0 != X86Insn::X86_INS_MOV as u32 { return slot.map(|_| Unknown); }
        let X86OperandType::Reg(src) = x86.operands().nth(1)?.op_type else { return slot.map(|_| Unknown) };
        let name = self.disassembler.reg_name(src)?.to_ascii_uppercase();
        let reg = spec.register_varnode(spec.register(&name)?.id)?;
        let value = executor.read_register(local, spec, reg);
        let source = load_source(&value, spec.default_space());
        match slot {
            Some(offset) if source.as_ref() == Some(vsp) => Some(PopSlot { offset, size }),
            Some(_) => Some(Unknown),
            None if source == Some(vsp.add_offset(vsp.size() as u128)) => Some(Store(size)),
            None => None,
        }
    }

    // 同时用于取指流和工作槽。只接受已求值的偏移，不能忽略索引或扩展方式。
    pub(super) fn arm_address(&self, a: &capstone::arch::arm64::Arm64InsnDetail, vm: &VM_CONTEXT,
        executor: &PcodeSymbolicExecutor) -> Option<(Varnode, Rc<Expr>, Varnode)> {
        use capstone::arch::arm64::{Arm64Extender::*, Arm64OperandType::*, Arm64Shift};
        let spec = self.lifter.specification();
        let reg = |r| {
            let name = self.disassembler.reg_name(r)?;
            let name = match name.as_str() { "lr" => "x30", "fp" => "x29", n => n };
            spec.register_varnode(spec.register(name)?.id)
        };
        let mut ops = a.operands();
        let Reg(data) = ops.next()?.op_type else { return None };
        let addr = ops.next()?;
        let Mem(mem) = addr.op_type else { return None };
        let base = reg(mem.base())?;
        let mut offset = mem.disp() as u128;
        if mem.index() != capstone::RegId::INVALID_REG {
            let index = executor.read_register(&vm.state_map, spec, reg(mem.index())?).as_const()?;
            let index = match addr.ext {
                ARM64_EXT_INVALID | ARM64_EXT_UXTX | ARM64_EXT_SXTX => index,
                ARM64_EXT_UXTW => index as u32 as u128,
                ARM64_EXT_SXTW => index as i32 as u128,
                _ => return None,
            };
            let shift = match addr.shift { Arm64Shift::Invalid => 0, Arm64Shift::Lsl(n) => n, _ => return None };
            offset = offset.wrapping_add(index << shift);
        }
        let address = executor.read_register(&vm.state_map, spec, base).add_offset(offset);
        Some((base, address, reg(data)?))
    }

    pub(super) fn arm_memory_effect(&self, id: capstone::InsnId, a: &capstone::arch::arm64::Arm64InsnDetail, vm: &VM_CONTEXT,
        local: &HashMap<StateKey, Rc<Expr>>, (frame, vsp): (&Rc<Expr>, &Rc<Expr>), executor: &PcodeSymbolicExecutor) -> Option<HandlerSemantic> {
        use capstone::arch::arm64::Arm64Insn::*;
        if ![ARM64_INS_LDR, ARM64_INS_LDRH, ARM64_INS_LDRB, ARM64_INS_STR, ARM64_INS_STRH, ARM64_INS_STRB]
            .iter().any(|op| id.0 == *op as u32) { return None; }
        let spec = self.lifter.specification();
        let (_, address, data) = self.arm_address(a, vm, executor)?;
        let size = match id.0 {
            n if n == ARM64_INS_LDRB as u32 || n == ARM64_INS_STRB as u32 => 1,
            n if n == ARM64_INS_LDRH as u32 || n == ARM64_INS_STRH as u32 => 2,
            n if n == ARM64_INS_LDR as u32 || n == ARM64_INS_STR as u32 => data.size,
            _ => return None,
        };
        let offset = distance(&address, frame)? as u64;
        if offset as u128 + size as u128 > distance(vsp, frame)?.saturating_sub(vsp.size() as u128) { return None; }
        if [ARM64_INS_LDR, ARM64_INS_LDRH, ARM64_INS_LDRB].iter().any(|op| id.0 == *op as u32) {
            return Some(HandlerSemantic::PushSlot { offset, size });
        }
        let value = executor.read_register(local, spec, data);
        if load_source(&Expr::extract(&value, 0, size), spec.default_space()).as_ref() != Some(vsp) { return Some(HandlerSemantic::Unknown); }
        Some(HandlerSemantic::PopSlot { offset, size })
    }
}

// 局部内存字节可能被临时栈别名包成 ite(addr == other, byte, MEM[addr])。
// 只沿地址一致的别名链取来源；保留原始状态，由调用处另核实栈变化和实际访存。
fn load_source(value: &Rc<Expr>, ram: sleigh::SpaceId) -> Option<Rc<Expr>> {
    match value.as_ref() {
        Expr::Memory { space, address, .. } if *space == ram => Some(address.clone()),
        Expr::Concat { high, low } => {
            let base = load_source(low, ram)?;
            (load_source(high, ram)? == base.add_offset(low.size() as u128)).then_some(base)
        }
        Expr::Ite { .. } => {
            let mut tail = value;
            let mut at = None;
            while let Expr::Ite { condition, no, .. } = tail.as_ref() {
                let Expr::Op { opcode: Opcode::IntEqual, args, .. } = condition.as_ref() else { return None };
                if at.is_some_and(|a: &Rc<Expr>| *a != args[0]) { return None; }
                at = Some(&args[0]);
                tail = no;
            }
            let base = load_source(tail, ram)?;
            (at == Some(&base)).then_some(base)
        }
        _ => None,
    }
}

// 实际路径上已折成常量，局部表达式仍须能追到入口 VIP 附近的字节码读取。
pub(super) fn reads_stream(value: &Expr, vip: Varnode, ram: sleigh::SpaceId, step: i64) -> bool {
    let start = Rc::new(Expr::Input(vip));
    let mut stack = vec![value];
    let mut seen = HashSet::new();
    while let Some(node) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(node)) { continue; }
        if let Expr::Memory { address, size, space } = node && *space == ram && address.size() == vip.size
            && let Some(delta) = distance(address, &start) {
            let offset = if vip.size == 4 { delta as i32 as i64 } else { delta as i64 };
            if offset >= step.min(0) && offset <= step.max(0) - *size as i64 { return true; }
        }
        node.children(|child| stack.push(child));
    }
    false
}

fn unmask(value: &Rc<Expr>) -> Option<&Rc<Expr>> {
    match value.as_ref() {
        Expr::Op { opcode: Opcode::IntNegate, args, .. } => Some(&args[0]),
        Expr::Op { opcode: Opcode::IntXor, args, size } if args[1].as_const() == Some((1u128 << (size*8))-1) => Some(&args[0]),
        _ => None,
    }
}

fn unextend(value: &Rc<Expr>) -> &Rc<Expr> {
    match value.as_ref() {
        Expr::Op { opcode: Opcode::IntZext, args, .. } => &args[0],
        Expr::Extract { value: inner, offset: 0, size } if matches!(inner.as_ref(),
            Expr::Op { opcode: Opcode::IntZext, args, .. } if args[0].size() <= *size) => unextend(inner),
        _ => value,
    }
}

impl HandlerSemantic {
    // 两次写回必须来自同一宽运算。高位的扩展方式区分 MUL/IMUL，低位乘法本身无法区分。
    fn wide_result(first: &Rc<Expr>, second: &Rc<Expr>, vsp: &Rc<Expr>, delta: i64, ram: sleigh::SpaceId) -> Option<Self> {
        use Opcode::*;
        let n = first.size();
        if !matches!(n, 4 | 8) || second.size() != n { return None; }
        let input = |offset: usize| Rc::new(Expr::Memory { space: ram, address: vsp.add_offset(offset as u128), size: n });
        let (a, b) = (input(0), input(n));
        let wide = |op, args| Expr::op(op, args, n * 2).ok();
        let Expr::Extract { value, offset, .. } = first.as_ref() else { return None };
        let Expr::Op { opcode, args, size } = value.as_ref() else { return None };
        if *size != 2 * n { return None; }
        if *opcode == IntMult && delta == 0 && *offset == n {
            let Expr::Op { opcode: ext @ (IntSext | IntZext), .. } = args[0].as_ref() else { return None };
            let (x,y) = (wide(*ext, vec![a.clone()])?, wide(*ext, vec![b.clone()])?);
            if !((args[0] == x && args[1] == y) || (args[0] == y && args[1] == x)) { return None; }
            // SLEIGH 也可能独立计算低半部的截断乘积。
            if *second != Expr::extract(value, 0, n) && !matches!(second.as_ref(),
                Expr::Op { opcode: IntMult, args, .. } if (args[0] == a && args[1] == b) || (args[0] == b && args[1] == a)) {
                return None;
            }
            return Some(if *ext == IntSext { Self::IMul(n) } else { Self::Mul(n) });
        }
        // [高位, 低位, 除数] -> [余数, 商]，先验证输入顺序，再验证两个输出。
        if delta != n as i64 || *offset != 0 { return None; }
        let (div, ext, op) = match opcode {
            IntRem => (IntDiv, IntZext, Self::Div(n)),
            IntSRem => (IntSDiv, IntSext, Self::IDiv(n)),
            _ => return None,
        };
        let high = wide(IntZext, vec![a])?;
        let low = wide(IntZext, vec![b])?;
        let Expr::Op { opcode: IntOr, args: parts, .. } = args[0].as_ref() else { return None };
        let shifted = |part: &Rc<Expr>| matches!(part.as_ref(), Expr::Op { opcode: IntLeft, args, .. }
            if args[0] == high && args[1].as_const() == Some((n * 8) as u128));
        if !((shifted(&parts[0]) && parts[1] == low) || (shifted(&parts[1]) && parts[0] == low)) { return None; }
        if args[1] != wide(ext, vec![input(2 * n)])? { return None; }
        (*second == Expr::extract(&wide(div, args.clone())?, 0, n)).then_some(op)
    }

    // 两个相反方向的移位共用计数 c 与 bits-c；第二个输入必须来自下一个栈槽。
    fn double_shift(value: &Rc<Expr>, vsp: &Rc<Expr>, ram: sleigh::SpaceId) -> Option<Self> {
        use Opcode::*;
        let Expr::Op { opcode: IntOr, args, size: n } = value.as_ref() else { return None };
        let n = *n;
        let bits = (8 * n) as u128;
        for (left, right) in [(&args[0], &args[1]), (&args[1], &args[0])] {
            let Expr::Op { opcode: op @ (IntLeft | IntRight), args: a, .. } = left.as_ref() else { continue };
            let Expr::Op { opcode: other, args: b, .. } = right.as_ref() else { continue };
            if !matches!((op,other), (IntLeft,IntRight) | (IntRight,IntLeft)) { continue; }
            let Expr::Op { opcode: IntSub, args: rest, .. } = b[1].as_ref() else { continue };
            if rest[0].as_const() != Some(bits) || rest[1] != a[1] { continue; }
            let Expr::Op { opcode: IntAnd, args: count, .. } = unextend(&a[1]).as_ref() else { continue };
            if count[1].as_const() == Some(bits - 1) && count[0].size() == 1
                && load_source(&a[0], ram)? == *vsp && load_source(&b[0], ram)? == vsp.add_offset(n as u128)
                && load_source(&count[0], ram)? == vsp.add_offset(2 * n as u128) {
                return Some(if *op == IntLeft { Self::Shld(n) } else { Self::Shrd(n) });
            }
        }
        None
    }

    fn binary(value: &Rc<Expr>, vsp: &Rc<Expr>, delta: i64, ram: sleigh::SpaceId) -> Option<Self> {
        use Opcode::*;
        let value = unextend(value);
        let width = value.size();
        if !matches!(width, 1 | 2 | 4 | 8) { return None; }
        let inverted = unmask(value);
        let Expr::Op { opcode, args, .. } = inverted.unwrap_or(value).as_ref() else { return None };
        let [a,b] = args.as_slice() else { return None };
        let next = vsp.add_offset(width.max(2) as u128);
        if matches!(opcode, IntLeft | IntRight) && inverted.is_none() && delta == 2 {
            let count = unextend(b);
            let Expr::Op { opcode: IntAnd, args, .. } = count.as_ref() else { return None };
            // x86 从两字节槽读 CL，ARM64 用 LDRH 后零扩展；掩码只保留低 5/6 位。
            let source = unextend(&args[0]);
            if args[1].as_const()? != (if width == 8 { 63 } else { 31 }) || !matches!(source.size(), 1 | 2)
                || load_source(a, ram)? != *vsp || load_source(source, ram)? != next { return None; }
            return Some(if *opcode == IntLeft { Self::Shl(width) } else { Self::Shr(width) });
        }
        if delta != width.max(2) as i64 { return None; }
        // 同时接受 ~(a & b) 和 ~a | ~b 等德摩根等价形式。
        let (op, a, b) = match (opcode, inverted.is_some()) {
            (IntAdd, false) => (Self::Add(width), a, b),
            (IntAnd, true) => (Self::Nand(width), a, b),
            (IntOr, true) => (Self::Nor(width), a, b),
            (IntOr, false) => (Self::Nand(width), unmask(a)?, unmask(b)?),
            (IntAnd, false) => (Self::Nor(width), unmask(a)?, unmask(b)?),
            _ => return None,
        };
        let (x,y) = (load_source(a, ram)?, load_source(b, ram)?);
        ((x == *vsp && y == next) || (y == *vsp && x == next)).then_some(op)
    }

    pub(super) fn recognize(local: &HashMap<StateKey, Rc<Expr>>, vm: &VM_CONTEXT, vsp: &Rc<Expr>,
        (entry_ip, vip): (Varnode, &Rc<Expr>), memory_op: Option<Self>, ram: sleigh::SpaceId) -> Self {
        use HandlerSemantic::*;
        let Some(reg) = vm.vsp_reg else { return Unknown };
        let top = |v: &Rc<Expr>| v.size() == vsp.size() && load_source(v, ram).as_ref() == Some(vsp);
        let Some(ip) = vm.vip_reg else { return Unknown };
        let ip_key = StateKey::Register(ip);
        // POP_VIP 可同时轮转 VSP。必须核对栈顶来源，不能仅按分支数量推断。
        if memory_op.is_none() && local.get(&ip_key).is_some_and(top) {
            return if vm.stack_register(&vsp.add_offset(vsp.size() as u128)).is_some() { PopVip } else { Unknown };
        }
        let Some(out) = vm.state_map.get(&StateKey::Register(reg)) else { return Unknown };
        if memory_op.is_none() && local.get(&StateKey::Register(reg)).is_some_and(top) {
            return PopVsp;
        }
        let Some(delta) = distance(out, vsp).map(|d| if vsp.size() == 4 { d as i32 as i64 } else { d as i64 }) else { return Unknown };
        if let Some(op @ PopSlot { size, .. }) = memory_op {
            return if delta == size.max(2) as i64 { op } else { Unknown };
        }

        let mut result = None;
        for (key,value) in local {
            let StateKey::Memory { space, address, size } = key else { continue };
            if *space != ram { continue; }
            if memory_op == Some(Store(*size)) && top(address) && delta == vsp.size() as i64 + (*size).max(2) as i64 {
                return Store(*size);
            }
            if address != out { continue; }
            if result.is_some() { return Unknown; }
            result = Some((key,value));
        }
        let Some((key,value)) = result else {
            if memory_op.is_none() && delta == 0 && ip == entry_ip && let Some(ptr) = vm.state_map.get(&ip_key)
                && let (Some(a),Some(b)) = (ptr.as_const(), vip.as_const()) && a.abs_diff(b) == 4
                && local.iter().any(|(key,v)| matches!(key, StateKey::Register(r) if r.size == vsp.size())
                    && reads_stream(v, entry_ip, ram, a.wrapping_sub(b) as i64)) {
                return Dispatch;
            }
            return Unknown;
        };
        let size = value.size();
        if !matches!(size, 2 | 4 | 8) { return Unknown; }
        if delta == -(size as i64) {
            if let Some(PushSlot { offset, size: width }) = memory_op {
                if width.max(2) == size && unextend(value).size() == width && load_source(unextend(value),ram).is_some() {
                    return PushSlot { offset, size: width };
                }
            } else if memory_op.is_none() {
                if size == vsp.size() && value == vsp { return PushVsp; }
                if let Some(imm) = vm.state_map.get(key).and_then(|v| v.as_const())
                    && let (Some(a),Some(b)) = (vm.state_map.get(&ip_key).and_then(|v|v.as_const()),vip.as_const())
                    && matches!(a.abs_diff(b), 5 | 6 | 8 | 12)
                    && reads_stream(value, entry_ip, ram, a.wrapping_sub(b) as i64) {
                    return PushImm { value: imm as u64, size };
                }
            }
            return Unknown;
        }
        if memory_op.is_some() { return Unknown; }
        if matches!(size, 4 | 8) {
            if delta == (size + 2) as i64 && let Some(op) = Self::double_shift(value, vsp, ram) { return op; }
            if (delta == 0 || delta == size as i64)
                && let Some(second) = local.get(&StateKey::Memory { space: ram, address: out.add_offset(size as u128), size })
                && let Some(op) = Self::wide_result(value, second, vsp, delta, ram) { return op; }
        }
        // 字节间接读取零扩展到 2 字节的栈槽，槽宽不等于数据宽度。
        let loaded = unextend(value);
        if delta == vsp.size() as i64 - size as i64 && loaded.size().max(2) == size && load_source(loaded,ram).as_ref().is_some_and(top) {
            return Load(loaded.size());
        }
        Self::binary(value, vsp, delta, ram).unwrap_or(Unknown)
    }
}

