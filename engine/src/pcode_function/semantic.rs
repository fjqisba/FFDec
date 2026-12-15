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
    Add(usize),
    Nand(usize),
    Nor(usize),
    Shl(usize),
    Shr(usize),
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
            PushVsp => return f.write_str("PUSH_VSP.64"),
            PushSlot { offset, size } => return write!(f, "PUSH_SLOT.{} [frame+0x{offset:X}]", size * 8),
            PopSlot { offset, size } => return write!(f, "POP_SLOT.{} [frame+0x{offset:X}]", size * 8),
            PushImm { value, size } => return write!(f, "PUSH_IMM.{} 0x{value:X}", size * 8),
            Add(n) => ("ADD", n), Nand(n) => ("NAND", n), Nor(n) => ("NOR", n),
            Shl(n) => ("SHL", n), Shr(n) => ("SHR", n),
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
    (found && (offset as i64) >= 0).then_some(offset)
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
        let slot = frame_offset(mem, vm, frame, &self.disassembler, spec);
        let size = usize::from(op.size);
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
            None if source == Some(vsp.add_offset(8)) => Some(Store(size)),
            None => None,
        }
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
fn reads_stream(value: &Expr, vip: Varnode, ram: sleigh::SpaceId, step: i64) -> bool {
    let start = Rc::new(Expr::Input(vip));
    let mut stack = vec![value];
    let mut seen = HashSet::new();
    while let Some(node) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(node)) { continue; }
        if let Expr::Memory { address, size, space } = node && *space == ram && address.size() == vip.size
            && let Some(delta) = distance(address, &start) {
            let offset = delta as i64;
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
            if args[1].as_const()? != (if width == 8 { 63 } else { 31 }) || args[0].size() != 1
                || load_source(a, ram)? != *vsp || load_source(&args[0], ram)? != next { return None; }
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
        let top = |v: &Rc<Expr>| v.size() == 8 && load_source(v, ram).as_ref() == Some(vsp);
        let Some(ip) = vm.vip_reg else { return Unknown };
        let ip_key = StateKey::Register(ip);
        // POP_VIP 可同时轮转 VSP。必须核对栈顶来源，不能仅按分支数量推断。
        if memory_op.is_none() && local.get(&ip_key).is_some_and(top) {
            return if vm.stack_register(&vsp.add_offset(8)).is_some() { PopVip } else { Unknown };
        }
        let Some(out) = vm.state_map.get(&StateKey::Register(reg)) else { return Unknown };
        let Some(delta) = distance(out, vsp).map(|d| d as i64) else { return Unknown };
        if let Some(op @ PopSlot { size, .. }) = memory_op {
            return if delta == size.max(2) as i64 { op } else { Unknown };
        }

        let mut result = None;
        for (key,value) in local {
            let StateKey::Memory { space, address, size } = key else { continue };
            if *space != ram { continue; }
            if memory_op == Some(Store(*size)) && top(address) && delta == 8 + (*size).max(2) as i64 {
                return Store(*size);
            }
            if address != out { continue; }
            if result.is_some() { return Unknown; }
            result = Some((key,value));
        }
        let Some((key,value)) = result else {
            if memory_op.is_none() && delta == 0 && ip == entry_ip && let Some(ptr) = vm.state_map.get(&ip_key)
                && let (Some(a),Some(b)) = (ptr.as_const(), vip.as_const()) && a.abs_diff(b) == 4
                && local.iter().any(|(key,v)| matches!(key, StateKey::Register(r) if r.size == 8)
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
                if size == 8 && value == vsp { return PushVsp; }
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
        if delta == 8 - size as i64 && load_source(value,ram).as_ref().is_some_and(top) { return Load(size); }
        Self::binary(value, vsp, delta, ram).unwrap_or(Unknown)
    }
}

