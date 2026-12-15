use crate::{pcode::{Opcode, Varnode}, symbolic::Expr};
use sleigh::{CompiledSpec, SpaceId};
use std::{collections::HashMap, rc::Rc};

/// 寄存器只保留根位置。内存地址是已经求值的表达式，size 以字节计。
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum StateKey {
    Register(Varnode),
    Memory { space: SpaceId, address: Rc<Expr>, size: usize },
}

/// 当前 VM 所处阶段，由上层探索逻辑决定何时切换。
#[allow(non_camel_case_types)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum VM_PHASE {
    /// 建立初始 VM 上下文。
    #[default]
    VM_INIT_CONTEXT,
    /// 执行 VM Handler。
    VM_HANDLER,
}

/// 一条探索路径的符号状态。unique 只在 updateIns 内有效。
#[allow(non_camel_case_types)]
#[derive(Debug, Default, Clone)]
pub struct VM_CONTEXT {
    pub state_map: HashMap<StateKey, Rc<Expr>>,
    /// 新建上下文从 VM_INIT_CONTEXT 开始。
    pub vm_phase: VM_PHASE,
    /// 虚拟指令指针所在寄存器，未唯一识别时为 None。
    pub vip_reg: Option<Varnode>,
    /// 当前路径的虚拟栈指针，随分派发生寄存器轮转。
    pub vsp_reg: Option<Varnode>,
    /// 从入口到当前任务的分支约束；无条件路径为 None。
    pub path_condition: Option<Rc<Expr>>,
}

impl VM_CONTEXT {
    const SAVED_GPRS: [&'static str; 15] = ["RAX", "RBX", "RCX", "RDX", "RSI", "RDI", "RBP", "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"];
    const SAVED_SLOTS: usize = Self::SAVED_GPRS.len() + 2;

    /// 初始化保存区起点即首个 Handler 的 VSP。
    pub(crate) fn saved_base(rsp: Varnode) -> Rc<Expr> {
        Rc::new(Expr::Input(rsp)).add_offset(((Self::SAVED_SLOTS * 8) as u128).wrapping_neg())
    }

    /// 同一栈地址可能同时保存在临时寄存器中，只有唯一匹配时才认定新角色。
    pub(crate) fn stack_register(&self, address: &Rc<Expr>) -> Option<Varnode> {
        let mut regs = self.state_map.iter().filter_map(|(key, value)| match key {
            StateKey::Register(reg) if reg.size == 8 && value == address => Some(*reg),
            _ => None,
        });
        let first = regs.next()?;
        regs.next().is_none().then_some(first)
    }

    /// 始终以父路径为基础约束当前分支，不能把兄弟分支的谓词串在一起。
    pub(crate) fn select_branch(&mut self, rip_reg: Varnode, (vip,rip): (u64,u64), condition: Option<&Rc<Expr>>) {
        let Some(condition) = condition else { return };
        let reg = self.vip_reg.unwrap();
        self.state_map.insert(StateKey::Register(reg), Expr::constant(vip as u128, reg.size));
        self.state_map.insert(StateKey::Register(rip_reg), Expr::constant(rip as u128, rip_reg.size));
        // branch_targets 已在父路径上求交，直接复用边谓词，避免再次叠加相同约束。
        self.path_condition = Some(condition.clone());
    }

    /// 初始化时的 4 字节取数。只认有效地址与某个通用寄存器一致的情况，排除辅助索引。
    pub fn init_vip(&self, spec: &CompiledSpec, cs: &capstone::Capstone, mem: capstone::arch::x86::X86OpMem) -> Option<(Varnode, u64)> {
        use capstone::arch::x86::X86Reg;
        if mem.segment() != capstone::RegId::INVALID_REG { return None; }
        let mut address = mem.disp() as u64;
        let mut operands = [None, None];
        for (i, (reg, scale)) in [(mem.base(), 1), (mem.index(), mem.scale() as u64)].into_iter().enumerate() {
            if reg == capstone::RegId::INVALID_REG || reg.0 == X86Reg::X86_REG_RIZ as u16 || reg.0 == X86Reg::X86_REG_EIZ as u16 { continue; }
            let name = cs.reg_name(reg)?.to_ascii_uppercase();
            if matches!(name.as_str(), "RSP" | "RIP") { return None; }
            let node = spec.register_varnode(spec.register(&name)?.id)?;
            if node.size != 8 { return None; }
            let value = u64::try_from(self.state_map.get(&StateKey::Register(node))?.as_const()?).ok()?;
            address = address.wrapping_add(value.wrapping_mul(scale));
            operands[i] = Some((node, value));
        }
        let mut candidates = operands.into_iter().flatten().filter(|&(_, value)| value == address);
        let vip = candidates.next()?;
        if candidates.next().is_some() { return None; }
        Some(vip)
    }

    /// 常量分派要求已观察到 VIP 取数；未折叠时仍可按原有分派表达式判断。
    pub fn is_init_complete(&self, spec: &CompiledSpec, target: Option<&Expr>) -> bool {
        let Some(target) = target else { return false };
        let Some(rsp) = spec.register("RSP").and_then(|r| spec.register_varnode(r.id)) else { return false };
        let Some(stack) = self.state_map.get(&StateKey::Register(rsp)) else { return false };
        match target {
            Expr::Const { size: 8, .. } if self.vip_reg.is_some() => {}
            Expr::Op { opcode: Opcode::IntAdd, args, size: 8 } => {
                let [delta, base] = args.as_slice() else { return false };
                if base.as_const().is_none() || !matches!(delta.as_ref(),
                    Expr::Op { opcode: Opcode::IntSext, args, size: 8 } if matches!(args.as_slice(), [v] if v.size() == 4)) {
                    return false;
                }
            }
            _ => return false,
        }

        // 保存区由 15 个通用寄存器、打包的条件标志和一个零槽组成。
        let regs = Self::SAVED_GPRS.map(|name| spec.register(name).and_then(|r| spec.register_varnode(r.id)));
        let initial = Rc::new(Expr::Input(rsp));
        let slots = Self::SAVED_SLOTS;
        let saved_base = Self::saved_base(rsp);
        // 有一个通用寄存器保留了旧栈保存区的起点，实际 RSP 已切到新的工作栈。
        let (root, inner, _, outer) = crate::symbolic::aligned_address(stack);
        let highest_offset = inner.wrapping_add(outer) as u64 as i64;
        if root != Some(&initial) || highest_offset >= -((slots * 8) as i64) { return false; }
        if !regs.iter().flatten().any(|&v| self.state_map.get(&StateKey::Register(v)) == Some(&saved_base)) {
            return false;
        }
        let mut saved = 0u16;
        let mut flags = false;
        let mut zero = false;
        for i in 0..slots {
            let address = saved_base.add_offset((i * 8) as u128);
            let key = StateKey::Memory { space: spec.default_space(), address, size: 8 };
            let Some(value) = self.state_map.get(&key) else { return false };
            match value.as_ref() {
                Expr::Input(v) => {
                    let Some(index) = regs.iter().position(|r| *r == Some(*v)) else { return false };
                    saved |= 1 << index;
                }
                Expr::Const { value: 0, .. } => zero = true,
                _ => flags = packed_entry_flags(spec, value),
            }
        }
        saved == (1 << regs.len()) - 1 && flags && zero
    }
}

/// 对照特殊 PUSHFQ 的打包顺序检查每个入口标志，避免把任意 OR 表达式当作标志槽。
fn packed_entry_flags(spec: &CompiledSpec, mut value: &Expr) -> bool {
    for (name, shift) in [("OF", 11), ("SF", 7), ("ZF", 6), ("PF", 2), ("CF", 0)] {
        let term = if shift == 0 {
            value
        } else {
            let Expr::Op { opcode: Opcode::IntOr, args, size: 8 } = value else { return false };
            value = &args[0];
            let Expr::Op { opcode: Opcode::IntLeft, args, size: 8 } = args[1].as_ref() else { return false };
            if args[1].as_const() != Some(shift) { return false; }
            &args[0]
        };
        let Expr::Op { opcode: Opcode::IntZext, args, size: 8 } = term else { return false };
        let Expr::FlagInput(v) = args[0].as_ref() else { return false };
        if spec.register(name).and_then(|r| spec.register_varnode(r.id)) != Some(*v) { return false; }
    }
    true
}
