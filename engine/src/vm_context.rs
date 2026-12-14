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
#[derive(Debug, Default)]
pub struct VM_CONTEXT {
    pub state_map: HashMap<StateKey, Rc<Expr>>,
    /// 新建上下文从 VM_INIT_CONTEXT 开始。
    pub vm_phase: VM_PHASE,
}

impl VM_CONTEXT {
    /// 当前 x64 样本的入口模板。只匹配状态与转移目标，不依赖指令地址、寄存器保存顺序或 eN 编号。
    pub fn is_init_complete(&self, spec: &CompiledSpec, target: Option<&Expr>) -> bool {
        let Some(target) = target else { return false };
        let Some(rsp) = spec.register("RSP").and_then(|r| spec.register_varnode(r.id)) else { return false };
        let Some(stack) = self.state_map.get(&StateKey::Register(rsp)) else { return false };
        // 分派目标为基址加符号扩展后的 32 位偏移。排除初始化过程中穿插的直接 CALL/JMP。
        let Expr::Op { opcode: Opcode::IntAdd, args, size: 8 } = target else { return false };
        let [delta, base] = args.as_slice() else { return false };
        if base.as_const().is_none() || !matches!(delta.as_ref(),
            Expr::Op { opcode: Opcode::IntSext, args, size: 8 } if matches!(args.as_slice(), [v] if v.size() == 4)) {
            return false;
        }

        // 保存区由 15 个通用寄存器、打包的条件标志和一个零槽组成。
        let names = ["RAX", "RBX", "RCX", "RDX", "RSI", "RDI", "RBP", "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"];
        let regs = names.map(|name| spec.register(name).and_then(|r| spec.register_varnode(r.id)));
        let initial = Rc::new(Expr::Input(rsp));
        let slots = names.len() + 2;
        let saved_base = initial.add_offset(((slots * 8) as u128).wrapping_neg());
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
        saved == (1 << names.len()) - 1 && flags && zero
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
