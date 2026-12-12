use crate::{pcode::Varnode, symbolic::Expr};
use sleigh::SpaceId;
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
