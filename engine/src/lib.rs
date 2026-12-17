//! FFDec 核心入口。
mod ffdec;
pub mod disasm;
pub mod pe;
pub mod pcode;
pub mod pcode_function;
pub mod symbolic;
pub mod vm_context;
pub mod mir;
pub mod hir;

pub use pcode_function::{HandlerSemantic, PcodeFunction, VM_Handler};
pub use symbolic::{Expr, PcodeSymbolicExecutor};
pub use vm_context::{StateKey, VM_CONTEXT, VM_PHASE};

pub use ffdec::{FFDec, FFDecParams};
