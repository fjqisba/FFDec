//! FFDec 核心入口。
mod ffdec;
pub mod disasm;
pub mod pe;
pub mod pcode;
pub mod pcode_function;

pub use pcode_function::PcodeFunction;

pub use ffdec::{FFDec, FFDecParams};
