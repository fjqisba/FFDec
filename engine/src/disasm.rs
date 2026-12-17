//! 统一初始化 Capstone；保留原生指令和结构化操作数接口。
use capstone::prelude::*;
pub use capstone;

/// ARM 与 Thumb 是不同的解码模式，调用方必须明确选择。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Architecture {
    Arm,
    Thumb,
    Arm64,
    X86,
    X64,
}

/// Windows/Android 目标均按小端解码；X64 使用 Intel 语法。
/// 单条用 disasm_count(bytes, address, 1)，连续解码用 disasm_all。
/// 默认不跳过无效字节；连续解码可能返回有效前缀，调用方需核对消费长度。
pub fn new(architecture: Architecture) -> CsResult<Capstone> {
    match architecture {
        Architecture::Arm => Capstone::new().arm().mode(arch::arm::ArchMode::Arm).endian(capstone::Endian::Little).detail(true).build(),
        Architecture::Thumb => Capstone::new().arm().mode(arch::arm::ArchMode::Thumb).endian(capstone::Endian::Little).detail(true).build(),
        Architecture::Arm64 => Capstone::new().arm64().mode(arch::arm64::ArchMode::Arm).endian(capstone::Endian::Little).detail(true).build(),
        Architecture::X86 | Architecture::X64 => {
            let mode = if architecture == Architecture::X86 { arch::x86::ArchMode::Mode32 } else { arch::x86::ArchMode::Mode64 };
            Capstone::new().x86().mode(mode).syntax(arch::x86::ArchSyntax::Intel).detail(true).build()
        }
    }
}

