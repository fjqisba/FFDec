use std::path::PathBuf;
use crate::pe::Pe;
use crate::disasm::{self, Architecture};
use crate::pcode::PcodeLifter;

/// 一次工作的目标参数，通过 Go 传入核心。
#[derive(Debug)]
pub struct FFDecParams {
    /// 目标二进制文件路径。
    pub binary_path: PathBuf,
    /// 镜像基址；None 表示未指定。
    pub image_base: Option<u64>,
    /// 入口绝对虚拟地址（VA）；None 表示未指定。
    pub entry_address: Option<u64>,
}

/// FFDec 核心，统一承接工作入口。
#[derive(Default)]
pub struct FFDec {
    /// 当前工作的 PE 文件；原始字节由 Pe 独占管理。
    pub image: Option<Pe>,
    /// 当前目标的 Capstone 引擎，直接提供原生解码和指令详情。
    pub disassembler: Option<capstone::Capstone>,
    /// 纯 Rust SLEIGH 前端，独立生成 P-code。
    pub lifter: Option<PcodeLifter>,
}

impl FFDec {
    pub fn new() -> Self {
        Self::default()
    }

    /// 接收本次工作目标；日志由 main 统一初始化。
    #[allow(non_snake_case)] // 沿用 NeREUS 的 Go 入口命名。
    pub fn Go(&mut self, params: FFDecParams) {
        log::info!("目标文件：{}", params.binary_path.display());
        log::debug!("镜像基址：{:x?}，入口地址：{:x?}", params.image_base, params.entry_address);
        self.image = None;
        self.disassembler = None;
        self.lifter = None;
        let image = Pe::new(&params.binary_path).expect("PE 加载失败");
        let header = image.header().expect("PE 头部解析失败");
        let image_base = params.image_base.unwrap_or(header.image_base);
        let entry = params.entry_address.unwrap_or_else(|| image_base.checked_add(header.entry_rva as u64).expect("入口地址溢出"));
        let architecture = match header.machine {
            0x8664 => Architecture::X64,
            0xaa64 => Architecture::Arm64,
            0x1c4 => Architecture::Thumb,
            0x1c0 if entry & 1 != 0 => Architecture::Thumb,
            0x1c0 => Architecture::Arm,
            machine => panic!("不支持的反汇编架构：Machine={machine:#x}"),
        };
        self.disassembler = Some(disasm::new(architecture).expect("Capstone 初始化失败"));
        log::info!("Capstone 解码模式：{architecture:?}");
        self.lifter = Some(PcodeLifter::new(architecture).expect("SLEIGH 初始化失败"));

        self.image = Some(image);
    }
}
