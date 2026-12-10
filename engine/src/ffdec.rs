use std::path::PathBuf;
use std::rc::Rc;
use crate::pe::Pe;
use crate::disasm;
use crate::pcode::PcodeLifter;
use crate::PcodeFunction;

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
    /// 当前工作的 PE 文件，与函数共享同一对象。
    pub image: Option<Rc<Pe>>,
    /// 当前目标的 Capstone 引擎，直接提供原生解码和指令详情。
    pub disassembler: Option<Rc<capstone::Capstone>>,
    /// 纯 Rust SLEIGH 前端，独立生成 P-code。
    pub lifter: Option<Rc<PcodeLifter>>,
    /// 当前分析函数，入口由本次工作参数确定。
    pub function: Option<PcodeFunction>,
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
        self.function = None;
        self.image = None;
        self.disassembler = None;
        self.lifter = None;
        let image = Rc::new(Pe::new(&params.binary_path).expect("PE 加载失败"));
        let header = image.header().expect("PE 头部解析失败");
        let image_base = params.image_base.unwrap_or(header.image_base);
        let entry = params.entry_address.unwrap_or_else(|| image_base.checked_add(header.entry_rva as u64).expect("入口地址溢出"));
        let architecture = image.architecture(entry).expect("PE 架构识别失败");
        let disassembler = Rc::new(disasm::new(architecture).expect("Capstone 初始化失败"));
        log::info!("Capstone 解码模式：{architecture:?}");
        let lifter = Rc::new(PcodeLifter::new(architecture).expect("SLEIGH 初始化失败"));
        self.function = Some(PcodeFunction::new(entry, Rc::clone(&image), Rc::clone(&disassembler), Rc::clone(&lifter)));
        log::info!("创建 PcodeFunction，入口：{entry:#x}");
        self.function.as_mut().expect("PcodeFunction 尚未初始化").explore_cfg();
        self.disassembler = Some(disassembler);
        self.lifter = Some(lifter);
        self.image = Some(image);
    }
}
