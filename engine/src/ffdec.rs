use std::path::PathBuf;
use crate::pe::Pe;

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
        let image = Pe::new(&params.binary_path).expect("PE 加载失败");
        let header = image.header().expect("PE 头部解析失败");
        let image_base = params.image_base.unwrap_or(header.image_base);
        let entry = params.entry_address.unwrap_or_else(|| image_base.checked_add(header.entry_rva as u64).expect("入口地址溢出"));
        // 参数中的基址仅用于分析地址计算，不对文件应用重定位。
        log::info!("架构：{}，PE{}，Machine={:#x}，分析基址={image_base:#x}，入口={entry:#x}", header.architecture(), if header.is_64 { "32+" } else { "32" }, header.machine);
        for section in image.sections().expect("PE 区段解析失败") {
            log::info!("区段 {}：RVA={:#x}，虚拟大小={:#x}，文件偏移={:#x}，文件大小={:#x}，属性={:#x}", section.name(), section.virtual_address, section.virtual_size, section.raw_offset, section.raw_size, section.characteristics);
        }
        self.image = Some(image);
    }
}
