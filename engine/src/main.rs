use ffdec::{FFDec, FFDecParams};
use std::{path::PathBuf, sync::Arc};

fn main() {
    // 全局日志只在进程入口初始化一次，RUST_LOG 可覆盖默认级别。
    env_logger::Builder::from_env(env_logger::Env::default().default_filter_or("debug"))
        .format_timestamp_millis()
        .init();

    log::info!("FFDec 启动");

    let params = FFDecParams {
        // 在这里配置实际工作目标；地址使用该镜像基址下的 VA。
        binary_path: PathBuf::from("D:/BIGAI/FFDec/temp_data/vmp_basic/release/vmp_basic.vmp.exe"),
        image_base: None,
        entry_address: Some(0x1400018D0),
    };

    let mut ffdec = FFDec::new();
    ffdec.Go(params);
}
