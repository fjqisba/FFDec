use ffdec::{FFDec, FFDecParams, Protect};

fn main() {
    env_logger::Builder::new().filter_level(log::LevelFilter::Debug).format_timestamp_millis().init();

    let params = FFDecParams {
        protect: Protect::OLLVM,
        binary_path: "D:/Work/ACE/scan_000_key_27CEB35F.o".into(),
        image_base: None,
        // 自包含 ET_REL 的入口是 .text 节内偏移，0 是有效入口。
        entry_address: Some(0),
    };

    FFDec::new().Go(params);
}
