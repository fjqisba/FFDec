use ffdec::{FFDec, FFDecParams, Protect};

fn main() {
    env_logger::Builder::new().filter_level(log::LevelFilter::Debug).format_timestamp_millis().init();

    let params = FFDecParams {
        protect: Protect::OLLVM,
        binary_path: "D:/Work/ACE/libtprt.so".into(),
        image_base: None,
        entry_address: Some(0x25D1C),
    };

    FFDec::new().Go(params);
}
