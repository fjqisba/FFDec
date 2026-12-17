use ffdec::{FFDec, FFDecParams};
use std::path::{Path, PathBuf};

fn main() {
    // 全局日志只在进程入口初始化一次，固定使用 Debug 级别，不读取 RUST_LOG。
    env_logger::Builder::new()
        .filter_level(log::LevelFilter::Debug)
        .format_timestamp_millis()
        .init();

    log::info!("FFDec 启动");

    let params = FFDecParams {
        // 在这里配置实际工作目标；地址使用该镜像基址下的 VA。
        binary_path: PathBuf::from("D:/BIGAI/FFDec/temp_data/vmp_basic/release/vmp_basic.vmp.exe"),
        image_base: None,
        entry_address: Some(0x1400018D0),
    };
    let mut params = params;
    let mut return_bits = 32;
    let mut output = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().join("temp_data/decompile");
    let mut inputs = None;
    let mut args = std::env::args().skip(1);
    while let Some(flag) = args.next() {
        if flag == "--help" {
            println!("ffdec [--binary PE] [--entry 0xVA] [--return-bits 32|64] [--output DIR] [--inputs CSV]\nCSV 每行按 MIR 参数顺序提供十进制整数，无表头；输出 evaluation.csv。");
            return;
        }
        let value = args.next().expect("命令行选项缺少值");
        match flag.as_str() {
            "--binary" => params.binary_path = value.into(),
            "--entry" => params.entry_address = Some(u64::from_str_radix(value.trim_start_matches("0x"), 16).expect("非法入口地址")),
            "--return-bits" => return_bits = value.parse().expect("非法返回位宽"),
            "--output" => output = value.into(),
            "--inputs" => inputs = Some(PathBuf::from(value)),
            _ => panic!("未知选项 {flag}"),
        }
    }

    let mut ffdec = FFDec::new();
    ffdec.Go(params);
    let function = ffdec.function.as_ref().unwrap();
    let directory = output;
    std::fs::create_dir_all(&directory).expect("创建输出目录失败");
    let prefix = directory.join(format!("handler_cfg_{:X}", function.entry_address));
    let (dot, svg) = function.write_handler_cfg(prefix).expect("导出 Handler CFG 失败");
    log::info!("Handler CFG：{} 条虚拟指令，{}，{}", function.handler_cfg.len(), dot.display(), svg.display());
    // 当前样本返回 EAX。位宽来自函数签名，不能从恢复现场的 64 位 POP 推断。
    let mut ir = function.lift_mir(return_bits).expect("MIR Lift 失败");
    std::fs::write(directory.join("function.raw.mir"), ir.text()).unwrap();
    let original = ir.clone();
    let report = ir.optimize().expect("MIR 优化失败");
    std::fs::write(directory.join("function.mir"), ir.text()).unwrap();
    let hir = ir.lower_hir().expect("HIR 提升失败");
    std::fs::write(directory.join("function.c"), hir.to_c().expect("伪代码输出失败")).unwrap();
    std::fs::write(directory.join("passes.txt"), format!("{report:#?}\n")).unwrap();
    if let Some(path) = inputs {
        let text = std::fs::read_to_string(path).expect("读取输入失败");
        let widths: Vec<_> = ir.parameters.iter().filter_map(|p| if let ffdec::mir::Type::Bits(n) = ir.values[p.value.0].ty { Some(n) } else { None }).collect();
        let mut out = String::from("case,result\n");
        for (i,line) in text.lines().filter(|l| !l.trim().is_empty()).enumerate() {
            let values: Vec<u128> = line.split(',').map(|v| v.trim().parse().expect("CSV 非法整数")).collect();
            assert_eq!(values.len(), widths.len(), "CSV 参数数量错误");
            let values: Vec<_> = widths.iter().zip(values).map(|(n,v)| ffdec::mir::BitConst::new(*n,v)).collect();
            let before = original.evaluate(&values).expect("原始 MIR 执行失败");
            let result = ir.evaluate(&values).expect("优化 MIR 执行失败");
            assert_eq!(before,result,"优化改变了第 {i} 组结果");
            out += &format!("{i},{}\n",result.as_u128().expect("输出结果超过 u128"));
        }
        std::fs::write(directory.join("evaluation.csv"),out).unwrap();
    }
    log::info!("自研反编译完成：{report:?}，输出 {}", directory.join("function.c").display());
}
