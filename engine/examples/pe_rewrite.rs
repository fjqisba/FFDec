//! 用法：cargo run --example pe_rewrite -- <输入 PE> <输出 PE>
use ffdec::pe::Pe;
use std::{io, path::PathBuf};

fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    assert_eq!(args.len(), 2, "需要输入 PE 和输出 PE 路径");
    let input = PathBuf::from(&args[0]);
    let output = PathBuf::from(&args[1]);
    assert_ne!(std::path::absolute(&input)?, std::path::absolute(&output)?, "验证样例请使用不同的输出路径");
    let mut pe = Pe::new(&input)?;
    let original_count = pe.sections()?.len();
    println!("{}，{} 个区段", pe.header()?.architecture(), original_count);

    // 新增只读数据段，再扩展文件和虚拟空间，保留原有代码和 RVA。
    let index = pe.add_section(".fftest", b"FFDec PE rewrite", 0x40000040)?;
    pe.extend_section(index, 0x1800, 0x1800)?;
    let section = pe.sections()?.remove(index);
    pe.patch(section.raw_offset + 0x1000, b"extended")?;
    pe.write(&output)?;

    let written = Pe::new(&output)?;
    assert_eq!(written.sections()?.len(), original_count + 1);
    assert_eq!(&written.section_data(index)?[0x1000..0x1008], b"extended");
    println!("已保存并重新解析：{}", output.display());
    Ok(())
}
