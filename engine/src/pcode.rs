//! SLEIGH 解码与标准 P-code 提升。特殊改写由 PcodeFunction 处理。
use crate::disasm::Architecture;
use std::path::Path;
use sha2::{Digest, Sha256};
mod text;
pub use sleigh::{ContextBytes, ContextDatabase, InstructionPcode, Opcode, PcodeOp, Varnode};
pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// 一条机器指令及其原始 P-code；unique 临时量只在这条指令内有效。
/// decoded 保留上下文效果，调用方可用 ContextDatabase::apply 显式接收。
pub struct LiftedInstruction<'spec, 'bytes> {
    pub decoded: sleigh::Instruction<'spec, 'bytes>,
    pub pcode: InstructionPcode,
}

/// 每个实例持有一份已编译规范，磁盘文件只用于省去重复编译。
pub struct PcodeLifter {
    spec: sleigh::CompiledSpec,
    pub(crate) architecture: Architecture,
}

impl PcodeLifter {
    /// 规范固定保留在本 crate 的 sleigh 目录，无需外部 Ghidra 或环境变量。
    pub fn new(architecture: Architecture) -> Result<Self> {
        let language = match architecture {
            Architecture::X86 => "x86/data/languages/x86.slaspec",
            Architecture::X64 => "x86/data/languages/x86-64.slaspec",
            Architecture::Arm | Architecture::Thumb => "ARM/data/languages/ARM7_le.slaspec",
            Architecture::Arm64 => "AARCH64/data/languages/AARCH64.slaspec",
        };
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("sleigh").join(language);
        let started = std::time::Instant::now();
        let mut sources = sleigh::SourceDb::new();
        let file = sources.add_file_from_path(&path)?;
        // 预处理确定实际 include 文件，对这些文件内容和依赖锁定文件取摘要。
        // 保存的是未设置模式上下文的规范，因此 ARM 与 Thumb 可以共用文件。
        sources.preprocess(file, &sleigh::PreprocessOptions::default()).map_err(|e| format!("SLEIGH 预处理失败：{e:?}"))?;
        let mut hash = Sha256::new();
        hash.update(b"ffdec-sleigh-bincode-2-standard-v1");
        hash.update(include_bytes!("../Cargo.lock"));
        for (_, dependency, text) in sources.files() {
            let name = dependency.file_name().unwrap().to_string_lossy();
            hash.update((name.len() as u64).to_le_bytes());
            hash.update(name.as_bytes());
            hash.update((text.len() as u64).to_le_bytes());
            hash.update(text.as_bytes());
        }
        let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../temp_data/pcode/spec-cache");
        let cache = directory.join(format!("{}-{:x}.bin", path.file_stem().unwrap().to_string_lossy(), hash.finalize()));
        let config = bincode::config::standard();
        let mut spec: sleigh::CompiledSpec = match std::fs::read(&cache) {
            Ok(bytes) => {
                // 文件损坏明确报错；不静默忽略错误重新编译。
                let (spec, used) = bincode::serde::decode_from_slice(&bytes, config).map_err(|e| format!("规范缓存损坏 {}：{e}；请删除该文件后重试", cache.display()))?;
                if used != bytes.len() { return Err(format!("规范缓存存在尾部数据：{}", cache.display()).into()); }
                log::info!("加载 SLEIGH 缓存：{}，耗时 {:.1} ms", cache.display(), started.elapsed().as_secs_f64() * 1000.0);
                spec
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                let spec = sleigh::Compiler::new(&mut sources).compile(file).map_err(|e| format!("SLEIGH 编译失败 {}：{e:?}", path.display()))?;
                let bytes = bincode::serde::encode_to_vec(&spec, config)?;
                std::fs::create_dir_all(&directory)?;
                // 完整写入临时文件后发布，避免中断运行留下半个缓存文件。
                let temporary = cache.with_extension(format!("{}.tmp", std::process::id()));
                std::fs::write(&temporary, bytes)?;
                std::fs::rename(&temporary, &cache)?;
                log::info!("编译并保存 SLEIGH 规范：{}，耗时 {:.1} ms", cache.display(), started.elapsed().as_secs_f64() * 1000.0);
                spec
            }
            Err(error) => return Err(error.into()),
        };
        let mut context = spec.new_context();
        let fields: &[(&str, u64)] = match architecture {
            Architecture::X86 => &[("addrsize", 1), ("opsize", 1)],
            Architecture::X64 => &[("longMode", 1), ("addrsize", 2), ("opsize", 1)],
            Architecture::Arm => &[("TMode", 0), ("LRset", 0)],
            Architecture::Thumb => &[("TMode", 1), ("LRset", 0)],
            Architecture::Arm64 => &[],
        };
        for &(name, value) in fields {
            let field = spec.field(name).ok_or_else(|| format!("缺少 SLEIGH 上下文字段 {name}"))?;
            spec.set_context_field(&mut context, field.id, value)?;
        }
        spec.set_context_bytes(context)?;
        Ok(Self { spec, architecture })
    }

    // 架构只决定机器角色；VIP/VSP 仍由每条 VM 路径识别。
    pub(crate) fn vm_registers(&self) -> (Varnode, Varnode, Varnode) {
        let names = match self.architecture {
            Architecture::X86 => ("ESP", "EIP", "EAX"),
            Architecture::X64 => ("RSP", "RIP", "RAX"),
            Architecture::Arm64 => ("sp", "pc", "x0"),
            _ => panic!("当前 VM 前端不支持 {:?}", self.architecture),
        };
        let reg = |name| self.spec.register_varnode(self.spec.register(name).unwrap().id).unwrap();
        (reg(names.0), reg(names.1), reg(names.2))
    }

    /// 暴露寄存器、空间和 userop 元数据；不复制为第二套状态。
    pub fn specification(&self) -> &sleigh::CompiledSpec { &self.spec }

    /// 每次提升一条机器指令，以 Vec 返回，并保留解码信息及完整的标准 P-code。
    /// 调用方持有路径相关上下文；Thumb IT/模式切换等效果不在此自动传播。
    pub fn lift<'spec, 'bytes>(&'spec self, bytes: &'bytes [u8], address: u64, context: &ContextBytes) -> Result<Vec<LiftedInstruction<'spec, 'bytes>>> {
        if bytes.is_empty() { return Err("Lift 输入为空".into()); }
        let address_size = self.spec.spaces().find(|s| s.id == self.spec.default_space()).ok_or("缺少默认地址空间")?.address_size();
        let maximum = if address_size >= 8 { u64::MAX } else { (1u64 << (address_size * 8)) - 1 };
        if address > maximum { return Err("指令地址超过目标架构地址范围".into()); }
        let decoded = sleigh::Decoder::new(&self.spec).decode_one(address, bytes, context)?;
        if decoded.is_empty() || decoded.len() > bytes.len() { return Err("指令被截断或长度无效".into()); }
        if decoded.len() as u64 - 1 > maximum - address { return Err("指令末尾地址溢出".into()); }
        let pcode = decoded.pcode_ops()?;
        Ok(vec![LiftedInstruction { decoded, pcode }])
    }
}

