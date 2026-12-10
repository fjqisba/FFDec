//! 纯 Rust SLEIGH Lift。CALL、FLAGS 暂时保持 Ghidra 规范语义。
use crate::disasm::Architecture;
use std::path::Path;
pub use sleigh::{ContextBytes, ContextDatabase, InstructionPcode, Opcode, PcodeOp, Varnode};
pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// 一条机器指令及其原始 P-code；unique 临时量只在这条指令内有效。
/// decoded 保留上下文效果，调用方可用 ContextDatabase::apply 显式接收。
pub struct LiftedInstruction<'spec, 'bytes> {
    pub decoded: sleigh::Instruction<'spec, 'bytes>,
    pub pcode: InstructionPcode,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ghidra_architectures() -> Result<()> {
        for architecture in [Architecture::X64, Architecture::Arm, Architecture::Thumb, Architecture::Arm64] {
            let lifter = PcodeLifter::new(architecture)?;
            let mut contexts = ContextDatabase::new(lifter.specification());
            let (add, ret): (&[u8], &[u8]) = match architecture {
                Architecture::X64 => (&[0x48, 0x01, 0xd8], &[0xc3]),
                Architecture::Arm => (&[0x01, 0x00, 0x80, 0xe0], &[0x1e, 0xff, 0x2f, 0xe1]),
                Architecture::Thumb => (&[0x08, 0x44], &[0x70, 0x47]),
                Architecture::Arm64 => (&[0x00, 0x00, 0x01, 0x8b], &[0xc0, 0x03, 0x5f, 0xd6]),
            };
            let cs = crate::disasm::new(architecture)?;
            for (address, bytes) in [(0x1000, add), (0x1000 + add.len() as u64, ret)] {
                let lifted = lifter.lift(bytes, address, &contexts.context_at(address))?;
                assert_eq!(lifted.decoded.len(), cs.disasm_count(bytes, address, 1)?.iter().next().unwrap().bytes().len());
                assert!(!lifted.pcode.is_empty(), "{architecture:?}");
                if address == 0x1000 { assert!(lifted.pcode.ops.iter().any(|op| op.opcode == Opcode::IntAdd)); }
                contexts.apply(&lifted.decoded);
                println!("{architecture:?}: {} => {} P-code ops", lifted.decoded, lifted.pcode.ops.len());
            }
            assert!(lifter.lift(&[], 0x1000, &contexts.context_at(0x1000)).is_err());
            if matches!(architecture, Architecture::Arm | Architecture::Thumb) {
                assert!(lifter.lift(add, 0x1_0000_0000, &contexts.context_at(0x1000)).is_err());
            }
            if architecture == Architecture::Thumb {
                // IT EQ 的上下文必须流到下一条 MOV，MOV 应出现条件分支。
                let it = lifter.lift(&[0x08, 0xbf], 0x3000, &contexts.context_at(0x3000))?;
                contexts.apply(&it.decoded);
                let mov = lifter.lift(&[0x08, 0x46], 0x3002, &contexts.context_at(0x3002))?;
                assert!(mov.pcode.ops.iter().any(|op| op.opcode == Opcode::CBranch));
            }
            if architecture == Architecture::X64 {
                for (bytes, opcode) in [(vec![0xe8, 1, 0, 0, 0], Opcode::Call), (vec![0xff, 0xd0], Opcode::CallInd), (vec![0x9c], Opcode::Store), (vec![0x9d], Opcode::Load)] {
                    let lifted = lifter.lift(&bytes, 0x2000, &contexts.context_at(0x2000))?;
                    assert!(lifted.pcode.ops.iter().any(|op| op.opcode == opcode));
                }
                assert!(lifter.lift(&[0x0f], 0x2000, &contexts.context_at(0x2000)).is_err());
                let nop = lifter.lift(&[0x90], 0x2000, &contexts.context_at(0x2000))?;
                assert!(nop.pcode.is_empty());
                // 对当前项目中的真实 VMP 入口做一次单指令 Lift，不执行样本。
                let sample = Path::new(env!("CARGO_MANIFEST_DIR")).join("../temp_data/vmp_basic/release/vmp_basic.vmp.exe");
                let image = crate::pe::Pe::new(sample)?;
                let offset = image.rva_to_offset(0x18d0)? as usize;
                let lifted = lifter.lift(&image.bytes()[offset..], 0x1400018d0, &contexts.context_at(0x1400018d0))?;
                assert!(!lifted.pcode.is_empty());
                assert_eq!(lifted.decoded.len(), cs.disasm_count(&image.bytes()[offset..], 0x1400018d0, 1)?.iter().next().unwrap().bytes().len());
                println!("VMP 入口：{} => {} P-code ops", lifted.decoded, lifted.pcode.ops.len());
            }
        }
        Ok(())
    }
}

/// 每个实例持有一份已编译规范，不使用全局缓存或持久检查点。
pub struct PcodeLifter {
    spec: sleigh::CompiledSpec,
}

impl PcodeLifter {
    /// 规范固定保留在本 crate 的 sleigh 目录，无需外部 Ghidra 或环境变量。
    pub fn new(architecture: Architecture) -> Result<Self> {
        let language = match architecture {
            Architecture::X64 => "x86/data/languages/x86-64.slaspec",
            Architecture::Arm | Architecture::Thumb => "ARM/data/languages/ARM7_le.slaspec",
            Architecture::Arm64 => "AARCH64/data/languages/AARCH64.slaspec",
        };
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("sleigh").join(language);
        log::info!("编译 SLEIGH 规范：{}", path.display());
        let mut sources = sleigh::SourceDb::new();
        let file = sources.add_file_from_path(&path)?;
        let mut spec = sleigh::Compiler::new(&mut sources).compile(file).map_err(|e| format!("SLEIGH 编译失败 {}：{e:?}", path.display()))?;
        let mut context = spec.new_context();
        let fields: &[(&str, u64)] = match architecture {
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
        Ok(Self { spec })
    }

    /// 暴露寄存器、空间和 userop 元数据；不复制为第二套状态。
    pub fn specification(&self) -> &sleigh::CompiledSpec { &self.spec }

    /// 调用方持有路径相关上下文；Thumb IT/模式切换等效果不在此自动传播。
    pub fn lift<'spec, 'bytes>(&'spec self, bytes: &'bytes [u8], address: u64, context: &ContextBytes) -> Result<LiftedInstruction<'spec, 'bytes>> {
        if bytes.is_empty() { return Err("Lift 输入为空".into()); }
        let address_size = self.spec.spaces().find(|s| s.id == self.spec.default_space()).ok_or("缺少默认地址空间")?.address_size();
        let maximum = if address_size >= 8 { u64::MAX } else { (1u64 << (address_size * 8)) - 1 };
        if address > maximum { return Err("指令地址超过目标架构地址范围".into()); }
        let decoded = sleigh::Decoder::new(&self.spec).decode_one(address, bytes, context)?;
        if decoded.is_empty() || decoded.len() > bytes.len() { return Err("指令被截断或长度无效".into()); }
        if decoded.len() as u64 - 1 > maximum - address { return Err("指令末尾地址溢出".into()); }
        // 当前直接采用 SLEIGH 的平坦 P-code 类型，不引入重复 IR 容器。
        // CALL、FLAGS 的二次改写由用户后续确定，不在此擅自改变语义。
        let pcode = decoded.pcode_ops()?;
        Ok(LiftedInstruction { decoded, pcode })
    }
}

