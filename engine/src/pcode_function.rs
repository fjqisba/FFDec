use std::rc::Rc;
use crate::{pe::Pe, pcode::{ContextDatabase, PcodeLifter}};

/// P-code 函数及其分析资源，作为后续 VMP 反混淆的核心对象。
pub struct PcodeFunction {
    /// 原始函数入口 VA，后续探索不替换该入口。
    pub entry_address: u64,
    /// 与 FFDec 共享同一份 PE，基址等文件信息从这里读取。
    pub image: Rc<Pe>,
    pub disassembler: Rc<capstone::Capstone>,
    pub lifter: Rc<PcodeLifter>,
}

impl PcodeFunction {
    /// 仅接收现有资源，不复制镜像或重新初始化引擎。
    pub fn new(entry_address: u64, image: Rc<Pe>, disassembler: Rc<capstone::Capstone>, lifter: Rc<PcodeLifter>) -> Self {
        Self { entry_address, image, disassembler, lifter }
    }

    /// 从入口顺序反汇编并 Lift，分支指令保留标准 P-code 语义，暂不跟踪分支。
    pub fn explore_cfg(&mut self) {
        let mut address = self.entry_address;
        let mut context = ContextDatabase::new(self.lifter.specification());

        while let Some(next_address) = self.lift_instruction(address, &mut context) {
            address = next_address;
        }
    }

    /// 按地址完成单条指令的取字节、反汇编、Lift 和日志输出。
    /// 返回顺序后继地址；当前连续映射的数据已消费完时返回 None，失败直接报错。
    fn lift_instruction(&self, address: u64, context: &mut ContextDatabase) -> Option<u64> {
        let bytes = self.image.data_at_va(address).unwrap_or_else(|e| panic!("读取指令失败 {address:#x}：{e}"));
        let instructions = self.disassembler.disasm_count(bytes, address, 1).unwrap_or_else(|e| panic!("反汇编失败 {address:#x}：{e}"));
        let instruction = instructions.iter().next().unwrap_or_else(|| panic!("无法解码指令 {address:#x}"));
        let size = instruction.bytes().len();
        assert!(size > 0, "指令长度为零 {address:#x}");
        log::debug!("{instruction}");

        let lifted = self.lifter.lift(instruction.bytes(), address, &context.context_at(address)).unwrap_or_else(|e| panic!("Lift 失败 {address:#x}：{e}"));
        for lifted_instruction in &lifted {
            assert_eq!(lifted_instruction.decoded.len(), size, "Capstone 与 SLEIGH 指令长度不一致 {address:#x}");
            // 上下文由当前探索路径持有，单条指令处理后显式传播其效果。
            context.apply(&lifted_instruction.decoded);
            for op in &lifted_instruction.pcode.ops {
                log::debug!("  {op:?}");
            }
        }
        let next_address = address.checked_add(size as u64).expect("下一条指令地址溢出");
        (size < bytes.len()).then_some(next_address)
    }
}
