use std::{collections::HashMap, rc::Rc};
use capstone::{arch::x86::{X86Insn, X86OperandType}, prelude::*};
use crate::{Expr, PcodeSymbolicExecutor, VM_CONTEXT, VM_PHASE, pe::Pe, pcode::{ContextDatabase, InstructionPcode, LiftedInstruction, Opcode, PcodeLifter, PcodeOp, Varnode}};

#[cfg(test)]
mod symbolic_tests;

/// P-code 函数及其分析资源，作为后续 VMP 反混淆的核心对象。
pub struct PcodeFunction {
    /// 原始函数入口 VA，后续探索不替换该入口。
    pub entry_address: u64,
    /// 与 FFDec 共享同一份 PE，基址等文件信息从这里读取。
    pub image: Rc<Pe>,
    pub disassembler: Rc<capstone::Capstone>,
    pub lifter: Rc<PcodeLifter>,
    /// 函数内部持有解码上下文，逐条 Lift 时延续指令产生的上下文效果。
    context: ContextDatabase,
}

impl PcodeFunction {
    /// 仅接收现有资源，不复制镜像或重新初始化引擎。
    pub fn new(entry_address: u64, image: Rc<Pe>, disassembler: Rc<capstone::Capstone>, lifter: Rc<PcodeLifter>) -> Self {
        let context = ContextDatabase::new(lifter.specification());
        Self { entry_address, image, disassembler, lifter, context }
    }

    /// 从入口反汇编并 Lift，跟踪 JMP IMM、CALL IMM 和已求出常量目标的 RET。
    pub fn explore_cfg(&mut self) {
        let executor = PcodeSymbolicExecutor { image: Rc::clone(&self.image) };
        let mut vm = VM_CONTEXT::default();
        let mut vip_read = None;
        let mut address = Some(self.entry_address);
        while let Some(current_address) = address {
            if vm.vm_phase == VM_PHASE::VM_HANDLER {
                self.explore_handler(current_address, &mut vm);
                break;
            }
            let (instruction, mut next_address) = self.disassemble_instruction(current_address);
            let detail = self.disassembler.insn_detail(&instruction).expect("读取指令详情失败");
            let is_jump = detail.groups().contains(&capstone::InsnGroupId(capstone::InsnGroupType::CS_GRP_JUMP as u8));
            let is_call = detail.groups().contains(&capstone::InsnGroupId(capstone::InsnGroupType::CS_GRP_CALL as u8));
            let is_ret = detail.groups().contains(&capstone::InsnGroupId(capstone::InsnGroupType::CS_GRP_RET as u8));
            let is_jmp_imm = instruction.id() == capstone::InsnId(X86Insn::X86_INS_JMP as u32)
                && detail.arch_detail().x86().is_some_and(|x86| matches!(x86.operands().next().map(|op| op.op_type), Some(X86OperandType::Imm(_))));
            let is_call_imm = instruction.id() == capstone::InsnId(X86Insn::X86_INS_CALL as u32)
                && detail.arch_detail().x86().is_some_and(|x86| matches!(x86.operands().next().map(|op| op.op_type), Some(X86OperandType::Imm(_))));
            let is_jmp_reg = instruction.id() == capstone::InsnId(X86Insn::X86_INS_JMP as u32)
                && detail.arch_detail().x86().is_some_and(|x86| matches!(x86.operands().next().map(|op| op.op_type), Some(X86OperandType::Reg(_))));
            let is_jcc = detail.arch_detail().x86().is_some() && [
                X86Insn::X86_INS_JA, X86Insn::X86_INS_JAE, X86Insn::X86_INS_JB, X86Insn::X86_INS_JBE,
                X86Insn::X86_INS_JE, X86Insn::X86_INS_JNE, X86Insn::X86_INS_JG, X86Insn::X86_INS_JGE,
                X86Insn::X86_INS_JL, X86Insn::X86_INS_JLE, X86Insn::X86_INS_JO, X86Insn::X86_INS_JNO,
                X86Insn::X86_INS_JP, X86Insn::X86_INS_JNP, X86Insn::X86_INS_JS, X86Insn::X86_INS_JNS,
            ].iter().any(|id| instruction.id().0 == *id as u32);
            log::debug!("{instruction}");

            // 命中指定地址时，打印执行当前指令前的符号状态。
            if current_address == 0x14018BB05 {
                log::debug!("{current_address:#x}，状态 DAG：{}", executor.write_state_svg(&vm.state_map, self.lifter.specification(), "init", current_address).display());
            }

            // instruction 提供 id/address/mnemonic/op_str，detail.arch_detail() 提供架构操作数。
            // 跳转组包含 JMP 和条件跳转；精确区分时在这里判断 instruction.id()。
            if is_jump {
                // 在这里续写 JMP / 条件跳转的处理。
            } else if is_call {
                // 在这里续写 CALL 的处理。
            }

            // 在 MOV 改写目的寄存器之前辨认取数地址。常量折叠后不再有 Memory 节点可供反查。
            if instruction.id() == capstone::InsnId(X86Insn::X86_INS_MOV as u32)
                && let Some(x86) = detail.arch_detail().x86()
                && let Some(src) = x86.operands().nth(1)
                && src.size == 4 && let X86OperandType::Mem(mem) = src.op_type
                && let Some((reg, va)) = vm.init_vip(self.lifter.specification(), &self.disassembler, mem)
                && self.image.readonly_data_at_va(va, 4).expect("读取 VIP 数据失败").is_some() {
                vip_read = Some((reg, va));
            }

            // 在上面的指令判断完成后决定是否使用特殊 Lift。
            let lifted = self.lift_instruction(&instruction, true);
            for ins in &lifted {
                // 使用改写后的 IR 更新当前路径，是否跟踪目标仍由上层决定。
                let target = executor.updateIns(&mut vm.state_map, ins).expect("符号执行失败");
                // RET/RET imm 的目标已由 P-code 在弹栈前读出，立即数只影响栈清理。
                if is_ret && let Some(va) = target.as_ref().and_then(|expr| expr.as_const()) {
                    next_address = Some(u64::try_from(va).expect("RET 目标超出地址范围"));
                }
                // RET 的目标已在弹栈前求值。此处不要再以更新后的 RSP 读取返回地址。
                if vm.vm_phase == VM_PHASE::VM_INIT_CONTEXT && (is_jump || is_call || is_ret) {
                    let spec = ins.decoded.spec();
                    // 正向取数后 VIP 增加 4，反向取数前已减 4。直接 CALL/JMP 不能作为分派出口。
                    if is_ret || is_jmp_reg {
                        vm.vip_reg = vip_read.and_then(|(reg, va)| {
                            let current = executor.read_register(&vm.state_map, spec, reg).as_const()?;
                            (current == va as u128 || current == va as u128 + 4).then_some(reg)
                        });
                    }
                    let complete = (is_ret || is_jmp_reg) && vm.is_init_complete(spec, target.as_deref());
                    log::debug!("VM_INIT_CONTEXT 检测 {instruction}，完成={complete}");
                    if complete {
                        if let Some(vip) = vm.vip_reg {
                            let reg = spec.registers().nth(usize::from(spec.register_at(vip).unwrap())).unwrap();
                            log::info!("VM_INIT_CONTEXT {current_address:#x}，VIP={} ({:#x})",
                                reg.name(), executor.read_register(&vm.state_map, spec, vip).as_const().unwrap());
                        } else {
                            log::warn!("VM_INIT_CONTEXT {current_address:#x}，无法唯一识别 VIP");
                        }
                        vm.vm_phase = VM_PHASE::VM_HANDLER;
                        log::info!("VM 初始化结束 {instruction}，进入 VM_HANDLER");
                    }
                }
                if let Some(target) = &target { log::trace!("控制转移目标 {}", target.format(ins.decoded.spec())); }
            }
            if is_jmp_imm {
                // 符号更新完成后，直接使用 Capstone 已解析的绝对跳转地址。
                let detail = self.disassembler.insn_detail(&instruction).expect("读取 JMP 操作数失败");
                let X86OperandType::Imm(target) = detail.arch_detail().x86().unwrap().operands().next().unwrap().op_type else { unreachable!() };
                next_address = Some(target as u64);
            }
            if is_call_imm {
                // 返回地址已由 updateIns 压栈，下一步直接进入 CALL 的绝对目标地址。
                let detail = self.disassembler.insn_detail(&instruction).expect("读取 CALL 操作数失败");
                let X86OperandType::Imm(target) = detail.arch_detail().x86().unwrap().operands().next().unwrap().op_type else { unreachable!() };
                next_address = Some(target as u64);
            }
            if is_jmp_reg {
                // 显示完成当前 JMP 符号更新后的寄存器与内存状态。
                log::info!("JMP REG {current_address:#x}，状态 DAG：{}", executor.write_state_svg(&vm.state_map, self.lifter.specification(), "jmp_reg", current_address).display());
                // 特殊 Lift 已将跳转寄存器的值写入 RIP，从当前符号状态取出目标。
                let target = self.read_rip(&vm, &executor);
                if let Some(target) = target.as_const() {
                    next_address = Some(u64::try_from(target).expect("JMP REG 目标超出地址范围"));
                }
            }
            if is_jcc {
                // updateIns 已按当前标志位写入 RIP；上层只接受唯一的常量后继。
                let target = self.read_rip(&vm, &executor);
                let target = target.as_const().unwrap_or_else(|| panic!("JCC {instruction} 无法确定唯一后继，RIP = {}", target.format(self.lifter.specification())));
                next_address = Some(u64::try_from(target).expect("JCC 目标超出地址范围"));
            }
            address = next_address;
        }
    }

    /// 从空的局部符号状态探索 Handler，分派识别和结束规则在此继续补充。
    fn explore_handler(&mut self, entry_address: u64, _vm: &mut VM_CONTEXT) {
        let executor = PcodeSymbolicExecutor { image: Rc::clone(&self.image) };
        // 本次 Handler 探索独立累积符号状态，结束后丢弃。
        let mut handler_state_map = HashMap::new();
        let mut address = Some(entry_address);
        log::info!("开始探索 VM_HANDLER，入口 {entry_address:#x}");
        while let Some(current_address) = address {
            let (instruction, mut next_address) = self.disassemble_instruction(current_address);
            let detail = self.disassembler.insn_detail(&instruction).expect("读取 Handler 指令详情失败");
            let is_jump = detail.groups().contains(&capstone::InsnGroupId(capstone::InsnGroupType::CS_GRP_JUMP as u8));
            let is_call = detail.groups().contains(&capstone::InsnGroupId(capstone::InsnGroupType::CS_GRP_CALL as u8));
            let is_ret = detail.groups().contains(&capstone::InsnGroupId(capstone::InsnGroupType::CS_GRP_RET as u8));
            let is_jmp = instruction.id() == capstone::InsnId(X86Insn::X86_INS_JMP as u32);
            let is_x86_call = instruction.id() == capstone::InsnId(X86Insn::X86_INS_CALL as u32);
            let operand = detail.arch_detail().x86().and_then(|x86| x86.operands().next()).map(|op| op.op_type);
            let is_jmp_imm = is_jmp && matches!(operand, Some(X86OperandType::Imm(_)));
            let is_call_imm = is_x86_call && matches!(operand, Some(X86OperandType::Imm(_)));
            let is_jcc = detail.arch_detail().x86().is_some() && [
                X86Insn::X86_INS_JA, X86Insn::X86_INS_JAE, X86Insn::X86_INS_JB, X86Insn::X86_INS_JBE,
                X86Insn::X86_INS_JE, X86Insn::X86_INS_JNE, X86Insn::X86_INS_JG, X86Insn::X86_INS_JGE,
                X86Insn::X86_INS_JL, X86Insn::X86_INS_JLE, X86Insn::X86_INS_JO, X86Insn::X86_INS_JNO,
                X86Insn::X86_INS_JP, X86Insn::X86_INS_JNP, X86Insn::X86_INS_JS, X86Insn::X86_INS_JNS,
            ].iter().any(|id| instruction.id().0 == *id as u32);
            log::debug!("VM_HANDLER {instruction}");

            if current_address == 0x140210A9C     {
                log::debug!("{current_address:#x}，状态 DAG：{}", executor.write_state_svg(&handler_state_map, self.lifter.specification(), "handler", current_address).display());
            }

            // 在这里根据 instruction / detail 补充 Handler 特征识别和特殊 Lift 的选择。
            let lifted = self.lift_instruction(&instruction, true);
            for ins in &lifted {
                let target = executor.updateIns(&mut handler_state_map, ins).expect("Handler 符号执行失败");
                // 间接 JMP/CALL 和没有 RIP 的架构继续使用本条指令求出的目标。
                if ((is_ret && ins.decoded.spec().register("RIP").is_none()) || (is_jmp && !is_jmp_imm) || (is_x86_call && !is_call_imm))
                    && let Some(va) = target.as_ref().and_then(|expr| expr.as_const()) {
                    next_address = Some(u64::try_from(va).expect("Handler 转移目标超出地址范围"));
                }
                if let Some(target) = target { log::trace!("Handler 控制转移目标 {}", target.format(ins.decoded.spec())); }
            }
            if is_ret {
                // RET 已把弹栈前的返回地址写入 RIP；只有解析出常量才覆盖顺序后继。
                let spec = self.lifter.specification();
                if let Some(rip) = spec.register("RIP").and_then(|reg| spec.register_varnode(reg.id))
                    && let Some(va) = executor.read_register(&handler_state_map, spec, rip).as_const() {
                    next_address = Some(u64::try_from(va).expect("RET 目标超出地址范围"));
                }
            }
            if is_jmp_imm || is_call_imm {
                let Some(X86OperandType::Imm(target)) = operand else { unreachable!() };
                next_address = Some(target as u64);
            }
            if is_jcc {
                let spec = self.lifter.specification();
                let rip = spec.register_varnode(spec.register("RIP").expect("SLEIGH 缺少 RIP").id).unwrap();
                let target = executor.read_register(&handler_state_map, spec, rip);
                let target = target.as_const().unwrap_or_else(|| panic!("JCC {instruction} 无法确定唯一后继，RIP = {}", target.format(self.lifter.specification())));
                next_address = Some(u64::try_from(target).expect("JCC 目标超出地址范围"));
            }

            if is_jump || is_call || is_ret {
                // 在这里补充 Handler 分派、结束判定及阶段切换；当前沿用既有后继规则。
            }
            address = next_address;
        }
    }

    /// 从当前 VM 状态读取 RIP，集中处理 SLEIGH 寄存器定位与符号值查询。
    fn read_rip(&self, vm: &VM_CONTEXT, executor: &PcodeSymbolicExecutor) -> Rc<Expr> {
        let spec = self.lifter.specification();
        let rip = spec.register_varnode(spec.register("RIP").expect("SLEIGH 缺少 RIP").id).unwrap();
        executor.read_register(&vm.state_map, spec, rip)
    }

    /// 按地址读取一条 Capstone 指令，同时给出当前连续映射内的顺序后继地址。
    /// OwnedInsn 自己持有指令及详情，上层可直接使用，不依赖临时解码数组的生命周期。
    fn disassemble_instruction(&self, address: u64) -> (capstone::OwnedInsn<'static>, Option<u64>) {
        let bytes = self.image.data_at_va(address).unwrap_or_else(|e| panic!("读取指令失败 {address:#x}：{e}"));
        let instructions = self.disassembler.disasm_count(bytes, address, 1).unwrap_or_else(|e| panic!("反汇编失败 {address:#x}：{e}"));
        let instruction = instructions.iter().next().unwrap_or_else(|| panic!("无法解码指令 {address:#x}"));
        let size = instruction.bytes().len();
        assert!(size > 0, "指令长度为零 {address:#x}");
        let next_address = address.checked_add(size as u64).expect("下一条指令地址溢出");
        (capstone::OwnedInsn::from(instruction), (size < bytes.len()).then_some(next_address))
    }

    /// 仅提升已解码的指令、传播上下文并输出 P-code，指令分类和控制流判断由 explore_cfg 决定。
    fn lift_instruction<'spec, 'bytes>(&'spec mut self, instruction: &'bytes capstone::Insn<'_>, special_lift: bool) -> Vec<LiftedInstruction<'spec, 'bytes>> {
        let address = instruction.address();
        let context = self.context.context_at(address);
        let spec = self.lifter.specification();
        let mut lifted = if special_lift && instruction.id() == capstone::InsnId(X86Insn::X86_INS_PUSHFQ as u32) && spec.register("RIP").is_some() {
            // 仍由 SLEIGH 解码，但跳过完整的 packflags / packeflags 展开。
            let decoded = sleigh::Decoder::new(spec).decode_one(address, instruction.bytes(), &context).unwrap_or_else(|e| panic!("PUSHFQ 解码失败 {address:#x}：{e}"));
            let mut pcode = InstructionPcode::new();
            let unique = spec.space("unique").unwrap().id;
            let bit = Varnode::new(unique, 0, 1);
            let term = Varnode::new(unique, 8, 8);
            let packed = Varnode::new(unique, 16, 8);
            // 只把 Jcc 使用的五个标志打包到原位，其他位为零，不修改标志寄存器本身。
            for (name, shift) in [("CF", 0), ("PF", 2), ("ZF", 6), ("SF", 7), ("OF", 11)] {
                let flag = spec.register_varnode(spec.register(name).unwrap().id).unwrap();
                pcode.ops.push(PcodeOp::new(Opcode::IntAnd, Some(bit), vec![flag, Varnode::constant(1, 1)]));
                if shift == 0 {
                    pcode.ops.push(PcodeOp::new(Opcode::IntZext, Some(packed), vec![bit]));
                } else {
                    pcode.ops.push(PcodeOp::new(Opcode::IntZext, Some(term), vec![bit]));
                    pcode.ops.push(PcodeOp::new(Opcode::IntLeft, Some(term), vec![term, Varnode::constant(shift, 4)]));
                    pcode.ops.push(PcodeOp::new(Opcode::IntOr, Some(packed), vec![packed, term]));
                }
            }
            let rsp = spec.register_varnode(spec.register("RSP").unwrap().id).unwrap();
            let ram = Varnode::constant(usize::from(spec.default_space()) as u64, 4);
            pcode.ops.push(PcodeOp::new(Opcode::IntSub, Some(rsp), vec![rsp, Varnode::constant(8, 8)]));
            pcode.ops.push(PcodeOp::new(Opcode::Store, None, vec![ram, rsp, packed]));
            vec![LiftedInstruction { decoded, pcode }]
        } else {
            self.lifter.lift(instruction.bytes(), address, &context).unwrap_or_else(|e| panic!("Lift 失败 {address:#x}：{e}"))
        };
        if special_lift && instruction.id() == capstone::InsnId(X86Insn::X86_INS_JMP as u32) {
            let detail = self.disassembler.insn_detail(instruction).expect("读取 JMP 操作数失败");
            let arch_detail = detail.arch_detail();
            if let Some(x86) = arch_detail.x86() && let Some(rip) = spec.register("RIP") {
                let rip = spec.register_varnode(rip.id).unwrap();
                let target = match x86.operands().next().expect("JMP 缺少目标操作数").op_type {
                    X86OperandType::Reg(reg) => {
                        let name = self.disassembler.reg_name(reg).expect("JMP 目标寄存器没有名称").to_ascii_uppercase();
                        Some(spec.register_varnode(spec.register(&name).expect("SLEIGH 缺少 JMP 目标寄存器").id).unwrap())
                    }
                    // Capstone 的立即数已解析为绝对目标 VA，不是指令编码中的相对位移。
                    X86OperandType::Imm(target) => Some(Varnode::constant(target as u64, rip.size)),
                    _ => None,
                };
                if let Some(target) = target {
                    for instruction in &mut lifted {
                        for op in &mut instruction.pcode.ops {
                            if matches!(op.opcode, Opcode::Branch | Opcode::BranchInd) {
                                // 真正改写 IR：JMP REG/IMM 变成 RIP = REG/IMM，不再产生跳转操作。
                                op.opcode = Opcode::Copy;
                                op.output = Some(rip);
                                op.inputs = vec![target];
                            }
                        }
                    }
                }
            }
        }
        if special_lift && instruction.id() == capstone::InsnId(X86Insn::X86_INS_CALL as u32) {
            let detail = self.disassembler.insn_detail(instruction).expect("读取 CALL 详情失败");
            if detail.arch_detail().x86().is_some() && let Some(rip) = spec.register("RIP") {
                let rip = spec.register_varnode(rip.id).unwrap();
                for instruction in &mut lifted {
                    for op in &mut instruction.pcode.ops {
                        if matches!(op.opcode, Opcode::Call | Opcode::CallInd | Opcode::Branch | Opcode::BranchInd) {
                            // SLEIGH 已生成返回地址压栈；CALL 到下一条指令可能以 BRANCH 表示。
                            // 间接目标沿用压栈前捕获的值，不能在 RSP 改变后重新读取寄存器或内存。
                            if matches!(op.opcode, Opcode::Call | Opcode::Branch) {
                                op.inputs[0] = Varnode::constant(op.inputs[0].offset, rip.size);
                            }
                            op.opcode = Opcode::Copy;
                            op.output = Some(rip);
                        }
                    }
                }
            }
        }
        if special_lift && spec.register("RIP").is_some() {
            for instruction in &mut lifted {
                // 单线程 VMP 分析无需总线锁，只移除 x86 的无参数同步标记。
                instruction.pcode.ops.retain(|op| !(op.opcode == Opcode::CallOther
                    && op.output.is_none() && op.inputs.len() == 1 && op.inputs[0].is_constant()
                    && matches!(spec.pcode_ops().nth(op.inputs[0].offset as usize), Some("LOCK" | "UNLOCK"))));
            }
        }
        // 尚无特殊规则的指令保留普通 Lift 的结果。
        for lifted_instruction in &lifted {
            assert_eq!(lifted_instruction.decoded.len(), instruction.bytes().len(), "Capstone 与 SLEIGH 指令长度不一致 {address:#x}");
            // 复用函数内部的上下文，不能每条指令重新初始化，否则会丢失 Thumb IT 等状态。
            self.context.apply(&lifted_instruction.decoded);
            if log::log_enabled!(log::Level::Debug) {
                for line in self.lifter.format_pcode(lifted_instruction.decoded.address(), &lifted_instruction.pcode).lines() {
                    log::debug!("  {line}");
                }
            }
        }
        lifted
    }
}
