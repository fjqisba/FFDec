use std::{collections::{HashMap, VecDeque, hash_map::Entry}, rc::Rc};
use crate::disasm::Architecture;
use capstone::arch::arm64::Arm64Insn;
use capstone::{arch::x86::{X86Insn, X86OperandType}, prelude::*};
use crate::{Expr, PcodeSymbolicExecutor, StateKey, VM_CONTEXT, VM_PHASE, image::BinaryImage, pcode::{ContextDatabase, InstructionPcode, LiftedInstruction, Opcode, PcodeLifter, PcodeOp, Varnode}};

mod handler_cfg;
mod handler_lift;
pub use handler_lift::{HandlerIr, LiftedBlock, Terminator};
mod countdown;
mod semantic;
pub use semantic::HandlerSemantic;

const X86_JCC: [X86Insn; 16] = [
    X86Insn::X86_INS_JA, X86Insn::X86_INS_JAE, X86Insn::X86_INS_JB, X86Insn::X86_INS_JBE,
    X86Insn::X86_INS_JE, X86Insn::X86_INS_JNE, X86Insn::X86_INS_JG, X86Insn::X86_INS_JGE,
    X86Insn::X86_INS_JL, X86Insn::X86_INS_JLE, X86Insn::X86_INS_JO, X86Insn::X86_INS_JNO,
    X86Insn::X86_INS_JP, X86Insn::X86_INS_JNP, X86Insn::X86_INS_JS, X86Insn::X86_INS_JNS,
];

/// 一条虚拟指令的执行记录。节点身份是 handler_cfg 的键 (入口 VIP, 入口 RIP)。
#[allow(non_camel_case_types)]
#[derive(Debug, Default)]
pub struct VM_Handler {
    /// 入口 (VIP, RIP) 对应的主操作，操作数不按 RIP 复用。
    pub semantic: HandlerSemantic,
    /// 保留执行顺序、重复执行的指令和最后一条控制转移，允许直接查询 Capstone 详情。
    pub instructions: Vec<capstone::OwnedInsn<'static>>,
    /// 按发现顺序保存唯一后继，包括指向已探索节点的回边和汇合边。
    pub successors: Vec<(u64, u64)>,
    /// 仅记录有条件的边。键与 successors 相同，条件引用符号执行的输入。
    pub successor_conditions: HashMap<(u64, u64), Rc<Expr>>,
    /// POP_VIP 本轮的 (减一前计数槽偏移, 归零目标 VIP)，不是函数入口谓词。
    pub countdown: Option<(u64, u64)>,
    /// 初始化分派到的首个 Handler，即使存在回边也能定位。
    pub is_entry: bool,
    /// 只有明确返回调用者才标记退出，未探索的节点也可能暂时没有后继。
    pub is_exit: bool,
    /// 仅入口保留初始化保存区，按 VSP 起的地址递增排列，复用已有表达式。
    pub entry_stack: Vec<Rc<Expr>>,
    /// EXIT 局部执行的返回值；其中的初始内存引用指向该 Handler 执行前的栈。
    pub exit_rax: Option<Rc<Expr>>,
}

/// P-code 函数及其分析资源。
pub struct PcodeFunction {
    /// 原始函数入口 VA，后续探索不替换该入口。
    pub entry_address: u64,
    /// 与 FFDec 共享同一份映像。
    pub image: Rc<BinaryImage>,
    pub disassembler: Rc<capstone::Capstone>,
    pub lifter: Rc<PcodeLifter>,
    /// 按虚拟指令入口 (VIP, RIP) 组织的流程图，节点在首次入队时建立。
    pub handler_cfg: HashMap<(u64, u64), VM_Handler>,
    /// 函数内部持有解码上下文，逐条 Lift 时延续指令产生的上下文效果。
    context: ContextDatabase,
}

impl PcodeFunction {
    pub fn new(entry_address: u64, image: Rc<BinaryImage>, disassembler: Rc<capstone::Capstone>, lifter: Rc<PcodeLifter>) -> Self {
        let context = ContextDatabase::new(lifter.specification());
        Self { entry_address, image, disassembler, lifter, handler_cfg: HashMap::new(), context }
    }

    /// 初始化和 Handler 按入口先进先出调度，单个任务内按机器指令顺序推进。
    pub fn explore_cfg(&mut self) {
        let executor = PcodeSymbolicExecutor { image: Rc::clone(&self.image) };
        let (rsp, rip, _) = self.lifter.vm_registers();
        let arm = self.lifter.architecture == Architecture::Arm64;
        let mut tasks = VecDeque::from([VM_CONTEXT::default()]);
        self.handler_cfg.clear();
        while let Some(mut vm) = tasks.pop_front() {
            if vm.vm_phase == VM_PHASE::VM_HANDLER {
                let entry_rip = self.read_rip(&vm, &executor).as_const().expect("Handler 入口 RIP 不是常量");
                let entry_rip = u64::try_from(entry_rip).expect("Handler 入口 RIP 超出地址范围");
                self.explore_handler(entry_rip, vm, &mut tasks);
                continue;
            }

            let mut vip_read = None;
            let mut address = Some(self.entry_address);
            while vm.vm_phase == VM_PHASE::VM_INIT_CONTEXT && let Some(current_address) = address {
                let (instruction, mut next_address) = self.disassemble_instruction(current_address);
                let detail = self.disassembler.insn_detail(&instruction).expect("读取指令详情失败");
                let is_ret = detail.groups().contains(&capstone::InsnGroupId(capstone::InsnGroupType::CS_GRP_RET as u8));
                let arch = detail.arch_detail();
                let x86 = arch.x86();
                let id = instruction.id().0;
                let operand = x86.and_then(|x86| x86.operands().next()).map(|op| op.op_type);
                let is_jmp_reg = id == X86Insn::X86_INS_JMP as u32 && matches!(operand, Some(X86OperandType::Reg(_)));
                let indirect = x86.is_some() && (id == X86Insn::X86_INS_JMP as u32 || id == X86Insn::X86_INS_CALL as u32)
                    && !matches!(operand, Some(X86OperandType::Imm(_)));
                let is_jcc = x86.is_some() && X86_JCC.iter().any(|&cc| id == cc as u32);
                log::debug!("{instruction}");

                // 分派偏移既可直接载入，也可在累加时读入。常量折叠前保留实际取数地址。
                if (id == X86Insn::X86_INS_MOV as u32 || id == X86Insn::X86_INS_ADD as u32)
                    && let Some(x86) = x86
                    && let Some(src) = x86.operands().nth(1)
                    && src.size == 4 && let X86OperandType::Mem(mem) = src.op_type
                    && let Some((reg, va)) = vm.init_vip(self.lifter.specification(), &self.disassembler, mem)
                    && self.image.readonly_data_at_va(va, 4).expect("读取 VIP 数据失败").is_some() {
                    vip_read = Some((reg, va));
                }

                if let Some(a) = arch.arm64() && id == Arm64Insn::ARM64_INS_LDR as u32
                    && let Some((reg, addr, data)) = self.arm_address(a, &vm, &executor)
                    && data.size == 4 && let Some(va) = addr.as_const()
                    && self.image.readonly_data_at_va(va as u64, 4).unwrap().is_some() {
                    vip_read = Some((reg, va as u64));
                }
                let lifted = self.lift_instruction(&instruction, true);
                for ins in &lifted {
                    let target = executor.updateIns(&mut vm.state_map, ins).expect("符号执行失败");
                    // 间接转移必须使用本条 IR 产生的目标，不能回退到顺序地址或上次的 RIP。
                    if is_ret || indirect || (arm && target.is_some()) {
                        next_address = Some(Self::transfer_address(&instruction, target.as_deref(), ins.decoded.spec()));
                    }
                    let arm_br = arm && id == Arm64Insn::ARM64_INS_BR as u32;
                    if arm_br { executor.write_register(&mut vm.state_map, ins.decoded.spec(), rip, target.clone().unwrap()); }
                    if vm.vm_phase == VM_PHASE::VM_INIT_CONTEXT && (is_ret || is_jmp_reg || arm_br) {
                        let spec = ins.decoded.spec();
                        // 正向取数后 VIP 增加 4，反向取数前已减 4。
                        vm.vip_reg = vip_read.and_then(|(reg, va)| {
                            let current = executor.read_register(&vm.state_map, spec, reg).as_const()?;
                            (current == va as u128 || current == va as u128 + 4).then_some(reg)
                        });
                        let complete = vm.is_init_complete(spec, target.as_deref());
                        log::debug!("VM_INIT_CONTEXT 检测 {instruction}，完成={complete}");
                        if complete {
                            vm.vsp_reg = vm.stack_register(&VM_CONTEXT::saved_base(spec, rsp));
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
                // JMP/CALL 立即数由 Capstone 解析为绝对目标，CALL 压栈已由 updateIns 完成。
                if x86.is_some() && (id == X86Insn::X86_INS_JMP as u32 || id == X86Insn::X86_INS_CALL as u32)
                    && let Some(X86OperandType::Imm(target)) = operand {
                    next_address = Some(target as u64);
                }
                if is_jcc {
                    // updateIns 已按当前标志位写入 RIP；上层只接受唯一的常量后继。
                    let target = self.read_rip(&vm, &executor);
                    next_address = Some(Self::transfer_address(&instruction, Some(&target), self.lifter.specification()));
                }
                address = next_address;
            }

            if vm.vm_phase == VM_PHASE::VM_HANDLER && address.is_some() {
                // 初始化只有一个后继，转移指令已将目标写入 VM_CONTEXT。
                self.AddTask(&mut tasks, None, vm, &[]);
            }
        }
    }

    /// 普通分派直接移动 vm；条件分派使用 Handler 出口已求出的 VIP 和边条件。
    #[allow(non_snake_case)]
    fn AddTask(&mut self, tasks: &mut VecDeque<VM_CONTEXT>, source: Option<(u64, u64)>, vm: VM_CONTEXT, branches: &[((u64,u64), Rc<Expr>)]) {
        let Some(vip_reg) = vm.vip_reg else {
            // 未识别 VIP 时不能只凭 RIP 合并入口。
            assert!(branches.is_empty(), "缺少 VIP 寄存器，无法分叉");
            tasks.push_back(vm);
            return;
        };
        let spec = self.lifter.specification();
        let (rsp, rip_reg, _) = self.lifter.vm_registers();
        let read = |reg| u64::try_from(vm.state_map[&StateKey::Register(reg)].as_const().expect("任务入口不是常量")).unwrap();
        let single = branches.is_empty().then(|| ((read(vip_reg), read(rip_reg)), None));
        let mut pending = None;
        for ((vip,rip), condition) in single.into_iter().chain(branches.iter().map(|(v,c)| (*v, Some(c)))) {
            // 先连边再检查目标是否已入队，否则会丢失回边和不同路径汇合处的边。
            if let Some(source) = source {
                let handler = self.handler_cfg.get_mut(&source).unwrap();
                if !handler.successors.contains(&(vip, rip)) { handler.successors.push((vip, rip)); }
                if let Some(cond) = condition {
                    handler.successor_conditions.insert((vip,rip), cond.clone());
                }
            }
            let Entry::Vacant(node) = self.handler_cfg.entry((vip, rip)) else {
                log::debug!("跳过重复入口 VIP:RIP = {vip:#x}:{rip:#x}");
                continue;
            };
            let handler = node.insert(VM_Handler { is_entry: source.is_none(), ..VM_Handler::default() });
            if handler.is_entry && vm.vsp_reg.is_some() {
                let base = VM_CONTEXT::saved_base(spec, rsp);
                for i in 0..VM_CONTEXT::saved_slots(spec) {
                    let address = base.add_offset((i * rsp.size) as u128);
                    let key = StateKey::Memory { space: spec.default_space(), address, size: rsp.size };
                    handler.entry_stack.push(vm.state_map[&key].clone());
                }
            }
            if let Some((pair, cond)) = pending.replace(((vip,rip), condition)) {
                let mut fork = vm.clone();
                fork.select_branch(rip_reg, pair, cond);
                tasks.push_back(fork);
            }
            log::debug!("Handler 入队 VIP:RIP = {vip:#x}:{rip:#x}");
        }
        if let Some((pair, condition)) = pending {
            let mut vm = vm;
            vm.select_branch(rip_reg, pair, condition);
            tasks.push_back(vm);
        }
    }

    /// 控制流切换后的分派序列先用新 VIP 初始化滚动值，再从同一寄存器读取偏移。
    /// 只看直线指令与直接转移，不执行或修改下一任务的状态。
    fn dispatch_vip(&self, mut address: u64) -> Option<Varnode> {
        let mut seen = std::collections::HashSet::new();
        let mut copied = Vec::new();
        let mut resets_base = false;
        let spec = self.lifter.specification();
        while seen.insert(address) {
            let (ins, next) = self.disassemble_instruction(address);
            let detail = self.disassembler.insn_detail(&ins).unwrap();
            let arch = detail.arch_detail();
            let x86 = arch.x86()?;
            let mut operands = x86.operands();
            let dst = operands.next();
            let src = operands.next();
            if matches!(ins.id().0, id if id == X86Insn::X86_INS_CALL as u32 || id == X86Insn::X86_INS_JMP as u32) {
                let X86OperandType::Imm(va) = dst?.op_type else { return None };
                address = va as u64;
                continue;
            }
            if detail.groups().iter().any(|g| g.0 == capstone::InsnGroupType::CS_GRP_JUMP as u8
                || g.0 == capstone::InsnGroupType::CS_GRP_RET as u8) { return None; }
            if let (Some(dst), Some(src)) = (dst,src) {
                // 普通 Handler 也会复制索引寄存器。切换分派时还会以 RIP 相对 LEA 重建基址。
                if ins.id().0 == X86Insn::X86_INS_LEA as u32 && dst.size == 8
                    && let X86OperandType::Mem(mem) = &src.op_type
                    && mem.base().0 == capstone::arch::x86::X86Reg::X86_REG_RIP as u16 {
                    resets_base = true;
                }
                if ins.id().0 == X86Insn::X86_INS_MOV as u32 && src.size == 8
                    && let (X86OperandType::Reg(_), X86OperandType::Reg(reg)) = (dst.op_type,&src.op_type) {
                    copied.push(*reg);
                }
                if src.size == 4 && ins.id().0 != X86Insn::X86_INS_LEA as u32
                    && let X86OperandType::Mem(mem) = src.op_type {
                    if !resets_base { return None; }
                    let reg = copied.iter().find(|&&r| r == mem.base() || r == mem.index() && mem.scale() == 1)?;
                    let name = self.disassembler.reg_name(*reg)?.to_ascii_uppercase();
                    if name == "RSP" { return None; }
                    return spec.register_varnode(spec.register(&name)?.id);
                }
            }
            address = next?;
        }
        None
    }

    /// 只探索当前 Handler，分派时把执行后的上下文交回 FIFO。
    fn explore_handler(&mut self, entry_address: u64, mut vm: VM_CONTEXT, tasks: &mut VecDeque<VM_CONTEXT>) {
        let executor = PcodeSymbolicExecutor { image: Rc::clone(&self.image) };
        let spec = self.lifter.specification();
        let (rsp, rip_reg, result_reg) = self.lifter.vm_registers();
        let arm = self.lifter.architecture == Architecture::Arm64;
        let word = rsp.size;
        let cf = spec.register_varnode(spec.register(if arm { "CY" } else { "CF" }).unwrap().id).unwrap();
        let zf = spec.register_varnode(spec.register(if arm { "ZR" } else { "ZF" }).unwrap().id).unwrap();
        let entry_sp = executor.read_register(&vm.state_map, spec, rsp);
        let entry_vsp = vm.vsp_reg.map(|reg| executor.read_register(&vm.state_map, spec, reg));
        let mut memory_op = None;
        let entry_vip = vm.vip_reg.map(|reg| executor.read_register(&vm.state_map, spec, reg));
        // 执行后 VIP/RIP 已指向后继，当前节点始终使用出队时的入口。
        let entry = entry_vip.as_ref().map(|vip| (u64::try_from(vip.as_const().unwrap()).unwrap(), entry_address));
        // 局部状态保留符号 VIP，不继承内存；路径状态保留具体 VIP 和跨 Handler 的写入。
        let mut handler_state_map = HashMap::new();
        for (key, value) in &vm.state_map {
            if let StateKey::Register(reg) = key && Some(*reg) != vm.vip_reg {
                handler_state_map.insert(StateKey::Register(*reg), Rc::clone(value));
            }
        }
        let mut address = Some(entry_address);
        log::info!("开始探索 VM_HANDLER，入口 {entry_address:#x}");
        if let (Some((vip, rip)), Some(vsp)) = (entry, vm.vsp_reg) {
            log::debug!("Handler {vip:#x}:{rip:#x} VSP={}", spec.registers().nth(usize::from(spec.register_at(vsp).unwrap())).unwrap().name());
        }
        while let Some(current_address) = address {
            let (instruction, mut next_address) = self.disassemble_instruction(current_address);
            let detail = self.disassembler.insn_detail(&instruction).expect("读取 Handler 指令详情失败");
            let is_ret = detail.groups().contains(&capstone::InsnGroupId(capstone::InsnGroupType::CS_GRP_RET as u8));
            let is_jmp = if arm { instruction.id().0 == Arm64Insn::ARM64_INS_BR as u32 } else { instruction.id() == capstone::InsnId(X86Insn::X86_INS_JMP as u32) };
            let is_x86_call = !arm && instruction.id() == capstone::InsnId(X86Insn::X86_INS_CALL as u32);
            let arch = detail.arch_detail();
            let x86 = arch.x86();
            let operand = x86.and_then(|x86| x86.operands().next()).map(|op| op.op_type);
            let is_jmp_imm = is_jmp && matches!(operand, Some(X86OperandType::Imm(_)));
            let is_call_imm = is_x86_call && matches!(operand, Some(X86OperandType::Imm(_)));
            let is_jcc = x86.is_some() && X86_JCC.iter().any(|&cc| instruction.id().0 == cc as u32);
            log::debug!("VM_HANDLER {instruction}");

            // 在写回和别名合并前取证；有多个候选的复合操作不能按单条传送识别。
            if let (Some(x86), Some(vsp)) = (x86, &entry_vsp)
                && let Some(op) = self.memory_effect(instruction.id(), x86, &vm, &handler_state_map, (&entry_sp, vsp), &executor) {
                memory_op = Some(if memory_op.is_none() { op } else { HandlerSemantic::Unknown });
            }
            if let (Some(a), Some(vsp)) = (arch.arm64(), &entry_vsp)
                && let Some(op) = self.arm_memory_effect(instruction.id(), a, &vm, &handler_state_map, (&entry_sp, vsp), &executor) {
                memory_op = Some(if memory_op.is_none() { op } else { HandlerSemantic::Unknown });
            }

            // 同一份 IR 分别执行一次，局部目标用于判断分派，实际路径决定下一条指令。
            let lifted = self.lift_instruction(&instruction, true);
            let mut transfer = None;
            for ins in &lifted {
                executor.updateIns(&mut handler_state_map, ins).expect("Handler 局部符号执行失败");
                let target = executor.updateIns(&mut vm.state_map, ins).expect("Handler 路径符号执行失败");
                if let Some(target) = target {
                    log::trace!("Handler 控制转移目标 {}", target.format(ins.decoded.spec()));
                    transfer = Some(target);
                }
            }
            // 工作栈检查的 CMP 和 Jcc 之间可能夹有 CALL、JMP、LEA。在 CMP 处恢复标志，
            // 后续按实际条件码跳过扩栈路径，不把所有 JA 都当作成立。
            if arm && instruction.id().0 == Arm64Insn::ARM64_INS_CMP as u32 {
                let spec = self.lifter.specification();
                // AArch64 SUBS 的 C 表示无借位，SLEIGH 表达式为 rhs <= lhs。
                let carry = executor.read_register(&vm.state_map, spec, cf);
                let base = Rc::new(Expr::Input(rsp));
                if let Expr::Op { opcode: Opcode::IntLessEqual, args, .. } = carry.as_ref()
                    && args[0].size() == word
                    && let Some(rhs) = crate::symbolic::distance(&args[0], &base)
                    && let Some(lhs) = crate::symbolic::distance(&args[1], &base) {
                    for state in [&mut vm.state_map, &mut handler_state_map] {
                        executor.write_register(state, spec, cf, Expr::constant((lhs as i64 >= rhs as i64) as u128, 1));
                        executor.write_register(state, spec, zf, Expr::constant((lhs == rhs) as u128, 1));
                    }
                }
            }
            if !arm && instruction.id() == capstone::InsnId(X86Insn::X86_INS_CMP as u32) {
                let spec = self.lifter.specification();
                let carry = executor.read_register(&vm.state_map, spec, cf);
                if let Expr::Op { opcode: Opcode::IntLess, args, .. } = carry.as_ref()
                    && args[0].size() == rsp.size {
                    let (a, ai, am, ao) = crate::symbolic::aligned_address(&args[0]);
                    let (b, bi, bm, bo) = crate::symbolic::aligned_address(&args[1]);
                    let (_, si, sm, _) = crate::symbolic::aligned_address(&entry_sp);
                    // x86 工作栈不一定向下对齐。只消解同一入口 ESP 上的栈内比较。
                    if word == 4 && am == 0 && bm == 0 && a == b
                        && matches!(a.map(Rc::as_ref), Some(Expr::Input(reg)) if *reg == rsp) {
                        let (x, y) = (ao as i32, bo as i32);
                        for state in [&mut vm.state_map, &mut handler_state_map] {
                            executor.write_register(state, spec, cf, Expr::constant((x < y) as u128, 1));
                            executor.write_register(state, spec, zf, Expr::constant((x == y) as u128, 1));
                        }
                    }
                    // 一侧是原栈上的虚拟栈指针，另一侧是从当前对齐工作栈计算的边界。
                    if matches!(a.map(Rc::as_ref), Some(Expr::Input(reg)) if *reg == rsp)
                        && a == b && sm != 0
                        && ((am == 0 && bm == sm && bi == si) || (bm == 0 && am == sm && ai == si)) {
                        // 栈内地址不回绕。向下对齐最多后退 mask 字节，区间重叠时仍保留原条件。
                        let x = ai.wrapping_add(ao) as i64 as i128;
                        let y = bi.wrapping_add(bo) as i64 as i128;
                        if x < y - bm as i128 || y < x - am as i128 {
                            for state in [&mut vm.state_map, &mut handler_state_map] {
                                executor.write_register(state, spec, cf, Expr::constant((x < y) as u128, 1));
                                executor.write_register(state, spec, zf, Expr::constant(0, 1));
                            }
                            log::debug!("工作栈检查 {instruction}，CF={}，ZF=0", (x < y) as u8);
                        }
                    }
                }
            }
            if arm && !is_ret && let Some(target) = &transfer {
                next_address = Some(Self::transfer_address(&instruction, Some(target), self.lifter.specification()));
            }
            if is_jmp_imm || is_call_imm {
                let Some(X86OperandType::Imm(target)) = operand else { unreachable!() };
                next_address = Some(target as u64);
            }
            if is_x86_call && !is_call_imm {
                next_address = Some(Self::transfer_address(&instruction, transfer.as_deref(), self.lifter.specification()));
            } else if is_jcc {
                let target = self.read_rip(&vm, &executor);
                next_address = Some(Self::transfer_address(&instruction, Some(&target), self.lifter.specification()));
            }

            // Lift 和符号执行已完成，直接移交 OwnedInsn，分派和退出指令也属于当前节点。
            let instruction = if let Some(entry) = entry {
                self.handler_cfg.get_mut(&entry).unwrap().instructions.push(instruction);
                self.handler_cfg[&entry].instructions.last().unwrap()
            } else {
                &instruction
            };
            if is_ret || (is_jmp && !is_jmp_imm) {
                let spec = self.lifter.specification();
                let sp = executor.read_register(&vm.state_map, spec, rsp);
                // RET 从函数入口的原栈顶取回调用者地址，当前路径结束，不能顺序进入 RET 后的字节。
                if is_ret && match transfer.as_deref() {
                    Some(Expr::Memory { space, address, size }) => !arm && *size == word && *space == spec.default_space() && address.as_ref() == &Expr::Input(rsp),
                    Some(Expr::Input(reg)) => arm && spec.register("x30").and_then(|r| spec.register_varnode(r.id)) == Some(*reg),
                    _ => false,
                } {
                    log::info!("VM 退出 {instruction}，入口 {entry_address:#x}，返回调用者");
                    if let Some(entry) = entry {
                        let handler = self.handler_cfg.get_mut(&entry).unwrap();
                        handler.is_exit = true;
                        handler.semantic = HandlerSemantic::Exit;
                        handler.exit_rax = Some(executor.read_register(&handler_state_map, spec, result_reg));
                    }
                    return;
                }
                let dest = Self::transfer_address(instruction, transfer.as_deref(), spec);
                next_address = Some(dest);
                // 栈上的 OR、局部内存别名等会改写 RET 的表达式。也检查值与真实 RIP
                // 相同的分派寄存器，不能仅凭 VIP 已推进就把内部跳转当成新入口。
                if let (Some(vip), Some(initial)) = (vm.vip_reg, &entry_vip)
                    && sp == entry_sp
                    && executor.read_register(&vm.state_map, spec, vip) != *initial
                    && handler_state_map.iter().any(|(key, value)| {
                        if !matches!(key, StateKey::Register(_)) || vm.state_map.get(key).and_then(|v| v.as_const()) != Some(dest as u128) {
                            return false;
                        }
                        // ADC 可能在入口加偏移后再叠加一个符号进位。
                        let mut sum = value.as_ref();
                        if let Expr::Op { opcode: Opcode::IntAdd, args, .. } = sum
                            && matches!(args[1].as_ref(), Expr::Op { opcode: Opcode::IntZext, .. }) {
                            sum = &args[0];
                        }
                        let Expr::Op { opcode: Opcode::IntAdd, args, size } = sum else { return false };
                        if *size != word { return false; }
                        if word == 4 || arm {
                            let Some(next) = executor.read_register(&vm.state_map, spec, vip).as_const() else { return false };
                            let step = next.wrapping_sub(initial.as_const().unwrap());
                            let step = if word == 4 { step as i32 as i64 } else { step as i64 };
                            return args[1].as_const().is_some() && semantic::reads_stream(&args[0], vip, spec.default_space(), step);
                        }
                        // 分派序列也可能使用自身中间的 RIP 相对地址作为新基址。
                        args[1].as_const().is_some_and(|base| base == entry_address as u128 ||
                            self.handler_cfg[&entry.unwrap()].instructions.iter().any(|ins| ins.address() as u128 == base))
                            && matches!(args[0].as_ref(), Expr::Op { opcode: Opcode::IntSext, args, size: 8 } if args[0].size() == 4)
                    }) {
                    log::info!("Handler 结束 {instruction}，入口 {entry_address:#x}");
                    // 内存间接跳转的 BRANCHIND 只返回目标，不一定写 RIP。
                    executor.write_register(&mut vm.state_map, spec, rip_reg, Expr::constant(dest as u128, rip_reg.size));
                    if !arm && let Some(next) = self.dispatch_vip(dest) && next != vip {
                        log::debug!("VIP 轮转 {dest:#x}：{} → {}", spec.registers().nth(usize::from(spec.register_at(vip).unwrap())).unwrap().name(),
                            spec.registers().nth(usize::from(spec.register_at(next).unwrap())).unwrap().name());
                        vm.vip_reg = Some(next);
                    }
                    let next = executor.read_register(&vm.state_map, spec, vm.vip_reg.unwrap());
                    let mut branches = Vec::new();
                    if next.as_const().is_none() {
                        log::debug!("符号 VIP {dest:#x}，深度 {}", next.depth());
                        for (va, cond) in next.branch_targets(vm.path_condition.as_ref(), &self.image, rsp, spec.default_space()) {
                            log::info!("VM 分支 {entry_address:#x} → {va:#x}:{dest:#x}");
                            branches.push(((va,dest),cond));
                        }
                        assert!(!branches.is_empty(), "当前路径无可行 VIP");
                    }
                    let mut semantic = HandlerSemantic::Unknown;
                    let mut exit = None;
                    if let Some(vsp) = &entry_vsp {
                        semantic = HandlerSemantic::recognize(&handler_state_map, &vm, vsp, (vip, initial), memory_op, spec.default_space());
                        if semantic == HandlerSemantic::PopVip {
                            vm.vsp_reg = vm.stack_register(&vsp.add_offset(word as u128));
                            if word == 8 && let Some(observed) = next.as_const() {
                                exit = self.countdown_exit(entry.unwrap(), &vm, &entry_sp, observed as u64);
                            }
                        }
                    }
                    let handler = self.handler_cfg.get_mut(&entry.unwrap()).unwrap();
                    handler.semantic = semantic;
                    handler.countdown = exit.as_ref().map(|(slot, zero, _)| (*slot, *zero));
                    log::debug!("Handler 语义 {:#x}:{entry_address:#x}: {}", entry.unwrap().0, handler.semantic);
                    self.AddTask(tasks, entry, vm, &branches);
                    // 两个局部去向都沿用父路径约束。归零分支仍由 AddTask 连边和按入口去重。
                    if let Some((slot, zero, exit)) = exit {
                        log::info!("POP_VIP 倒计数 frame+{slot:#x} 归零 → {zero:#x}:{dest:#x}");
                        self.AddTask(tasks, entry, exit, &[]);
                    }
                    return;
                }
                log::debug!("内部转移 {instruction}，RIP={dest:#x}，栈恢复={}", sp == entry_sp);
            }
            address = next_address;
        }
    }

    fn transfer_address(instruction: &capstone::Insn<'_>, target: Option<&Expr>, spec: &sleigh::CompiledSpec) -> u64 {
        let target = target.unwrap_or_else(|| panic!("{instruction} 没有产生转移目标"));
        let va = target.as_const().unwrap_or_else(|| panic!("{instruction} 无法确定唯一后继，目标 = {}", target.summary(spec)));
        u64::try_from(va).unwrap_or_else(|_| panic!("{instruction} 转移目标超出地址范围：{va:#x}"))
    }

    /// 从当前 VM 状态读取 RIP，集中处理 SLEIGH 寄存器定位与符号值查询。
    fn read_rip(&self, vm: &VM_CONTEXT, executor: &PcodeSymbolicExecutor) -> Rc<Expr> {
        let spec = self.lifter.specification();
        let (_, rip, _) = self.lifter.vm_registers();
        executor.read_register(&vm.state_map, spec, rip)
    }

    /// 按地址读取一条 Capstone 指令，同时给出当前连续映射内的顺序后继地址。
    /// OwnedInsn 自己持有指令及详情，上层可直接使用，不依赖临时解码数组的生命周期。
    fn disassemble_instruction(&self, address: u64) -> (capstone::OwnedInsn<'static>, Option<u64>) {
        let bytes = self.image.code(address).unwrap_or_else(|e| panic!("读取指令失败 {address:#x}：{e}"));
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
        let x86 = matches!(self.lifter.architecture, Architecture::X86 | Architecture::X64);
        let push_flags = if self.lifter.architecture == Architecture::X86 { X86Insn::X86_INS_PUSHFD } else { X86Insn::X86_INS_PUSHFQ };
        let mut lifted = if special_lift && x86 && instruction.id().0 == push_flags as u32 {
            let (rsp, _, _) = self.lifter.vm_registers();
            // 仍由 SLEIGH 解码，但跳过完整的 packflags / packeflags 展开。
            let decoded = sleigh::Decoder::new(spec).decode_one(address, instruction.bytes(), &context).unwrap_or_else(|e| panic!("PUSHFQ 解码失败 {address:#x}：{e}"));
            let mut pcode = InstructionPcode::new();
            let unique = spec.space("unique").unwrap().id;
            let bit = Varnode::new(unique, 0, 1);
            let term = Varnode::new(unique, 8, rsp.size);
            let packed = Varnode::new(unique, 16, rsp.size);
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
            let ram = Varnode::constant(usize::from(spec.default_space()) as u64, 4);
            pcode.ops.push(PcodeOp::new(Opcode::IntSub, Some(rsp), vec![rsp, Varnode::constant(rsp.size as u64, rsp.size)]));
            pcode.ops.push(PcodeOp::new(Opcode::Store, None, vec![ram, rsp, packed]));
            vec![LiftedInstruction { decoded, pcode }]
        } else {
            self.lifter.lift(instruction.bytes(), address, &context).unwrap_or_else(|e| panic!("Lift 失败 {address:#x}：{e}"))
        };
        if special_lift && x86 && instruction.id().0 == X86Insn::X86_INS_BSR as u32 {
            // 保留 SLEIGH 生成的取数、ZF 和目的寄存器回写。将位扫描回边改成定宽 LZCOUNT。
            // 零源沿用当前 SLEIGH 的 bitIndex 初值 bits-1，不对未定义的硬件结果作额外假设。
            let zf = spec.register_varnode(spec.register("ZF").unwrap().id).unwrap();
            for ins in &mut lifted {
                let ops = &mut ins.pcode.ops;
                let Some(test) = ops.iter().position(|op| op.output == Some(zf) && op.opcode == Opcode::IntEqual) else { continue };
                let Some(back) = ops.iter().rposition(|op| op.opcode == Opcode::Branch && op.inputs[0].is_constant()) else { continue };
                let Some(copy) = ops.get(back+1).filter(|op| op.opcode == Opcode::Copy) else { continue };
                let index = copy.inputs[0];
                let src = ops[test].inputs[0];
                if back <= test || index.space != spec.space("unique").unwrap().id || index.size != src.size
                    || !matches!(src.size, 2 | 4 | 8) || ops[test].inputs[1] != Varnode::constant(0, src.size) { continue; }
                let mask = Varnode::constant((8 * src.size - 1) as u64, src.size);
                ops.splice(test+1..=back, [
                    PcodeOp::new(Opcode::LzCount, Some(index), vec![src]),
                    PcodeOp::new(Opcode::IntAnd, Some(index), vec![index, mask]),
                    PcodeOp::new(Opcode::IntXor, Some(index), vec![index, mask]),
                ]);
                // 原循环的初始值不再使用，保留寻址和 LOAD。
                if let Some(init) = ops[..test].iter().rposition(|op| op.output == Some(index)
                    && op.opcode == Opcode::Copy && op.inputs.as_slice() == [mask]) {
                    ops.remove(init);
                }
            }
        }
        if special_lift && x86 && instruction.id() == capstone::InsnId(X86Insn::X86_INS_JMP as u32) {
            let detail = self.disassembler.insn_detail(instruction).expect("读取 JMP 操作数失败");
            let arch_detail = detail.arch_detail();
            if let Some(x86) = arch_detail.x86() && let Some(rip) = spec.register("RIP").or_else(|| spec.register("EIP")) {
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
        if special_lift && x86 && instruction.id() == capstone::InsnId(X86Insn::X86_INS_CALL as u32) {
            let detail = self.disassembler.insn_detail(instruction).expect("读取 CALL 详情失败");
            if detail.arch_detail().x86().is_some() && let Some(rip) = spec.register("RIP").or_else(|| spec.register("EIP")) {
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
        if special_lift && x86 {
            let is_xchg = instruction.id() == capstone::InsnId(X86Insn::X86_INS_XCHG as u32);
            for instruction in &mut lifted {
                // 单线程 VMP 分析无需总线锁，只移除 x86 的无参数同步标记。
                instruction.pcode.ops.retain(|op| !(op.opcode == Opcode::CallOther
                    && op.output.is_none() && op.inputs.len() == 1 && op.inputs[0].is_constant()
                    && matches!(spec.pcode_ops().nth(op.inputs[0].offset as usize), Some("LOCK" | "UNLOCK"))));
                // 内存型 XCHG 的 SLEIGH 规则只回写 r32。交换完成后清高位，避免影响旧地址和写入内存的值。
                let ops = &mut instruction.pcode.ops;
                if is_xchg && ops.iter().any(|op| op.opcode == Opcode::Store)
                    && let Some(dst) = ops.last().and_then(|op| op.output)
                    && dst.size == 4 && let Some(slice) = spec.enclosing_register(dst)
                    && let Some(root) = spec.register_varnode(slice.register)
                    && root.size == 8 && root.offset == dst.offset {
                    ops.push(PcodeOp::new(Opcode::IntZext, Some(root), vec![dst]));
                }
            }
        }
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
