use super::*;
use crate::{Expr, StateKey, disasm::{self, Architecture}, pcode::PcodeOp};

#[test]
fn unresolved_transfer_never_executes_fallthrough() {
    let cs = Rc::new(disasm::new(Architecture::X64).unwrap());
    let lifter = Rc::new(PcodeLifter::new(Architecture::X64).unwrap());
    let spec = lifter.specification();
    let vip = spec.register_varnode(spec.register("R10").unwrap().id).unwrap();
    let pe = Pe::new(std::env::current_exe().unwrap()).unwrap();
    let text = pe.sections().unwrap().into_iter().find(|s| s.name() == ".text").unwrap();
    let pc = pe.header().unwrap().image_base + text.virtual_address as u64 + text.raw_size as u64 - 3;
    let mut f = PcodeFunction::new(pc, Rc::new(pe), cs, lifter);
    for code in [[0xff, 0xe0, 0x90], [0xff, 0xd0, 0x90], [0xff, 0x20, 0x90], [0x50, 0xc3, 0x90]] {
        // jmp rax、call rax、jmp [rax]、push rax; ret。最后的 NOP 都不应被执行。
        Rc::get_mut(&mut f.image).unwrap().patch(text.raw_offset + text.raw_size - 3, &code).unwrap();
        for handler in [false,true] {
            let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                if handler {
                    let mut vm = VM_CONTEXT { vip_reg: Some(vip), vm_phase: VM_PHASE::VM_HANDLER, ..Default::default() };
                    vm.state_map.insert(StateKey::Register(vip), Expr::constant(pc as u128, 8));
                    f.handler_cfg.insert((pc, pc), VM_Handler::default());
                    f.explore_handler(pc, vm, &mut VecDeque::new());
                } else {
                    f.explore_cfg();
                }
            })).unwrap_err();
            let message = failed.downcast::<String>().unwrap();
            assert!(message.contains("无法确定唯一后继"), "{message}");
        }
    }
}

#[test]
fn nonzero_conditions_and_shared_expression_output() {
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let image = Pe::new(std::env::current_exe().unwrap()).unwrap();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let base = image.header().unwrap().image_base;
    let x = Rc::new(Expr::Input(reg("AL")));
    let a = Expr::constant((base+100) as u128, 8);
    let b = Expr::constant((base+200) as u128, 8);
    for mask in [1,2,0x80,0xff] {
        let test = Expr::op(Opcode::IntAnd, vec![x.clone(),Expr::constant(mask,1)], 1).unwrap();
        let target = Expr::ite(test.clone(), a.clone(), b.clone());
        let solve = |path| target.branch_targets(path, &image, reg("RSP"), spec.default_space());
        assert_eq!(solve(None).len(), 2);
        assert_eq!(solve(Some(&test)).iter().map(|e| e.0).collect::<Vec<_>>(), [base+100]);
    }
    let mut dag = x;
    for _ in 0..80 { dag = Expr::op(Opcode::IntAdd, vec![dag.clone(), dag], 1).unwrap(); }
    let text = dag.format(spec);
    assert_eq!(text.matches(" + ").count(), 80);
    assert!(text.len() < 3000);
    assert_eq!(dag.summary(spec), "IntAdd [depth=80]");
}

#[test]
fn handler_cfg_keeps_merge_and_loop_edges_without_requeuing() {
    let cs = Rc::new(disasm::new(Architecture::X64).unwrap());
    let lifter = Rc::new(PcodeLifter::new(Architecture::X64).unwrap());
    let image = Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap());
    let mut function = PcodeFunction::new(0x1000, image, cs, lifter.clone());
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let (vip, rip) = (reg("R10"), reg("RIP"));
    let task = |(v, r): (u64, u64)| {
        let mut vm = VM_CONTEXT { vm_phase: VM_PHASE::VM_HANDLER, vip_reg: Some(vip), ..VM_CONTEXT::default() };
        vm.state_map.insert(StateKey::Register(vip), Expr::constant(v as u128, 8));
        vm.state_map.insert(StateKey::Register(rip), Expr::constant(r as u128, 8));
        vm
    };
    let mut queue = VecDeque::new();
    let (a, b, c, d) = ((1, 10), (2, 10), (1, 11), (3, 12));
    function.AddTask(&mut queue, None, task(a), &[]);
    queue.pop_front().unwrap();
    // A 分叉到 B/C，B 和 C 同时指向 D，D 再回到 A 和自身。
    let edge = |key| (key, Expr::constant(1,1));
    function.AddTask(&mut queue, Some(a), task(b), &[edge(b), edge(c), edge(b)]);
    for (source, expected) in [(b, task(b)), (c, task(c))] {
        assert_eq!(queue.pop_front().unwrap().state_map, expected.state_map);
        function.AddTask(&mut queue, Some(source), task(d), &[]);
    }
    assert_eq!(queue.pop_front().unwrap().state_map, task(d).state_map);
    function.AddTask(&mut queue, Some(d), task(a), &[edge(a), edge(d)]);
    assert!(queue.is_empty());
    let graph = &function.handler_cfg;
    assert_eq!(graph.len(), 4);
    assert!(graph[&a].is_entry);
    assert_eq!(graph[&a].successors, [b, c]);
    assert_eq!(graph[&b].successors, [d]);
    assert_eq!(graph[&c].successors, [d]);
    assert_eq!(graph[&d].successors, [a, d]);

    // 将 B 到 D 的路径延长，地址顺序故意与执行顺序不同；D 仍因汇合而另起一块。
    let (e, f) = ((9, 10), (4, 10));
    function.handler_cfg.get_mut(&b).unwrap().successors = vec![e];
    function.handler_cfg.insert(e, VM_Handler { semantic: HandlerSemantic::PushImm { value: 42, size: 4 }, successors: vec![f], ..VM_Handler::default() });
    function.handler_cfg.insert(f, VM_Handler { semantic: HandlerSemantic::Add(4), successors: vec![d], ..VM_Handler::default() });
    let dot = function.handler_cfg_dot();
    // 即使有回边指向首块，展示入口仍只连到 is_entry，且不写入真实 CFG。
    assert!(dot.contains(r#"VM_ENTRY [label="VM_ENTRY\nVA: 0x1000""#));
    assert_eq!(dot.matches("VM_ENTRY -> ").count(), 1);
    assert!(dot.contains("VM_ENTRY -> v1_rA "));
    assert_eq!(function.handler_cfg.len(), 6);
    assert_eq!(dot.matches(" -> ").count(), 7);
    assert!(dot.contains(r#"v2_rA [label="0x2 : 0xA  UNKNOWN\l0x9 : 0xA  PUSH_IMM.32 0x2A\l0x4 : 0xA  ADD.32\l""#));
    for edge in ["v2_rA -> v3_rC", "v1_rB -> v3_rC", "v3_rC -> v1_rA", "v3_rC -> v3_rC"] {
        assert!(dot.contains(edge), "丢失 CFG 边：{edge}");
    }
    let svg = graphviz_pure::render_dot(&dot, "dot", "svg").unwrap().into_output();
    assert_eq!(svg.matches("class=\"node\"").count(), 5);
    assert_eq!(svg.matches("class=\"edge\"").count(), 7);
    assert!(svg.contains("VA: 0x1000"));
}

#[test]
fn pop_vip_recovers_countdown_without_requeuing_the_loop() {
    use HandlerSemantic::*;
    let image = Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap());
    let section = image.sections().unwrap().into_iter().find(|s| s.name() == ".text").unwrap();
    let repeat = image.header().unwrap().image_base + section.virtual_address as u64;
    let exit = repeat + 1;
    let dispatch = repeat + 0x40;
    let lifter = Rc::new(PcodeLifter::new(Architecture::X64).unwrap());
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let mut f = PcodeFunction::new(repeat, image.clone(), Rc::new(disasm::new(Architecture::X64).unwrap()), lifter.clone());
    let exec = PcodeSymbolicExecutor { image };
    let (vip, vsp, rip) = (reg("R9"), reg("R11"), reg("RIP"));
    let frame = Expr::constant(0x1000,8);
    let stack = Expr::constant(0x2000,8);
    let ram = spec.default_space();
    let mut vm = VM_CONTEXT { vip_reg: Some(vip), vsp_reg: Some(vsp), vm_phase: VM_PHASE::VM_HANDLER, ..Default::default() };
    for (r,v) in [(vip,repeat),(vsp,0x2000),(rip,dispatch)] {
        exec.write_register(&mut vm.state_map,spec,r,Expr::constant(v as u128,8));
    }
    let push = |offset| PushSlot {offset,size:8};
    let pop = |offset| PopSlot {offset,size:8};
    let imm = |value| PushImm {value,size:8};
    // 用不同的槽、地址和计数值构造倒计数。由 d=n-1 的零判定位选择 base 或 base+1。
    let ops = [
        pop(8), imm(1), push(8), pop(16), push(16), push(16), Nor(8), Add(8),
        PushVsp, Load(8), Nor(8), pop(24), PushImm {value:63,size:2},
        imm(i64::MAX as u64), push(24), Add(8), push(24), Nor(8), imm(1<<63), Nand(8),
        PushVsp, Load(8), Nor(8), Shr(8), imm(repeat), Add(8), pop(32), push(24), push(32), PopVip,
    ];
    let source = (ops.len() as u64-1,dispatch);
    for (i,semantic) in ops.into_iter().enumerate() {
        let successors = if semantic == PopVip { vec![] } else { vec![(i as u64+1,dispatch)] };
        f.handler_cfg.insert((i as u64,dispatch),VM_Handler { semantic, successors, ..Default::default() });
    }
    let write = |vm:&mut VM_CONTEXT, addr:&Rc<Expr>, v:u64| exec.write_memory(&mut vm.state_map,ram,addr.clone(),Expr::constant(v as u128,8));
    write(&mut vm,&frame.add_offset(16),7);
    write(&mut vm,&frame.add_offset(32),repeat);
    write(&mut vm,&stack,6);
    let (slot,zero,terminal) = f.countdown_exit(source,&vm,&frame,repeat).unwrap();
    assert_eq!((slot,zero),(16,exit));
    assert_eq!(exec.read_memory(&terminal.state_map,ram,stack.clone(),8).as_const(),Some(0));
    assert_eq!(exec.read_memory(&vm.state_map,ram,stack.clone(),8).as_const(),Some(6));
    let mut q=VecDeque::new();
    f.handler_cfg.insert((repeat,dispatch),VM_Handler::default());
    f.AddTask(&mut q,Some(source),vm.clone(),&[]);
    f.AddTask(&mut q,Some(source),terminal,&[]);
    assert_eq!(q.len(),1);
    assert_eq!(f.handler_cfg[&source].successors,[(repeat,dispatch),(exit,dispatch)]);
    assert_eq!(f.read_rip(&q[0],&exec).as_const(),Some(dispatch as u128));
    assert!(q[0].path_condition.is_none());
    // 计数未传出、或下一 VIP 根本不受计数影响时，不得构造第二条边。
    write(&mut vm,&stack,5);
    assert!(f.countdown_exit(source,&vm,&frame,repeat).is_none());
    write(&mut vm,&stack,6);
    f.handler_cfg.get_mut(&(28,dispatch)).unwrap().semantic=imm(repeat);
    assert!(f.countdown_exit(source,&vm,&frame,repeat).is_none());
}

#[test]
fn handler_semantics_require_stack_and_data_flow_evidence() {
    use HandlerSemantic::*;
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let (sp, ip, rotated) = (reg("R11"), reg("R10"), reg("RBX"));
    let vsp = Rc::new(Expr::Input(reg("RSP")));
    let vip = Expr::constant(0x1000, 8);
    let ram = spec.default_space();
    let load = |offset, size| Rc::new(Expr::Memory { space: ram, address: vsp.add_offset(offset), size });
    let mut vm = VM_CONTEXT { vip_reg: Some(ip), vsp_reg: Some(sp), ..Default::default() };
    let mut local = HashMap::new();
    let classify = |state: &VM_CONTEXT, map: &HashMap<_,_>| HandlerSemantic::recognize(map, state, &vsp, (ip, &vip), None, ram);

    // 两个 8 位操作数各占一个 2 字节栈槽；不能把读同一位置两次也识别为双输入 NAND。
    let op = |offset| {
        let x = Expr::op(Opcode::IntNegate, vec![load(0,1)], 1).unwrap();
        let y = Expr::op(Opcode::IntNegate, vec![load(offset,1)], 1).unwrap();
        let or = Expr::op(Opcode::IntOr, vec![x,y], 1).unwrap();
        Expr::op(Opcode::IntZext, vec![or], 2).unwrap()
    };
    let result = StateKey::Memory { space: ram, address: vsp.add_offset(2), size: 2 };
    vm.state_map.insert(StateKey::Register(sp), vsp.add_offset(2));
    local.insert(result.clone(), op(2));
    assert_eq!(classify(&vm,&local), Nand(1));
    local.insert(result, op(0));
    assert_eq!(classify(&vm,&local), Unknown);

    // 仅有常量写入和 VIP 步长，没有字节码读取证据，不应误判 PUSH_IMM。
    local.clear();
    let out = vsp.add_offset((-4i64) as u128);
    let key = StateKey::Memory { space: ram, address: out.clone(), size: 4 };
    vm.state_map.insert(StateKey::Register(sp), out);
    vm.state_map.insert(StateKey::Register(ip), vip.add_offset(8));
    vm.state_map.insert(key.clone(), Expr::constant(42,4));
    local.insert(key.clone(), Expr::constant(42,4));
    assert_eq!(classify(&vm,&local), Unknown);
    local.insert(key, Rc::new(Expr::Memory { space: ram, address: Rc::new(Expr::Input(ip)), size: 4 }));
    assert_eq!(classify(&vm,&local), PushImm { value: 42, size: 4 });

    // 新栈顶的唯一持有者可成为下一任务的 VSP；有歧义时不能按 HashMap 顺序任选。
    local.clear();
    local.insert(StateKey::Register(ip), load(0,8));
    vm.state_map.insert(StateKey::Register(rotated), vsp.add_offset(8));
    assert_eq!(classify(&vm,&local), PopVip);
    assert_eq!(vm.stack_register(&vsp.add_offset(8)), Some(rotated));
    vm.state_map.insert(StateKey::Register(sp), vsp.add_offset(8));
    assert_eq!(classify(&vm,&local), Unknown);
}

#[test]
fn vip_mask_and_indexed_table_keep_path_constraints() {
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let mut image = Pe::new(std::env::current_exe().unwrap()).unwrap();
    let section = image.sections().unwrap().into_iter().find(|s| s.name() == ".text").unwrap();
    let base = image.header().unwrap().image_base;
    let table = base + section.virtual_address as u64;
    // 索引 0 和 2 共用一个目标，索引 3 在范围外。先求掩码分支，再带入读表。
    image.patch(section.raw_offset, &[4,0,0,0, 8,0,0,0, 4,0,0,0, 12,0,0,0]).unwrap();
    let x = Expr::extract(&Rc::new(Expr::Input(reg("RCX"))), 0, 4);
    let valid = Expr::op(Opcode::IntLess, vec![x.clone(), Expr::constant(3,4)], 1).unwrap();
    let valid = Expr::op(Opcode::IntZext, vec![valid], 8).unwrap();
    let mask = Expr::op(Opcode::Int2Comp, vec![valid], 8).unwrap();
    let vip = Expr::op(Opcode::IntAnd, vec![mask, Expr::constant(16,8)], 8).unwrap().add_offset(table as u128);
    let solve = |v: &Expr, path| v.branch_targets(path, &image, reg("RSP"), spec.default_space());
    let paths = solve(&vip, None);
    assert_eq!(paths.iter().map(|p| p.0).collect::<Vec<_>>(), [table, table+16]);
    let x = Expr::op(Opcode::IntZext, vec![x], 8).unwrap();
    let offset = Expr::op(Opcode::IntLeft, vec![x.clone(), Expr::constant(2,1)], 8).unwrap();
    let address = offset.add_offset(table as u128);
    let load = Rc::new(Expr::Memory { space: spec.default_space(), address, size: 4 });
    let target = Expr::op(Opcode::IntZext, vec![load], 8).unwrap().add_offset(base as u128);
    let cases = solve(&target, Some(&paths[1].1));
    assert_eq!(cases.iter().map(|p| p.0).collect::<Vec<_>>(), [base+4, base+8]);
    let index = x.add_offset(table as u128);
    let merged = solve(&index, Some(&cases[0].1));
    assert_eq!(merged.iter().map(|p| p.0).collect::<Vec<_>>(), [table, table+2]);
}

#[test]
fn init_vip_uses_the_effective_read_address() {
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let cs = disasm::new(Architecture::X64).unwrap();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let mut vm = VM_CONTEXT::default();
    // mov eax, [rdx + r11 - 0x20]：辅助寄存器和位移抵消后，只有 R11 指向取数地址。
    let ins = cs.disasm_count(&[0x42, 0x8b, 0x44, 0x1a, 0xe0], 0x1000, 1).unwrap();
    let detail = cs.insn_detail(&ins[0]).unwrap();
    let X86OperandType::Mem(mem) = detail.arch_detail().x86().unwrap().operands().nth(1).unwrap().op_type else { unreachable!() };
    vm.state_map.insert(StateKey::Register(reg("R11")), Expr::constant(0x140009000, 8));
    assert_eq!(vm.init_vip(spec, &cs, mem), None);
    vm.state_map.insert(StateKey::Register(reg("RDX")), Expr::constant(0x20, 8));
    assert_eq!(vm.init_vip(spec, &cs, mem), Some((reg("R11"), 0x140009000)));
    vm.state_map.insert(StateKey::Register(reg("R11")), Expr::constant(0x20, 8));
    assert_eq!(vm.init_vip(spec, &cs, mem), None);
}

#[test]
fn readonly_image_loads_and_overrides() {
    let mut image = Pe::new(std::env::current_exe().unwrap()).unwrap();
    let base = image.header().unwrap().image_base;
    let section = image.sections().unwrap().into_iter().find(|s| s.name() == ".text").unwrap();
    let va = base + section.virtual_address as u64;
    image.patch(section.raw_offset, &[0xf8, 0x7b, 0x40, 0x78]).unwrap();
    let exec = PcodeSymbolicExecutor { image: Rc::new(image) };
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let mut vm = VM_CONTEXT::default();
    let state = &mut vm.state_map;
    let stack = exec.read_register(state, spec, reg("RSP"));
    exec.write_memory(state, spec.default_space(), stack, Expr::constant(0, 8));
    exec.write_register(state, spec, reg("R10"), Expr::constant(va as u128, 8));
    let load = lifter.lift(&[0x45, 0x8b, 0x0a], 0x1000, &spec.new_context()).unwrap(); // mov r9d, [r10]
    exec.updateIns(state, &load[0]).unwrap();
    assert_eq!(exec.read_register(state, spec, reg("R9")).as_const(), Some(0x78407bf8));
    exec.write_memory(state, spec.default_space(), Expr::constant(va as u128 + 1, 8), Expr::constant(0xaa, 1));
    exec.updateIns(state, &load[0]).unwrap();
    assert_eq!(exec.read_register(state, spec, reg("R9")).as_const(), Some(0x7840aaf8));
    let mut direct = lifter.lift(&[0x90], 0x1000, &spec.new_context()).unwrap().remove(0);
    direct.pcode.ops = vec![PcodeOp::new(Opcode::Copy, Some(reg("EAX")), vec![Varnode::new(spec.default_space(), va, 4)])];
    exec.updateIns(state, &direct).unwrap();
    assert_eq!(exec.read_register(state, spec, reg("EAX")).as_const(), Some(0x7840aaf8));
    let writable = exec.image.sections().unwrap().into_iter().find(|s| s.name() == ".data").unwrap();
    exec.write_register(state, spec, reg("R10"), Expr::constant((base + writable.virtual_address as u64) as u128, 8));
    exec.updateIns(state, &load[0]).unwrap();
    assert_eq!(exec.read_register(state, spec, reg("R9")).as_const(), None);
    let end = va + section.raw_size.min(section.virtual_size) as u64;
    assert!(exec.image.readonly_data_at_va(end - 1, 2).unwrap().is_none());
}

#[test]
fn vm_init_dispatch_requires_saved_context_and_work_stack() {
    let pc = 0x140002000;
    let cs = Rc::new(disasm::new(Architecture::X64).unwrap());
    let lifter = Rc::new(PcodeLifter::new(Architecture::X64).unwrap());
    let image = Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap());
    let mut function = PcodeFunction::new(pc, image, cs.clone(), lifter.clone());
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let exec = PcodeSymbolicExecutor { image: function.image.clone() };
    let mut vm = VM_CONTEXT::default();
    let initial = exec.read_register(&vm.state_map, spec, reg("RSP"));
    let mut step = |vm: &mut VM_CONTEXT, bytes: &[u8]| {
        let decoded = cs.disasm_count(bytes, pc, 1).unwrap();
        let lifted = function.lift_instruction(&decoded[0], true);
        exec.updateIns(&mut vm.state_map, &lifted[0]).unwrap()
    };
    // 使用不同的保存顺序、保存区指针寄存器和间接跳转寄存器。
    step(&mut vm, &[0x9c]);
    for n in [0, 1, 2, 3, 5, 6, 7] { step(&mut vm, &[0x50 + n]); }
    for n in 0..8 { step(&mut vm, &[0x41, 0x50 + n]); }
    step(&mut vm, &[0x6a, 0]);
    step(&mut vm, &[0x48, 0x89, 0xe6]); // mov rsi, rsp
    let delta = Expr::op(Opcode::IntSext, vec![exec.read_register(&vm.state_map, spec, reg("EDX"))], 8).unwrap();
    exec.write_register(&mut vm.state_map, spec, reg("RAX"), delta.add_offset(pc as u128));
    let target = step(&mut vm, &[0xff, 0xe0]); // jmp rax
    assert!(!vm.is_init_complete(spec, target.as_deref()));
    step(&mut vm, &[0x48, 0x81, 0xec, 0, 2, 0, 0]); // sub rsp, 0x200
    assert!(!vm.is_init_complete(spec, None));
    assert!(!vm.is_init_complete(spec, Some(&Expr::constant(pc as u128, 8))));
    let target = step(&mut vm, &[0xff, 0xe0]);
    assert!(vm.is_init_complete(spec, target.as_deref()));
    step(&mut vm, &[0x50]); // push rax
    let ret = step(&mut vm, &[0xc2, 0x10, 0]);
    assert_eq!(ret, target);
    assert!(vm.is_init_complete(spec, ret.as_deref()));
    // 保存区中一个槽被重复的入口值替代，即使槽总数不变也不能通过。
    let slot = initial.add_offset(16u128.wrapping_neg());
    exec.write_memory(&mut vm.state_map, spec.default_space(), slot, Rc::new(Expr::Input(reg("RBX"))));
    assert!(!vm.is_init_complete(spec, ret.as_deref()));
}

#[test]
fn special_xchg_removes_locks_and_preserves_exchange() {
    let pc = 0x14007ed1b;
    let cs = Rc::new(disasm::new(Architecture::X64).unwrap());
    let lifter = Rc::new(PcodeLifter::new(Architecture::X64).unwrap());
    let image = Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap());
    let mut function = PcodeFunction::new(pc, image, cs.clone(), lifter.clone());
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let exec = PcodeSymbolicExecutor { image: function.image.clone() };
    // 无前缀 XCHG 内存形式同样隐式 LOCK；覆盖字节、32 位、64 位及显式前缀。
    for (bytes, size, name) in [
        (&[0x86, 0x03][..], 1, "AL"),
        (&[0x87, 0x03][..], 4, "EAX"),
        (&[0x48, 0x87, 0x03][..], 8, "RAX"),
        (&[0xf0, 0x48, 0x87, 0x03][..], 8, "RAX"),
    ] {
        let ins = cs.disasm_count(bytes, pc, 1).unwrap();
        let normal = function.lift_instruction(&ins[0], false).remove(0).pcode;
        let userops = normal.ops.iter().filter(|op| op.opcode == Opcode::CallOther)
            .map(|op| spec.pcode_ops().nth(op.inputs[0].offset as usize).unwrap()).collect::<Vec<_>>();
        assert_eq!(userops, ["LOCK", "UNLOCK"]);
        let lifted = function.lift_instruction(&ins[0], true);
        let expected = normal.ops.into_iter().filter(|op| op.opcode != Opcode::CallOther).collect::<Vec<_>>();
        assert!(lifted[0].pcode.ops.starts_with(&expected), "清高位之前必须先完成交换");
        let mut vm = VM_CONTEXT::default();
        exec.write_register(&mut vm.state_map, spec, reg("RBX"), Expr::constant(0x1000, 8));
        exec.write_register(&mut vm.state_map, spec, reg("RAX"), Expr::constant(0xffffffffffff1234, 8));
        let address = Expr::constant(0x1000, 8);
        let old_reg = exec.read_register(&vm.state_map, spec, reg(name));
        exec.write_memory(&mut vm.state_map, spec.default_space(), address.clone(), Expr::constant(0x56, size));
        assert_eq!(exec.updateIns(&mut vm.state_map, &lifted[0]).unwrap(), None);
        assert_eq!(exec.read_register(&vm.state_map, spec, reg(name)).as_const(), Some(0x56));
        assert_eq!(exec.read_memory(&vm.state_map, spec.default_space(), address, size), old_reg);
        if size == 1 {
            assert_eq!(exec.read_register(&vm.state_map, spec, reg("RAX")).as_const(), Some(0xffffffffffff1256));
        } else {
            assert_eq!(exec.read_register(&vm.state_map, spec, reg("RAX")).as_const(), Some(0x56));
        }
    }
}

#[test]
fn shr_masked_count_preserves_or_sets_overflow_before_jg() {
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let exec = PcodeSymbolicExecutor { image: Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap()) };
    for (count, old, expected) in [(0x81, 0, 1), (0x20, 1, 1), (0x20, 0, 0)] {
        let mut state = HashMap::new();
        exec.write_register(&mut state, spec, reg("RAX"), Expr::constant(0xff, 8));
        exec.write_register(&mut state, spec, reg("OF"), Expr::constant(old, 1));
        let bytes = [0xc0, 0xe8, count]; // shr al, imm8
        let ins = lifter.lift(&bytes, 0x1000, &spec.new_context()).unwrap();
        exec.updateIns(&mut state, &ins[0]).unwrap();
        assert_eq!(exec.read_register(&state, spec, reg("OF")).as_const(), Some(expected));
        if count == 0x81 {
            let jg = lifter.lift(&[0x7f, 0x10], 0x1003, &spec.new_context()).unwrap();
            exec.updateIns(&mut state, &jg[0]).unwrap();
            assert_eq!(exec.read_register(&state, spec, reg("RIP")).as_const(), Some(0x1005));
        }
    }
}

#[test]
fn jcc_updates_rip_from_current_flags() {
    let pc = 0x1400d78c3;
    let cs = disasm::new(Architecture::X64).unwrap();
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let exec = PcodeSymbolicExecutor { image: Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap()) };
    for cc in 0..16 {
        let bytes = [0x0f, 0x80 + cc, 0x43, 0xfc, 0xfe, 0xff];
        let instruction = cs.disasm_count(&bytes, pc, 1).unwrap();
        let X86OperandType::Imm(dest) = cs.insn_detail(&instruction[0]).unwrap().arch_detail().x86().unwrap().operands().next().unwrap().op_type else { unreachable!() };
        assert_eq!(dest as u64, 0x1400c750c);
        let lifted = lifter.lift(&bytes, pc, &spec.new_context()).unwrap();
        for flags in 0..32 {
            let mut vm = VM_CONTEXT::default();
            for (i, name) in ["OF", "CF", "ZF", "SF", "PF"].iter().enumerate() {
                exec.write_register(&mut vm.state_map, spec, reg(name), Expr::constant(((flags >> i) & 1) as u128, 1));
            }
            // 预先留下旧 RIP，条件不成立时也必须覆盖它。
            exec.write_register(&mut vm.state_map, spec, reg("RIP"), Expr::constant(0xdeadbeef, 8));
            let [of, cf, zf, sf, pf] = std::array::from_fn(|i| flags & (1 << i) != 0);
            let taken = match cc {
                0 => of, 1 => !of, 2 => cf, 3 => !cf, 4 => zf, 5 => !zf, 6 => cf || zf, 7 => !cf && !zf,
                8 => sf, 9 => !sf, 10 => pf, 11 => !pf, 12 => sf != of, 13 => sf == of, 14 => zf || sf != of, 15 => !zf && sf == of,
                _ => unreachable!(),
            };
            exec.updateIns(&mut vm.state_map, &lifted[0]).unwrap();
            let rip = exec.read_register(&vm.state_map, spec, reg("RIP"));
            assert_eq!(rip.as_const(), Some(if taken { dest as u128 } else { pc as u128 + 6 }), "cc={cc}, flags={flags}");
        }
        let mut vm = VM_CONTEXT::default();
        exec.updateIns(&mut vm.state_map, &lifted[0]).unwrap();
        let rip = exec.read_register(&vm.state_map, spec, reg("RIP"));
        assert!(matches!(rip.as_ref(), Expr::Ite { .. }), "未确定标志位应产生条件 RIP：{rip:?}");
        assert_eq!(rip.as_const(), None);
    }
}

#[test]
fn special_pushfq_keeps_only_branch_flags() {
    let pc = 0x14000825e;
    let image = Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap());
    let cs = Rc::new(disasm::new(Architecture::X64).unwrap());
    let lifter = Rc::new(PcodeLifter::new(Architecture::X64).unwrap());
    let mut f = PcodeFunction::new(pc, image, cs.clone(), lifter.clone());
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let decoded = cs.disasm_count(&[0x9c], pc, 1).unwrap();
    let exec = PcodeSymbolicExecutor { image: f.image.clone() };
    let normal = f.lift_instruction(&decoded[0], false).remove(0).pcode;
    let special = f.lift_instruction(&decoded[0], true);
    let ops = &special[0].pcode.ops;
    assert!(ops.len() < normal.ops.len());
    for name in ["NT", "DF", "IF", "TF", "AF", "ID", "VIP", "VIF", "AC"] {
        assert!(normal.ops.iter().any(|op| op.inputs.contains(&reg(name))));
        assert!(!ops.iter().any(|op| op.inputs.contains(&reg(name))));
    }
    // 穷举五个条件标志，其他位保持符号值，确保没有额外输入污染栈顶。
    for flags in (0..=0x8c5).filter(|n| n & !0x8c5 == 0) {
        let mut vm = VM_CONTEXT::default();
        exec.write_register(&mut vm.state_map, spec, reg("RSP"), Expr::constant(0x1000, 8));
        for (name, bit) in [("CF", 0), ("PF", 2), ("ZF", 6), ("SF", 7), ("OF", 11)] {
            exec.write_register(&mut vm.state_map, spec, reg(name), Expr::constant((flags >> bit) & 1, 1));
        }
        assert_eq!(exec.updateIns(&mut vm.state_map, &special[0]).unwrap(), None);
        let rsp = exec.read_register(&vm.state_map, spec, reg("RSP"));
        assert_eq!(rsp.as_const(), Some(0xff8));
        assert_eq!(vm.state_map[&StateKey::Memory { space: spec.default_space(), address: rsp, size: 8 }].as_const(), Some(flags));
    }

    // 符号标志在 PUSHFQ / POPFQ 往返后恢复原值，无须留下恒等绑定。
    let mut vm = VM_CONTEXT::default();
    exec.updateIns(&mut vm.state_map, &special[0]).unwrap();
    let pop = cs.disasm_count(&[0x9d], pc + 1, 1).unwrap();
    let lifted = f.lift_instruction(&pop[0], true);
    exec.updateIns(&mut vm.state_map, &lifted[0]).unwrap();
    for name in ["ID", "IF", "TF", "DF", "AF", "NT", "AC"] {
        assert_eq!(exec.read_register(&vm.state_map, spec, reg(name)).as_const(), Some(0), "{name}");
    }
    for name in ["CF", "PF", "ZF", "SF", "OF"] {
        let value = exec.read_register(&vm.state_map, spec, reg(name));
        assert_eq!(value.format(spec), format!("{name}_init"));
        assert!(!vm.state_map.contains_key(&StateKey::Register(reg(name))));
    }
}

#[test]
fn flag_inputs_have_one_effective_bit() {
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let exec = PcodeSymbolicExecutor { image: Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap()) };
    let mut vm = VM_CONTEXT::default();
    for name in ["CF", "PF", "AF", "ZF", "SF", "TF", "IF", "DF", "OF", "NT", "RF", "VM", "AC", "VIF", "VIP", "ID"] {
        let flag = exec.read_register(&vm.state_map, spec, reg(name));
        let apply = |op, k| Expr::op(op, vec![flag.clone(), Expr::constant(k, 1)], 1).unwrap();
        assert_eq!(flag.size(), 1);
        assert_eq!(apply(Opcode::IntAnd, 1), flag);
        assert_eq!(apply(Opcode::IntAnd, 0xfe).as_const(), Some(0));
        assert_eq!(apply(Opcode::IntNotEqual, 0), flag);
        assert_eq!(apply(Opcode::IntEqual, 1), flag);
        assert_eq!(apply(Opcode::IntLess, 2).as_const(), Some(1));
        assert_eq!(apply(Opcode::IntOr, 1).as_const(), Some(1));
        assert_eq!(apply(Opcode::IntXor, 1).format(spec), format!("!{name}_init"));
    }
    for name in ["AL", "IOPL"] {
        let byte = exec.read_register(&vm.state_map, spec, reg(name));
        let masked = Expr::op(Opcode::IntAnd, vec![byte.clone(), Expr::constant(1, 1)], 1).unwrap();
        assert_ne!(masked, byte);
        assert_eq!(masked.as_const(), None);
    }
    for k in [0xfe, 0xff] {
        exec.write_register(&mut vm.state_map, spec, reg("CF"), Expr::constant(k, 1));
        assert_eq!(exec.read_register(&vm.state_map, spec, reg("CF")).as_const(), Some(k & 1));
    }
}

#[test]
fn execute_lifted_x64() {
    let pc = 0x1400018d0;
    let image = Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap());
    let cs = Rc::new(disasm::new(Architecture::X64).unwrap());
    let lifter = Rc::new(PcodeLifter::new(Architecture::X64).unwrap());
    let mut f = PcodeFunction::new(pc, image, cs.clone(), lifter.clone());
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let ram = spec.default_space();
    let exec = PcodeSymbolicExecutor { image: f.image.clone() };
    let mut step = |vm: &mut VM_CONTEXT, bytes: &[u8], special| {
        let decoded = cs.disasm_count(bytes, pc, 1).unwrap();
        let lifted = f.lift_instruction(&decoded[0], special);
        exec.updateIns(&mut vm.state_map, &lifted[0]).unwrap()
    };
    let read = |vm: &VM_CONTEXT, name| exec.read_register(&vm.state_map, spec, reg(name));
    let mut vm = VM_CONTEXT::default();
    let rax = read(&vm, "RAX");
    let rsp = read(&vm, "RSP");
    assert!(vm.state_map.is_empty());
    step(&mut vm, &[0x48, 0x89, 0xc3], true); // mov rbx, rax
    step(&mut vm, &[0xb0, 0x34], true); // mov al, 0x34
    step(&mut vm, &[0xb4, 0x12], true); // mov ah, 0x12
    assert_eq!(read(&vm, "RBX"), rax);
    assert_eq!(read(&vm, "AX").as_const(), Some(0x1234));
    assert_eq!(Expr::extract(&read(&vm, "RAX"), 2, 6), Expr::extract(&rax, 2, 6));
    assert!(!vm.state_map.contains_key(&StateKey::Register(reg("AL"))));
    step(&mut vm, &[0xb8, 0xff, 0xff, 0xff, 0xff], true); // mov eax, -1
    assert_eq!(read(&vm, "RAX").as_const(), Some(0xffffffff));
    step(&mut vm, &[0x83, 0xc0, 1], true); // add eax, 1
    assert_eq!(read(&vm, "RAX").as_const(), Some(0));
    assert_eq!(read(&vm, "ZF").as_const(), Some(1));
    assert_eq!(read(&vm, "CF").as_const(), Some(1));
    assert_eq!(step(&mut vm, &[0x74, 5], true).unwrap().as_const(), Some(pc as u128 + 7));
    assert_eq!(step(&mut vm, &[0x75, 5], true), None);
    assert_eq!(step(&mut vm, &[0xff, 0xe3], true), Some(rax.clone()));
    assert_eq!(step(&mut vm, &[0x90], true), None);

    for (bytes, target) in [
        (&[0xff, 0xd4][..], rsp.clone()), // call rsp
        (&[0xff, 0x14, 0x24][..], Rc::new(Expr::Memory { space: ram, address: rsp.clone(), size: 8 })), // call [rsp]
        (&[0xe8, 5, 0, 0, 0][..], Expr::constant(pc as u128 + 10, 8)),
        (&[0xe8, 0, 0, 0, 0][..], Expr::constant(pc as u128 + 5, 8)),
    ] {
        let mut vm = VM_CONTEXT::default();
        let ret = Expr::constant(pc as u128 + bytes.len() as u128, 8);
        assert_eq!(step(&mut vm, bytes, true), Some(target.clone()));
        assert_eq!(read(&vm, "RIP"), target);
        let stack = read(&vm, "RSP");
        assert_eq!(stack.add_offset(8), rsp);
        assert_eq!(vm.state_map[&StateKey::Memory { space: ram, address: stack, size: 8 }], ret);
        if bytes == [0xff, 0xd4] {
            let text = exec.format_state(&vm.state_map, spec);
            assert_eq!(text, "MEM64[e0] = 0x1400018d2\nRIP = RSP_init\nRSP = e0\n\n表达式定义（eN 引用下列节点，运算名后的数字为位宽）：\ne0 = IntAdd64(RSP_init, 0xfffffffffffffff8)");
        }
        assert_eq!(step(&mut vm, &[0xc3], false), Some(ret)); // ret
        assert_eq!(read(&vm, "RSP"), rsp);
    }

    // 手工构造同一条指令内的相对条件跳转，跳过对 RAX 的写入。
    let mut ins = lifter.lift(&[0x90], pc, &spec.new_context()).unwrap().remove(0);
    let mut vm = VM_CONTEXT::default();
    let flag = read(&vm, "ZF");
    ins.pcode.ops = vec![
        PcodeOp::new(Opcode::CBranch, None, vec![Varnode::constant(2, 8), reg("ZF")]),
        PcodeOp::new(Opcode::Copy, Some(reg("RAX")), vec![Varnode::constant(7, 8)]),
        PcodeOp::new(Opcode::Copy, Some(reg("RBX")), vec![reg("RAX")]),
    ];
    assert_eq!(exec.updateIns(&mut vm.state_map, &ins).unwrap(), None);
    assert_eq!(read(&vm, "RBX"), Expr::ite(flag, rax, Expr::constant(7, 8)));
    let tmp = Varnode::new(spec.space("unique").unwrap().id, 0, 8);
    ins.pcode.ops = vec![PcodeOp::new(Opcode::Copy, Some(tmp), vec![reg("RAX")])];
    exec.updateIns(&mut vm.state_map, &ins).unwrap();
    ins.pcode.ops = vec![PcodeOp::new(Opcode::Copy, Some(reg("RAX")), vec![tmp])];
    let failure = |ins: &LiftedInstruction<'_, '_>| {
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            exec.updateIns(&mut HashMap::new(), ins).unwrap();
        })).unwrap_err();
        *panic.downcast::<String>().unwrap()
    };
    let err = failure(&ins);
    assert!(err.contains("0x1400018d0:0") && err.contains("unique"), "{err}");
    ins.pcode.ops = vec![
        PcodeOp::new(Opcode::CBranch, None, vec![Varnode::constant(2, 8), reg("ZF")]),
        PcodeOp::new(Opcode::Copy, Some(tmp), vec![reg("RAX")]),
        PcodeOp::new(Opcode::Copy, Some(reg("RBX")), vec![tmp]),
    ];
    let err = failure(&ins);
    assert!(err.contains("0x1400018d0:2") && err.contains("unique"), "{err}");
    ins.pcode.ops = vec![PcodeOp::new(Opcode::CallOther, None, vec![Varnode::constant(0, 4)])];
    let err = failure(&ins);
    assert!(err.contains("0x1400018d0:0") && err.contains(spec.pcode_ops().next().unwrap()), "{err}");
}

#[test]
fn format_state_keeps_shared_expressions_as_references() {
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let flag = Rc::new(Expr::FlagInput(reg("ZF")));
    let mut address = Rc::new(Expr::Input(reg("RSP")));
    // 只有 80 个条件节点，按树展开却会复制 2^80 份叶子。
    for _ in 0..80 {
        address = Rc::new(Expr::Ite { condition: flag.clone(), yes: address.clone(), no: address.clone() });
    }
    let memory = Rc::new(Expr::Memory { space: spec.default_space(), address: address.clone(), size: 8 });
    let low = Rc::new(Expr::Extract { value: memory, offset: 0, size: 4 });
    let pair = Rc::new(Expr::Concat { high: low.clone(), low });
    let value = Rc::new(Expr::Op { opcode: Opcode::IntAdd, args: vec![pair, Expr::constant(1, 8)], size: 8 });
    assert_eq!(value.depth(), 84);
    let mut vm = VM_CONTEXT::default();
    vm.state_map.insert(StateKey::Register(reg("RAX")), value);
    // 内存键使用常量，避免在进入打印前触发此次未处理的地址表达式哈希问题。
    vm.state_map.insert(StateKey::Memory { space: spec.default_space(), address: Expr::constant(0x1000, 8), size: 8 }, Expr::constant(0, 8));
    let exec = PcodeSymbolicExecutor { image: Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap()) };
    let short = exec.format_bindings(vm.state_map.iter(), spec, Some(16));
    assert!(short.contains("depth=84, nodes=84, folded") && !short.contains(" = ite("));
    assert!(short.contains("MEM64[0x1000] = 0x0"));
    assert_eq!(vm.state_map.len(), 2);
    let text = exec.format_state(&vm.state_map, spec);
    assert!(text.len() < 12_000, "共享节点不应展开成重复文本");
    assert_eq!(text.matches(" = ite(").count(), 80);
    assert_eq!(text.matches(" = MEM64_init[").count(), 1);
    assert_eq!(text.matches(" = concat(").count(), 1);
    assert_eq!(text.matches(" = IntAdd64(").count(), 1);
    // 状态绑定及节点定义中的每个 eN 引用都必须能找到定义。
    let definitions = text.lines().filter_map(|line| line.split_once(" = "))
        .map(|(name, _)| name).filter(|name| name.starts_with('e')).collect::<std::collections::HashSet<_>>();
    for token in text.split(|c: char| !c.is_ascii_alphanumeric()) {
        if let Some(id) = token.strip_prefix('e') && !id.is_empty() && id.chars().all(|c| c.is_ascii_digit()) {
            assert!(definitions.contains(token), "缺少节点定义：{token}");
        }
    }
}

#[test]
fn liveness_requires_overwrite_on_every_path_before_read() {
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let (rax, rbx, rsp) = (reg("RAX"), reg("RBX"), reg("RSP"));
    let exec = PcodeSymbolicExecutor { image: Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap()) };
    let mut vm = VM_CONTEXT::default();
    let state = &mut vm.state_map;
    let copy = |out, arg| PcodeOp::new(Opcode::Copy, Some(out), vec![arg]);
    let write = copy(rax, Varnode::constant(1, 8));
    let skip = PcodeOp::new(Opcode::CBranch, None, vec![Varnode::constant(2, 8), reg("ZF")]);
    exec.write_register(state, spec, rax, Expr::constant(42, 8));
    for ops in [
        vec![skip.clone(), write.clone()],
        vec![copy(rbx, rax), write.clone()],
        vec![copy(reg("AL"), Varnode::constant(1, 1))],
        vec![PcodeOp::new(Opcode::BranchInd, None, vec![rbx]), write.clone()],
    ] {
        exec.eliminate_dead_state(state, spec, &ops);
        assert_eq!(exec.read_register(state, spec, rax).as_const(), Some(42));
    }
    exec.eliminate_dead_state(state, spec, &[skip, write.clone(), write]);
    assert!(state.is_empty());

    let space = spec.default_space();
    let ram = Varnode::constant(usize::from(space) as u64, 4);
    let store = PcodeOp::new(Opcode::Store, None, vec![ram, rsp, rax]);
    let stack = exec.read_register(state, spec, rsp);
    exec.write_memory(state, space, stack.clone(), Expr::constant(123, 8));
    let load = PcodeOp::new(Opcode::Load, Some(rax), vec![ram, rbx]);
    exec.eliminate_dead_state(state, spec, &[load, store.clone()]);
    assert_eq!(exec.read_memory(state, space, stack.clone(), 8).as_const(), Some(123));
    exec.eliminate_dead_state(state, spec, &[PcodeOp::new(Opcode::Store, None, vec![ram, rsp, reg("AL")])]);
    assert_eq!(state.len(), 1);
    exec.eliminate_dead_state(state, spec, &[store]);
    assert!(state.is_empty());
}

#[test]
fn reassemble_aligned_stack_bytes_without_merging_unrelated_slices() {
    let space = sleigh::SpaceId::from(2usize);
    let sp = Rc::new(Expr::Input(Varnode::new(space, 0, 8)));
    let other = Rc::new(Expr::Input(Varnode::new(space, 8, 8)));
    let frame = sp.add_offset(0x2a8u128.wrapping_neg());
    let low = Expr::op(Opcode::IntAnd, vec![Expr::extract(&frame, 0, 1), Expr::constant(0xf0, 1)], 1).unwrap();
    // 模拟 unique 按小端逐字节读回，最低字节已被 AND 修改。
    let rebuilt = (1..8).fold(low.clone(), |tail, i| Expr::concat(Expr::extract(&frame, i, 1), tail));
    assert_eq!(rebuilt, Expr::concat(Expr::extract(&frame, 1, 7), low.clone()));
    let (root, inner, mask, outer) = crate::symbolic::aligned_address(&rebuilt);
    assert_eq!((root, inner as u64 as i64, mask, outer), (Some(&sp), -0x2a8, 15, 0));

    let pair = Expr::concat(Expr::extract(&frame, 1, 1), low);
    for high in [Expr::extract(&other, 2, 1), Expr::extract(&frame, 3, 1), Expr::extract(&frame, 1, 1)] {
        let result = Expr::concat(high.clone(), pair.clone());
        assert_eq!(Expr::extract(&result, 2, 1), high);
        assert_eq!(Expr::extract(&result, 0, 2), pair);
    }
}

#[test]
fn aligned_stack_does_not_alias_distant_slots() {
    let exec = PcodeSymbolicExecutor { image: Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap()) };
    let mut vm = VM_CONTEXT::default();
    let space = sleigh::SpaceId::from(1usize);
    let sp = Rc::new(Expr::Input(Varnode::new(sleigh::SpaceId::from(2usize), 0, 8)));
    let frame = sp.add_offset(0x2c0u128.wrapping_neg());
    let low = Expr::op(Opcode::IntAnd, vec![Expr::extract(&frame, 0, 1), Expr::constant(0xf0, 1)], 1).unwrap();
    let aligned = Expr::concat(Expr::extract(&frame, 1, 7), low);
    let slot = sp.add_offset(0x38u128.wrapping_neg());
    let dest = aligned.add_offset(0x18u128.wrapping_neg());
    exec.write_memory(&mut vm.state_map, space, slot.clone(), Expr::constant(0x55, 8));
    assert!(matches!(exec.read_memory(&vm.state_map, space, dest.clone(), 8).as_ref(), Expr::Memory { .. }));
    exec.write_memory(&mut vm.state_map, space, dest.clone(), Expr::constant(0x1234, 8));
    assert_eq!(exec.read_memory(&vm.state_map, space, slot, 8).as_const(), Some(0x55));
    assert_eq!(exec.read_memory(&vm.state_map, space, dest, 8).as_const(), Some(0x1234));
    assert!(matches!(exec.read_memory(&vm.state_map, space, Expr::constant(0x140007000, 8), 1).as_ref(), Expr::Ite { .. }));
}

#[test]
fn memory_ranges_and_unknown_aliases() {
    let exec = PcodeSymbolicExecutor { image: Rc::new(Pe::new(std::env::current_exe().unwrap()).unwrap()) };
    let mut vm = VM_CONTEXT::default();
    let map = &mut vm.state_map;
    let space = sleigh::SpaceId::from(1usize);
    let p = Rc::new(Expr::Input(Varnode::new(sleigh::SpaceId::from(2usize), 0, 8)));
    let q = Rc::new(Expr::Input(Varnode::new(sleigh::SpaceId::from(2usize), 8, 8)));
    let initial = exec.read_memory(map, space, p.clone(), 8);
    assert_eq!(Expr::extract(&initial, 2, 4), exec.read_memory(map, space, p.add_offset(2), 4));
    exec.write_memory(map, space, p.clone(), Expr::constant(0x11223344, 4));
    exec.write_memory(map, space, p.add_offset(1), Expr::constant(0xaa, 1));
    assert_eq!(exec.read_memory(map, space, p.clone(), 4).as_const(), Some(0x1122aa44));
    exec.write_memory(map, space, p.add_offset(2), Expr::constant(0xfedcba98, 4));
    assert_eq!(exec.read_memory(map, space, p.clone(), 6).as_const(), Some(0xfedcba98aa44));
    exec.write_memory(map, space, p.clone(), Expr::constant(0x1234, 8));
    assert_eq!(map.len(), 1);
    exec.write_memory(map, space, q.clone(), Expr::constant(0x99, 1));
    let byte = exec.read_memory(map, space, p.clone(), 1);
    assert!(matches!(byte.as_ref(), Expr::Ite { yes, no, .. } if yes.as_const() == Some(0x99) && no.as_const() == Some(0x34)));
    assert_eq!(exec.read_memory(map, space, q, 1).as_const(), Some(0x99));
    assert_eq!(map.len(), 2);
}
