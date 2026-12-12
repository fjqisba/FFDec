use super::*;
use crate::{Expr, StateKey, disasm::{self, Architecture}, pcode::PcodeOp};

#[test]
fn jcc_updates_rip_from_current_flags() {
    let pc = 0x1400d78c3;
    let cs = disasm::new(Architecture::X64).unwrap();
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let exec = PcodeSymbolicExecutor;
    for cc in 0..16 {
        // JNO 对应 0F 81 43 FC FE FF，完整编码跳往用户给出的 0x1400c750c。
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
    let normal = f.lift_instruction(&decoded[0], false).remove(0).pcode;
    let special = f.lift_instruction(&decoded[0], true);
    let ops = &special[0].pcode.ops;
    println!("PUSHFQ 标准 {} 条，特殊 {} 条", normal.ops.len(), ops.len());
    assert!(ops.len() < normal.ops.len());
    for name in ["NT", "DF", "IF", "TF", "AF", "ID", "VIP", "VIF", "AC"] {
        assert!(normal.ops.iter().any(|op| op.inputs.contains(&reg(name))));
        assert!(!ops.iter().any(|op| op.inputs.contains(&reg(name))));
    }
    // 穷举五个条件标志，其他位保持符号值，确保没有额外输入污染栈顶。
    let exec = PcodeSymbolicExecutor;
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
    println!("{}", exec.format_state(&vm.state_map, spec));
}

#[test]
fn flag_inputs_have_one_effective_bit() {
    let lifter = PcodeLifter::new(Architecture::X64).unwrap();
    let spec = lifter.specification();
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let exec = PcodeSymbolicExecutor;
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
    let exec = PcodeSymbolicExecutor;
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
            assert_eq!(text, "MEM64[(RSP_init - 0x8)] = 0x1400018d2\nRIP = RSP_init\nRSP = (RSP_init - 0x8)");
            println!("call rsp\n{text}");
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
    let err = exec.updateIns(&mut vm.state_map, &ins).unwrap_err().to_string();
    assert!(err.contains("0x1400018d0:0") && err.contains("unique"), "{err}");
    ins.pcode.ops = vec![
        PcodeOp::new(Opcode::CBranch, None, vec![Varnode::constant(2, 8), reg("ZF")]),
        PcodeOp::new(Opcode::Copy, Some(tmp), vec![reg("RAX")]),
        PcodeOp::new(Opcode::Copy, Some(reg("RBX")), vec![tmp]),
    ];
    let err = exec.updateIns(&mut vm.state_map, &ins).unwrap_err().to_string();
    assert!(err.contains("0x1400018d0:2") && err.contains("unique"), "{err}");
    ins.pcode.ops = vec![PcodeOp::new(Opcode::CallOther, None, vec![Varnode::constant(0, 4)])];
    let err = exec.updateIns(&mut vm.state_map, &ins).unwrap_err().to_string();
    assert!(err.contains("0x1400018d0:0") && err.contains(spec.pcode_ops().next().unwrap()), "{err}");
}

#[test]
fn memory_ranges_and_unknown_aliases() {
    let exec = PcodeSymbolicExecutor;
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
