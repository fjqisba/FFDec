use ffdec::{
    Expr,
    HandlerSemantic::*,
    PcodeFunction, VM_Handler,
    disasm::{self, Architecture},
    mir::*,
    pcode::PcodeLifter,
    image::BinaryImage,
};
use std::rc::Rc;

fn synthetic() -> PcodeFunction {
    let lifter = Rc::new(PcodeLifter::new(Architecture::X64).unwrap());
    let cs = Rc::new(disasm::new(Architecture::X64).unwrap());
    let image = Rc::new(BinaryImage::open(std::env::current_exe().unwrap()).unwrap());
    PcodeFunction::new(0x1000, image, cs, lifter)
}

// 每轮交换两个 b64 并递减计数。退出条件读取本轮减一前的定义。
fn swap_loop() -> MirFunction {
    let mut f = synthetic();
    let spec = f.lifter.specification();
    let reg = |name| Rc::new(Expr::Input(spec.register_varnode(spec.register(name).unwrap().id).unwrap()));
    let pop = |offset| PopSlot { offset, size: 8 };
    let push = |offset| PushSlot { offset, size: 8 };
    let ops = [
        pop(0),
        pop(8),
        pop(16),
        push(8),
        push(16),
        push(0),
        PushImm { value: u64::MAX, size: 8 },
        Add(8),
        PushImm { value: 0, size: 8 },
        PopVip,
        Exit,
    ];
    for (i, semantic) in ops.into_iter().enumerate() {
        let mut node = VM_Handler { semantic, ..Default::default() };
        if i == 0 {
            node.is_entry = true;
            node.entry_stack = vec![Expr::constant(0, 8); 17];
            node.entry_stack[..3].clone_from_slice(&[reg("RCX"), reg("RDX"), reg("R8")]);
        }
        if semantic == Exit {
            node.is_exit = true;
            node.exit_rax =
                Some(Rc::new(Expr::Memory { space: spec.default_space(), address: reg("RSP").add_offset((-128i64) as u128), size: 8 }));
        } else {
            node.successors.push((i as u64 + 1, 0));
            if semantic == PopVip {
                node.successors.push((0, 0));
                node.countdown = Some((0, i as u64 + 1));
            }
        }
        f.handler_cfg.insert((i as u64, 0), node);
    }
    f.lift_mir(64).unwrap()
}

fn partial_write() -> MirFunction {
    let mut f = synthetic();
    let spec = f.lifter.specification();
    let reg = |name| Rc::new(Expr::Input(spec.register_varnode(spec.register(name).unwrap().id).unwrap()));
    let ops = [
        PopSlot { offset: 0, size: 8 },
        PopSlot { offset: 16, size: 8 },
        PushImm { value: 0, size: 8 },
        PopVip,
        PushImm { value: 0xab, size: 2 },
        PopSlot { offset: 17, size: 1 },
        PushSlot { offset: 16, size: 8 },
        Exit,
    ];
    for (i, semantic) in ops.into_iter().enumerate() {
        let mut node = VM_Handler { semantic, ..Default::default() };
        if i == 0 {
            node.is_entry = true;
            node.entry_stack = vec![Expr::constant(0, 8); 17];
            node.entry_stack[..2].clone_from_slice(&[reg("RCX"), reg("RDX")]);
        }
        if semantic == Exit {
            node.is_exit = true;
            node.exit_rax =
                Some(Rc::new(Expr::Memory { space: spec.default_space(), address: reg("RSP").add_offset((-128i64) as u128), size: 8 }));
        } else {
            node.successors.push((i as u64 + 1, 0));
            if semantic == PopVip {
                node.successors.push((6, 0));
                node.countdown = Some((0, 4));
            }
        }
        f.handler_cfg.insert((i as u64, 0), node);
    }
    f.lift_mir(64).unwrap()
}

#[test]
fn one_arm_overwrites_only_the_second_byte() {
    let mut f = partial_write();
    for optimize in [false, true] {
        if optimize {
            f.optimize().unwrap();
        }
        for (pick, expected) in [(1, 0x1234_5678_90ab_abef), (2, 0x1234_5678_90ab_cdef)] {
            let inputs = [BitConst::new(64, pick), BitConst::new(64, 0x1234_5678_90ab_cdef)];
            assert_eq!(f.evaluate(&inputs).unwrap().as_u128(), Some(expected));
        }
    }
}

#[test]
fn carry_whole_values_and_swap_simultaneously() {
    let mut f = swap_loop();
    let phis: Vec<_> = f
        .blocks
        .iter()
        .flat_map(|b| &b.phis)
        .map(|id| f.insts[id.0].as_ref().unwrap().results[0])
        .filter(|v| f.values[v.0].ty != Type::State)
        .collect();
    assert_eq!(phis.len(), 3);
    assert!(phis.iter().all(|v| f.bits(*v) == 64));
    for optimize in [false, true] {
        if optimize {
            f.optimize().unwrap();
        }
        for n in 1..=6 {
            let args = [n, 0x1_0000_0000, 0xffff_ffff].map(|v| BitConst::new(64, v));
            assert_eq!(f.evaluate(&args).unwrap(), args[1 + (n as usize & 1)]);
        }
    }
    f.lower_hir().unwrap().to_c().unwrap();
}

// 两条边来自同一个块，且高、低半的输入顺序不同，必须以 EdgeId 配对。
fn halves(mixed: bool) -> MirFunction {
    let mut f = MirFunction::new("halves".into(), 64);
    let x = f.parameter("x".into(), Type::Bits(64));
    let cond = f.parameter("pick".into(), Type::Bits(1));
    let s = f.parameter("state".into(), Type::State);
    let start = f.block(vec![]);
    let end = f.block(vec![]);
    let yes = f.edge(start, end);
    let no = f.edge(start, end);
    let one = f.constant(BitConst::new(64, 1));
    let next = f.emit(start, PureOp::Sub, vec![x, one]).unwrap();
    let mut slice = |v, offset| f.emit(start, PureOp::Extract { offset, bits: 32 }, vec![v]).unwrap();
    let (lo, hi) = (slice(x, 0), slice(x, 32));
    let (lo1, hi1) = (slice(next, 0), slice(if mixed { x } else { next }, 32));
    f.blocks[start.0].terminator = Some(Terminator::Branch { condition: cond, yes, no, state: s });
    let state = f.phi(end, Type::State);
    let low = f.phi(end, Type::Bits(32));
    let high = f.phi(end, Type::Bits(32));
    f.set_phi(state, vec![(yes, s), (no, s)]);
    f.set_phi(low, vec![(yes, lo1), (no, lo)]);
    f.set_phi(high, vec![(no, hi), (yes, hi1)]);
    let value = f.emit(end, PureOp::Concat, vec![high, low]).unwrap();
    f.blocks[end.0].terminator = Some(Terminator::Return { value, state });
    f
}

#[test]
fn borrow_across_halves_requires_matching_sources_on_every_edge() {
    for mixed in [false, true] {
        let mut f = halves(mixed);
        f.optimize().unwrap();
        for pick in [0, 1] {
            let args = [BitConst::new(64, 0x1_0000_0000), BitConst::new(1, pick)];
            let expected = if pick == 0 {
                0x1_0000_0000
            } else if mixed {
                0x1_ffff_ffff
            } else {
                0xffff_ffff
            };
            assert_eq!(f.evaluate(&args).unwrap().as_u128(), Some(expected));
        }
        if !mixed {
            assert!(
                f.insts
                    .iter()
                    .flatten()
                    .any(|inst| matches!(inst.kind, InstKind::Phi { .. }) && f.values[inst.results[0].0].ty == Type::Bits(64))
            );
        }
    }
}
