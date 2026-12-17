use ffdec::{
    Expr, HandlerSemantic::*, PcodeFunction, VM_Handler,
    disasm::{self, Architecture},
    mir::BitConst,
    pcode::{ContextDatabase, PcodeLifter},
    image::BinaryImage,
};
use std::rc::Rc;

// 不依赖受保护二进制：同一条虚拟 LOAD 在 x86 上使用四字节地址，从返回地址上方取参。
#[test]
fn x86_stack_argument_survives_handler_and_mir_lift() {
    let arch = Architecture::X86;
    let cs = Rc::new(disasm::new(arch).unwrap());
    let lifter = Rc::new(PcodeLifter::new(arch).unwrap());
    let spec = lifter.specification();
    let image = Rc::new(BinaryImage::open(std::env::current_exe().unwrap()).unwrap());
    let mut f = PcodeFunction::new(0x1000, image, cs, lifter.clone());
    let esp = Rc::new(Expr::Input(spec.register_varnode(spec.register("ESP").unwrap().id).unwrap()));
    let mut ops: Vec<_> = (0..9).map(|i| PopSlot { offset: i*4, size: 4 }).collect();
    ops.extend([PushVsp, PushImm { value: 4, size: 4 }, Add(4), Load(4), Exit]);
    for (i, semantic) in ops.into_iter().enumerate() {
        let mut h = VM_Handler { semantic, ..Default::default() };
        if i == 0 {
            h.is_entry = true;
            h.entry_stack = vec![Expr::constant(0, 4); 9];
        }
        if semantic == Exit {
            h.is_exit = true;
            h.exit_rax = Some(Rc::new(Expr::Memory {
                space: spec.default_space(), address: esp.add_offset((-4i64) as u128), size: 4,
            }));
        } else {
            h.successors.push((i as u64+1, 1));
        }
        f.handler_cfg.insert((i as u64, 1), h);
    }
    let mut ir = f.lift_mir(32).unwrap();
    ir.optimize().unwrap();
    let input = BitConst::new(32, 0xfedcba98);
    assert_eq!(ir.evaluate(std::slice::from_ref(&input)).unwrap(), input);
    assert!(f.lift_mir(64).is_err());
}

#[test]
fn arm64_extract_low_word_and_return_through_lr() {
    let arch = Architecture::Arm64;
    let cs = disasm::new(arch).unwrap();
    let lifter = PcodeLifter::new(arch).unwrap();
    let spec = lifter.specification();
    let ctx = ContextDatabase::new(spec);
    let exec = ffdec::PcodeSymbolicExecutor { image: Rc::new(BinaryImage::open(std::env::current_exe().unwrap()).unwrap()) };
    let reg = |name| spec.register_varnode(spec.register(name).unwrap().id).unwrap();
    let mut state = std::collections::HashMap::new();
    exec.write_register(&mut state, spec, reg("x8"), Expr::constant(0xfedcba9887654321, 8));
    exec.write_register(&mut state, spec, reg("x30"), Expr::constant(0x100002000, 8));
    // ubfx x0, x8, #0, #32 ; ret。零旋转曾触发解码阶段的 64 位超宽移位。
    let code = [0, 0x7d, 0x40, 0xd3, 0xc0, 0x03, 0x5f, 0xd6];
    let mut target = None;
    for ins in cs.disasm_all(&code, 0x100001000).unwrap().iter() {
        for op in lifter.lift(ins.bytes(), ins.address(), &ctx.context_at(ins.address())).unwrap() {
            target = exec.updateIns(&mut state, &op).unwrap();
        }
    }
    assert_eq!(target.unwrap().as_const(), Some(0x100002000));
    assert_eq!(exec.read_register(&state, spec, reg("x0")).as_const(), Some(0x87654321));
}
