use ffdec::{
    image::{BinaryImage, ElfImage},
    mir::*,
    native::NativeFunction,
};

// 合成 ELF 不依赖本机 SO。代码偏移和 VA 特意不同，尾部有八个零填充字节。
fn image(code: &[u32]) -> Vec<u8> {
    let mut data = vec![0; 0x100];
    data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (i, n, x) in [
        (16, 2, 3u64),
        (18, 2, 183),
        (20, 4, 1),
        (32, 8, 64),
        (52, 2, 64),
        (54, 2, 56),
        (56, 2, 1),
        (64, 4, 1),
        (68, 4, 5),
        (72, 8, 0x100),
        (80, 8, 0x2100),
        (96, 8, code.len() as u64 * 4),
        (104, 8, code.len() as u64 * 4 + 8),
    ] {
        data[i..i + n].copy_from_slice(&x.to_le_bytes()[..n]);
    }
    for w in code {
        data.extend(w.to_le_bytes())
    }
    data
}

#[test]
fn conditional_compare_has_no_skipped_temporary_input() {
    // cmp x0,#0; ccmp x1,#0,#4,ne; cset w0,ne; ret
    let words = [0xf100001f, 0xfa401824, 0x1a9f07e0, 0xd65f03c0];
    let img = BinaryImage::Elf(ElfImage::parse(image(&words)).unwrap());
    let mut f = NativeFunction::decode(&img, 0x2100, None).unwrap().lift_mir(32).unwrap();
    f.optimize().unwrap();
    for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 2), (1, 1u128 << 63)] {
        let out = f.evaluate(&[BitConst::new(64, a), BitConst::new(64, b)]).unwrap();
        assert_eq!(out.as_u128(), Some((a != 0 && b != 0) as u128));
    }
}

#[test]
fn mapped_bytes_and_zero_fill_are_distinct() {
    let bytes = image(&[0xd65f03c0]);
    let elf = ElfImage::parse(bytes.clone()).unwrap();
    assert_eq!(elf.read(0x2102, 4).unwrap(), [0x5f, 0xd6, 0, 0]);
    assert!(elf.readonly(0x2102, 4).unwrap().is_none());
    assert!(elf.read(0x210b, 2).is_err());
    assert!(elf.read(u64::MAX, 2).is_err());
    assert!(BinaryImage::Elf(elf).code(0x2104).is_err());
    let mut writable = bytes.clone();
    writable[68] = 7;
    assert!(ElfImage::parse(writable).unwrap().readonly(0x2100, 4).unwrap().is_none());
    assert!(ElfImage::parse(bytes[..0x103].to_vec()).is_err());
}

#[test]
fn arm64_reused_flags_and_return_after_an_earlier_ret() {
    // cmp w0,#0; b.lt negative; mov w0,#7; ret; negative: mov w0,#3; ret
    let bytes = image(&[0x7100001f, 0x5400006b, 0x528000e0, 0xd65f03c0, 0x52800060, 0xd65f03c0]);
    let img = BinaryImage::Elf(ElfImage::parse(bytes).unwrap());
    let func = NativeFunction::decode(&img, 0x2100, None).unwrap();
    assert_eq!(func.counts(), (3, 2));
    let raw = func.lift_mir(32).unwrap();
    let (mut opt, _) = raw.recover_dispatch().unwrap();
    opt.optimize().unwrap();
    for (x, want) in [(0, 7), (0x7fffffff, 7), (0x80000000, 3), (0xffffffff, 3)] {
        for f in [&raw, &opt] {
            assert_eq!(f.evaluate(&[BitConst::new(64, x)]).unwrap().as_u128(), Some(want));
        }
    }
}

#[test]
fn effect_chain_respects_call_clobbers_and_faults() {
    let mut f = MirFunction::new("observe".into(), 32);
    let b = f.block(vec![(0x100, 0)]);
    let sp = f.parameter("sp".into(), Type::Bits(64));
    let s = f.parameter("state".into(), Type::State);
    let k = f.constant(BitConst::new(32, 9));
    let t = f.effect(b, EffectOp::Store, s, vec![sp, k]).unwrap()[0];
    let addr = f.constant(BitConst::new(64, 0x4000));
    let result = f.effect(b, EffectOp::Call { indirect: false, clobbers: vec![("x0".into(), 64)] }, t, vec![addr, sp]).unwrap();
    let load = f.effect(b, EffectOp::Load { bits: 32 }, result[1], vec![sp]).unwrap();
    f.blocks[0].terminator = Some(Terminator::Return { value: load[0], state: load[1] });
    let mut broken = f.clone();
    broken.blocks[0].terminator = Some(Terminator::Return { value: load[0], state: t });
    assert!(broken.verify().is_err());
    let (mut opt, _) = f.recover_dispatch().unwrap();
    opt.optimize().unwrap();
    for ir in [&f, &opt] {
        let input = [BitConst::new(64, 0x1000)];
        assert!(ir.evaluate(&input).unwrap_err().to_string().contains("Incomplete"));
        assert!(ir.lower_hir().unwrap().to_c().is_err());
        for fault in [false, true] {
            let mut trace = vec![];
            let mut mem = 0;
            let value = ir.evaluate_with(&input, |_, op, args| match op {
                EffectOp::Store => {
                    trace.push("store");
                    mem = args[1].as_u128().unwrap();
                    Ok(vec![])
                }
                EffectOp::Call { .. } => {
                    trace.push("call");
                    assert_eq!(mem, 9);
                    if fault {
                        return Err("fault".into());
                    }
                    mem = 17;
                    Ok(vec![BitConst::zero(64)])
                }
                EffectOp::Load { .. } => {
                    trace.push("load");
                    Ok(vec![BitConst::new(32, mem)])
                }
            });
            if fault {
                assert_eq!(trace, ["store", "call"]);
                assert_eq!(value.unwrap_err().to_string(), "fault");
            } else {
                assert_eq!(trace, ["store", "call", "load"]);
                assert_eq!(value.unwrap().as_u128(), Some(17));
            }
        }
    }
}

#[test]
fn selector_specializes_edges_without_merging_shared_phi_values() {
    let mut f = MirFunction::new("dispatch".into(), 32);
    let s = f.parameter("state".into(), Type::State);
    let c = f.parameter("pick".into(), Type::Bits(1));
    let start = f.block(vec![]);
    let root = f.block(vec![(0x200, 0)]);
    let end = f.block(vec![(0x300, 0)]);
    let e0 = f.edge(start, root);
    let yes = f.edge(root, end);
    let no = f.edge(root, end);
    let a = f.constant(BitConst::new(32, 0x80000001));
    let b = f.constant(BitConst::new(32, 7));
    let next = f.emit(start, PureOp::Select, vec![c, a, b]).unwrap();
    f.blocks[start.0].terminator = Some(Terminator::Jump { edge: e0, state: s });
    let state = f.phi(root, Type::State);
    let sel = f.phi(root, Type::Bits(32));
    f.set_phi(state, vec![(e0, s)]);
    f.set_phi(sel, vec![(e0, next)]);
    let test = f.emit(root, PureOp::ICmp(Predicate::Slt), vec![sel, b]).unwrap();
    f.blocks[root.0].terminator = Some(Terminator::Branch { condition: test, yes, no, state });
    let out = f.phi(end, Type::Bits(32));
    let last = f.phi(end, Type::State);
    f.set_phi(last, vec![(yes, state), (no, state)]);
    f.set_phi(out, vec![(no, a), (yes, b)]);
    f.blocks[end.0].terminator = Some(Terminator::Return { state: last, value: out });
    let (mut opt, log) = f.recover_dispatch().unwrap();
    opt.optimize().unwrap();
    assert!(log.contains("Split"));
    for pick in [0, 1] {
        let input = [BitConst::new(1, pick)];
        let expected = Some(if pick == 1 { 7 } else { 0x80000001 });
        assert_eq!(f.evaluate(&input).unwrap().as_u128(), expected);
        assert_eq!(opt.evaluate(&input).unwrap().as_u128(), expected);
    }
}

#[test]
fn backedge_with_no_progress_remains_a_loop() {
    let mut f = MirFunction::new("spin".into(), 32);
    let s = f.parameter("state".into(), Type::State);
    let entry = f.block(vec![]);
    let spin = f.block(vec![(0x300, 0)]);
    let first = f.edge(entry, spin);
    let repeat = f.edge(spin, spin);
    let state = f.phi(spin, Type::State);
    f.set_phi(state, vec![(first, s), (repeat, state)]);
    f.blocks[entry.0].terminator = Some(Terminator::Jump { edge: first, state: s });
    f.blocks[spin.0].terminator = Some(Terminator::Jump { edge: repeat, state });
    let (mut out, _) = f.recover_dispatch().unwrap();
    out.optimize().unwrap();
    assert!(out.edges.iter().any(|e| e.from == e.to));
    assert!(out.blocks.iter().all(|b| !matches!(b.terminator, Some(Terminator::Return { .. }))));
}

#[test]
fn unresolved_indirect_branch_is_not_a_return() {
    // br x0
    let img = BinaryImage::Elf(ElfImage::parse(image(&[0xd61f0000])).unwrap());
    let raw = NativeFunction::decode(&img, 0x2100, None).unwrap().lift_mir(32).unwrap();
    let (mut opt, _) = raw.recover_dispatch().unwrap();
    opt.optimize().unwrap();
    assert!(opt.evaluate(&[BitConst::new(64, 0x4000)]).unwrap_err().to_string().contains("Incomplete"));
    let hir = opt.lower_hir().unwrap();
    assert!(hir.to_c().is_err());
    assert!(hir.pseudocode().unwrap().contains("residual_exit"));
}

#[test]
fn known_bits_remove_only_the_impossible_phi_edge() {
    let mut f = MirFunction::new("bounded".into(), 32);
    let start = f.block(vec![]);
    let join = f.block(vec![]);
    let state = f.parameter("state".into(), Type::State);
    let x = f.parameter("x".into(), Type::Bits(32));
    let mask = f.constant(BitConst::new(32, 0xff));
    let limit = f.constant(BitConst::new(32, 0x100));
    let low = f.emit(start, PureOp::And, vec![x, mask]).unwrap();
    let condition = f.emit(start, PureOp::ICmp(Predicate::Ult), vec![low, limit]).unwrap();
    let yes = f.edge(start, join);
    let no = f.edge(start, join);
    f.blocks[start.0].terminator = Some(Terminator::Branch { condition, yes, no, state });
    let last = f.phi(join, Type::State);
    f.set_phi(last, vec![(yes, state), (no, state)]);
    let value = f.phi(join, Type::Bits(32));
    f.set_phi(value, vec![(no, limit), (yes, low)]);
    f.blocks[join.0].terminator = Some(Terminator::Return { value, state: last });
    f.optimize().unwrap();
    assert_eq!(f.blocks.len(), 1);
    for input in [0, 0xffff_ffff, 0x100, 0x8000_0001] {
        assert_eq!(f.evaluate(&[BitConst::new(32, input)]).unwrap().as_u128(), Some(input & 255));
    }
}

#[test]
fn signed_compare_recovers_overflow_at_minimum() {
    // cmp w0, #1; b.lt negative; mov w0,#7; ret; negative: mov w0,#3; ret
    let img = BinaryImage::Elf(ElfImage::parse(image(&[0x7100041f, 0x5400006b, 0x528000e0, 0xd65f03c0, 0x52800060, 0xd65f03c0])).unwrap());
    let mut f = NativeFunction::decode(&img, 0x2100, None).unwrap().lift_mir(32).unwrap();
    f.optimize().unwrap();
    assert!(f.insts.iter().flatten().any(|ins| matches!(ins.kind, InstKind::Pure { op: PureOp::ICmp(Predicate::Slt), .. })));
    for (x, want) in [(0, 3), (1, 7), (0x7fff_ffff, 7), (0x8000_0000, 3), (0xffff_ffff, 3)] {
        assert_eq!(f.evaluate(&[BitConst::new(64, x)]).unwrap().as_u128(), Some(want));
    }
}
