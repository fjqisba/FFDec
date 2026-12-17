use ffdec::{disasm::Architecture, image::BinaryImage, native::NativeFunction};

fn put(b: &mut [u8], off: usize, n: usize, val: u64) {
    b[off..off + n].copy_from_slice(&val.to_le_bytes()[..n]);
}

// PE：文件偏移 0x200 映射到 RVA 0x1000。ELF：0x100 映射到 VA 0x2100。
fn pe(machine: u16, wide: bool, entry: u32) -> Vec<u8> {
    let mut b = vec![0; 0x400];
    b[..2].copy_from_slice(b"MZ");
    put(&mut b, 0x3c, 4, 0x80);
    b[0x80..0x84].copy_from_slice(b"PE\0\0");
    let opt = 0x98;
    let len = if wide { 240 } else { 224 };
    let section = opt + len;
    for (off, n, x) in [
        (0x84, 2, machine as u64),
        (0x86, 2, 1),
        (0x94, 2, len as u64),
        (opt, 2, if wide { 0x20b } else { 0x10b }),
        (opt + 16, 4, entry as u64),
        (opt + 32, 4, 0x1000),
        (opt + 36, 4, 0x200),
        (opt + 56, 4, 0x2000),
        (opt + 60, 4, 0x200),
        (section + 8, 4, 0x100),
        (section + 12, 4, 0x1000),
        (section + 16, 4, 0x200),
        (section + 20, 4, 0x200),
        (section + 36, 4, 0x60000020),
    ] {
        put(&mut b, off, n, x);
    }
    if wide {
        put(&mut b, opt + 24, 8, 0x140000000);
    } else {
        put(&mut b, opt + 28, 4, 0x400000);
    }
    b[0x200] = 0xc3;
    b
}

fn elf(machine: u16, wide: bool, entry: u64, code: &[u8]) -> Vec<u8> {
    let mut b = vec![0; 0x100];
    let w = if wide { 8 } else { 4 };
    let ph = if wide { 64 } else { 52 };
    b[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    if wide {
        b[4] = 2;
    }
    for (off, n, x) in [
        (16, 2, 3u64),
        (18, 2, machine as u64),
        (20, 4, 1),
        (24, w, entry),
        (24 + w, w, ph as u64),
        (ph - 12, 2, ph as u64),
        (ph - 10, 2, if wide { 56 } else { 32 }),
        (ph - 8, 2, 1),
        (ph, 4, 1),
        (ph + w, w, 0x100),
        (ph + 2 * w, w, 0x2100),
        (ph + 4 * w, w, code.len() as u64),
        (ph + 5 * w, w, code.len() as u64),
        (ph + if wide { 4 } else { 24 }, 4, 5),
    ] {
        put(&mut b, off, n, x);
    }
    b.extend(code);
    b
}

#[test]
fn relocatable_code_uses_explicit_section_offsets() {
    let mut b = vec![0; 0x140];
    b[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (off, n, x) in [
        (16, 2, 1u64),
        (18, 2, 183),
        (40, 8, 64),
        (58, 2, 64),
        (60, 2, 3),
        (0x84, 4, 1),
        (0x88, 8, 7),
        (0x98, 8, 0x100),
        (0xa0, 8, 4),
        (0x100, 4, 0xd65f03c0),
    ] {
        put(&mut b, off, n, x);
    }
    let image = BinaryImage::parse(b.clone()).unwrap();
    assert_eq!(image.entry(Some(0), None).unwrap(), (0, None));
    assert_eq!(image.code(0).unwrap(), 0xd65f03c0u32.to_le_bytes());
    assert!(image.code(4).is_err());
    // 另有分配节或代码节仍需重定位时，不把未链接地址当成真实代码。
    for (off, n, x) in [(0xc4, 4, 4), (0xd8, 8, 0x110), (0xe0, 8, 24), (0xec, 4, 1), (0xf8, 8, 24)] {
        put(&mut b, off, n, x)
    }
    assert!(BinaryImage::parse(b.clone()).is_err());
    put(&mut b, 0xc4, 4, 1);
    put(&mut b, 0xc8, 8, 3);
    assert!(BinaryImage::parse(b).is_err());
}

#[test]
fn format_and_machine_are_independent() {
    use Architecture::*;
    for (coff, em, wide, arch) in [(0x14c, 3, false, X86), (0x8664, 62, true, X64), (0xaa64, 183, true, Arm64), (0x1c0, 40, false, Arm)] {
        let p = BinaryImage::parse(pe(coff, wide, 0x1000)).unwrap();
        let e = BinaryImage::parse(elf(em, wide, 0x2100, &[1, 2, 3, 4])).unwrap();
        assert_eq!((p.format(), e.format()), ("PE", "ELF"));
        for (image, va) in [(&p, if wide { 0x140001000 } else { 0x401000 }), (&e, 0x2100)] {
            assert_eq!(image.entry(None, None).unwrap().0, va);
            assert_eq!(image.architecture(va).unwrap(), arch);
        }
        assert_eq!(p.entry(Some(0x77001000), Some(0x77000000)).unwrap(), p.entry(None, None).unwrap());
        assert_eq!(e.entry(Some(0x77002100), Some(0x77000000)).unwrap(), e.entry(None, None).unwrap());
        assert_eq!(p.code(p.entry(None, None).unwrap().0).unwrap()[0], 0xc3);
        assert_eq!(e.code(0x2100).unwrap(), &[1, 2, 3, 4]);
    }
    for machine in [0x1c2, 0x1c4] {
        assert_eq!(BinaryImage::parse(pe(machine, false, 0x1000)).unwrap().architecture(0x401000).unwrap(), Thumb);
    }
}

#[test]
fn no_default_entry_and_invalid_headers_are_not_guessed() {
    let e = BinaryImage::parse(elf(183, true, 0, &[1, 2, 3, 4])).unwrap();
    assert!(e.entry(None, None).is_err());
    assert_eq!(e.entry(Some(0x2100), None).unwrap().0, 0x2100);
    assert!(e.entry(Some(0x2102), None).is_err());
    assert!(e.entry(Some(0x2100), Some(0x9000)).is_err());
    assert!(BinaryImage::parse(vec![0, 1, 2, 3]).is_err());
    assert!(BinaryImage::parse(b"MZ".to_vec()).is_err());
    assert!(BinaryImage::parse(elf(183, false, 0x2100, &[0; 4])).is_err());
    assert!(BinaryImage::parse(pe(0x8664, false, 0x1000)).unwrap().entry(None, None).is_err());
    assert!(BinaryImage::parse(pe(0x14c, false, 0)).unwrap().entry(None, None).is_err());
}

#[test]
fn arm_and_thumb_use_matching_decoders() {
    // mov r0,#42 ; bx lr
    for (addr, arch, code) in [
        (0x2100, Architecture::Arm, &[0x2a, 0, 0xa0, 0xe3, 0x1e, 0xff, 0x2f, 0xe1][..]),
        (0x2101, Architecture::Thumb, &[0x2a, 0x20, 0x70, 0x47][..]),
    ] {
        let image = BinaryImage::parse(elf(40, false, addr, code)).unwrap();
        let (entry, end) = image.entry(None, None).unwrap();
        assert_eq!(image.architecture(entry).unwrap(), arch);
        let function = NativeFunction::decode(&image, entry, end).unwrap();
        assert_eq!(function.entry, 0x2100);
        assert_eq!(function.instruction_count, 2);
        let ir = function.lift_mir(32).unwrap();
        assert_eq!(ir.evaluate(&[]).unwrap().as_u128(), Some(42));
    }
}
