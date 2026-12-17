//! 自包含 AArch64 对象：表项是节内偏移，执行一次私有重定位后才是指针。
//! 只在阅读投影中按表初值恢复边，不改变 ElfImage 的只读语义。
use super::*;
use sleigh::CompiledSpec;
use std::collections::HashSet;
mod frame;
mod trace;

fn word(bytes: &[u8], at: usize) -> Option<usize> {
    Some(usize::try_from(u64::from_le_bytes(bytes.get(at..at.checked_add(8)?)?.try_into().ok()?)).ok()?)
}

// 描述符包含修正列表的偏移和项数。要求每个槽唯一、目标在可解码的代码前缀内，且存在实际 ADR 引用。
fn fixups(bytes: &[u8]) -> Option<(usize, BTreeMap<u64, u64>)> {
    let mut result = None;
    for off in (0..bytes.len().saturating_sub(15)).step_by(8) {
        let Some(list) = word(bytes, off) else { continue };
        let Some(n) = word(bytes, off + 8) else { continue };
        if list <= off || list % 8 != 0 || n < 2 || n > bytes.len().saturating_sub(list) / 8 {
            continue;
        }
        let mut slots = BTreeMap::new();
        for j in 0..n {
            let Some(slot) = word(bytes, list + 8 * j) else { break };
            let Some(to) = word(bytes, slot) else { break };
            if slot >= off || slot % 8 != 0 || to % 4 != 0 || to >= slot {
                break;
            }
            slots.insert(slot as u64, to as u64);
        }
        if slots.len() != n {
            continue;
        }
        let base = *slots.first_key_value()?.0;
        if slots.values().any(|&v| v >= base) || result.is_some() {
            return None;
        }
        result = Some((off, slots));
    }
    result
}

fn target(op: &PcodeOp) -> Option<u64> {
    matches!(op.opcode, Opcode::Call | Opcode::Branch).then(|| op.inputs[0]).filter(|v| !v.is_constant()).map(|v| v.offset)
}

pub(crate) fn recover(image: &BinaryImage, cs: &capstone::Capstone, lifter: Rc<PcodeLifter>, entry: u64, dir: &Path) -> Result<bool> {
    let BinaryImage::Elf(elf) = image else { return Ok(false) };
    if lifter.architecture != Architecture::Arm64 || !elf.is_object() {
        return Ok(false);
    }
    let bytes = image.code(0)?;
    let Some((descriptor, slots)) = fixups(bytes) else { return Ok(false) };
    let base = *slots.first_key_value().unwrap().0;
    let ctx = ContextDatabase::new(lifter.specification());
    let mut code = BTreeMap::new();
    let mut functions = BTreeSet::from([0]);
    let mut references = BTreeSet::new();
    let mut restored = false;
    // 仅用连续解码前缀寻找 BL 落点及恢复 SP 后的尾跳；最终范围以实际执行路径为准。
    for i in cs.disasm_all(&bytes[..base as usize], 0)?.iter() {
        let pc = i.address();
        let mnemonic = i.mnemonic().unwrap_or("");
        let operands = i.op_str().unwrap_or("");
        let Ok(lifted) = lifter.lift(i.bytes(), pc, &ctx.context_at(pc)) else { break };
        let ops = lifted.into_iter().flat_map(|x| x.pcode.ops).collect::<Vec<_>>();
        for op in &ops {
            if mnemonic == "adr" && op.opcode == Opcode::Copy && op.inputs[0].is_constant() {
                references.insert(op.inputs[0].offset);
            }
            if let Some(to) = target(op)
                && (op.opcode == Opcode::Call || restored)
                && to < base
                && to % 4 == 0
            {
                functions.insert(to);
            }
        }
        restored = mnemonic == "add" && operands.starts_with("sp, sp,") || mnemonic == "ldp" && operands.contains("[sp],");
        code.insert(pc, MachineInst { pc, text: format!("{mnemonic} {operands}"), ops, next: pc + 4 });
    }
    if !references.contains(&base) || !references.contains(&(descriptor as u64)) || !functions.contains(&entry) {
        return Ok(false);
    }
    let Some(end) = code.values().rev().find(|i| i.ops.last().is_some_and(|p| p.opcode == Opcode::Return)).map(|i| i.next) else {
        return Ok(false);
    };
    functions.retain(|p| *p < end);
    if !functions.contains(&entry) {
        return Ok(false);
    }
    let mut starts: Vec<_> = functions.into_iter().collect();
    starts.push(end);
    let mut report = format!(
        "SelfRelocation: descriptor={descriptor:#x} table={base:#x} slots={}\nFunctionDiscovery: {} functions\n",
        slots.len(),
        starts.len() - 1
    );
    let mut output = String::from(
        "/* ARM64 ET_REL · 阅读视图。地址相对代码节；假设自修正表完成初始化，私有状态槽未被外部改写。\n * 带地址的名称和参数个数由使用方式推断；... 表示未知签名。括号内的多个赋值同时生效。 */\n",
    );
    let mut incomplete = String::new();

    let mut lifted = BTreeMap::new();
    let mut arities = BTreeMap::new();
    let mut wrappers = BTreeSet::new();
    let types = elf.object_types();
    if let Some(t) = &types {
        writeln!(report, "DWARF: {}({} *{}) fields={}", t.entry, t.structure, t.arg, t.members.len())?
    }
    for range in starts.windows(2) {
        let (start, limit) = (range[0], range[1]);
        // 仅识别完整寄存器转发序列 + SVC #0 + RET，不把未知 CALLOTHER 当空操作。
        let seq = &bytes[start as usize..limit as usize];
        if syscall_thunk(seq) {
            wrappers.insert(start);
            arities.insert(start, 7usize);
            writeln!(report, "{start:#06x}..{limit:#06x} AAPCS64 -> SVC #0")?;
            continue;
        }
        match trace::specialize(&code, start, limit, &slots, lifter.clone(), dir, &mut report) {
            Ok(f) => {
                lifted.insert(start, f);
            }
            Err(e) => {
                writeln!(incomplete, "{start:#x}: {e}")?;
            }
        }
    }
    // 按被调者的实际数据依赖反推寄存器前缀，不把调用破坏集合当作源码形参。
    loop {
        let mut changed = false;
        for (&pc, (f, hidden)) in &lifted {
            let n = arguments(f, hidden, &arities);
            if arities.insert(pc, n) != Some(n) {
                changed = true
            }
        }
        if !changed {
            break;
        }
    }
    let mut typed = BTreeSet::from([0]);
    for (&addr, (f, _)) in &lifted {
        if !typed.contains(&addr) {
            continue;
        }
        for i in f.insts.iter().flatten() {
            if let InstKind::Effect { op: EffectOp::Call { indirect: false, .. }, args, .. } = &i.kind
                && let Some(pc) = f.constant_value(args[0]).and_then(BitConst::as_u128)
                && arities.get(&(pc as u64)) == Some(&1)
                && matches!(f.values[args[1].0].def,ValueDef::Parameter(p) if f.parameters[p].name=="x0")
            {
                typed.insert(pc as u64);
            }
        }
    }
    // 名称只描述候选用途；保留定义和地址，不把未经证明的函数替换成库调用。
    let mut names = BTreeMap::new();
    for &addr in &wrappers {
        names.insert(addr, format!("svc_{addr:X}"));
    }
    for (&addr, (f, hidden)) in &lifted {
        let mut reads = BTreeSet::new();
        let mut stores = BTreeSet::new();
        let mut calls = vec![];
        let mut constants = BTreeSet::new();
        let number = |v| f.constant_value(v).and_then(BitConst::as_u128);
        let mut shift4 = false;
        let mut descriptor_ref = false;
        for (id, i) in f.insts.iter().enumerate() {
            if hidden.contains(&InstId(id)) {
                continue;
            }
            let Some(i) = i else { continue };
            match &i.kind {
                InstKind::Effect { op, args, .. } => match op {
                    EffectOp::Call { .. } => calls.push((number(args[0]).map(|n| n as u64), number(args[1]))),
                    EffectOp::Load { bits } => {
                        reads.insert(*bits);
                        descriptor_ref |= number(args[0]) == Some(descriptor as u128);
                    }
                    EffectOp::Store => {
                        stores.insert(f.bits(args[1]));
                    }
                },
                InstKind::Pure { op, args } => {
                    constants.extend(args.iter().filter_map(|&v| number(v)));
                    shift4 |= *op == PureOp::Shl && number(args[1]) == Some(4);
                }
                _ => {}
            }
        }
        let argc = arities[&addr];
        let role = if descriptor_ref && calls.is_empty() && stores.contains(&64) {
            "relocate"
        } else if argc == 3 && calls.is_empty() && reads.is_empty() && stores.contains(&8) && constants.contains(&0x1010101) {
            "fill_bytes"
        } else if argc == 3 && calls.is_empty() && reads.contains(&128) && stores.contains(&128) && reads.contains(&8) {
            "copy_bytes"
        } else if argc == 2
            && calls.is_empty()
            && shift4
            && reads.contains(&8)
            && stores.contains(&64)
            && [48, 65, 97, 10, 6].iter().all(|n| constants.contains(n))
        {
            "parse_hex"
        } else if argc == 3
            && calls.iter().any(|(dst, n)| dst.is_some_and(|x| wrappers.contains(&x)) && *n == Some(270))
            && calls.iter().any(|(dst, n)| dst.is_some_and(|x| wrappers.contains(&x)) && *n == Some(172))
        {
            "read_region"
        } else if argc == 3
            && calls.len() == 1
            && reads.contains(&8)
            && stores.contains(&8)
            && stores.contains(&64)
            && calls[0].0.is_some_and(|to| arities.get(&to) == Some(&3))
        {
            "move_bytes"
        } else {
            "sub"
        };
        names.insert(addr, format!("{role}_{addr:X}"));
        writeln!(report, "  {addr:#06x} candidate={role} register_inputs={argc}")?;
    }
    if let Some(t) = &types {
        names.insert(0, t.entry.clone());
    }
    for &addr in &starts[..starts.len() - 1] {
        writeln!(output, "\n// .text + {addr:#x}")?;
        if wrappers.contains(&addr) {
            let text = format!(
                "uint64_t svc_{addr:X}(word nr, word a, word b, word c, word d, word e, word f) {{\n    return svc_0(nr, a, b, c, d, e, f);\n}}"
            );
            fs::write(dir.join(format!("{addr:04x}.pseudo.c")), &text)?;
            writeln!(output, "{text}")?;
        } else if let Some((mut f, hidden)) = lifted.remove(&addr) {
            f.name = names[&addr].clone();
            let mut view = crate::hir::source::SourceView::new(&f, None);
            if typed.contains(&addr) {
                view.types = types.as_ref();
            }
            view.symbols = Some(&names);
            view.object_calls(&arities, bytes, hidden, &mut report)?;
            let text = view.decompile(&mut report)?;
            fs::write(dir.join(format!("{addr:04x}.pseudo.c")), &text)?;
            writeln!(output, "{text}")?;
        } else {
            writeln!(output, "/* 该函数未完整恢复，见 incomplete.txt */")?;
        }
    }
    fs::write(dir.join("function.pseudo.c"), output)?;
    fs::write(dir.join("passes.txt"), &report)?;
    fs::write(dir.join("incomplete.txt"), &incomplete)?;
    log::info!("{report}");
    if !incomplete.is_empty() {
        log::warn!("{incomplete}")
    }
    Ok(true)
}

fn syscall_thunk(bytes: &[u8]) -> bool {
    let mut expected = vec![0xaa0003e8u32];
    for i in 0..6 {
        expected.push(0xaa0003e0 | (i + 1) << 16 | i)
    }
    expected.extend([0xd4000001, 0xd65f03c0]);
    expected.iter().flat_map(|x| x.to_le_bytes()).eq(bytes.iter().copied())
}

fn arguments(f: &MirFunction, hidden: &HashSet<InstId>, known: &BTreeMap<u64, usize>) -> usize {
    let mut work = vec![];
    for block in &f.blocks {
        work.extend(block.terminator.as_ref().unwrap().values());
        for id in &block.body {
            if hidden.contains(id) {
                continue;
            }
            if let InstKind::Effect { op, args, .. } = &f.insts[id.0].as_ref().unwrap().kind {
                let n = if matches!(op, EffectOp::Call { .. }) {
                    f.constant_value(args[0]).and_then(BitConst::as_u128).and_then(|x| known.get(&(x as u64))).copied().unwrap_or(0) + 1
                } else {
                    args.len()
                };
                work.extend(args.iter().take(n).copied());
            }
        }
    }
    let mut seen = BTreeSet::new();
    let mut count = 0;
    while let Some(v) = work.pop() {
        if !seen.insert(v) || f.values[v.0].ty == Type::State {
            continue;
        }
        match f.values[v.0].def {
            ValueDef::Parameter(i) => {
                if let Some(n) = f.parameters[i].name.strip_prefix('x').and_then(|n| n.parse::<usize>().ok()).filter(|n| *n < 8) {
                    count = count.max(n + 1)
                }
            }
            ValueDef::Instruction { inst, .. } => match &f.insts[inst.0].as_ref().unwrap().kind {
                InstKind::Phi { incoming } => work.extend(incoming.iter().map(|p| p.1)),
                InstKind::Pure { args, .. } => work.extend(args),
                _ => {}
            },
            _ => {}
        }
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn private_table_keeps_both_arms_and_late_add() {
        // 合成 A64：入口取 table[0]，再经间接栈写选择 table[1/2]。
        // 读取状态字到 BR 之间，两条路径都还要给 X0 加 9。
        let words = [
            0xd10083ffu32,
            0x100003ea,
            0x1000030b,
            0x528000ec,
            0xb90017ec,
            0x910053ed,
            0xf90007ed,
            0xf940016e,
            0xd61f01c0,
            0xf100001f,
            0x52800021,
            0x52800042,
            0x1a820023,
            0xf94007ef,
            0xb90001e3,
            0xb94017e9,
            0x91002400,
            0xf869596e,
            0xd61f01c0,
            0x91002c00,
            0x910083ff,
            0xd65f03c0,
            0x91005800,
            0x910083ff,
            0xd65f03c0,
        ];
        let mut bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        bytes.resize(104, 0);
        for n in [0x24u64, 0x4c, 0x58, 0x90, 3, 0x68, 0x70, 0x78] {
            bytes.extend(n.to_le_bytes())
        }
        let (_, slots) = fixups(&bytes).unwrap();
        let arch = Architecture::Arm64;
        let lifter = Rc::new(PcodeLifter::new(arch).unwrap());
        let ctx = ContextDatabase::new(lifter.specification());
        let mut code = BTreeMap::new();
        for pc in (0u64..100).step_by(4) {
            let ops = lifter.lift(&bytes[pc as usize..], pc, &ctx.context_at(pc)).unwrap().into_iter().flat_map(|i| i.pcode.ops).collect();
            code.insert(pc, MachineInst { pc, next: pc + 4, text: String::new(), ops });
        }
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../temp_data/object_tests/dispatch");
        fs::create_dir_all(&dir).unwrap();
        let (f, _) = trace::specialize(&code, 0, 100, &slots, lifter, &dir, &mut String::new()).unwrap();
        for (arg, want) in [(0, 20), (1, 32), (0xffff_ffff_ffff_ffff, 30)] {
            let inputs: Vec<_> = f
                .parameters
                .iter()
                .filter_map(|p| match f.values[p.value.0].ty {
                    Type::Bits(n) => Some(BitConst::new(n, if p.name == "x0" { arg } else { 0x10000 })),
                    _ => None,
                })
                .collect();
            assert_eq!(f.evaluate(&inputs).unwrap().as_u128(), Some(want));
        }
        bytes[160..].copy_from_slice(&0x70u64.to_le_bytes());
        assert!(fixups(&bytes).is_none(), "重复的表槽不能当作独立重定位");
    }
}
