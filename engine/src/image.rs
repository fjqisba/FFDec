//! 两个前端共用的 Loader。格式由文件签名决定，处理器由文件头及 ARM 模式位决定。
use crate::{
    disasm::{self, Architecture},
    pcode::{PcodeLifter, Result},
    pe::Pe,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
    path::Path,
    rc::Rc,
};

pub(crate) mod dwarf;
pub enum BinaryImage {
    Pe(Pe),
    Elf(ElfImage),
}

#[derive(Debug)]
struct Segment {
    va: u64,
    offset: u64,
    file: u64,
    mem: u64,
    flags: u32,
}
pub struct ElfImage {
    bytes: Vec<u8>,
    arch: Architecture,
    entry: u64,
    segments: Vec<Segment>,
    symbols: Vec<(String, u64, u64)>,
    // [起点, 末尾) 和可选的 RELATIVE 初值。初值只用于提出候选，不能参与只读折叠。
    relocations: Vec<(u64, u64, Option<u64>)>,
    imports: BTreeMap<u64, String>,
    dynamic: bool,
}

fn range(data: &[u8], off: u64, size: u64) -> Result<&[u8]> {
    let end = off.checked_add(size).ok_or("ELF 范围溢出")?;
    data.get(usize::try_from(off)?..usize::try_from(end)?).ok_or_else(|| "ELF 数据被截断".into())
}
fn field(data: &[u8], off: u64, size: u64) -> Result<u64> {
    let mut b = [0; 8];
    b[..size as usize].copy_from_slice(range(data, off, size)?);
    Ok(u64::from_le_bytes(b))
}

impl ElfImage {
    pub(crate) fn is_object(&self) -> bool {
        self.bytes.get(16..18) == Some(&[1, 0])
    }

    pub fn parse(bytes: Vec<u8>) -> Result<Self> {
        if !bytes.starts_with(b"\x7fELF") || bytes.get(5) != Some(&1) || !matches!(field(&bytes, 16, 2)?, 1..=3) {
            return Err("需要小端 ELF ET_REL/ET_DYN/ET_EXEC".into());
        }
        let object = field(&bytes, 16, 2)? == 1;
        let (arch, w) = match (bytes[4], field(&bytes, 18, 2)?) {
            (1, 3) => (Architecture::X86, 4u64),
            (1, 40) => (Architecture::Arm, 4),
            (2, 62) => (Architecture::X64, 8),
            (2, 183) => (Architecture::Arm64, 8),
            (class, machine) => return Err(format!("不支持的 ELF 架构或位宽：class={class} machine={machine:#x}").into()),
        };
        let entry = field(&bytes, 24, w)?;
        let wide = w == 8;
        let hdr = if wide { 54 } else { 42 };
        let table = |off: u64, stride: u64, count: u64, min: u64| -> Result<Vec<&[u8]>> {
            if count == 0 {
                return Ok(vec![]);
            }
            if stride < min {
                return Err("ELF 表项过短".into());
            }
            Ok(range(&bytes, off, stride.checked_mul(count).ok_or("ELF 表长溢出")?)?.chunks_exact(stride as usize).collect())
        };
        let ph = table(field(&bytes, 24 + w, w)?, field(&bytes, hdr, 2)?, field(&bytes, hdr + 2, 2)?, if wide { 56 } else { 32 })?;
        let mut segments = vec![];
        let mut dynamic = false;
        for p in ph {
            let kind = field(p, 0, 4)?;
            dynamic |= kind == 2;
            if kind != 1 {
                continue;
            }
            let seg = Segment {
                va: field(p, 2 * w, w)?,
                offset: field(p, w, w)?,
                file: field(p, 4 * w, w)?,
                mem: field(p, 5 * w, w)?,
                flags: field(p, if wide { 4 } else { 24 }, 4)? as u32,
            };
            if seg.file > seg.mem || seg.va.checked_add(seg.mem).is_none() {
                return Err("非法 PT_LOAD 区间".into());
            }
            range(&bytes, seg.offset, seg.file)?;
            segments.push(seg);
        }
        let sections =
            table(field(&bytes, 24 + 2 * w, w)?, field(&bytes, hdr + 4, 2)?, field(&bytes, hdr + 6, 2)?, if wide { 64 } else { 40 })?;
        // 单节自包含对象没有 PT_LOAD，显式入口使用节内偏移（包括 0）。不猜链接布局。
        let mut code_section = None;
        if object {
            if !segments.is_empty() {
                return Err("ET_REL 不应包含 PT_LOAD".into());
            }
            for (i, s) in sections.iter().enumerate() {
                let flags = field(s, 8, w)?;
                let size = field(s, 8 + 3 * w, w)?;
                if flags & 2 == 0 || size == 0 {
                    continue;
                }
                if code_section.is_some() || flags & 4 == 0 || field(s, 4, 4)? != 1 || flags & 0x800 != 0 {
                    return Err("需要先链接：ET_REL 只支持单个未压缩的可执行分配节".into());
                }
                let offset = field(s, 8 + 2 * w, w)?;
                range(&bytes, offset, size)?;
                code_section = Some(i as u64);
                segments.push(Segment { va: 0, offset, file: size, mem: size, flags: 5 | ((flags as u32 & 1) << 1) });
            }
        }
        if segments.is_empty() {
            return Err("没有可映射的 ELF 代码段".into());
        }
        let mut symbols = vec![];
        let mut relocations = vec![];
        let mut imports = BTreeMap::new();
        for s in &sections {
            let kind = field(s, 4, 4)?;
            if !matches!(kind, 2 | 11 | 4 | 9) {
                continue;
            }
            let stride = field(s, if wide { 56 } else { 36 }, w)?;
            let offset = field(s, 8 + 2 * w, w)?;
            let size = field(s, 8 + 3 * w, w)?;
            if stride == 0 || size % stride != 0 {
                return Err("ELF 表项尺寸不一致".into());
            }
            let records = table(offset, stride, size / stride, if matches!(kind, 2 | 11) { 8 + 2 * w } else { 2 * w })?;
            if matches!(kind, 4 | 9) {
                if object {
                    if size != 0 && Some(field(s, 12 + 4 * w, 4)?) == code_section {
                        return Err("ET_REL 代码节含未应用重定位，请先链接".into());
                    }
                    continue;
                }
                for r in records {
                    let va = field(r, 0, w)?;
                    // 用重定位引用的符号表，不能假定 PLT 和动态符号表按相同顺序排列。
                    if arch == Architecture::Arm64 && kind == 4 && field(s, 8, w)? & 2 != 0 && field(r, w, 4)? == 1026 {
                        let syms = sections.get(field(s, 40, 4)? as usize).ok_or("JUMP_SLOT 符号表越界")?;
                        let stride = field(syms, 56, w)?;
                        let i = field(r, 12, 4)?;
                        if stride < 24 || i >= field(syms, 32, w)? / stride {
                            return Err("JUMP_SLOT 符号索引越界".into());
                        }
                        let data = range(&bytes, field(syms, 24, w)?, field(syms, 32, w)?)?;
                        let names = sections.get(field(syms, 40, 4)? as usize).ok_or("动态字符串表越界")?;
                        let names = range(&bytes, field(names, 24, w)?, field(names, 32, w)?)?;
                        let name = names.get(field(data, i * stride, 4)? as usize..).ok_or("导入名称越界")?;
                        let end = name.iter().position(|&c| c == 0).ok_or("导入名称未终止")?;
                        if field(data, i * stride + 6, 2)? == 0 {
                            imports.insert(va, std::str::from_utf8(&name[..end])?.to_owned());
                        }
                    }
                    // SHT_RELA + SHF_ALLOC，r_info 同时检查符号索引为 0 和 R_AARCH64_RELATIVE。
                    let target = if arch == Architecture::Arm64 && kind == 4 && field(s, 8, w)? & 2 != 0 && field(r, w, w)? == 1027 {
                        Some(field(r, 2 * w, w)?)
                    } else {
                        None
                    };
                    relocations.push((va, va.saturating_add(w), target));
                }
                continue;
            }
            let link = field(s, 8 + 4 * w, 4)? as usize;
            let strings = sections.get(link).ok_or("符号表字符串索引越界")?;
            let names = range(&bytes, field(strings, 8 + 2 * w, w)?, field(strings, 8 + 3 * w, w)?)?;
            for r in records {
                let info = if wide { 4 } else { 12 };
                let section = field(r, info + 2, 2)?;
                if field(r, info, 1)? & 15 != 2 || section == 0 || object && Some(section) != code_section {
                    continue;
                }
                let text = names.get(field(r, 0, 4)? as usize..).ok_or("符号名称越界")?;
                let name = std::str::from_utf8(&text[..text.iter().position(|c| *c == 0).ok_or("符号名未终止")?])?;
                symbols.push((name.to_string(), field(r, w, w)?, field(r, 2 * w, w)?));
            }
        }
        relocations.sort_unstable_by_key(|r| r.0);
        Ok(Self { bytes, arch, entry, segments, symbols, relocations, imports, dynamic })
    }

    pub(crate) fn plt_name(&self, pc: u64) -> Option<&str> {
        if self.arch != Architecture::Arm64 {
            return None;
        }
        // AArch64 标准 PLT: [BTI c;] ADRP x16; LDR x17,[x16,#imm]; ADD x16; BR x17。
        let pc = if field(self.file_data(pc, 4)?, 0, 4).ok()? == 0xd503245f { pc.checked_add(4)? } else { pc };
        let stub = self.file_data(pc, 16)?;
        let adrp = field(stub, 0, 4).ok()?;
        let ldr = field(stub, 4, 4).ok()?;
        let add = field(stub, 8, 4).ok()?;
        if adrp & 0x9f00001f != 0x90000010
            || ldr & 0xffc003ff != 0xf9400211
            || add & 0xffc003ff != 0x91000210
            || field(stub, 12, 4).ok()? != 0xd61f0220
        {
            return None;
        }
        let delta = (((adrp >> 5) & 0x7ffff) << 2) | ((adrp >> 29) & 3);
        let page = (pc & !4095).checked_add_signed(((delta << 43) as i64) >> 31)?;
        let low = ((ldr >> 10) & 0xfff) * 8;
        if (add >> 10) & 0xfff != low {
            return None;
        }
        let slot = page.checked_add(low)?;
        let i = self.relocations.partition_point(|r| r.0 < slot);
        if self.relocations.get(i + 1).is_some_and(|r| r.0 == slot) {
            return None;
        }
        self.imports.get(&slot).map(String::as_str)
    }

    // GNU EH header v1，datarel/sdata4 表，zR CIE 的 pcrel/sdata4 FDE。
    // 双重核对起点；只取 FDE 的实际长度，不用下一函数的起点猜测。
    fn unwind_size(&self, start: u64) -> Option<u64> {
        if self.arch != Architecture::Arm64 {
            return None;
        }
        let stride = field(&self.bytes, 54, 2).ok()?;
        let count = field(&self.bytes, 56, 2).ok()?;
        let headers = range(&self.bytes, field(&self.bytes, 32, 8).ok()?, stride * count).ok()?;
        let ph = headers.chunks_exact(stride.max(1) as usize).find(|p| field(p, 0, 4).ok() == Some(0x6474e550))?;
        let (base, off, len) = (field(ph, 16, 8).ok()?, field(ph, 8, 8).ok()?, field(ph, 32, 8).ok()?);
        let hdr = range(&self.bytes, off, len).ok()?;
        if hdr.get(..4)? != [1, 0x1b, 3, 0x3b] {
            return None;
        }
        let count = field(hdr, 8, 4).ok()?;
        let rows = range(hdr, 12, count.checked_mul(8)?).ok()?;
        let signed = |data: &[u8], i| field(data, i, 4).ok().map(|x| x as i32 as i64);
        let mut matches = rows.chunks_exact(8).filter(|r| signed(r, 0).and_then(|d| base.checked_add_signed(d)) == Some(start));
        let row = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        let va = base.checked_add_signed(signed(row, 4)?)?;
        let fde = self.file_data(va, 16)?;
        let size = field(fde, 0, 4).ok()?;
        if size < 12 || size == u32::MAX as u64 {
            return None;
        }
        self.file_data(va, size + 4)?;
        let cie_va = va.checked_add(4)?.checked_sub(field(fde, 4, 4).ok()?)?;
        let cie = self.file_data(cie_va, 17)?;
        if field(cie, 0, 4).ok()? < 13
            || cie.get(4..12)? != b"\0\0\0\0\x01zR\0"
            || cie[12..15].iter().any(|b| b & 128 != 0)
            || cie[15..17] != [1, 0x1b]
        {
            return None;
        }
        if va.checked_add(8)?.checked_add_signed(signed(fde, 8)?)? != start {
            return None;
        }
        let len = signed(fde, 12)?;
        if len <= 0 {
            return None;
        }
        self.file_data(start, len as u64)?;
        Some(len as u64)
    }
    fn file_data(&self, va: u64, len: u64) -> Option<&[u8]> {
        let s = self.segment(va, len).ok()?;
        let delta = va - s.va;
        if delta + len > s.file {
            return None;
        }
        range(&self.bytes, s.offset + delta, len).ok()
    }
    pub(crate) fn relative_target(&self, slot: u64) -> Option<u64> {
        if slot % 8 != 0 || self.segment(slot, 8).ok()?.flags & 4 == 0 {
            return None;
        }
        let i = self.relocations.partition_point(|r| r.0 < slot);
        let &(start, end, target) = self.relocations.get(i)?;
        if start != slot || i > 0 && self.relocations[i - 1].1 > slot || self.relocations.get(i + 1).is_some_and(|r| r.0 < end) {
            return None;
        }
        target
    }
    fn segment(&self, va: u64, len: u64) -> Result<&Segment> {
        let end = va.checked_add(len).ok_or("VA 越界")?;
        let mut it = self.segments.iter().filter(|s| s.va <= va && end <= s.va + s.mem);
        let s = it.next().ok_or("VA 不在连续 PT_LOAD 范围内")?;
        if it.next().is_some() {
            return Err("多个 PT_LOAD 覆盖 VA".into());
        }
        Ok(s)
    }
    pub fn read(&self, va: u64, len: usize) -> Result<Vec<u8>> {
        let s = self.segment(va, len as u64)?;
        if s.flags & 4 == 0 {
            return Err("ELF 区段不可读".into());
        }
        let delta = va - s.va;
        let size = s.file.saturating_sub(delta).min(len as u64);
        let mut result = range(&self.bytes, s.offset + delta.min(s.file), size)?.to_vec();
        result.try_reserve(len - result.len())?;
        result.resize(len, 0);
        Ok(result)
    }
    pub fn readonly(&self, va: u64, len: usize) -> Result<Option<&[u8]>> {
        if len == 0 || !self.segments.iter().any(|s| va >= s.va && va.checked_add(len as u64).is_some_and(|end| end <= s.va + s.mem)) {
            return Ok(None);
        }
        let s = self.segment(va, len as u64)?;
        // 动态装载还可能有 RELR、Android packed relocations；未完整解析时不折叠其数据。
        if self.dynamic
            || s.flags & 6 != 4
            || va - s.va + len as u64 > s.file
            || self.relocations.iter().any(|&(a, b, _)| va < b && a < va + len as u64)
        {
            return Ok(None);
        }
        Ok(Some(range(&self.bytes, s.offset + (va - s.va), len as u64)?))
    }
}

impl BinaryImage {
    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        Self::parse(std::fs::read(path)?)
    }

    pub fn parse(bytes: Vec<u8>) -> Result<Self> {
        match bytes.as_slice() {
            [0x7f, b'E', b'L', b'F', ..] => Ok(Self::Elf(ElfImage::parse(bytes)?)),
            [b'M', b'Z', ..] => Ok(Self::Pe(Pe::from_bytes(bytes)?)),
            _ => Err("无法识别文件格式：需要 PE 或 ELF 文件头".into()),
        }
    }

    pub fn format(&self) -> &'static str {
        match self {
            Self::Pe(_) => "PE",
            Self::Elf(_) => "ELF",
        }
    }

    /// PE 运行时基址对应首选 ImageBase，ELF 使用 load bias。内部始终使用链接 VA。
    pub fn entry(&self, address: Option<u64>, image_base: Option<u64>) -> Result<(u64, Option<u64>)> {
        let va = match (address, image_base) {
            (Some(addr), Some(base)) => {
                let relative = addr.checked_sub(base).ok_or("入口 VA 低于指定基址")?;
                self.linked_base()?.checked_add(relative).ok_or("入口地址溢出")?
            }
            (Some(addr), None) => addr,
            (None, _) => match self {
                Self::Pe(p) => {
                    let h = p.header()?;
                    if h.entry_rva == 0 { None } else { Some(h.image_base.checked_add(h.entry_rva as u64).ok_or("PE 入口地址溢出")?) }
                }
                Self::Elf(e) => (e.entry != 0).then_some(e.entry),
            }
            .ok_or("映像没有默认入口，请指定 FFDecParams.entry_address")?,
        };
        self.function(Some(va), None)
    }

    pub(crate) fn decoders(&self, entry: u64) -> Result<(capstone::Capstone, Rc<PcodeLifter>)> {
        let arch = self.architecture(entry)?;
        log::info!("Loader: {} / {arch:?}，入口 {entry:#x}", self.format());
        Ok((disasm::new(arch)?, Rc::new(PcodeLifter::new(arch)?)))
    }

    pub(crate) fn mapped_ranges(&self) -> Result<Vec<Range<u64>>> {
        match self {
            Self::Pe(p) => {
                let h = p.header()?;
                let end = h.image_base.checked_add(h.size_of_image as u64).ok_or("PE 映像范围溢出")?;
                Ok(std::iter::once(h.image_base..end).collect())
            }
            Self::Elf(e) => Ok(e.segments.iter().map(|s| s.va..s.va + s.mem).collect()),
        }
    }

    pub(crate) fn readonly_data_at_va(&self, va: u64, size: usize) -> Result<Option<&[u8]>> {
        match self {
            Self::Pe(p) => Ok(p.readonly_data_at_va(va, size)?),
            Self::Elf(e) => e.readonly(va, size),
        }
    }

    pub(crate) fn linked_base(&self) -> Result<u64> {
        match self {
            Self::Pe(p) => Ok(p.header()?.image_base),
            Self::Elf(_) => Ok(0),
        }
    }
    pub fn architecture(&self, va: u64) -> Result<Architecture> {
        Ok(match self {
            Self::Elf(e)
                if e.arch == Architecture::Arm
                    && (va & 1 != 0
                        || e.symbols.iter().any(|s| s.1 & 1 != 0 && s.1 & !1 == va)
                        || e.entry & 1 != 0 && e.entry & !1 == va) =>
            {
                Architecture::Thumb
            }
            Self::Elf(e) => e.arch,
            Self::Pe(p) => p.architecture(va)?,
        })
    }
    pub fn function(&self, va: Option<u64>, name: Option<&str>) -> Result<(u64, Option<u64>)> {
        let symbols = match self {
            Self::Elf(e) => e.symbols.as_slice(),
            Self::Pe(_) => &[],
        };
        let start = match (va, name) {
            (Some(v), None) => v,
            (None, Some(n)) => {
                let addrs: BTreeSet<_> = symbols.iter().filter(|s| s.0 == n).map(|s| s.1).collect();
                if addrs.len() != 1 {
                    return Err(format!("函数符号 {n} 缺失或不唯一").into());
                }
                *addrs.first().unwrap()
            }
            _ => return Err("定位原生函数需要地址或符号名，二者只能指定一个".into()),
        };
        // 保留 Thumb 标记到选择解码器时，读取代码和计算函数末尾使用真实偶地址。
        let arch = self.architecture(start)?;
        let mask = if arch == Architecture::Thumb { !1 } else { u64::MAX };
        let pc = start & mask;
        if matches!(arch, Architecture::Arm64 | Architecture::Arm) && pc % 4 != 0 {
            return Err(format!("未对齐的 {arch:?} 入口 {pc:#x}").into());
        }
        let bytes = self.code(pc)?;
        let min = match arch {
            Architecture::Arm | Architecture::Arm64 => 4,
            Architecture::Thumb => 2,
            _ => 1,
        };
        if bytes.len() < min {
            return Err("入口处的指令被截断".into());
        }
        let sizes: BTreeSet<_> = symbols.iter().filter(|s| s.1 & mask == pc && s.2 > 0).map(|s| s.2).collect();
        if sizes.len() > 1 {
            return Err("函数符号大小冲突".into());
        }
        let size = sizes.first().copied().or_else(|| match self {
            Self::Elf(e) => e.unwind_size(pc),
            _ => None,
        });
        let end = size.map(|s| pc.checked_add(s).ok_or("函数末尾溢出")).transpose()?;
        Ok((start, end))
    }
    pub fn code(&self, va: u64) -> Result<&[u8]> {
        match self {
            Self::Elf(e) => {
                let s = e.segment(va, 1)?;
                if s.flags & 1 == 0 || va - s.va >= s.file {
                    return Err(format!("{va:#x} 不在可执行文件字节中").into());
                }
                range(&e.bytes, s.offset + (va - s.va), s.file - (va - s.va))
            }
            Self::Pe(p) => {
                let rva = va.checked_sub(p.header()?.image_base).ok_or("非法 PE VA")?;
                if !p
                    .sections()?
                    .iter()
                    .any(|s| s.characteristics & 0x20000000 != 0 && rva.wrapping_sub(s.virtual_address as u64) < s.raw_size as u64)
                {
                    return Err(format!("{va:#x} 不在可执行节").into());
                }
                Ok(p.data_at_va(va)?)
            }
        }
    }
}
