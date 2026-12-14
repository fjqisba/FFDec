//! PE32/PE32+ 文件操作。字节是唯一状态来源，头部和区段信息按需解析。
use std::io::{self, Error, ErrorKind};
use std::path::Path;
use crate::disasm::Architecture;

fn invalid(message: &str) -> Error { Error::new(ErrorKind::InvalidData, message) }
fn range(bytes: &[u8], offset: usize, size: usize) -> io::Result<&[u8]> {
    bytes.get(offset..offset.checked_add(size).ok_or_else(|| invalid("文件范围溢出"))?).ok_or_else(|| invalid("PE 数据被截断"))
}

fn u16_at(bytes: &[u8], offset: usize) -> io::Result<u16> { Ok(u16::from_le_bytes(range(bytes, offset, 2)?.try_into().unwrap())) }
fn u32_at(bytes: &[u8], offset: usize) -> io::Result<u32> { Ok(u32::from_le_bytes(range(bytes, offset, 4)?.try_into().unwrap())) }
fn put16(bytes: &mut [u8], offset: usize, value: u16) { bytes[offset..offset + 2].copy_from_slice(&value.to_le_bytes()); }
fn put32(bytes: &mut [u8], offset: usize, value: u32) { bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes()); }
fn align(value: u32, alignment: u32) -> io::Result<u32> {
    if !alignment.is_power_of_two() { return Err(invalid("PE 对齐必须为非零的 2 次幂")); }
    value.checked_add(alignment - 1).map(|v| v & !(alignment - 1)).ok_or_else(|| invalid("PE 对齐溢出"))
}
fn length(value: usize) -> io::Result<u32> { u32::try_from(value).map_err(|_| invalid("PE 文件大小超过 32 位偏移范围")) }

/// PE 架构及布局信息；machine 保留原始 IMAGE_FILE_MACHINE 值。
#[derive(Debug)]
pub struct PeHeader {
    pub machine: u16,
    pub is_64: bool,
    pub image_base: u64,
    pub entry_rva: u32,
    pub section_alignment: u32,
    pub file_alignment: u32,
    pub size_of_image: u32,
    pub size_of_headers: u32,
}

impl PeHeader {
    pub fn architecture(&self) -> &'static str {
        match self.machine { 0x14c => "x86", 0x8664 => "x64", 0x1c0 => "ARM", 0x1c4 => "ARM Thumb-2", 0xaa64 => "ARM64", 0xa641 => "ARM64EC", _ => "Unknown" }
    }
}

/// 区段表快照；修改文件后应重新获取，避免使用旧的文件偏移。
#[derive(Debug)]
pub struct PeSection {
    pub name: [u8; 8],
    pub virtual_address: u32,
    pub virtual_size: u32,
    pub raw_offset: u32,
    pub raw_size: u32,
    pub characteristics: u32,
}

impl PeSection {
    pub fn name(&self) -> String {
        String::from_utf8_lossy(&self.name[..self.name.iter().position(|&b| b == 0).unwrap_or(8)]).into_owned()
    }
}

/// 独立 PE 操作类；加载不会修改原文件，只有 write 才落盘。
pub struct Pe { bytes: Vec<u8> }

impl Pe {
    pub fn new(path: impl AsRef<Path>) -> io::Result<Self> {
        let pe = Self { bytes: std::fs::read(path)? };
        pe.validate()?;
        Ok(pe)
    }

    pub fn bytes(&self) -> &[u8] { &self.bytes }

    /// 根据 PE Machine 和实际分析入口选择解码模式。
    /// entry 使用调用方最终确定的 VA，保留 ARM 入口最低位的 Thumb 标记。
    pub fn architecture(&self, entry: u64) -> io::Result<Architecture> {
        match self.header()?.machine {
            0x8664 => Ok(Architecture::X64),
            0xaa64 => Ok(Architecture::Arm64),
            0x1c4 => Ok(Architecture::Thumb),
            0x1c0 if entry & 1 != 0 => Ok(Architecture::Thumb),
            0x1c0 => Ok(Architecture::Arm),
            machine => Err(invalid(&format!("不支持的反汇编架构：Machine={machine:#x}"))),
        }
    }

    // 仅计算位置，不保存第二套头部或索引状态。
    fn layout(&self) -> io::Result<(usize, usize, usize)> {
        if range(&self.bytes, 0, 2)? != b"MZ" { return Err(invalid("缺少 MZ 签名")); }
        let nt = u32_at(&self.bytes, 0x3c)? as usize;
        if range(&self.bytes, nt, 4)? != b"PE\0\0" { return Err(invalid("缺少 PE 签名")); }
        let optional = nt + 24;
        let size = u16_at(&self.bytes, nt + 20)? as usize;
        range(&self.bytes, optional, size)?;
        let minimum = match u16_at(&self.bytes, optional)? { 0x10b => 96, 0x20b => 112, _ => return Err(invalid("不支持的 OptionalHeader Magic")) };
        if size < minimum { return Err(invalid("可选头长度不足")); }
        Ok((nt, optional, optional + size))
    }

    pub fn header(&self) -> io::Result<PeHeader> {
        let (nt, o, _) = self.layout()?;
        let is_64 = u16_at(&self.bytes, o)? == 0x20b;
        let image_base = if is_64 { u64::from_le_bytes(range(&self.bytes, o + 24, 8)?.try_into().unwrap()) } else { u32_at(&self.bytes, o + 28)? as u64 };
        Ok(PeHeader { machine: u16_at(&self.bytes, nt + 4)?, is_64, image_base, entry_rva: u32_at(&self.bytes, o + 16)?, section_alignment: u32_at(&self.bytes, o + 32)?, file_alignment: u32_at(&self.bytes, o + 36)?, size_of_image: u32_at(&self.bytes, o + 56)?, size_of_headers: u32_at(&self.bytes, o + 60)? })
    }

    pub fn sections(&self) -> io::Result<Vec<PeSection>> {
        let (nt, _, table) = self.layout()?;
        let count = u16_at(&self.bytes, nt + 6)? as usize;
        range(&self.bytes, table, count * 40)?;
        (0..count).map(|i| {
            let p = table + i * 40;
            Ok(PeSection { name: range(&self.bytes, p, 8)?.try_into().unwrap(), virtual_size: u32_at(&self.bytes, p + 8)?, virtual_address: u32_at(&self.bytes, p + 12)?, raw_size: u32_at(&self.bytes, p + 16)?, raw_offset: u32_at(&self.bytes, p + 20)?, characteristics: u32_at(&self.bytes, p + 36)? })
        }).collect()
    }

    /// 校验当前字节中的 PE 结构：签名、头部长度、对齐参数、数据目录数量、
    /// 区段文件范围、虚拟范围及区段重叠；失败返回具体错误，不修改文件。
    /// 这是结构一致性检查，不验证目录内容、数字签名或程序可执行性。
    pub fn validate(&self) -> io::Result<()> {
        length(self.bytes.len())?;
        let h = self.header()?;
        align(0, h.file_alignment)?;
        align(0, h.section_alignment)?;
        let (_, o, table) = self.layout()?;
        let directory_count = u32_at(&self.bytes, o + if h.is_64 { 108 } else { 92 })? as usize;
        let directory_start = o + if h.is_64 { 112 } else { 96 };
        if directory_count > (table - directory_start) / 8 { return Err(invalid("数据目录超出可选头")); }
        let sections = self.sections()?;
        if table + sections.len() * 40 > h.size_of_headers as usize { return Err(invalid("区段表超出 SizeOfHeaders")); }
        range(&self.bytes, 0, h.size_of_headers as usize)?;
        for s in &sections {
            s.virtual_address.checked_add(s.virtual_size.max(s.raw_size)).ok_or_else(|| invalid("区段虚拟范围溢出"))?;
            if s.raw_size > 0 {
                if s.raw_offset < h.size_of_headers { return Err(invalid("区段原始数据与头部重叠")); }
                range(&self.bytes, s.raw_offset as usize, s.raw_size as usize)?;
            }
        }
        for (i, a) in sections.iter().enumerate() {
            for b in &sections[i + 1..] {
                if a.raw_size > 0 && b.raw_size > 0 && a.raw_offset < b.raw_offset + b.raw_size && b.raw_offset < a.raw_offset + a.raw_size { return Err(invalid("区段原始数据重叠")); }
                if a.virtual_address < b.virtual_address + b.virtual_size.max(b.raw_size) && b.virtual_address < a.virtual_address + a.virtual_size.max(a.raw_size) { return Err(invalid("区段虚拟范围重叠")); }
            }
        }
        Ok(())
    }

    /// RVA 只能映射到实际存在的文件数据；虚拟零填充区域不伪造偏移。
    pub fn rva_to_offset(&self, rva: u32) -> io::Result<u32> {
        if rva < self.header()?.size_of_headers { return Ok(rva); }
        for s in self.sections()? {
            if rva >= s.virtual_address && rva - s.virtual_address < s.raw_size { return Ok(s.raw_offset + rva - s.virtual_address); }
        }
        Err(invalid("RVA 没有对应的文件数据"))
    }

    /// 按 VA 借用连续映射的文件数据，范围止于当前头部或区段的原始数据末尾。
    /// 不跨区段拼接，不为虚拟零填充区域伪造字节。
    pub fn data_at_va(&self, address: u64) -> io::Result<&[u8]> {
        let header = self.header()?;
        let rva = u32::try_from(address.checked_sub(header.image_base).ok_or_else(|| invalid("VA 低于镜像基址"))?).map_err(|_| invalid("VA 对应的 RVA 超出 32 位范围"))?;
        if rva < header.size_of_headers {
            return range(&self.bytes, rva as usize, (header.size_of_headers - rva) as usize);
        }
        for section in self.sections()? {
            if rva >= section.virtual_address && rva - section.virtual_address < section.raw_size {
                let delta = (rva - section.virtual_address) as usize;
                return range(&self.bytes, section.raw_offset as usize + delta, section.raw_size as usize - delta);
            }
        }
        Err(invalid("VA 没有对应的文件数据"))
    }

    /// 只返回完整落在可读、不可写区段的文件字节。装载器会修改的地址不按磁盘常量处理。
    pub fn readonly_data_at_va(&self, address: u64, size: usize) -> io::Result<Option<&[u8]>> {
        let header = self.header()?;
        let Some(rva) = address.checked_sub(header.image_base).and_then(|r| u32::try_from(r).ok()) else { return Ok(None) };
        let Some(end) = rva.checked_add(length(size)?) else { return Ok(None) };
        if size == 0 || end > header.size_of_image || rva < header.size_of_headers { return Ok(None); }
        let Some(section) = self.sections()?.into_iter().find(|s| {
            let mapped = if s.virtual_size == 0 { s.raw_size } else { s.virtual_size.min(s.raw_size) };
            s.characteristics & 0xc000_0000 == 0x4000_0000 && rva >= s.virtual_address && end - s.virtual_address <= mapped
        }) else { return Ok(None) };

        // IAT 由装载器填充，即使位于 .rdata 也不能把文件里的值当作最终地址。
        if let Some(dir) = self.directory(12)? {
            let start = u32_at(&self.bytes, dir)?;
            let len = u32_at(&self.bytes, dir + 4)?;
            if len != 0 && start < end && rva < start.saturating_add(len) { return Ok(None); }
        }
        if let Some(dir) = self.directory(5)? {
            let reloc = u32_at(&self.bytes, dir)?;
            let len = u32_at(&self.bytes, dir + 4)? as usize;
            if len != 0 {
                let va = header.image_base.checked_add(reloc as u64).ok_or_else(|| invalid("重定位目录地址溢出"))?;
                let mut blocks = range(self.data_at_va(va)?, 0, len)?;
                while !blocks.is_empty() {
                    let page = u32_at(blocks, 0)?;
                    let block_size = u32_at(blocks, 4)? as usize;
                    if block_size < 8 || block_size % 2 != 0 { return Err(invalid("重定位块长度无效")); }
                    let items = range(blocks, 8, block_size - 8)?;
                    let mut entries = items.chunks_exact(2);
                    while let Some(item) = entries.next() {
                        let entry = u16::from_le_bytes(item.try_into().unwrap());
                        let width = match entry >> 12 {
                            0 => continue, // ABSOLUTE 填充项
                            1 | 2 => 2,
                            4 => {
                                // HIGHADJ 的下一项是附加值，不是第二个重定位位置。
                                entries.next().ok_or_else(|| invalid("HIGHADJ 缺少附加值"))?;
                                2
                            }
                            3 => 4,
                            _ => 8, // DIR64 和 ARM 指令对
                        };
                        let pos = u64::from(page) + u64::from(entry & 0xfff);
                        if pos < u64::from(end) && u64::from(rva) < pos + width { return Ok(None); }
                    }
                    blocks = &blocks[block_size..];
                }
            }
        }
        let offset = section.raw_offset as usize + (rva - section.virtual_address) as usize;
        Ok(Some(range(&self.bytes, offset, size)?))
    }

    pub fn section_data(&self, index: usize) -> io::Result<&[u8]> {
        let sections = self.sections()?;
        let s = sections.get(index).ok_or_else(|| invalid("区段索引越界"))?;
        range(&self.bytes, s.raw_offset as usize, s.raw_size as usize)
    }

    /// 按文件偏移修改已有字节；格式校验失败则不修改当前对象。
    pub fn patch(&mut self, offset: u32, data: &[u8]) -> io::Result<()> {
        range(&self.bytes, offset as usize, data.len())?;
        let mut edited = Self { bytes: self.bytes.clone() };
        edited.bytes[offset as usize..offset as usize + data.len()].copy_from_slice(data);
        edited.validate()?;
        self.bytes = edited.bytes;
        Ok(())
    }

    pub fn set_entry_rva(&mut self, rva: u32) -> io::Result<()> {
        let (_, o, _) = self.layout()?;
        put32(&mut self.bytes, o + 16, rva);
        Ok(())
    }

    /// 只修改 PE 声明的首选基址，不执行重定位修复。
    pub fn set_image_base(&mut self, image_base: u64) -> io::Result<()> {
        let (_, o, _) = self.layout()?;
        if self.header()?.is_64 {
            self.bytes[o + 24..o + 32].copy_from_slice(&image_base.to_le_bytes());
        } else {
            let base = u32::try_from(image_base).map_err(|_| invalid("PE32 基址超过 32 位范围"))?;
            put32(&mut self.bytes, o + 28, base);
        }
        Ok(())
    }

    // 数据目录 4（证书）使用文件偏移，其余目录使用 RVA。
    fn directory(&self, index: usize) -> io::Result<Option<usize>> {
        let (_, o, _) = self.layout()?;
        let wide = self.header()?.is_64;
        let count = u32_at(&self.bytes, o + if wide { 108 } else { 92 })? as usize;
        Ok((index < count).then_some(o + if wide { 112 } else { 96 } + index * 8))
    }

    /// 插入对齐空间，保留间隙和 overlay，并同步修正标准文件偏移字段。
    fn insert_space(&mut self, at: u32, size: u32) -> io::Result<()> {
        if size == 0 { return Ok(()); }
        let (_, _, table) = self.layout()?;
        let sections = self.sections()?;
        let (nt, _, _) = self.layout()?;
        let mut pointers = vec![nt + 12]; // COFF 符号表文件偏移。
        for i in 0..sections.len() {
            pointers.extend([table + i * 40 + 20, table + i * 40 + 24, table + i * 40 + 28]);
        }
        if let Some(p) = self.directory(4)? { pointers.push(p); }
        if let Some(p) = self.directory(6)? {
            let rva = u32_at(&self.bytes, p)?;
            let size = u32_at(&self.bytes, p + 4)?;
            if rva != 0 && size != 0 {
                if size % 28 != 0 { return Err(invalid("调试目录长度无效")); }
                let offset = self.rva_to_offset(rva)? as usize;
                range(&self.bytes, offset, size as usize)?;
                for i in 0..size as usize / 28 { pointers.push(offset + i * 28 + 24); }
            }
        }
        let updates = pointers.into_iter().map(|p| {
            let value = u32_at(&self.bytes, p)?;
            let shifted = if value != 0 && value >= at { value.checked_add(size).ok_or_else(|| invalid("文件偏移溢出"))? } else { value };
            Ok((p, shifted))
        }).collect::<io::Result<Vec<_>>>()?;
        let old_len = length(self.bytes.len())?;
        let new_len = old_len.checked_add(size).ok_or_else(|| invalid("文件大小溢出"))?;
        if at > old_len { return Err(invalid("插入位置超出文件")); }
        self.bytes.resize(new_len as usize, 0);
        self.bytes.copy_within(at as usize..old_len as usize, (at + size) as usize);
        self.bytes[at as usize..(at + size) as usize].fill(0);
        for (p, value) in updates { put32(&mut self.bytes, if p >= at as usize { p + size as usize } else { p }, value); }
        Ok(())
    }

    fn rebuild_sizes(&mut self) -> io::Result<()> {
        let h = self.header()?;
        let (_, o, _) = self.layout()?;
        let mut image = align(h.size_of_headers, h.section_alignment)?;
        let (mut code, mut initialized, mut uninitialized) = (0u32, 0u32, 0u32);
        for s in self.sections()? {
            image = image.max(align(s.virtual_address.checked_add(s.virtual_size.max(s.raw_size)).ok_or_else(|| invalid("镜像大小溢出"))?, h.section_alignment)?);
            if s.characteristics & 0x20 != 0 { code = code.checked_add(s.raw_size).ok_or_else(|| invalid("代码大小溢出"))?; }
            if s.characteristics & 0x40 != 0 { initialized = initialized.checked_add(s.raw_size).ok_or_else(|| invalid("数据大小溢出"))?; }
            if s.characteristics & 0x80 != 0 { uninitialized = uninitialized.checked_add(s.virtual_size).ok_or_else(|| invalid("BSS 大小溢出"))?; }
        }
        put32(&mut self.bytes, o + 4, code);
        put32(&mut self.bytes, o + 8, initialized);
        put32(&mut self.bytes, o + 12, uninitialized);
        put32(&mut self.bytes, o + 56, image);
        Ok(())
    }

    /// 扩展已有区段，新增文件空间清零；已有 RVA 保持不变。
    pub fn extend_section(&mut self, index: usize, virtual_size: u32, data_size: u32) -> io::Result<()> {
        let h = self.header()?;
        if h.section_alignment < 0x1000 { return Err(invalid("暂不重排低 SectionAlignment 镜像")); }
        if !(0x200..=0x10000).contains(&h.file_alignment) || h.file_alignment > h.section_alignment { return Err(invalid("区段重排要求标准 PE 文件对齐")); }
        let sections = self.sections()?;
        let s = sections.get(index).ok_or_else(|| invalid("区段索引越界"))?;
        let raw_size = align(data_size, h.file_alignment)?;
        if virtual_size < s.virtual_size || raw_size < s.raw_size { return Err(invalid("extend_section 只能扩展，不能缩小区段")); }
        let end = align(s.virtual_address.checked_add(virtual_size.max(raw_size)).ok_or_else(|| invalid("区段大小溢出"))?, h.section_alignment)?;
        if sections.iter().any(|next| next.virtual_address > s.virtual_address && next.virtual_address < end) { return Err(invalid("扩展区段会覆盖下一段 RVA；需要调用方决定地址迁移")); }
        let mut edited = Self { bytes: self.bytes.clone() };
        let (_, _, table) = edited.layout()?;
        if raw_size > s.raw_size {
            let at = if s.raw_size > 0 { s.raw_offset + s.raw_size } else { sections.iter().filter(|s| s.raw_size > 0).map(|s| s.raw_offset + s.raw_size).max().unwrap_or(h.size_of_headers).max(h.size_of_headers) };
            let start = if s.raw_size > 0 { s.raw_offset } else { align(at, h.file_alignment)? };
            edited.insert_space(at, if s.raw_size > 0 { raw_size - s.raw_size } else { start - at + raw_size })?;
            put32(&mut edited.bytes, table + index * 40 + 20, start);
        }
        put32(&mut edited.bytes, table + index * 40 + 8, virtual_size);
        put32(&mut edited.bytes, table + index * 40 + 16, raw_size);
        edited.rebuild_sizes()?;
        edited.validate()?;
        self.bytes = edited.bytes;
        Ok(())
    }

    /// 在虚拟地址末尾增加区段，原始数据插在 overlay 前。返回新区段索引。
    pub fn add_section(&mut self, name: &str, data: &[u8], characteristics: u32) -> io::Result<usize> {
        if name.is_empty() || name.len() > 8 || name.as_bytes().contains(&0) { return Err(invalid("区段名须为 1 至 8 字节，不能包含 NUL")); }
        let h = self.header()?;
        if h.section_alignment < 0x1000 { return Err(invalid("暂不重排低 SectionAlignment 镜像")); }
        if !(0x200..=0x10000).contains(&h.file_alignment) || h.file_alignment > h.section_alignment { return Err(invalid("区段重排要求标准 PE 文件对齐")); }
        let sections = self.sections()?;
        let count = u16::try_from(sections.len() + 1).map_err(|_| invalid("区段数量溢出"))?;
        let (nt, o, table) = self.layout()?;
        // 区段表后的空间可能被其他头部数据占用，不能当作空白覆盖。
        let slot = table + sections.len() * 40;
        let slot_end = (slot + 40).min(h.size_of_headers as usize);
        if self.bytes[slot..slot_end].iter().any(|&b| b != 0) { return Err(invalid("新区段头位置已有数据，不能直接覆盖")); }
        let headers = align(length(table + count as usize * 40)?, h.file_alignment)?.max(h.size_of_headers);
        let first_rva = sections.iter().map(|s| s.virtual_address).min().unwrap_or(u32::MAX);
        if align(headers, h.section_alignment)? > first_rva { return Err(invalid("新增区段头会覆盖首区段 RVA")); }
        let rva = align(sections.iter().map(|s| s.virtual_address + s.virtual_size.max(s.raw_size)).max().unwrap_or(headers).max(headers), h.section_alignment)?;
        let raw_size = align(length(data.len())?, h.file_alignment)?;
        let mut edited = Self { bytes: self.bytes.clone() };
        edited.insert_space(h.size_of_headers, headers - h.size_of_headers)?;
        put32(&mut edited.bytes, o + 60, headers);
        let at = edited.sections()?.iter().filter(|s| s.raw_size > 0).map(|s| s.raw_offset + s.raw_size).max().unwrap_or(headers).max(headers);
        let raw_offset = align(at, h.file_alignment)?;
        edited.insert_space(at, raw_offset - at + raw_size)?;
        let p = table + sections.len() * 40;
        edited.bytes[p..p + 40].fill(0);
        edited.bytes[p..p + name.len()].copy_from_slice(name.as_bytes());
        put32(&mut edited.bytes, p + 8, length(data.len())?);
        put32(&mut edited.bytes, p + 12, rva);
        put32(&mut edited.bytes, p + 16, raw_size);
        put32(&mut edited.bytes, p + 20, if raw_size > 0 { raw_offset } else { 0 });
        put32(&mut edited.bytes, p + 36, characteristics);
        put16(&mut edited.bytes, nt + 6, count);
        edited.bytes[raw_offset as usize..raw_offset as usize + data.len()].copy_from_slice(data);
        edited.rebuild_sizes()?;
        edited.validate()?;
        self.bytes = edited.bytes;
        Ok(sections.len())
    }

    /// 保存前重新计算 PE 校验和；修改内容后原有数字签名不会再有效。
    pub fn write(&self, path: impl AsRef<Path>) -> io::Result<()> {
        self.validate()?;
        let (_, o, _) = self.layout()?;
        let mut bytes = self.bytes.clone();
        put32(&mut bytes, o + 64, 0);
        let mut sum = 0u64;
        for pair in bytes.chunks(2) {
            sum += pair[0] as u64 + ((pair.get(1).copied().unwrap_or(0) as u64) << 8);
            sum = (sum & 0xffff) + (sum >> 16);
        }
        sum = (sum & 0xffff) + (sum >> 16);
        let checksum = (sum as u32).checked_add(length(bytes.len())?).ok_or_else(|| invalid("校验和溢出"))?;
        put32(&mut bytes, o + 64, checksum);
        std::fs::write(path, bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn readonly_data_excludes_loader_writes() {
        let mut image = Pe::new(std::env::current_exe().unwrap()).unwrap();
        let base = image.header().unwrap().image_base;
        let text = image.sections().unwrap().into_iter().find(|s| s.name() == ".text").unwrap();
        let rva = text.virtual_address;
        let reloc = image.directory(5).unwrap().unwrap();
        let iat = image.directory(12).unwrap().unwrap();
        // 构造一个 DIR64 重定位和一个 IAT 槽，验证跨界读取也不能折叠。
        put32(&mut image.bytes, reloc, rva + 0x100);
        put32(&mut image.bytes, reloc + 4, 12);
        let block = text.raw_offset as usize + 0x100;
        put32(&mut image.bytes, block, rva);
        put32(&mut image.bytes, block + 4, 12);
        put16(&mut image.bytes, block + 8, 0xa010);
        put16(&mut image.bytes, block + 10, 0);
        put32(&mut image.bytes, iat, rva + 0x20);
        put32(&mut image.bytes, iat + 4, 8);
        for (offset, size, known) in [(0, 4, true), (15, 2, false), (23, 2, false), (24, 8, true), (31, 2, false), (39, 1, false), (40, 4, true)] {
            assert_eq!(image.readonly_data_at_va(base + rva as u64 + offset, size).unwrap().is_some(), known);
        }
    }
}
