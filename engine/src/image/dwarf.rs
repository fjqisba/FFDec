//! 单个 DWARF32 v4 编译单元中的入口结构体。只解释已知 form；缺失类型时保留原偏移。
use super::*;

#[derive(Default)]
pub(crate) struct ObjectTypes {
    pub entry: String,
    pub arg: String,
    pub structure: String,
    pub members: BTreeMap<Vec<u64>, String>,
}

fn take(b: &mut &[u8], n: usize) -> Option<u64> {
    let v = field(b, 0, n as u64).ok()?;
    *b = &b[n..];
    Some(v)
}
fn leb(b: &mut &[u8]) -> Option<u64> {
    let mut v = 0;
    for i in (0..64).step_by(7) {
        let x = take(b, 1)?;
        if i == 63 && x > 1 {
            return None;
        }
        v |= (x & 127) << i;
        if x < 128 {
            return Some(v);
        }
    }
    None
}

fn name(data: &[u8], offset: u64) -> Option<&str> {
    let value = data.get(offset as usize..)?;
    std::str::from_utf8(&value[..value.iter().position(|x| *x == 0)?]).ok()
}

impl ElfImage {
    pub(crate) fn object_types(&self) -> Option<ObjectTypes> {
        let b = &self.bytes;
        let off = field(b, 40, 8).ok()?;
        let stride = field(b, 58, 2).ok()?;
        let count = field(b, 60, 2).ok()?;
        let sections = range(b, off, stride * count).ok()?;
        if stride < 64 {
            return None;
        }
        let section = |s: &[u8]| range(b, field(s, 24, 8).ok()?, field(s, 32, 8).ok()?).ok();
        let names = section(sections.chunks_exact(stride as usize).nth(field(b, 62, 2).ok()? as usize)?)?;
        let data = |label: &str| {
            section(sections.chunks_exact(stride as usize).find(|s| field(s, 0, 4).ok().and_then(|i| name(names, i)) == Some(label))?)
        };
        let info = data(".debug_info")?;
        let strings = data(".debug_str")?;
        let mut abbrev = data(".debug_abbrev")?;
        let mut rest = info;
        if take(&mut rest, 4)? != rest.len() as u64 || take(&mut rest, 2)? != 4 || take(&mut rest, 4)? != 0 || take(&mut rest, 1)? != 8 {
            return None;
        }
        let mut forms = BTreeMap::new();
        loop {
            let code = leb(&mut abbrev)?;
            if code == 0 {
                break;
            }
            let tag = leb(&mut abbrev)?;
            let children = take(&mut abbrev, 1)? != 0;
            let mut attrs = vec![];
            loop {
                let pair = (leb(&mut abbrev)?, leb(&mut abbrev)?);
                if pair == (0, 0) {
                    break;
                }
                attrs.push(pair)
            }
            forms.insert(code, (tag, children, attrs));
        }
        let mut stack = vec![];
        let mut types = BTreeMap::new();
        let mut fields = BTreeMap::<u64, Vec<_>>::new();
        let mut entry = None;
        let mut arg = None;
        while !rest.is_empty() {
            let id = (info.len() - rest.len()) as u64;
            let code = leb(&mut rest)?;
            if code == 0 {
                stack.pop()?;
                continue;
            }
            let (tag, kids, attrs) = forms.get(&code)?;
            let mut values = BTreeMap::new();
            for &(key, form) in attrs {
                let width = match form {
                    1 | 7 => 8,
                    5 => 2,
                    6 | 14 | 19 => 4,
                    11 | 12 => 1,
                    25 => 0,
                    _ => return None,
                };
                values.insert(key, take(&mut rest, width)?);
            }
            let label = values.get(&3).and_then(|i| name(strings, *i)).unwrap_or_default();
            let ty = values.get(&0x49).copied().unwrap_or(0);
            match *tag {
                0x2e if values.get(&0x11) == Some(&0) => entry = Some((id, label)),
                5 if arg.is_none() && entry.is_some_and(|(p, _)| stack.last() == Some(&p)) => arg = Some((label, ty)),
                0xd => fields.entry(*stack.last()?).or_default().push((*values.get(&0x38)?, label, ty)),
                _ => {
                    types.insert(id, (*tag, label, ty));
                }
            }
            if *kids {
                stack.push(id);
            }
        }
        let (arg, ptr) = arg?;
        let &(0xf, _, root) = types.get(&ptr)? else { return None };
        let mut out = ObjectTypes { entry: entry?.1.into(), arg: arg.into(), structure: types.get(&root)?.1.into(), ..Default::default() };
        for &(d, field, ty) in fields.get(&root)? {
            out.members.insert(vec![d], field.into());
            if let Some(&(0xf, _, child)) = types.get(&ty)
                && let Some(inner) = fields.get(&child)
            {
                for &(d2, member, _) in inner {
                    out.members.insert(vec![d, d2], format!("{field}->{member}"));
                }
            }
        }
        Some(out)
    }
}
