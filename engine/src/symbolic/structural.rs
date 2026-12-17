//! Rc 只决定共享关系。用作内存地址时，分配位置不同、结构相同的表达式必须命中同一个键。
use super::Expr;
use std::{collections::{HashMap, HashSet}, hash::{DefaultHasher, Hash, Hasher}, ptr};

impl Expr {
    fn leaf(&self) -> bool {
        matches!(self, Self::Const { .. } | Self::Input(_) | Self::FlagInput(_))
    }

    // 节点自身的信息与有序子节点分开计算。不能把 Rc 地址或遍历编号写入结构哈希。
    fn hash_fields(&self, h: &mut impl Hasher) {
        std::mem::discriminant(self).hash(h);
        match self {
            Self::Const { value, size } => (value, size).hash(h),
            Self::Input(v) | Self::FlagInput(v) => v.hash(h),
            Self::Memory { space, size, .. } => (space, size).hash(h),
            Self::Op { opcode, size, args } => (opcode, size, args.len()).hash(h),
            Self::Extract { offset, size, .. } => (offset, size).hash(h),
            Self::Concat { .. } | Self::Ite { .. } => {}
        }
    }
}

impl Hash for Expr {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // 常量地址和 RSP_init + 常量等浅层键直接写入，无需分配工作表。
        self.hash_fields(state);
        let mut shallow = true;
        self.children(|child| shallow &= child.leaf());
        if shallow {
            self.children(|child| child.hash_fields(state));
            return;
        }

        // 显式后序遍历，单次调用中每个共享节点只求一次摘要。父节点仍按操作数顺序引用摘要。
        let mut hashes = HashMap::new();
        let mut stack = vec![(self, false)];
        while let Some((node, visited)) = stack.pop() {
            let key = ptr::from_ref(node);
            if hashes.contains_key(&key) { continue; }
            if !visited && !node.leaf() {
                stack.push((node, true));
                node.children(|child| stack.push((child, false)));
                continue;
            }
            let mut h = DefaultHasher::new();
            node.hash_fields(&mut h);
            node.children(|child| h.write_u64(hashes[&ptr::from_ref(child)]));
            hashes.insert(key, h.finish());
        }
        state.write_u64(hashes[&ptr::from_ref(self)]);
    }
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        use Expr::*;
        // 热路径中两个栈地址通常只差一个常量。叶节点比较无需分配遍历栈。
        if ptr::eq(self, other) { return true; }
        if let (Op { opcode: x, size: s, args: u }, Op { opcode: y, size: t, args: v }) = (self, other) {
            if x != y || s != t || u.len() != v.len() { return false; }
            if u.iter().all(|v| v.leaf()) { return u == v; }
        }
        // 只跳过已经比较过的节点对，不能仅按一侧指针去重，也不能用哈希相等代替结构相等。
        let mut seen = HashSet::new();
        let mut stack = Vec::new();
        let (mut a, mut b) = (self, other);
        loop {
            if !ptr::eq(a, b) {
                match (a, b) {
                    (Const { value: x, size: s }, Const { value: y, size: t }) if x == y && s == t => {}
                    (Input(x), Input(y)) | (FlagInput(x), FlagInput(y)) if x == y => {}
                    (Memory { space: x, size: s, address: u }, Memory { space: y, size: t, address: v }) if x == y && s == t => {
                        stack.push((u.as_ref(), v.as_ref()));
                    }
                    (Extract { offset: x, size: s, value: u }, Extract { offset: y, size: t, value: v }) if x == y && s == t => {
                        stack.push((u.as_ref(), v.as_ref()));
                    }
                    (Op { opcode: x, size: s, args: u }, Op { opcode: y, size: t, args: v }) if x == y && s == t && u.len() == v.len() => {
                        if seen.insert((ptr::from_ref(a), ptr::from_ref(b))) {
                            stack.extend(u.iter().zip(v).map(|(l,r)| (l.as_ref(),r.as_ref())));
                        }
                    }
                    (Concat { high: h, low: l }, Concat { high: x, low: y }) => {
                        if seen.insert((ptr::from_ref(a), ptr::from_ref(b))) {
                            stack.extend([(h.as_ref(),x.as_ref()), (l.as_ref(),y.as_ref())]);
                        }
                    }
                    (Ite { condition: c, yes: y, no: n }, Ite { condition: d, yes: t, no: f }) => {
                        if seen.insert((ptr::from_ref(a), ptr::from_ref(b))) {
                            stack.extend([(c.as_ref(),d.as_ref()), (y.as_ref(),t.as_ref()), (n.as_ref(),f.as_ref())]);
                        }
                    }
                    _ => return false,
                }
            }
            let Some(next) = stack.pop() else { return true };
            (a, b) = next;
        }
    }
}
