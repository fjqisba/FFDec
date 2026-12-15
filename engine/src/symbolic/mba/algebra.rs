//! 稀疏多项式与逐位系数重建。所有系数按原位宽回绕。
use super::*;
use std::collections::BTreeMap;

type Poly = BTreeMap<Vec<usize>, u64>;

fn charge(work: &mut usize, n: usize) -> Option<()> {
    if *work < n {
        *work = 0;
        return None;
    }
    *work -= n;
    Some(())
}

fn atom(atoms: &mut Vec<E>, x: &E) -> usize {
    atoms.iter().position(|a| a == x).unwrap_or_else(|| {
        atoms.push(x.clone());
        atoms.len() - 1
    })
}

fn accumulate(p: &mut Poly, key: Vec<usize>, v: u64, m: u64) {
    let sum = p.get(&key).copied().unwrap_or(0).wrapping_add(v) & m;
    if sum == 0 {
        p.remove(&key);
    } else {
        p.insert(key, sum);
    }
}

// 不支持的子项按独立原子处理。相同多项式是充分条件，不同多项式不意味着一定不等价。
fn poly(e: &E, atoms: &mut Vec<E>, work: &mut usize) -> Option<Poly> {
    charge(work, 1)?;
    let m = mask(e.size());
    if let Some(c) = e.as_const() {
        return Some(if c == 0 { Poly::new() } else { Poly::from([(vec![], c as u64)]) });
    }
    if let Expr::Op { opcode, args, .. } = e.as_ref() {
        match opcode {
            IntAdd | IntSub => {
                let mut p = poly(&args[0], atoms, work)?;
                for (k, v) in poly(&args[1], atoms, work)? {
                    accumulate(&mut p, k, if *opcode == IntSub { v.wrapping_neg() } else { v }, m);
                }
                return Some(p);
            }
            Int2Comp | IntNegate => {
                let mut p = poly(&args[0], atoms, work)?;
                for v in p.values_mut() {
                    *v = v.wrapping_neg() & m;
                }
                if *opcode == IntNegate {
                    accumulate(&mut p, vec![], m, m);
                }
                return Some(p);
            }
            IntMult => {
                let a = poly(&args[0], atoms, work)?;
                let b = poly(&args[1], atoms, work)?;
                let mut p = Poly::new();
                for (i, x) in &a {
                    for (j, y) in &b {
                        charge(work, i.len() + j.len() + 1)?;
                        let mut key = i.clone();
                        key.extend(j);
                        key.sort_unstable();
                        accumulate(&mut p, key, x.wrapping_mul(*y), m);
                    }
                }
                return Some(p);
            }
            _ => {}
        }
    }
    Some(Poly::from([(vec![atom(atoms, e)], 1)]))
}

// 先展开算术外壳。按位子式里的加法、乘法、切片等整体作为一个原子，不假设无进位。
fn terms(e: &E, weight: u64, out: &mut Vec<(u64, E)>, work: &mut usize) -> Option<()> {
    charge(work, 1)?;
    if let Expr::Op { opcode, args, .. } = e.as_ref() {
        let neg = weight.wrapping_neg();
        match opcode {
            IntAdd | IntSub => {
                terms(&args[0], weight, out, work)?;
                return terms(&args[1], if *opcode == IntSub { neg } else { weight }, out, work);
            }
            Int2Comp => return terms(&args[0], neg, out, work),
            IntMult if let Some(k) = args[1].as_const() => return terms(&args[0], weight.wrapping_mul(k as u64), out, work),
            IntLeft if let Some(k) = args[1].as_const() => {
                if k < 64 {
                    terms(&args[0], weight << (k as u32), out, work)?;
                }
                return Some(());
            }
            _ => {}
        }
    }
    out.push((weight, e.clone()));
    Some(())
}

fn boolean(e: &E, atoms: &mut Vec<E>, assignment: usize, work: &mut usize) -> Option<u64> {
    charge(work, 1)?;
    if let Some(c) = e.as_const() {
        return Some(c as u64);
    }
    if let Expr::Op { opcode, args, .. } = e.as_ref() {
        match opcode {
            IntNegate => return Some(!boolean(&args[0], atoms, assignment, work)? & mask(e.size())),
            IntAnd | IntOr | IntXor => {
                let a = boolean(&args[0], atoms, assignment, work)?;
                let b = boolean(&args[1], atoms, assignment, work)?;
                return Some(match opcode {
                    IntAnd => a & b,
                    IntOr => a | b,
                    _ => a ^ b,
                });
            }
            _ => {}
        }
    }
    let id = atom(atoms, e);
    Some(if assignment & 1usize.checked_shl(id as u32)? == 0 { 0 } else { mask(e.size()) })
}

// 对每一位独立进行子集 Möbius 变换，得到各 AND 项在该位的贡献。
// 签名包含零输入偏置，非均匀常量掩码不会退化为只检查 0 和 1 的错误判等。
fn signature(terms: &[(u64, E)], atoms: &mut Vec<E>, size: usize, work: &mut usize) -> Option<Vec<u64>> {
    let width = size * 8;
    let m = mask(size);
    let count = 1usize.checked_shl(atoms.len() as u32)?;
    let cells = count.checked_mul(width)?;
    charge(work, cells.checked_mul(terms.len() + atoms.len() + 1)?)?;
    let mut sig = Vec::<u64>::new();
    sig.try_reserve_exact(cells).ok()?;
    sig.resize(cells, 0);
    for s in 0..count {
        for (weight, t) in terms {
            let mut v = boolean(t, atoms, s, work)?;
            while v != 0 {
                let bit = v.trailing_zeros() as usize;
                let slot = &mut sig[s * width + bit];
                *slot = slot.wrapping_add(weight << bit) & m;
                v &= v - 1;
            }
        }
    }
    for i in 0..atoms.len() {
        for s in 0..count {
            if s & (1 << i) == 0 {
                continue;
            }
            for bit in 0..width {
                let at = s * width + bit;
                sig[at] = sig[at].wrapping_sub(sig[(s ^ (1 << i)) * width + bit]) & m;
            }
        }
    }
    let bias = sig[..width].iter().fold(0u64, |a, b| a.wrapping_add(*b)) & m;
    sig[..width].fill(0);
    sig[0] = bias;
    Some(sig)
}

pub(super) fn prove(a: &E, b: &E, work: &mut usize) -> Option<Proof> {
    let mut vars = Vec::new();
    if poly(a, &mut vars, work)? == poly(b, &mut vars, work)? {
        return Some(Proof::Polynomial);
    }
    let (mut lhs, mut rhs, mut atoms) = (Vec::new(), Vec::new(), Vec::new());
    terms(a, 1, &mut lhs, work)?;
    terms(b, 1, &mut rhs, work)?;
    for (_, t) in lhs.iter().chain(&rhs) {
        boolean(t, &mut atoms, 0, work)?;
    }
    let l = signature(&lhs, &mut atoms, a.size(), work)?;
    let r = signature(&rhs, &mut atoms, b.size(), work)?;
    (l == r).then_some(Proof::BitSignature)
}
fn sum(xs: Vec<E>, size: usize) -> E {
    xs.into_iter().reduce(|x, y| op(IntAdd, x, y)).unwrap_or_else(|| constant(0, size))
}

fn weighted(items: Vec<(E, u64)>, bias: u64, size: usize) -> E {
    let mut groups: BTreeMap<u64, Vec<E>> = BTreeMap::new();
    for (item, k) in items {
        groups.entry(k).or_default().push(item);
    }
    let mut result = Vec::new();
    for (k, items) in groups {
        let x = sum(items, size);
        result.push(if k == 1 {
            x
        } else if k == mask(size) {
            Expr::op(Int2Comp, vec![x], size).unwrap()
        } else {
            op(IntMult, x, constant(k, size))
        });
    }
    sum(result, size).add_offset(bias as u128)
}

pub(super) fn synthesize(e: &E, work: &mut usize) -> Option<Vec<E>> {
    let size = e.size();
    let (width, m) = (size * 8, mask(size));
    let mut candidates = Vec::new();
    let mut vars = Vec::new();
    let mut p = poly(e, &mut vars, work)?;
    let bias = p.remove(&vec![]).unwrap_or(0);
    let mut items = Vec::new();
    for (k, v) in &p {
        let product = k.iter().map(|&i| vars[i].clone()).reduce(|a, b| op(IntMult, a, b)).unwrap();
        items.push((product, *v));
    }
    candidates.push(weighted(items, bias, size));
    // 二次式的因式候选：从平方项推断参与变量。是否成立仍由完整多项式比较决定。
    if p.keys().any(|k| k.len() == 2 && k[0] == k[1]) {
        let roots = p.keys().filter(|k| k.len() == 2 && k[0] == k[1]).map(|k| vars[k[0]].clone()).collect::<Vec<_>>();
        let x = sum(roots, size);
        candidates.push(op(IntMult, x.clone(), x));
    }

    let (mut pieces, mut atoms) = (Vec::new(), Vec::new());
    terms(e, 1, &mut pieces, work)?;
    for (_, t) in &pieces {
        boolean(t, &mut atoms, 0, work)?;
    }
    let Some(sig) = signature(&pieces, &mut atoms, size, work) else { return Some(candidates) };
    let mut items = Vec::new();
    let mut used = Vec::new();
    for (s, row) in sig.chunks_exact(width).enumerate().skip(1) {
        if row.iter().all(|&x| x == 0) {
            continue;
        }
        let mut factors = Vec::new();
        for (i, v) in atoms.iter().enumerate() {
            if s & (1 << i) != 0 {
                if !used.contains(&i) {
                    used.push(i);
                }
                factors.push(v.clone());
            }
        }
        let x = factors.into_iter().reduce(|a, b| op(IntAnd, a, b)).unwrap();
        // 第 j 位只能确定系数 mod 2^(w-j)，先从低位确定代表元，再合并相容的高位。
        let mut masks: Vec<(u64, u64)> = Vec::new();
        for (j, &contribution) in row.iter().enumerate() {
            if contribution == 0 {
                continue;
            }
            if let Some((_, bits)) = masks.iter_mut().find(|(k, _)| (*k << j) & m == contribution) {
                *bits |= 1 << j;
            } else {
                let k = contribution >> j;
                let signed = if k == (m >> j) { m } else { k };
                masks.push((signed, 1 << j));
            }
        }
        for (k, bits) in masks {
            // 乘偶数时高位移出原位宽，不需要为这些位置额外保留掩码。
            let live = m >> k.trailing_zeros();
            let arg = if bits & live == live { x.clone() } else { op(IntAnd, x.clone(), constant(bits, size)) };
            items.push((arg, k));
        }
    }
    candidates.push(weighted(items, sig[0], size));
    // 用参与的原子及常量偏置重新合成紧凑的布尔形式。
    if used.len() == 1 {
        let x = atoms[used[0]].clone();
        candidates.push(op(IntXor, x.clone(), constant(sig[0], size)));
        candidates.push(op(IntOr, x, constant(sig[0], size)));
    }
    if used.len() >= 2 {
        // 单变量列的最低位贡献给出全字布尔组合的候选公因子。
        let scale = sig[(1 << used[0]) * width];
        for code in [IntXor, IntOr, IntAnd] {
            let merged = used.iter().map(|&i| atoms[i].clone()).reduce(|a, b| op(code, a, b)).unwrap();
            if scale != 0 && scale != 1 {
                candidates.push(weighted(vec![(merged.clone(), scale)], sig[0], size));
            }
            candidates.push(merged.add_offset(sig[0] as u128));
        }
    }
    Some(candidates)
}
