//! MIR 的位向量不借用宿主有符号溢出或移位语义。
use crate::pcode::Result;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Bits(u32),
    State,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BitConst {
    pub width: u32,
    pub words: Vec<u64>,
}

impl BitConst {
    pub fn zero(width: u32) -> Self {
        assert!(width > 0);
        Self { width, words: vec![0; (width as usize).div_ceil(64)] }
    }
    pub fn new(width: u32, value: u128) -> Self {
        let mut v = Self::zero(width);
        v.words[0] = value as u64;
        if v.words.len() > 1 {
            v.words[1] = (value >> 64) as u64;
        }
        v.normalize();
        v
    }
    fn normalize(&mut self) {
        if self.width % 64 != 0 {
            *self.words.last_mut().unwrap() &= (1u64 << (self.width % 64)) - 1;
        }
    }
    pub fn bit(&self, n: u32) -> bool {
        n < self.width && self.words[n as usize / 64] & (1u64 << (n % 64)) != 0
    }
    pub fn set(&mut self, n: u32, value: bool) {
        assert!(n < self.width);
        let mask = 1u64 << (n % 64);
        if value {
            self.words[n as usize / 64] |= mask;
        } else {
            self.words[n as usize / 64] &= !mask;
        }
    }
    pub fn as_u128(&self) -> Option<u128> {
        if self.words.iter().skip(2).any(|v| *v != 0) {
            return None;
        }
        Some(self.words[0] as u128 | ((self.words.get(1).copied().unwrap_or(0) as u128) << 64))
    }
    pub fn is_zero(&self) -> bool {
        self.words.iter().all(|v| *v == 0)
    }
    pub fn extract(&self, offset: u32, width: u32) -> Self {
        assert!(width > 0 && offset <= self.width && width <= self.width - offset);
        let mut out = Self::zero(width);
        for i in 0..width {
            out.set(i, self.bit(offset + i));
        }
        out
    }
    pub fn extend(&self, width: u32, signed: bool) -> Self {
        assert!(width >= self.width);
        let mut out = Self::zero(width);
        for i in 0..width {
            out.set(i, if i < self.width { self.bit(i) } else { signed && self.bit(self.width - 1) });
        }
        out
    }
    pub fn not(&self) -> Self {
        let mut out = self.clone();
        for v in &mut out.words {
            *v = !*v;
        }
        out.normalize();
        out
    }
    pub fn add(&self, rhs: &Self) -> Self {
        assert_eq!(self.width, rhs.width);
        let mut out = Self::zero(self.width);
        let mut carry = false;
        for i in 0..out.words.len() {
            let (a, c1) = self.words[i].overflowing_add(rhs.words[i]);
            let (b, c2) = a.overflowing_add(u64::from(carry));
            out.words[i] = b;
            carry = c1 || c2;
        }
        out.normalize();
        out
    }
    pub fn neg(&self) -> Self {
        self.not().add(&Self::new(self.width, 1))
    }
    pub fn shl(&self, n: u32) -> Self {
        let mut out = Self::zero(self.width);
        if n < self.width {
            for i in n..self.width {
                out.set(i, self.bit(i - n));
            }
        }
        out
    }
    pub fn shr(&self, n: u32, signed: bool) -> Self {
        let mut out = Self::zero(self.width);
        for i in 0..self.width {
            out.set(i, if n < self.width - i { self.bit(i + n) } else { signed && self.bit(self.width - 1) });
        }
        out
    }
    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.width, rhs.width);
        let mut out = Self::zero(self.width);
        for i in 0..rhs.width {
            if rhs.bit(i) {
                out = out.add(&self.shl(i));
            }
        }
        out
    }
    pub fn unsigned_cmp(&self, rhs: &Self) -> std::cmp::Ordering {
        assert_eq!(self.width, rhs.width);
        self.words.iter().rev().cmp(rhs.words.iter().rev())
    }
    pub fn hex(&self) -> String {
        let mut text = String::new();
        for word in self.words.iter().rev() {
            text += &format!("{word:016x}");
        }
        format!("0x{}", if self.is_zero() { "0" } else { text.trim_start_matches('0') })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Predicate {
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PureOp {
    Copy,
    Add,
    Sub,
    Mul,
    Neg,
    And,
    Or,
    Xor,
    Not,
    ICmp(Predicate),
    Select,
    ZExt(u32),
    SExt(u32),
    Extract { offset: u32, bits: u32 },
    Concat,
    Shl,
    LShr,
    AShr,
    PopCount,
    Clz,
}

impl PureOp {
    pub fn result_type(&self, args: &[Type]) -> Result<Type> {
        use PureOp::*;
        let widths: Vec<_> = args.iter().map(|t| if let Type::Bits(n) = t { *n } else { 0 }).collect();
        if widths.contains(&0) {
            return Err("纯操作只能接受正位宽数据".into());
        }
        let w = |i| widths[i];
        let width = match self {
            Copy | Neg | Not | PopCount | Clz if widths.len() == 1 => w(0),
            Add | Sub | Mul | And | Or | Xor if widths.len() == 2 && w(0) == w(1) => w(0),
            ICmp(_) if widths.len() == 2 && w(0) == w(1) => 1,
            Select if widths.len() == 3 && w(0) == 1 && w(1) == w(2) => w(1),
            ZExt(n) | SExt(n) if widths.len() == 1 && *n >= w(0) => *n,
            Extract { offset, bits } if widths.len() == 1 && *bits > 0 && *offset <= w(0) && *bits <= w(0) - offset => *bits,
            Concat if widths.len() == 2 => w(0).checked_add(w(1)).ok_or("位宽溢出")?,
            Shl | LShr | AShr if widths.len() == 2 => w(0),
            _ => return Err(format!("非法操作 {self:?} {args:?}").into()),
        };
        Ok(Type::Bits(width))
    }
    pub fn evaluate(&self, a: &[BitConst]) -> Result<BitConst> {
        use PureOp::*;
        self.result_type(&a.iter().map(|a| Type::Bits(a.width)).collect::<Vec<_>>())?;
        let x = &a[0];
        Ok(match self {
            Copy => x.clone(),
            Neg => x.neg(),
            Not => x.not(),
            Add => x.add(&a[1]),
            Sub => x.add(&a[1].neg()),
            Mul => x.mul(&a[1]),
            And | Or | Xor => {
                let mut r = x.clone();
                for (v, b) in r.words.iter_mut().zip(&a[1].words) {
                    *v = match self {
                        And => *v & b,
                        Or => *v | b,
                        _ => *v ^ b,
                    };
                }
                r
            }
            ZExt(n) => x.extend(*n, false),
            SExt(n) => x.extend(*n, true),
            Extract { offset, bits } => x.extract(*offset, *bits),
            Concat => {
                let mut r = a[1].extend(x.width + a[1].width, false);
                for i in 0..x.width {
                    r.set(i + a[1].width, x.bit(i));
                }
                r
            }
            Select => a[if x.is_zero() { 2 } else { 1 }].clone(),
            Shl | LShr | AShr => {
                let n = a[1].as_u128().unwrap_or(u128::MAX).min(x.width as u128) as u32;
                if *self == Shl { x.shl(n) } else { x.shr(n, *self == AShr) }
            }
            PopCount => BitConst::new(x.width, x.words.iter().map(|v| v.count_ones() as u128).sum()),
            Clz => BitConst::new(x.width, (0..x.width).rev().take_while(|i| !x.bit(*i)).count() as u128),
            ICmp(p) => {
                let y = &a[1];
                let mut ord = x.unsigned_cmp(y);
                if matches!(p, Predicate::Slt | Predicate::Sle) && x.bit(x.width - 1) != y.bit(y.width - 1) {
                    ord = if x.bit(x.width - 1) { std::cmp::Ordering::Less } else { std::cmp::Ordering::Greater };
                }
                let yes = match p {
                    Predicate::Eq => ord.is_eq(),
                    Predicate::Ne => !ord.is_eq(),
                    Predicate::Ult | Predicate::Slt => ord.is_lt(),
                    _ => !ord.is_gt(),
                };
                BitConst::new(1, u128::from(yes))
            }
        })
    }
}
