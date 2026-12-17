//! Handler → 定宽表达式和基本块。Memory 表示块入口的值，出口绑定同时生效。
//! ram 用相对原 RSP 的有符号偏移，unique 用工作槽偏移；两者均以字节为单位。
use super::{HandlerSemantic, PcodeFunction};
use crate::{Expr, PcodeSymbolicExecutor, StateKey, VM_CONTEXT, pcode::{Opcode::*, Result, Varnode}, symbolic::distance};
use sleigh::{CompiledSpec, SpaceId};
use std::{collections::{BTreeMap, HashMap, HashSet, VecDeque}, rc::Rc};

mod jcc;
mod switch;

type Key = (u64, u64);
type Value = Rc<Expr>;

pub struct HandlerIr<'a> {
    pub entry: Key,
    pub inputs: Vec<(Varnode, Value)>,
    pub blocks: BTreeMap<Key, LiftedBlock>,
    spec: &'a CompiledSpec,
}

pub struct LiftedBlock {
    pub handlers: Vec<Key>,
    pub writes: Vec<(Varnode, Value)>,
    /// 按执行顺序检查除法定义域和只读表范围，失败时不能继续使用结果。
    pub guards: Vec<Value>,
    pub terminator: Terminator,
}

pub enum Terminator {
    Return(Value),
    Jump(Key),
    Branch { condition: Value, yes: Key, no: Key },
    Switch { vip: Value, targets: Vec<Key> },
    /// cases 的下标就是原始整数 case 值，允许多个下标指向相同的 (VIP, RIP)。
    IndexedSwitch { index: Value, cases: Vec<Key>, default: Key },
}

struct Lifter<'a> {
    function: &'a PcodeFunction,
    executor: PcodeSymbolicExecutor,
    state: HashMap<StateKey, Value>,
    rsp: Value,
    top: i64,
    ram: SpaceId,
    frame: SpaceId,
    guards: Vec<Value>,
}

impl PcodeFunction {
    /// 只恢复指定宽度的整数返回值。未知 Handler、未知内存和不完整的图均显式报错。
    pub fn lift_handlers(&self, return_bits: usize) -> Result<HandlerIr<'_>> {
        if !matches!(return_bits, 8 | 16 | 32 | 64) { return Err("返回位宽必须为 8/16/32/64".into()); }
        let spec = self.lifter.specification();
        let (rsp, _, result) = self.lifter.vm_registers();
        if return_bits > result.size * 8 { return Err("返回宽度超过单寄存器契约".into()); }
        let ram = spec.default_space();
        let frame = spec.space("unique").unwrap().id;
        let mut entries = self.handler_cfg.iter().filter(|(_, h)| h.is_entry);
        let (&entry, first) = entries.next().ok_or("没有 Handler 入口")?;
        if entries.next().is_some() || first.entry_stack.len() != VM_CONTEXT::saved_slots(spec) {
            return Err("需要唯一且保存区完整的 Handler 入口".into());
        }
        let top = -((first.entry_stack.len() * rsp.size) as i64);
        let inputs = first.entry_stack.iter().enumerate().map(|(i, value)| {
            (Varnode::new(ram, (top + (i * rsp.size) as i64) as u64, rsp.size), value.clone())
        }).collect();
        let mut ir = HandlerIr { entry, inputs, blocks: BTreeMap::new(), spec };
        let mut pending: HashMap<_, _> = self.handler_blocks().into_iter().map(|b| (b[0], b)).collect();
        let mut parents = HashMap::new();
        for (&start, block) in &pending {
            for &next in &self.handler_cfg[block.last().unwrap()].successors {
                parents.entry(next).and_modify(|p| *p = None).or_insert(Some(start));
            }
        }
        let mut tops = HashMap::from([(entry, top)]);
        let mut queue = VecDeque::from([entry]);
        while let Some(key) = queue.pop_front() {
            let handlers = pending.remove(&key).ok_or_else(|| format!("缺失块 {key:#x?}"))?;
            let mut lift = Lifter {
                function: self, executor: PcodeSymbolicExecutor { image: self.image.clone() },
                state: HashMap::new(), rsp: Rc::new(Expr::Input(rsp)), top: tops[&key], ram, frame, guards: Vec::new(),
            };
            // 无回边的入口直接绑定寄存器；唯一前驱处传播已知常量（例如映像重定位差值）。
            // 合流和循环的值来自块入口内存，不能拿首次探索的路径值替代。
            let known = if key == entry && !parents.contains_key(&entry) {
                &ir.inputs[..]
            } else if key != entry && let Some(Some(parent)) = parents.get(&key) {
                &ir.blocks[parent].writes[..]
            } else { &[] };
            for (slot, v) in known {
                if key == entry || v.as_const().is_some() { lift.write(slot.space, slot.offset, v.clone()); }
            }
            let last = *handlers.last().unwrap();
            let tail = &self.handler_cfg[&last];
            let mut target = None;
            for &at in &handlers {
                let h = &self.handler_cfg[&at];
                if h.is_exit != (h.semantic == HandlerSemantic::Exit) || h.is_exit && at != last {
                    return Err(format!("EXIT 标记异常 {at:#x?}").into());
                }
                let result = lift.step(h.semantic, &tail.successors)
                    .map_err(|e| format!("Lift {:#x}:{:#x} {}: {e}", at.0, at.1, h.semantic))?;
                if at == last { target = result; }
            }
            for &next in &tail.successors {
                if let Some(old) = tops.insert(next, lift.top) {
                    if old != lift.top { return Err(format!("块 {next:#x?} 合流 VSP 不一致：{old} / {}", lift.top).into()); }
                } else {
                    queue.push_back(next);
                }
            }
            let terminator = match tail.successors.as_slice() {
                [] if tail.is_exit => {
                    let value = lift.exit(tail.exit_rax.as_deref().ok_or("缺少 EXIT RAX")?, &mut HashMap::new())?;
                    Terminator::Return(Expr::extract(&value, 0, return_bits / 8))
                }
                [] => return Err(format!("块 {key:#x?} 没有出口").into()),
                _ if tail.is_exit => return Err("EXIT 存在后继".into()),
                [a, b] if let Some((slot, zero)) = tail.countdown => {
                    // countdown_exit 已证明计数槽未被覆盖，本轮 n-1 == 0 等价于 n == 1。
                    let (yes, no) = match (a.0 == zero, b.0 == zero) {
                        (true, false) => (*a, *b),
                        (false, true) => (*b, *a),
                        _ => return Err("无法唯一确定倒计数归零目标".into()),
                    };
                    let count = lift.read(frame, slot, 8);
                    let condition = Expr::op(IntEqual, vec![count, Expr::constant(1, 8)], 1)?;
                    Terminator::Branch { condition, yes, no }
                }
                [next] => Terminator::Jump(*next),
                targets => {
                    let vip = target.ok_or("多后继块没有 POP_VIP")?;
                    let mut seen = HashSet::new();
                    if !targets.iter().all(|k| seen.insert(k.0)) { return Err("VIP 无法区分后继 RIP".into()); }
                    Terminator::Switch { vip, targets: targets.to_vec() }
                }
            };
            let mut writes = Vec::new();
            for (slot, value) in lift.state {
                let StateKey::Memory { space, address, size } = slot else { unreachable!() };
                writes.push((Varnode::new(space, address.as_const().unwrap() as u64, size), value));
            }
            writes.sort_by_key(|(v, _)| (v.space == frame, v.offset as i64));
            ir.blocks.insert(key, LiftedBlock { handlers, writes, guards: lift.guards, terminator });
        }
        if !pending.is_empty() { return Err("Handler CFG 存在不可达块".into()); }
        ir.recover_jcc();
        ir.slice(&parents)?;
        Ok(ir)
    }
}

impl Lifter<'_> {
    fn read(&self, space: SpaceId, offset: u64, size: usize) -> Value {
        self.executor.read_memory(&self.state, space, Expr::constant(offset as u128, 8), size)
    }

    fn write(&mut self, space: SpaceId, offset: u64, value: Value) {
        self.executor.write_memory(&mut self.state, space, Expr::constant(offset as u128, 8), value);
    }

    fn pop(&mut self, size: usize) -> Value {
        let v = self.read(self.ram, self.top as u64, size);
        self.top += size.max(2) as i64;
        v
    }

    fn push(&mut self, mut value: Value) {
        if value.size() == 1 { value = Expr::concat(Expr::constant(0, 1), value); }
        self.top -= value.size() as i64;
        self.write(self.ram, self.top as u64, value);
    }

    fn step(&mut self, op: HandlerSemantic, targets: &[Key]) -> Result<Option<Value>> {
        use HandlerSemantic::*;
        match op {
            Unknown => return Err("未知 Handler".into()),
            Dispatch | Exit => {}
            PushImm { value, size } => self.push(Expr::constant(value as u128, size)),
            PushSlot { offset, size } => self.push(self.read(self.frame, offset, size)),
            PopSlot { offset, size } => {
                let value = self.pop(size);
                self.write(self.frame, offset, value);
            }
            PushVsp => self.push(self.rsp.add_offset(self.top as u128)),
            PopVsp => {
                let offset = distance(&self.pop(self.rsp.size()), &self.rsp).ok_or("VSP 不再是固定栈偏移")?;
                self.top = if self.rsp.size() == 4 { offset as i32 as i64 } else { offset as i64 };
            }
            PopVip => return Ok(Some(self.pop(self.rsp.size()))),
            Load(n) => {
                let addr = self.pop(self.rsp.size());
                let value = self.access(addr, n, None, targets)?.unwrap();
                self.push(value);
            }
            Store(n) => {
                let addr = self.pop(self.rsp.size());
                let value = self.pop(n);
                self.access(addr, n, Some(value), targets)?;
            }
            Add(n) | Nor(n) | Nand(n) => {
                let opcode = match op { Add(_) => IntAdd, Nor(_) => IntOr, _ => IntAnd };
                let value = Expr::op(opcode, vec![self.pop(n), self.pop(n)], n)?;
                self.push(if opcode == IntAdd { value } else { Expr::op(IntNegate, vec![value], n)? });
            }
            Shl(n) | Shr(n) | Shld(n) | Shrd(n) => {
                let left = matches!(op, Shl(_) | Shld(_));
                let a = self.pop(n);
                let (input, offset) = match op {
                    Shld(_) => (Expr::concat(a, self.pop(n)), n),
                    Shrd(_) => (Expr::concat(self.pop(n), a), 0),
                    _ => (a, 0),
                };
                let count = Expr::op(IntAnd, vec![self.pop(1), Expr::constant(if n == 8 { 63 } else { 31 }, 1)], 1)?;
                let size = input.size();
                let shifted = Expr::op(if left { IntLeft } else { IntRight }, vec![input, count], size)?;
                self.push(Expr::extract(&shifted, offset, n));
            }
            Mul(n) | IMul(n) => {
                let ext = if op == Mul(n) { IntZext } else { IntSext };
                let x = Expr::op(ext, vec![self.pop(n)], n * 2)?;
                let y = Expr::op(ext, vec![self.pop(n)], n * 2)?;
                let product = Expr::op(IntMult, vec![x, y], n * 2)?;
                self.push(Expr::extract(&product, 0, n));
                self.push(Expr::extract(&product, n, n));
            }
            Div(n) | IDiv(n) => {
                // [高, 低, 除数] → [余数, 商]。宽除法前排除零和 MIN/-1，随后检查商能否放回 n 字节。
                let (ext, div, rem) = if op == Div(n) { (IntZext, IntDiv, IntRem) } else { (IntSext, IntSDiv, IntSRem) };
                let (hi, lo) = (self.pop(n), self.pop(n));
                // CDQ/CQO：~(lo >> (bits-1)) + 1 正好是符号填充。只在高半部匹配时收窄。
                let narrow = if op == IDiv(n) {
                    let sign = Expr::op(IntRight, vec![lo.clone(), Expr::constant((8*n-1) as u128, 1)], n)?;
                    hi == Expr::op(IntNegate, vec![sign], n)?.add_offset(1)
                } else { hi.as_const() == Some(0) };
                let num = if narrow { lo } else { Expr::concat(hi, lo) };
                let w = num.size();
                let d = Expr::op(ext, vec![self.pop(n)], w)?;
                self.guards.push(Expr::op(IntNotEqual, vec![d.clone(), Expr::constant(0, w)], 1)?);
                if op == IDiv(n) {
                    let a = Expr::op(IntNotEqual, vec![num.clone(), Expr::constant(1 << (8*w-1), w)], 1)?;
                    let b = Expr::op(IntNotEqual, vec![d.clone(), Expr::constant(u128::MAX, w)], 1)?;
                    self.guards.push(Expr::op(BoolOr, vec![a, b], 1)?);
                }
                let q = Expr::op(div, vec![num.clone(), d.clone()], w)?;
                let r = Expr::op(rem, vec![num, d], w)?;
                let low = Expr::extract(&q, 0, n);
                if !narrow {
                    let restored = Expr::op(ext, vec![low.clone()], w)?;
                    self.guards.push(Expr::op(IntEqual, vec![q, restored], 1)?);
                }
                self.push(low);
                self.push(Expr::extract(&r, 0, n));
            }
        }
        Ok(None)
    }

    // 将 EXIT 局部的 MEM_init 换成虚拟栈上最后写入的值。保留 POPCNT/BSR 等退出计算。
    fn exit(&self, e: &Expr, memo: &mut HashMap<*const Expr, Value>) -> Result<Value> {
        let id = std::ptr::from_ref(e);
        if let Some(v) = memo.get(&id) { return Ok(v.clone()); }
        let value = match e {
            Expr::Const { value, size } => Expr::constant(*value, *size),
            Expr::Memory { space, address, size } if *space == self.ram => {
                let offset = distance(address, &self.rsp).ok_or("EXIT 读取非栈地址")?;
                let offset = if self.rsp.size() == 4 { offset as i32 as u64 } else { offset as u64 };
                self.read(self.ram, offset, *size)
            }
            Expr::Extract { value, offset, size } => Expr::extract(&self.exit(value, memo)?, *offset, *size),
            Expr::Concat { high, low } => Expr::concat(self.exit(high, memo)?, self.exit(low, memo)?),
            Expr::Ite { condition, yes, no } => Expr::ite(self.exit(condition, memo)?, self.exit(yes, memo)?, self.exit(no, memo)?),
            Expr::Op { opcode, args, size } => {
                let args = args.iter().map(|a| self.exit(a, memo)).collect::<Result<_>>()?;
                Expr::op(*opcode, args, *size)?
            }
            _ => return Err(format!("EXIT 来源未解析：{}", e.summary(self.function.lifter.specification())).into()),
        };
        memo.insert(id, value.clone());
        Ok(value)
    }

    fn access(&mut self, addr: Value, n: usize, store: Option<Value>, targets: &[Key]) -> Result<Option<Value>> {
        if let Some(offset) = distance(&addr, &self.rsp) {
            let offset = if self.rsp.size() == 4 { offset as i32 as u64 } else { offset as u64 };
            if let Some(v) = store {
                self.write(self.ram, offset, v);
                return Ok(None);
            }
            return Ok(Some(self.read(self.ram, offset, n)));
        }
        // 分离可交换的加数，不把未知指针当成栈地址。
        let mut terms = vec![&addr];
        let (mut offset, mut stack, mut index) = (0u64, false, None);
        while let Some(t) = terms.pop() {
            if let Expr::Op { opcode: IntAdd, args, .. } = t.as_ref() {
                terms.extend(args);
            } else if let Some(k) = t.as_const() {
                offset = offset.wrapping_add(k as u64);
            } else if *t == self.rsp && !stack {
                stack = true;
            } else if index.replace(t).is_some() {
                return Err(format!("间接地址含多个未知分量：{}", addr.format(self.function.lifter.specification())).into());
            }
        }
        if !stack {
            if store.is_some() { return Err("无法将外部写入投影为纯返回值".into()); }
            let image = &self.function.image;
            if index.is_none() {
                let data = image.readonly_data_at_va(offset, n)?.ok_or("非常量映像读取")?;
                let mut bytes = [0; 8];
                bytes[..n].copy_from_slice(data);
                return Ok(Some(Expr::constant(u64::from_le_bytes(bytes) as u128, n)));
            }
            // 只接受已验证指向本块后继的连续只读 RVA 表。用完整地址匹配，保留重复 case。
            if n != 4 || targets.len() < 2 { return Err("无法解析间接读表".into()); }
            let base = image.header()?.image_base;
            let mut valid = Expr::constant(0, 1);
            let mut result = Expr::constant(0, n);
            while let Some(bytes) = image.readonly_data_at_va(offset, n)? {
                let rva = u32::from_le_bytes(bytes.try_into()?) as u64;
                if !targets.iter().any(|t| base.checked_add(rva) == Some(t.0)) { break; }
                let cond = Expr::op(IntEqual, vec![addr.clone(), Expr::constant(offset as u128, addr.size())], 1)?;
                result = Expr::ite(cond.clone(), Expr::constant(rva as u128, n), result);
                valid = Expr::op(BoolOr, vec![valid, cond], 1)?;
                offset += n as u64;
            }
            if valid.as_const() == Some(0) { return Err("没有匹配后继的只读表项".into()); }
            self.guards.push(valid);
            return Ok(Some(result));
        }

        // 对齐有界栈索引：按实际别名条件合并读写，绝不凭一次路径的数组下标固定地址。
        let index = index.ok_or("未解析的栈偏移")?;
        let (raw, shift) = match index.as_ref() {
            Expr::Op { opcode: IntLeft, args, .. } => (&args[0], args[1].as_const().ok_or("非常量索引步长")?),
            _ => (index, 0),
        };
        let raw = match raw.as_ref() {
            Expr::Op { opcode: IntZext, args, .. } => &args[0],
            _ => raw,
        };
        let mask = match raw.as_ref() {
            Expr::Op { opcode: IntAnd, args, .. } => args[1].as_const(),
            // ~(x | k) 的可能置位只在 ~k 内。
            Expr::Op { opcode: IntNegate, args, size }
                if let Expr::Op { opcode: IntOr, args, .. } = args[0].as_ref() =>
                    args[1].as_const().map(|k| !k & (u128::MAX >> (128 - 8 * size))),
            _ => None,
        }.ok_or("未知栈索引范围")?;
        if addr.size() == 4 { offset = offset as i32 as u64; }
        let bits = addr.size() * 8;
        if shift >= bits as u128 || mask > (u128::MAX >> (128 - bits) >> shift) || (offset as i64 as i128) + ((mask << shift) as i128) + n as i128 > 0 {
            return Err("动态栈索引超出局部栈".into());
        }
        let mut result = None;
        let mut i = 0u128;
        loop {
            let delta = i << shift;
            let at = offset.wrapping_add(delta as u64);
            let old = self.read(self.ram, at, n);
            let cond = Expr::op(IntEqual, vec![index.clone(), Expr::constant(delta, index.size())], 1)?;
            if let Some(v) = &store {
                self.write(self.ram, at, Expr::ite(cond, v.clone(), old));
            } else {
                result = Some(match result { None => old, Some(prev) => Expr::ite(cond, old, prev) });
            }
            if i == mask { break; }
            i = i.wrapping_sub(mask) & mask;
        }
        Ok(result)
    }
}

type Bytes = HashSet<(SpaceId, u64)>;

fn bytes(v: Varnode) -> impl Iterator<Item = (SpaceId, u64)> {
    (0..v.size).map(move |i| (v.space, v.offset.wrapping_add(i as u64)))
}

fn reads(root: &Expr, live: &mut Bytes) {
    let mut stack = vec![root];
    let mut seen = HashSet::new();
    while let Some(e) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(e)) { continue; }
        if let Expr::Memory { space, address, size } = e {
            live.extend(bytes(Varnode::new(*space, address.as_const().unwrap() as u64, *size)));
        } else {
            e.children(|child| stack.push(child));
        }
    }
}

impl HandlerIr<'_> {
    // 从各出口、分派和检查反推所需字节。汇合取并集，回边反复传播直到不再新增。
    fn slice(&mut self, parents: &HashMap<Key, Option<Key>>) -> Result<()> {
        let mut live = HashMap::<Key, Bytes>::new();
        let outgoing = |b: &LiftedBlock, live: &HashMap<Key, Bytes>| {
            let mut out = Bytes::new();
            let mut take = |k| { if let Some(bytes) = live.get(k) { out.extend(bytes); } };
            match &b.terminator {
                Terminator::Return(_) => {}
                Terminator::Jump(k) => take(k),
                Terminator::Branch { yes, no, .. } => { take(yes); take(no); }
                Terminator::Switch { targets, .. } => targets.iter().for_each(take),
                Terminator::IndexedSwitch { cases, default, .. } => { take(default); cases.iter().for_each(take); }
            }
            out
        };
        loop {
            let mut changed = false;
            for (&key, b) in &self.blocks {
                let out = outgoing(b, &live);
                let mut needed = out.clone();
                for (v, _) in &b.writes {
                    for byte in bytes(*v) { needed.remove(&byte); }
                }
                for (v, e) in &b.writes {
                    if bytes(*v).any(|byte| out.contains(&byte)) { reads(e, &mut needed); }
                }
                for guard in &b.guards { reads(guard, &mut needed); }
                match &b.terminator {
                    Terminator::Return(v) | Terminator::Switch { vip: v, .. }
                    | Terminator::IndexedSwitch { index: v, .. }
                    | Terminator::Branch { condition: v, .. } => reads(v, &mut needed),
                    Terminator::Jump(_) => {}
                }
                let input = live.entry(key).or_default();
                let before = input.len();
                input.extend(needed);
                changed |= input.len() != before;
            }
            if !changed { break; }
        }
        for b in self.blocks.values_mut() {
            let out = outgoing(b, &live);
            b.writes.retain(|(v, _)| bytes(*v).any(|byte| out.contains(&byte)));
        }
        // 删掉死写后才能判断把 default 移到读表块是否安全。
        self.recover_switches(parents, &live);
        let mut entry = live.remove(&self.entry).unwrap();
        self.inputs.retain(|(v, _)| {
            let used = bytes(*v).any(|byte| entry.contains(&byte));
            for byte in bytes(*v) { entry.remove(&byte); }
            used
        });
        // x86 cdecl：ESP+0 为返回地址，按实际读取的栈槽绑定入口参数。保留缺省位置顺序。
        if self.spec.register("EIP").is_some() && self.spec.register("RIP").is_none() {
            let ram = self.spec.default_space();
            let slots: std::collections::BTreeSet<_> = entry.iter().filter_map(|&(s, off)| {
                (s == ram && (4..=i32::MAX as u64).contains(&off)).then_some(off & !3)
            }).collect();
            for off in slots {
                let v = Varnode::new(ram, off, 4);
                for byte in bytes(v) { entry.remove(&byte); }
                self.inputs.push((v, Rc::new(Expr::Input(v))));
            }
        }
        if let Some(&(space, offset)) = entry.iter().min_by_key(|(s, off)| (*s == self.spec.default_space(), *off)) {
            let name = if space == self.spec.default_space() { "RSP" } else { "frame" };
            return Err(format!("未绑定的块入口字节：{name}{:+}", offset as i64).into());
        }
        Ok(())
    }
}
