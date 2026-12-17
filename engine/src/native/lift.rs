//! 从 raw P-code 按顺序建立寄存器 SSA 和单一 State 链。
use super::*;
use sleigh::{CompiledSpec, SpaceType};
type Regs = HashMap<Varnode, ValueId>;
struct Import<'a> {
    spec: &'a CompiledSpec,
    arch: Architecture,
    elf: bool,
    f: MirFunction,
    input: Vec<Regs>,
    output: Vec<Regs>,
    states: Vec<ValueId>,
    block: BlockId,
    unique: Regs,
    // 含条件效果的指令按微块导入；unique 只能沿同一条指令的内部边传播。
    micro: HashMap<BlockId, u64>,
    current_pc: u64,
}
impl Import<'_> {
    fn reg(&self, name: &str) -> Result<Varnode> {
        self.spec.register(name).and_then(|r| self.spec.register_varnode(r.id)).ok_or_else(|| format!("缺少寄存器 {name}").into())
    }
    fn name(&self, v: Varnode) -> String {
        self.spec
            .register_at(v)
            .and_then(|r| self.spec.registers().nth(usize::from(r)))
            .map(|r| r.name().to_ascii_lowercase())
            .unwrap_or_else(|| format!("reg_{:x}", v.offset))
    }
    fn root(&self, v: Varnode) -> Varnode {
        self.spec.enclosing_register(v).and_then(|s| self.spec.register_varnode(s.register)).unwrap_or(v)
    }
    fn constant(&mut self, w: u32, x: u64) -> ValueId {
        self.f.constant(BitConst::new(w, x as u128))
    }
    fn op(&mut self, op: PureOp, args: Vec<ValueId>) -> Result<ValueId> {
        self.f.emit(self.block, op, args)
    }
    fn slice(&mut self, v: ValueId, offset: u32, bits: u32) -> Result<ValueId> {
        if offset == 0 && bits == self.f.bits(v) {
            return Ok(v);
        }
        if let ValueDef::Instruction { inst, .. } = self.f.values[v.0].def
            && let InstKind::Pure { op: PureOp::Concat, args } = &self.f.insts[inst.0].as_ref().unwrap().kind
        {
            let low = self.f.bits(args[1]);
            if offset + bits <= low {
                return self.slice(args[1], offset, bits);
            }
            if offset >= low {
                return self.slice(args[0], offset - low, bits);
            }
        }
        self.op(PureOp::Extract { offset, bits }, vec![v])
    }
    fn resize(&mut self, v: ValueId, w: u32) -> Result<ValueId> {
        if self.f.bits(v) < w { self.op(PureOp::ZExt(w), vec![v]) } else { self.slice(v, 0, w) }
    }
    fn boolean(&mut self, v: ValueId) -> Result<ValueId> {
        if self.f.bits(v) == 1 {
            return Ok(v);
        }
        let zero = self.constant(self.f.bits(v), 0);
        self.op(PureOp::ICmp(Predicate::Ne), vec![v, zero])
    }
    fn effect(&mut self, op: EffectOp, args: Vec<ValueId>) -> Result<Vec<ValueId>> {
        let state = &mut self.states[self.block.0];
        let mut out = self.f.effect(self.block, op, *state, args)?;
        *state = out.pop().unwrap();
        Ok(out)
    }
    fn incoming(&mut self, b: BlockId, r: Varnode) -> ValueId {
        if let Some(v) = self.input[b.0].get(&r) {
            return *v;
        }
        let ty = Type::Bits((r.size * 8) as u32);
        let v = if b == self.f.entry { self.f.parameter(self.name(r), ty) } else { self.f.phi(b, ty) };
        self.input[b.0].insert(r, v);
        v
    }
    fn read(&mut self, v: Varnode) -> Result<ValueId> {
        let bits = (8 * v.size) as u32;
        if v.is_constant() {
            return Ok(self.constant(bits, v.offset));
        }
        if v.space == self.spec.default_space() {
            let addr = self.constant(self.pointer(), v.offset);
            return Ok(self.effect(EffectOp::Load { bits }, vec![addr])?[0]);
        }
        if v.space == self.spec.space("unique").unwrap().id {
            if let Some(&value) = self.unique.get(&v) {
                return Ok(value);
            }
            if let Some((&part, &value)) =
                self.unique.iter().find(|(k, _)| v.offset >= k.offset && v.offset + v.size as u64 <= k.offset + k.size as u64)
            {
                return self.slice(value, ((v.offset - part.offset) * 8) as u32, bits);
            }
            if self.micro.get(&self.block) == Some(&self.current_pc) {
                let id = self.incoming(self.block, v);
                self.unique.insert(v, id);
                return Ok(id);
            }
            return Err(format!("未定义的指令临时量 {v:?}").into());
        }
        if !self.spec.spaces().any(|s| s.id == v.space && matches!(s.space().ty, SpaceType::Register)) {
            return Err("未知 P-code 空间".into());
        }
        let r = self.root(v);
        if self.arch == Architecture::Arm64 && self.name(r) == "xzr" {
            return Ok(self.constant(bits, 0));
        }
        let val = match self.output[self.block.0].get(&r) {
            Some(&x) => x,
            None => self.incoming(self.block, r),
        };
        self.slice(val, ((v.offset - r.offset) * 8) as u32, bits)
    }
    fn write(&mut self, v: Varnode, mut val: ValueId) -> Result<()> {
        val = self.resize(val, (8 * v.size) as u32)?;
        if v.space == self.spec.space("unique").unwrap().id {
            self.unique.retain(|k, _| k.offset + k.size as u64 <= v.offset || v.offset + v.size as u64 <= k.offset);
            self.unique.insert(v, val);
            return Ok(());
        }
        if v.space == self.spec.default_space() {
            let addr = self.constant(self.pointer(), v.offset);
            self.effect(EffectOp::Store, vec![addr, val])?;
            return Ok(());
        }
        let r = self.root(v);
        if self.arch == Architecture::Arm64 && self.name(r) == "xzr" {
            return Ok(());
        }
        if r != v {
            let old = self.read(r)?;
            let off = ((v.offset - r.offset) * 8) as u32;
            let end = off + self.f.bits(val);
            if off > 0 {
                let lo = self.slice(old, 0, off)?;
                val = self.op(PureOp::Concat, vec![val, lo])?;
            }
            if end < self.f.bits(old) {
                let hi = self.slice(old, end, self.f.bits(old) - end)?;
                val = self.op(PureOp::Concat, vec![hi, val])?;
            }
        }
        self.output[self.block.0].insert(r, val);
        Ok(())
    }
    fn pointer(&self) -> u32 {
        if matches!(self.arch, Architecture::X86 | Architecture::Arm | Architecture::Thumb) { 32 } else { 64 }
    }
    fn call(&mut self, target: ValueId, indirect: bool) -> Result<()> {
        let (inputs, clobbers): (&[&str], &[&str]) = match self.arch {
            Architecture::Arm | Architecture::Thumb => {
                (&["r0", "r1", "r2", "r3", "sp"], &["r0", "r1", "r2", "r3", "r12", "lr", "NG", "ZR", "CY", "OV"])
            }
            Architecture::Arm64 => (
                &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "sp"],
                &[
                    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17",
                    "x30", "NG", "ZR", "CY", "OV",
                ],
            ),
            Architecture::X64 if self.elf => (
                &["RDI", "RSI", "RDX", "RCX", "R8", "R9", "RSP"],
                &["RAX", "RCX", "RDX", "R8", "R9", "R10", "R11", "RDI", "RSI", "CF", "PF", "SF", "ZF", "OF", "AF"],
            ),
            Architecture::X64 => {
                (&["RCX", "RDX", "R8", "R9", "RSP"], &["RAX", "RCX", "RDX", "R8", "R9", "R10", "R11", "CF", "PF", "SF", "ZF", "OF", "AF"])
            }
            _ => (&["ESP", "ECX", "EDX"], &["EAX", "ECX", "EDX", "CF", "PF", "SF", "ZF", "OF", "AF"]),
        };
        let mut args = vec![target];
        for &name in inputs {
            args.push(self.read(self.reg(name)?)?)
        }
        let regs = clobbers.iter().map(|name| self.reg(name)).collect::<Result<Vec<_>>>()?;
        let clobbers = regs.iter().map(|&r| (self.name(r), (r.size * 8) as u32)).collect();
        let out = self.effect(EffectOp::Call { indirect, clobbers }, args)?;
        for (r, v) in regs.into_iter().zip(out) {
            self.write(r, v)?
        }
        // x86 CALL 的返回地址已由 SLEIGH 入栈，正常返回恢复一字。
        if matches!(self.arch, Architecture::X86 | Architecture::X64) {
            let sp = self.reg(if self.arch == Architecture::X86 { "ESP" } else { "RSP" })?;
            let old = self.read(sp)?;
            let step = self.constant(self.pointer(), sp.size as u64);
            let val = self.op(PureOp::Add, vec![old, step])?;
            self.write(sp, val)?;
        }
        Ok(())
    }

    fn pure(&mut self, code: Opcode, mut a: Vec<ValueId>, w: u32) -> Result<ValueId> {
        use Opcode::*;
        let width = self.f.bits(a[0]);
        let op = match code {
            Copy | Cast => return self.resize(a[0], w),
            IntAdd => PureOp::Add,
            IntSub => PureOp::Sub,
            IntMult => PureOp::Mul,
            IntAnd => PureOp::And,
            IntOr => PureOp::Or,
            IntXor => PureOp::Xor,
            Int2Comp => PureOp::Neg,
            IntNegate => PureOp::Not,
            IntLeft => PureOp::Shl,
            IntRight => PureOp::LShr,
            IntSRight => PureOp::AShr,
            IntZext => PureOp::ZExt(w),
            IntSext => PureOp::SExt(w),
            Piece => PureOp::Concat,
            SubPiece => {
                let k = self.f.constant_value(a[1]).and_then(BitConst::as_u128).ok_or("动态 SUBPIECE")?;
                return self.slice(a[0], u32::try_from(k)?.checked_mul(8).ok_or("切片溢出")?, w);
            }
            IntEqual => PureOp::ICmp(Predicate::Eq),
            IntNotEqual => PureOp::ICmp(Predicate::Ne),
            IntLess => PureOp::ICmp(Predicate::Ult),
            IntLessEqual => PureOp::ICmp(Predicate::Ule),
            IntSLess => PureOp::ICmp(Predicate::Slt),
            IntSLessEqual => PureOp::ICmp(Predicate::Sle),
            BoolAnd | BoolOr | BoolXor | BoolNegate => {
                for v in &mut a {
                    *v = self.boolean(*v)?;
                }
                match code {
                    BoolAnd => PureOp::And,
                    BoolOr => PureOp::Or,
                    BoolXor => PureOp::Xor,
                    _ => PureOp::Not,
                }
            }
            IntCarry => {
                let sum = self.op(PureOp::Add, a.clone())?;
                return self.op(PureOp::ICmp(Predicate::Ult), vec![sum, a[0]]);
            }
            IntSCarry | IntSBorrow => {
                let sub = code == IntSBorrow;
                let sum = self.op(if sub { PureOp::Sub } else { PureOp::Add }, a.clone())?;
                let changed = self.op(PureOp::Xor, vec![sum, a[0]])?;
                let mut diff = self.op(PureOp::Xor, a)?;
                if !sub {
                    diff = self.op(PureOp::Not, vec![diff])?;
                }
                let overflow = self.op(PureOp::And, vec![changed, diff])?;
                return self.slice(overflow, width - 1, 1);
            }
            PopCount => PureOp::PopCount,
            LzCount => PureOp::Clz,
            _ => return Err(format!("未实现的原生 P-code: {code:?}").into()),
        };
        self.op(op, a)
    }

    fn micro_block(&mut self, pc: u64, index: usize) -> BlockId {
        let b = self.f.block(vec![(pc, index as u64)]);
        self.micro.insert(b, pc);
        self.input.resize_with(b.0 + 1, Regs::new);
        self.output.resize_with(b.0 + 1, Regs::new);
        self.states.resize(b.0 + 1, self.states[0]);
        self.states[b.0] = self.f.phi(b, Type::State);
        b
    }

    fn instruction(&mut self, ins: &MachineInst, blocks: &BTreeMap<u64, BlockId>) -> Result<Option<Terminator>> {
        use Opcode::*;
        self.unique.clear();
        self.current_pc = ins.pc;
        let mut b = self.block;
        let mut merge = None;
        let mut skip = None;
        let mut term = None;
        for i in 0..=ins.ops.len() {
            if let Some((end, join)) = merge
                && end == i
            {
                self.output[b.0].extend(self.unique.drain());
                let edge = self.f.edge(b, join);
                self.f.blocks[b.0].terminator = Some(Terminator::Jump { edge, state: self.states[b.0] });
                b = join;
                self.block = b;
                merge = None;
            }
            let Some(p) = ins.ops.get(i) else { break };
            if skip.is_some_and(|(end, _)| end == i) {
                skip = None;
            }
            let before = self.f.insts.len();
            let state = self.states[b.0];
            let ptr = self.pointer();
            let a = &p.inputs;
            if (merge.is_some() || skip.is_some()) && matches!(p.opcode, Branch | CBranch | Return | BranchInd) {
                return Err("嵌套微控制流需要独立分块".into());
            }
            match p.opcode {
                CallOther
                    if self.arch == Architecture::Arm64
                        && a.len() == 5
                        && a[0].is_constant()
                        && self.spec.pcode_ops().nth(a[0].offset as usize) == Some("NEON_ext")
                        && a[4] == Varnode::constant(1, 1) =>
                {
                    // EXT 从 Vn:Vm 字节串取窗口；低地址是 Vn，不能用逐 lane 移位替代。
                    let dst = p.output.ok_or("NEON_ext 缺少结果")?;
                    let offset = self.read(a[3])?;
                    let offset = self
                        .f
                        .constant_value(offset)
                        .and_then(BitConst::as_u128)
                        .or_else(|| {
                            ins.ops[..i]
                                .iter()
                                .rev()
                                .find(|q| q.output == Some(a[3]))
                                .filter(|q| q.opcode == SubPiece && q.inputs[0].is_constant() && q.inputs[1].offset == 0)
                                .map(|q| q.inputs[0].offset as u128)
                        })
                        .ok_or("NEON_ext 需要立即数")?;
                    if offset >= dst.size as u128 || a[1].size != dst.size || a[2].size != dst.size {
                        return Err("NEON_ext 操作数不匹配".into());
                    }
                    let lo = self.read(a[1])?;
                    let hi = self.read(a[2])?;
                    let pair = self.op(PureOp::Concat, vec![hi, lo])?;
                    let result = self.slice(pair, offset as u32 * 8, dst.size as u32 * 8)?;
                    self.write(dst, result)?;
                }
                // BX LR 切换的是调用者的 ISA 模式，不改变当前函数的整数返回值。
                // 仅处理已被 SLEIGH 确认为 Return 的指令，其余模式切换不可直接忽略。
                CallOther
                    if matches!(self.arch, Architecture::Arm | Architecture::Thumb)
                        && ins.ops.last().is_some_and(|q| q.opcode == Return)
                        && a.len() == 2
                        && a[0].is_constant()
                        && self.spec.pcode_ops().nth(a[0].offset as usize) == Some("setISAMode") => {}
                CBranch if a[0].is_constant() || a[0].offset == ins.next && i + 1 < ins.ops.len() => {
                    let c = self.read(a[1])?;
                    let condition = self.boolean(c)?;
                    let end = if a[0].is_constant() {
                        i.checked_add(usize::try_from(a[0].offset)?).filter(|&j| j > i && j <= ins.ops.len()).ok_or("非前向微分支")?
                    } else {
                        ins.ops.len()
                    };
                    let effect = ins.ops[i + 1..end].iter().any(|q| {
                        matches!(q.opcode, Load | Store | Call | CallInd)
                            || q.inputs.iter().chain(&q.output).any(|v| v.space == self.spec.default_space())
                    });
                    if effect {
                        self.micro.insert(b, ins.pc);
                        self.output[b.0].extend(self.unique.drain());
                        let body = self.micro_block(ins.pc, i + 1);
                        let join = self.micro_block(ins.pc, end);
                        let yes = self.f.edge(b, join);
                        let no = self.f.edge(b, body);
                        self.f.blocks[b.0].terminator = Some(Terminator::Branch { condition, yes, no, state: self.states[b.0] });
                        merge = Some((end, join));
                        b = body;
                        self.block = b;
                    } else {
                        skip = Some((end, condition));
                    }
                }
                Branch | CBranch => {
                    if a[0].is_constant() {
                        return Err("指令内直接转移尚未正规化".into());
                    }
                    let to = a[0].offset;
                    term = Some(if p.opcode == Branch {
                        if let Some(&t) = blocks.get(&to) {
                            Terminator::Jump { edge: self.f.edge(b, t), state }
                        } else {
                            Terminator::ResidualExit { selector: self.constant(ptr, to), state }
                        }
                    } else {
                        let c = self.read(a[1])?;
                        let condition = self.boolean(c)?;
                        let yes = self.destination(blocks, to);
                        let no = self.destination(blocks, ins.next);
                        Terminator::Branch { condition, yes, no, state }
                    });
                }
                BranchInd => term = Some(Terminator::ResidualExit { selector: self.read(a[0])?, state }),
                Return => {
                    let r = match self.arch {
                        Architecture::Arm | Architecture::Thumb => "r0",
                        Architecture::Arm64 => "x0",
                        Architecture::X64 => "RAX",
                        _ => "EAX",
                    };
                    let v = self.read(self.reg(r)?)?;
                    let value = self.slice(v, 0, self.f.return_bits)?;
                    term = Some(Terminator::Return { value, state });
                }
                Call | CallInd => {
                    let target = if p.opcode == Call { self.constant(ptr, a[0].offset) } else { self.read(a[0])? };
                    self.call(target, p.opcode == CallInd)?;
                }
                Load | Store => {
                    if a[0].offset != usize::from(self.spec.default_space()) as u64 {
                        return Err("不支持非默认地址空间".into());
                    }
                    let addr = self.read(a[1])?;
                    if p.opcode == Load {
                        let dst = p.output.unwrap();
                        let data = self.effect(EffectOp::Load { bits: (dst.size * 8) as u32 }, vec![addr])?;
                        self.write(dst, data[0])?;
                    } else {
                        let data = self.read(a[2])?;
                        self.effect(EffectOp::Store, vec![addr, data])?;
                    }
                }
                code => {
                    let dst = p.output.ok_or_else(|| format!("无结果的 {code:?}"))?;
                    let args = a.iter().map(|&v| self.read(v)).collect::<Result<_>>()?;
                    let width = (dst.size * 8) as u32;
                    let mut val = self.pure(code, args, width)?;
                    // CCMP 跳过的是纯运算尾段。unique 在指令结束时失效，
                    // 跳过路径无需读取其旧值；只有可见寄存器写入需要 Select。
                    if let Some((end, c)) = skip
                        && !(end == ins.ops.len() && dst.space == self.spec.space("unique").unwrap().id)
                    {
                        let old = self.read(dst)?;
                        val = self.resize(val, width)?;
                        val = self.op(PureOp::Select, vec![c, old, val])?;
                    }
                    self.write(dst, val)?;
                }
            }
            for op in self.f.insts[before..].iter_mut().flatten() {
                op.origins = vec![(ins.pc, i as u64)];
            }
        }
        Ok(term)
    }
    fn destination(&mut self, blocks: &BTreeMap<u64, BlockId>, to: u64) -> EdgeId {
        let from = self.block;
        if let Some(&b) = blocks.get(&to) {
            return self.f.edge(from, b);
        }
        let residual = self.micro_block(to, 0);
        self.micro.remove(&residual);
        let e = self.f.edge(from, residual);
        let state = self.states[residual.0];
        let selector = self.constant(self.pointer(), to);
        self.f.blocks[residual.0].terminator = Some(Terminator::ResidualExit { selector, state });
        e
    }
}

impl NativeFunction {
    pub fn lift_mir(&self, bits: u32) -> Result<MirFunction> {
        let arch = self.lifter.architecture;
        if !matches!(bits, 8 | 16 | 32 | 64) || (matches!(arch, Architecture::X86 | Architecture::Arm | Architecture::Thumb) && bits == 64)
        {
            return Err("不支持的单寄存器返回位宽".into());
        }
        let mut f = MirFunction::new(format!("recover_{:x}", self.entry), bits);
        let entry = f.block(vec![]);
        let blocks: BTreeMap<_, _> = self.blocks.keys().map(|&pc| (pc, f.block(vec![(pc, 0)]))).collect();
        let n = f.blocks.len();
        let mut states = vec![f.parameter("state".into(), Type::State)];
        for i in 1..n {
            states.push(f.phi(BlockId(i), Type::State));
        }
        let edge = f.edge(entry, blocks[&self.entry]);
        f.blocks[0].terminator = Some(Terminator::Jump { edge, state: states[0] });
        let mut ctx = Import {
            spec: self.lifter.specification(),
            arch,
            elf: self.elf,
            f,
            input: vec![Regs::new(); n],
            output: vec![Regs::new(); n],
            states,
            block: entry,
            unique: Regs::new(),
            micro: HashMap::new(),
            current_pc: 0,
        };
        for (pc, block) in &self.blocks {
            let b = blocks[pc];
            ctx.block = b;
            let mut term = None;
            for ins in &block.code {
                if let Some(t) = ctx.instruction(ins, &blocks).map_err(|e| format!("原生 Lift {:#x} {}: {e}", ins.pc, ins.text))? {
                    if term.replace(t).is_some() {
                        return Err(format!("块 {pc:#x} 包含多个终结指令").into());
                    }
                }
            }
            let b = ctx.block;
            // 分派特化时，谓词可能在尾部存储之前就绪；两臂都必须消费最终的效果链。
            if let Some(Terminator::Branch { state, .. }) = &mut term {
                *state = ctx.states[b.0];
            }
            // 未能静态确认的 BR 继续沿 residual 退出；候选目标按实际读取的 PC 匹配。
            if let Some(Terminator::ResidualExit { selector, state }) = term
                && block.code.last().unwrap().ops.last().is_some_and(|op| op.opcode == Opcode::BranchInd)
                && !block.successors.is_empty()
            {
                let mut cases = Vec::new();
                for &target in &block.successors {
                    let e = ctx.f.edge(b, blocks[&target]);
                    cases.push((BitConst::new(ctx.f.bits(selector), target as u128), e));
                }
                let pc = block.code.last().unwrap().pc;
                let residual = ctx.micro_block(pc, 0);
                ctx.micro.remove(&residual);
                let default = ctx.f.edge(b, residual);
                let actual = ctx.f.phi(residual, ctx.f.values[selector.0].ty.clone());
                ctx.f.set_phi(actual, vec![(default, selector)]);
                ctx.f.blocks[residual.0].terminator = Some(Terminator::ResidualExit { selector: actual, state: ctx.states[residual.0] });
                term = Some(Terminator::Switch { index: selector, cases, default, state });
            }
            ctx.f.blocks[b.0].terminator = Some(term.unwrap_or_else(|| Terminator::Jump {
                edge: ctx.destination(&blocks, block.code.last().unwrap().next),
                state: ctx.states[b.0],
            }));
        }
        // 按需反向补入口定义。每个寄存器在每个块至多申请一次 Phi，含自环与重复目标边。
        let n = ctx.states.len();
        let mut incoming = vec![vec![]; n];
        for (i, e) in ctx.f.edges.iter().enumerate() {
            if e.to.0 < n {
                incoming[e.to.0].push((EdgeId(i), e.from));
            }
        }
        let mut todo = VecDeque::new();
        for i in 1..n {
            let state_phi = ctx.f.insts[ctx.f.blocks[i].phis[0].0].as_ref().unwrap().results[0];
            ctx.f.set_phi(state_phi, incoming[i].iter().map(|&(e, p)| (e, ctx.states[p.0])).collect());
            let mut regs: Vec<_> = ctx.input[i].keys().copied().collect();
            regs.sort_by_key(|v| (v.offset, v.size));
            for r in regs {
                todo.push_back((i, r));
            }
        }
        while let Some((i, r)) = todo.pop_front() {
            let mut args = vec![];
            for &(e, p) in &incoming[i] {
                if r.space == ctx.spec.space("unique").unwrap().id && (p == entry || ctx.micro.get(&BlockId(i)) != ctx.micro.get(&p)) {
                    return Err(format!("微块使用未定义的指令临时量 {r:?}").into());
                }
                let v = if let Some(&v) = ctx.output[p.0].get(&r) {
                    v
                } else {
                    if p != entry && !ctx.input[p.0].contains_key(&r) {
                        todo.push_back((p.0, r));
                    }
                    ctx.incoming(p, r)
                };
                args.push((e, v));
            }
            ctx.f.set_phi(ctx.input[i][&r], args);
        }
        let mut f = ctx.f;
        f.cleanup()?;
        // 构造时为高位拼接和标志申请的入口值，在死代码清理后可能已没有读者。
        let mut used = std::collections::HashSet::new();
        for inst in f.insts.iter().flatten() {
            match &inst.kind {
                InstKind::Phi { incoming } => used.extend(incoming.iter().map(|i| i.1)),
                InstKind::Pure { args, .. } | InstKind::Effect { args, .. } => used.extend(args),
            }
        }
        f.parameters.retain(|p| used.contains(&p.value) || p.value == ctx.states[0]);
        let abi: &[&str] = match arch {
            Architecture::Arm | Architecture::Thumb => &["r0", "r1", "r2", "r3"],
            Architecture::Arm64 => &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8"],
            Architecture::X64 if self.elf => &["rdi", "rsi", "rdx", "rcx", "r8", "r9"],
            Architecture::X64 => &["rcx", "rdx", "r8", "r9"],
            _ => &["ecx", "edx"],
        };
        f.parameters.sort_by_key(|p| (abi.iter().position(|&s| s == p.name).unwrap_or(abi.len()), p.name.clone()));
        for (i, p) in f.parameters.iter().enumerate() {
            f.values[p.value.0].def = ValueDef::Parameter(i);
        }
        f.verify()?;
        Ok(f)
    }
}
