//! 对照 Ghidra 12.2 的 typeop.cc、varnode.cc、space.cc 输出 raw P-code。
//! 仅表现现有 IR：操作序号使用指令内索引，不构造 SSA 标记或跨指令定义关系。
use super::{InstructionPcode, Opcode, PcodeLifter, PcodeOp, Varnode};
use sleigh::{SpaceId, SpaceType};
use std::fmt::Write;

impl PcodeLifter {
    /// 输出“机器指令地址:指令内操作序号: 表达式”，地址和序号均使用十六进制。
    /// 不修改 P-code；没有操作的指令返回空字符串。
    pub fn format_pcode(&self, address: u64, pcode: &InstructionPcode) -> String {
        let space = self.spec.spaces().find(|s| s.id == self.spec.default_space()).expect("缺少默认地址空间");
        let address = format_address(address, space.address_size(), space.word_size());
        let mut text = String::new();
        for (index, op) in pcode.ops.iter().enumerate() {
            if index > 0 { text.push('\n'); }
            write!(text, "{address}:{index:x}: {}", self.format_op(op)).unwrap();
        }
        text
    }

    fn format_op(&self, op: &PcodeOp) -> String {
        use Opcode::*;
        let arg = |index: usize| self.format_varnode(op.inputs[index]);
        let args = |start: usize| op.inputs[start..].iter().map(|&v| self.format_varnode(v)).collect::<Vec<_>>().join(",");
        let binary = |name: &str| format!("{} {name} {}", arg(0), arg(1));
        let unary = |name: &str| format!("{name} {}", arg(0));
        let function = |name: &str| format!("{name}({})", args(0));
        let mut assignment = op.output.map(|v| format!("{} = ", self.format_varnode(v))).unwrap_or_default();
        let expression = match op.opcode {
            Copy => arg(0),
            Load => format!("*({},{})", self.format_space_id(op.inputs[0]), arg(1)),
            Store => format!("*({},{}) = {}", self.format_space_id(op.inputs[0]), arg(1), arg(2)),
            Branch => format!("goto {}", arg(0)),
            CBranch => format!("goto {} if ({} != 0)", arg(0), arg(1)),
            BranchInd => format!("switch {}", arg(0)),
            Call | CallInd => {
                // Ghidra 的 callind 名称后没有空格。
                let name = if op.opcode == Call { "call " } else { "callind" };
                let mut text = format!("{name}{}", arg(0));
                if op.inputs.len() > 1 { write!(text, "({})", args(1)).unwrap(); }
                text
            }
            CallOther => {
                let id = op.inputs[0];
                assert!(id.is_constant(), "CALLOTHER 的 userop 编号必须是常量");
                let name = self.spec.pcode_ops().nth(usize::try_from(id.offset).unwrap()).expect("未知的 userop 编号");
                if op.inputs.len() > 1 { format!("{name}({})", args(1)) } else { name.to_owned() }
            }
            Return => {
                let mut text = String::from("return");
                if !op.inputs.is_empty() { write!(text, "({})", arg(0)).unwrap(); }
                if op.inputs.len() > 1 { write!(text, " {}", args(1)).unwrap(); }
                text
            }
            IntEqual => binary("=="),
            IntNotEqual => binary("!="),
            IntSLess => binary("s<"),
            IntSLessEqual => binary("s<="),
            IntLess => binary("<"),
            IntLessEqual => binary("<="),
            IntZext => function("ZEXT"),
            IntSext => function("SEXT"),
            IntAdd => binary("+"),
            IntSub => binary("-"),
            IntCarry => function("CARRY"),
            IntSCarry => function("SCARRY"),
            IntSBorrow => function("SBORROW"),
            Int2Comp => unary("-"),
            IntNegate => unary("~"),
            IntXor => binary("^"),
            IntAnd => binary("&"),
            IntOr => binary("|"),
            IntLeft => binary("<<"),
            IntRight => binary(">>"),
            IntSRight => binary("s>>"),
            IntMult => binary("*"),
            IntDiv => binary("/"),
            IntSDiv => binary("s/"),
            IntRem => binary("%"),
            IntSRem => binary("s%"),
            BoolNegate => unary("!"),
            BoolXor => binary("^^"),
            BoolAnd => binary("&&"),
            BoolOr => binary("||"),
            FloatEqual => binary("f=="),
            FloatNotEqual => binary("f!="),
            FloatLess => binary("f<"),
            FloatLessEqual => binary("f<="),
            FloatNan => function("NAN"),
            FloatAdd => binary("f+"),
            FloatDiv => binary("f/"),
            FloatMult => binary("f*"),
            FloatSub => binary("f-"),
            FloatNeg => unary("f-"),
            FloatAbs => function("ABS"),
            FloatSqrt => function("SQRT"),
            FloatInt2Float => function("INT2FLOAT"),
            FloatFloat2Float => function("FLOAT2FLOAT"),
            FloatTrunc => function("TRUNC"),
            FloatCeil => function("CEIL"),
            FloatFloor => function("FLOOR"),
            FloatRound => function("ROUND"),
            Piece => function(&format!("CONCAT{}{}", op.inputs[0].size, op.inputs[1].size)),
            SubPiece => function(&format!("SUB{}{}", op.inputs[0].size, op.output.expect("SUBPIECE 缺少输出").size)),
            Cast => unary("(cast)"),
            PtrAdd => format!("{} + {}(*{})", arg(0), arg(1), arg(2)),
            PtrSub => binary("->"),
            MultiEqual => {
                let mut text = op.inputs.iter().map(|&v| self.format_varnode(v)).collect::<Vec<_>>().join(" ? ");
                if op.inputs.len() == 1 { text.push_str(" ?"); }
                text
            }
            Indirect => binary("[]"),
            SegmentOp => format!("segmentop({},{},{})", self.format_space_id(op.inputs[0]), arg(1), arg(2)),
            CpoolRef => {
                // 与无常量池记录时的 Ghidra 输出一致，编号 input[1] 不作为表达式参数。
                let mut text = format!("cpoolref({}", arg(0));
                if op.inputs.len() > 2 { write!(text, ",{}", args(2)).unwrap(); }
                text.push(')');
                text
            }
            New => function("new"),
            Insert => function("INSERT"),
            // 当前 sleigh 依赖仍使用 EXTRACT 名称；不把显示操作改写为其他 IR。
            Extract => function("EXTRACT"),
            PopCount => function("POPCOUNT"),
            LzCount => function("LZCOUNT"),
        };
        assignment.push_str(&expression);
        assignment
    }

    fn format_varnode(&self, varnode: Varnode) -> String {
        let default_size = self.spec.spaces().find(|s| s.id == self.spec.default_space()).expect("缺少默认地址空间").address_size();
        // 优先使用规范声明的寄存器名；部分寄存器保留偏移和宽度，不能误认成完整寄存器。
        // SleighBase::getRegisterName 只检查不超过目标的最后一个寄存器起点。
        let base = self.spec.registers().filter(|r| r.space() == varnode.space && r.offset() as u64 <= varnode.offset).map(|r| r.offset()).max();
        let register = self.spec.registers().filter(|r| r.space() == varnode.space && Some(r.offset()) == base)
            .filter(|r| varnode.offset - r.offset() as u64 + varnode.size as u64 <= r.size() as u64).min_by_key(|r| r.size());
        let (mut text, expected_size, decimal_size) = if let Some(register) = register {
            let delta = varnode.offset - register.offset() as u64;
            let text = if delta == 0 { register.name().to_owned() } else { format!("{}+{delta}", register.name()) };
            (text, register.size(), delta != 0)
        } else if varnode.is_constant() {
            (format!("#0x{:x}", varnode.offset), default_size, false)
        } else {
            let space = self.spec.spaces().find(|s| s.id == varnode.space).expect("未知的 Varnode 地址空间");
            let shortcut = self.format_space_shortcut(varnode.space);
            (format!("{shortcut}{}", format_address(varnode.offset, space.address_size(), space.word_size())), default_size, varnode.offset % space.word_size() as u64 != 0)
        };
        if varnode.size != expected_size {
            // Ghidra 的偏移余数输出会把流切换为十进制，其余情况延续地址的十六进制。
            if decimal_size { write!(text, ":{}", varnode.size).unwrap(); } else { write!(text, ":{:x}", varnode.size).unwrap(); }
        }
        text
    }

    fn format_space_shortcut(&self, id: SpaceId) -> char {
        // 对应 AddrSpaceManager::assignShortcut，按规范空间顺序解决缩写冲突。
        let mut used = vec!['#'];
        for space in self.spec.spaces().filter(|s| s.id != sleigh::SPACE_CONST) {
            let mut shortcut = match space.space().ty {
                SpaceType::Unique => 'u',
                SpaceType::Register => '%',
                SpaceType::Ram | SpaceType::Rom => space.name().expect("地址空间缺少名称").chars().next().unwrap().to_ascii_lowercase(),
            };
            let mut collisions = 0;
            while used.contains(&shortcut) {
                collisions += 1;
                if collisions > 26 { shortcut = 'z'; break; }
                shortcut = if shortcut >= 'a' && shortcut < 'z' { char::from_u32(shortcut as u32 + 1).unwrap() } else { 'a' };
            }
            if space.id == id { return shortcut; }
            used.push(shortcut);
        }
        panic!("未知的 Varnode 地址空间");
    }

    fn format_space_id(&self, varnode: Varnode) -> String {
        assert!(varnode.is_constant(), "内存操作的地址空间编号必须是常量");
        let id = SpaceId::from(usize::try_from(varnode.offset).unwrap());
        self.spec.spaces().find(|s| s.id == id).expect("未知的内存地址空间编号").name().expect("地址空间缺少名称").to_owned()
    }
}

/// 对应 AddrSpace::printRaw：64 位空间只在必要时打印完整宽度，保留字寻址余数。
fn format_address(offset: u64, address_size: usize, word_size: usize) -> String {
    let size = if address_size > 4 && offset >> 32 == 0 { 4 } else if address_size > 4 && offset >> 48 == 0 { 6 } else { address_size };
    let mut text = format!("0x{:0width$x}", offset / word_size as u64, width = size * 2);
    if offset % word_size as u64 != 0 { write!(text, "+{}", offset % word_size as u64).unwrap(); }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lifter() -> PcodeLifter {
        let mut sources = sleigh::SourceDb::new();
        let file = sources.add_file("text.slaspec", r#"
define endian=little;
define space ram type=ram_space size=4 default;
define space register type=register_space size=4;
define register offset=0 size=4 [ EAX EBP ];
define register offset=0 size=2 [ AX ];
define register offset=0 size=1 [ AL AH ];
define register offset=0x20 size=16 [ XMM0 ];
define pcodeop test_userop;
define token instr(8) opcode=(0,7);
:add is opcode=1 { EAX = EBP + 0xfffffffc; }
"#);
        PcodeLifter { spec: sleigh::Compiler::new(&mut sources).compile(file).unwrap() }
    }

    #[test]
    fn reference_expressions_without_ssa_markup() {
        let lifter = lifter();
        let unique = lifter.spec.space("unique").unwrap().id;
        let ram = lifter.spec.default_space();
        let ebp = lifter.spec.register_varnode(lifter.spec.register("EBP").unwrap().id).unwrap();
        let a = Varnode::new(unique, 0x10002f95, 4);
        let b = Varnode::new(unique, 0x100000d4, 4);
        let c = Varnode::new(unique, 0x1000015a, 4);
        let space = Varnode::constant(usize::from(ram) as u64, 8);
        let pcode = InstructionPcode { ops: vec![
            PcodeOp::new(Opcode::IntAdd, Some(a), vec![ebp, Varnode::constant(0xfffffffc, 4)]),
            PcodeOp::new(Opcode::Cast, Some(b), vec![a]),
            PcodeOp::new(Opcode::Load, Some(c), vec![space, b]),
            PcodeOp::new(Opcode::Store, None, vec![space, b, c]),
        ] };
        let text = lifter.format_pcode(0x004a11fb, &pcode);
        assert_eq!(text, "0x004a11fb:0: u0x10002f95 = EBP + #0xfffffffc\n0x004a11fb:1: u0x100000d4 = (cast) u0x10002f95\n0x004a11fb:2: u0x1000015a = *(ram,u0x100000d4)\n0x004a11fb:3: *(ram,u0x100000d4) = u0x1000015a");
        println!("{text}");
    }

    #[test]
    fn lift_output_formats_as_an_expression() {
        let lifter = lifter();
        let lifted = lifter.lift(&[1], 0x455d02, &lifter.spec.new_context()).unwrap();
        assert_eq!(lifter.format_pcode(lifted[0].decoded.address(), &lifted[0].pcode), "0x00455d02:0: EAX = EBP + #0xfffffffc");
        assert_eq!(lifter.format_pcode(0, &InstructionPcode::new()), "");
    }

    #[test]
    fn register_aliases_partial_widths_and_address_widths() {
        let lifter = lifter();
        let reg = lifter.spec.space("register").unwrap().id;
        assert_eq!(lifter.format_varnode(Varnode::new(reg, 0, 4)), "EAX");
        assert_eq!(lifter.format_varnode(Varnode::new(reg, 0, 2)), "AX");
        assert_eq!(lifter.format_varnode(Varnode::new(reg, 1, 1)), "AH");
        assert_eq!(lifter.format_varnode(Varnode::new(reg, 0x22, 10)), "XMM0+2:10");
        assert_eq!(lifter.format_varnode(Varnode::constant(1, 1)), "#0x1:1");
        assert_eq!(lifter.format_varnode(Varnode::new(reg, 0x100, 16)), "%0x00000100:10");
        assert_eq!(format_address(0x4a11fb, 8, 1), "0x004a11fb");
        assert_eq!(format_address(0x1400018d0, 8, 1), "0x0001400018d0");
        assert_eq!(format_address(0xffff800000001000, 8, 1), "0xffff800000001000");
        assert_eq!(format_address(0x101, 4, 2), "0x00000080+1");
    }

    #[test]
    fn operator_names_and_special_operands_match_ghidra() {
        let lifter = lifter();
        let eax = lifter.spec.register_varnode(lifter.spec.register("EAX").unwrap().id).unwrap();
        let a = Varnode::constant(1, 4);
        let b = Varnode::constant(2, 4);
        // 对照 typeop.cc 的有符号、浮点、函数式操作及宽度后缀，防止显示混淆语义。
        for (opcode, expected) in [
            (Opcode::IntSLess, "EAX = #0x1 s< #0x2"),
            (Opcode::IntSRight, "EAX = #0x1 s>> #0x2"),
            (Opcode::IntSDiv, "EAX = #0x1 s/ #0x2"),
            (Opcode::IntSRem, "EAX = #0x1 s% #0x2"),
            (Opcode::FloatAdd, "EAX = #0x1 f+ #0x2"),
            (Opcode::IntCarry, "EAX = CARRY(#0x1,#0x2)"),
            (Opcode::Piece, "EAX = CONCAT44(#0x1,#0x2)"),
            (Opcode::SubPiece, "EAX = SUB44(#0x1,#0x2)"),
        ] {
            assert_eq!(lifter.format_op(&PcodeOp::new(opcode, Some(eax), vec![a, b])), expected);
        }
        assert_eq!(lifter.format_op(&PcodeOp::new(Opcode::CBranch, None, vec![a, b])), "goto #0x1 if (#0x2 != 0)");
        assert_eq!(lifter.format_op(&PcodeOp::new(Opcode::CallInd, None, vec![eax])), "callindEAX");
        assert_eq!(lifter.format_op(&PcodeOp::new(Opcode::Return, None, vec![eax, a])), "return(EAX) #0x1");
        assert_eq!(lifter.format_op(&PcodeOp::new(Opcode::CallOther, None, vec![Varnode::constant(0, 4), eax])), "test_userop(EAX)");
        let pcode = InstructionPcode { ops: vec![PcodeOp::new(Opcode::Copy, Some(eax), vec![a]); 17] };
        assert_eq!(lifter.format_pcode(0x1000, &pcode).lines().nth(16).unwrap(), "0x00001000:10: EAX = #0x1");
    }
}
