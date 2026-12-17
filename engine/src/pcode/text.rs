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
