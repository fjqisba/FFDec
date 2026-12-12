# FFDec 的 Rust P-code 符号执行方案

本文是接口与语义提案。已确定的分工是由独立的符号执行类提供 `updateIns`，`VM_CONTEXT` 持有 `state_map`。下文用 `PcodeSymbolicExecutor` 作为执行器的建议名称。类型、依赖和接入方式尚未落入引擎代码。

## 调用方式

希望在一条机器指令执行结束后，能够查看寄存器、标志位和内存相对于入口状态的表达式，并把控制转移目标交给上层。以现有的特殊 Lift 为例，若入口时 `RSP = S₀`，那么 `call rsp` 的结果应当是 `RSP = S₀ - 8`、`Mem64[S₀ - 8] = 返回地址`、`RIP = S₀`。这条指令同时检验读取时机、符号栈和临时量的处理。

建议让调用者显式传入当前路径的状态。执行器不保留路径状态，也不持有 `VM_CONTEXT` 的长期引用。

```rust
// 接口草案。ins 是一条完成特殊改写的 LiftedInstruction。
let target = executor.updateIns(&mut vm.state_map, ins)?;
```

| 对象 | 职责 |
| --- | --- |
| `VM_CONTEXT` | 持有当前路径唯一的 `state_map`。同一路径连续执行时复用它。 |
| `PcodeSymbolicExecutor` | 解释 P-code，读取并更新传入的状态，构造和化简表达式。 |
| `PcodeFunction::lift_instruction` | 负责 Lift、已有的特殊改写、解码上下文传播与日志。 |
| `PcodeFunction::explore_cfg` | 使用 Capstone 指令和符号结果决定下一步。是否跟踪分支、何时 fork、如何去重仍由这里决定。 |

现有 [lift_instruction](../engine/src/pcode_function.rs) 返回 `()`，修改后的 `lifted` 在函数末尾释放。建议让它直接返回已有的 `Vec<LiftedInstruction>`，保留当前日志和 `ContextDatabase::apply`，由上层按顺序借用每个元素。无需再次反汇编、重新 Lift 或复制 P-code。该返回值改动需要单独确认。

```rust
// 省略已有的 Capstone 分类和上层的分支处理。这里只展示数据流。
let lifted = self.lift_instruction(&instruction, special_lift);
for ins in &lifted {
    let target = executor.updateIns(&mut vm.state_map, ins)?;
    // 由 explore_cfg 使用 target 和 instruction 判断后继。
}
```

现有 `PcodeLifter::lift` 的输出同时借用规范和指令字节。返回值生命周期应分别绑定到 lifter 与当前 Capstone 指令，消费完 `lifted` 后再开始下次可变借用。表达式只保留自有的值和共享子表达式。不能把 `&Insn`、`&PcodeOp` 或 `&LiftedInstruction` 塞入跨指令状态。若需要在借用期间再次修改 `PcodeFunction`，应先完成本条求值并释放借用。

另一种接法是在 `lift_instruction` 内部完成特殊改写后就地调用执行器。它可以省去返回整个向量，但需要向 Lift 传入状态，并将执行结果传回上层。考虑到项目要求在 `explore_cfg` 中直接判断指令，推荐前一种。

## updateIns 的契约

以下是拟议的 `PcodeSymbolicExecutor` 方法签名，沿用项目的 `Result<T>`。单次调用对应一条机器指令。若改成单个 `PcodeOp`，调用方就必须额外管理临时量的起止边界和指令内分支。

```rust
#[allow(non_snake_case)]
pub(crate) fn updateIns(
    &self,
    state_map: &mut HashMap<StateKey, Rc<Expr>>,
    ins: &LiftedInstruction<'_, '_>,
) -> Result<Option<Rc<Expr>>>
```

- `Ok(None)` 表示所有可达出口均为自然顺序执行。包括空 P-code 的 NOP。
- `Ok(Some(expr))` 表示本条指令产生显式控制转移。目标可以是常量、符号值或条件表达式。即使显式目标等于下一条指令地址，也保留这次转移。
- `Err` 说明哪条机器指令的哪个 P-code 操作不能可靠建模。建议错误中包含 VA、操作索引和 opcode。若沿用项目出错即停止的约定，失败后的状态不得继续使用。此接口不承诺失败回滚。

通过 `ins.decoded.spec()` 取得寄存器、地址空间与 userop 元数据，通过 `address()` 和 `next_address()` 取得机器指令位置。只解释 `ins.pcode.ops`，因为 `ins.decoded.pcode_ops()` 会重新生成标准语义，丢掉项目对 JMP 和 CALL 的改写。

对于当前 x64 约定，显式写入 `RIP` 的特殊 Lift 返回本次写入的表达式，普通分支也返回求值后的目标。顺序执行时由调用者使用顺序地址，不读取上一次留下的 `RIP` 推断当前指令发生跳转。若需要让每步执行后的 `RIP` 都代表下一条指令，必须统一规定顺序指令也写入 `next_address()`。本文建议默认只记录 IR 的显式写入，普通控制转移通过返回值报告。

## 表达式和状态

Miasm 用 `ExprInt`、`ExprId`、`ExprOp`、`ExprSlice`、`ExprCompose`、`ExprCond` 和 `ExprMem` 表达值，再由 [SymbolicExecutionEngine](https://github.com/cea-sec/miasm/blob/master/miasm/ir/symbexec.py) 读写状态。FFDec 可复用现有 `Opcode` 表示纯运算，直接执行 [LiftedInstruction](../engine/src/pcode.rs)，无需添加另一套指令 IR 或构造函数级 SSA。

建议的 `Expr` 是带宽度的不可变表达式。共享同一计算结果时使用 `Rc<Expr>`。共享引用不会自动合并独立创建的等价表达式，化简时仍需比较结构。无需把表达式文本作为键。

| 表达式 | 含义和约束 |
| --- | --- |
| `Const(value, bits)` | 定宽位向量，值按模 2ⁿ 归一化。中间结果可超过 64 位。 |
| `Input(root)` | 入口时某个寄存器的值。后续改写这个寄存器不会改动已经引用它的表达式。 |
| `Op(opcode, args, bits)` | 纯运算和扩展。操作码保留有符号与无符号的区别。 |
| `Extract(x, lo, bits)`、`Concat(high, low)` | 读取子寄存器和组合部分写入，切片下标从最低位起算。 |
| `Ite(cond, yes, no)` | 条件表达式，两臂类型一致。P-code 条件按非零为真解释。 |
| `InitialMem(space)`、`Store(mem, addr, byte)`、`Select(mem, addr)` | 某个空间的初始内容、写入后的内存和读出的字节。内存表达式与位向量分开校验类型。 |

建议让 `VM_CONTEXT` 只持有一个 `state_map`，键区分寄存器根位置与内存空间。内存项的值是当前内存表达式的根。每次写入都从上一个根生成新值，先前的读取仍引用读取当时的内存。

```rust
pub(crate) enum StateKey {
    Register(Varnode),
    Memory(sleigh::SpaceId),
}

#[allow(non_camel_case_types)]
pub(crate) struct VM_CONTEXT {
    pub(crate) state_map: HashMap<StateKey, Rc<Expr>>,
}
```

这里的 `Register` 包括 FLAGS 等寄存器。只有地址已确定的 `Varnode` 无法直接表示 `Mem[RSP₀ - 8]`，因此建议按空间保存内存根。若必须保留 `HashMap<Varnode, ...>` 作为唯一键类型，需要另外约定符号地址内存的出处，不能把表达式哈希截成 `u64` 当地址。

**读取即取值。** 假设初始 `RAX = A₀`，执行 `RBX = RAX`、`RAX = 5`，最终必须得到 `RBX = A₀`。第一次赋值时将当时的表达式写入 RBX，后续读取 RBX 不再对 A₀ 做一次当前寄存器查表。未写过的同一入口位置每次读取应得到相同的符号身份。

**寄存器重叠。** 对常规寄存器使用现有规范的 `enclosing_register`、`register_varnode` 取得完整寄存器及字节偏移。写 AL 时保留 RAX 的高 56 位，写 AH 时替换第 8 到 15 位。写 EAX 导致的高位清零按 SLEIGH 产生的扩展操作执行。特殊重叠或跨寄存器区间必须从相同底层字节重组。若某架构无法用互不重叠的根覆盖，就将该寄存器空间统一按字节区间表示，不能同时维护根值和独立的别名值。

**临时量。** `unique` 在一次 `updateIns` 内按偏移和范围读写。下一条机器指令重新建立临时环境。跨指令保存的表达式已替换为实际输入，不能包含待查表的裸 `unique` 编号。读取未定义临时量应报告错误，避免和合法的入口符号混淆。

## 执行语义和内存

[Miasm 的 AssignBlock](https://github.com/cea-sec/miasm/blob/master/miasm/ir/symbexec.py#L915-L958) 会先计算一组右值，再一起写回。Ghidra 的 [raw P-code](https://ghidra.re/ghidra_docs/languages/html/pcoderef.html) 由有序操作组成。每步先读取该操作所需的所有输入，再写回结果，下一步立即可见。执行位置由当前操作索引控制。

| 操作 | 处理方式 |
| --- | --- |
| COPY、整数、位运算、比较、进借位、布尔 | 从当前状态取值，按原 opcode 和输出位宽构造或折叠表达式。比较结果遵守输出字节宽度。区分有符号移位、符号扩展和无符号运算。 |
| PIECE、SUBPIECE | 前者按高低顺序拼接。后者的偏移单位为字节，从最低有效端截取。 |
| LOAD、STORE | 按第一个输入指定的空间取内存根，第二个输入是地址表达式，依空间 word size 转成字节地址。LOAD 宽度取输出，STORE 宽度取第三个输入。 |
| BRANCH、CBRANCH | 常量空间目标按有符号 P-code 相对偏移处理，基准是当前操作索引。机器地址空间的直接目标取地址本身。 |
| BRANCHIND、CALL、CALLIND、RETURN | 直接目标使用地址，间接目标读取输入表达式。执行已有的栈和寄存器操作，不能额外模拟一次机器 CALL 或 RET。 |
| 浮点、CALLOTHER、特殊操作 | 浮点按目标格式和舍入规则解释。userop 通过规范名解析，必须知道其副作用才可执行。缺少语义时明确报告，不能用无副作用的普通表达式代替。 |

带符号条件的指令内分支要沿各自的操作索引执行，并在汇合处用 `Ite` 表示受影响的值与内存。若一侧提前离开指令，则分别保留其出口目标和状态。对指令内回边，具体条件可按语义重复执行。符号循环若无法得到可靠摘要，应明确表达未解决，不能假设循环只执行一次。跨机器指令的路径选择、合并及循环探索由上层另行决定。参见 [Ghidra 操作参考](https://ghidra.re/ghidra_docs/languages/html/pcodedescription.html)。

**内存别名是方案的关键取舍。** [Miasm MemSparse](https://github.com/cea-sec/miasm/blob/master/miasm/ir/symbexec.py#L425-L548) 将地址拆为符号基址与整数偏移，按字节处理重叠。它对固定栈偏移很有效。对于两个未知基址 P、Q，单凭表达式不同不能证明两者指向不同位置。建议 FFDec 以有序 Store/Select 表达式作为内存语义，尽早化简可以证明的同址或异址读写。

```text
M₁ = Store(M₀, P, 0x42)
Select(M₁, P)     → 0x42
Select(M₁, P + 1) → Select(M₀, P + 1)
Select(M₁, Q)     → Ite(Q == P, 0x42, Select(M₀, Q))
```

对不确定别名可保留未展开的 `Select(Store(...), Q)`，避免不断展开条件表达式。代价是长写入链上的读取可能需要回溯多次。多字节操作按端序拆分与重组，直接访问 ram 的 Varnode 与间接 LOAD/STORE 共用同一空间。初始内存由调用者的初始条件决定。只有确认某地址的内存内容与文件映射一致时才使用 PE 字节，需要考虑重定位、零填充与运行时写入。未知字节保留为初始内存读取。

## 单步推演与状态查询

以地址 `0x1400018d0` 的 `call rsp` 为例，长度为 2。按项目已验证的特殊 Lift 顺序，预期符号结果如下。表中 M₀ 是调用前的内存，Store64 是连续八个小端字节写入的简写。

| 输入 P-code | 本步结果 |
| --- | --- |
| `u0 = RSP` | `u0 = S₀` |
| `u8 = #0x1400018d2` | `u8 = 0x1400018d2` |
| `RSP = RSP - #0x8` | `RSP = S₀ - 8` |
| `*(ram,RSP) = u8` | `M₁ = Store64(M₀, S₀ - 8, 0x1400018d2)` |
| `RIP = u0` | `RIP = S₀`，返回 `Some(S₀)` |

下一条指令若从当前 RSP 读取 8 字节，应直接得到常量 `0x1400018d2`。即使下一条指令也分配了 `u0`，它也不能改变上一条指令写入的 RIP。改成 `call [rsp]` 时目标应为 `Load64(M₀, S₀)`，这里必须引用写入前的内存。

为了达到 Miasm 的可观察性，建议支持三类只读操作。查询某个 Varnode 的当前表达式，按符号地址读取指定宽度的内存，以及按入口符号对比显示已变更的寄存器与内存写入。它们与执行器复用同一套读取语义。查询不插入新状态，显示时才根据 SLEIGH 规范解析寄存器名称。已有 `format_pcode` 显示单条 IR，符号状态显示的是跨指令代入并化简后的结果。

## 化简、求解与纯 Rust 边界

构造表达式时执行局部化简，保证输出位宽与原运算一致。对整数可做常量折叠、交换项规范化、同宽的 `x ^ x → 0`、`(x - 8) + 8 → x`、切片与拼接消去、同址内存读写消去和相同分支合并。只有共享同一初始符号或同一内存版本的等价子式才能抵消。浮点、异常、除零和超位宽移位需遵守各自语义。不能把宿主 Rust 的溢出行为直接当作目标机语义。

建议分开看待三种能力。

| 能力 | Rust 实现建议 | 限制 |
| --- | --- | --- |
| 符号传播、化简、状态查询 | 直接读 P-code，使用不可变表达式。定宽常量可用纯 Rust 多字整数配合位宽掩码，或评估 [num-bigint](https://github.com/rust-num/num-bigint) | 任意精度整数仍需要显式处理位宽和有符号解释 |
| 条件判断、等价性证明 | 先用恒等式。需要证明时，把有限位向量条件按位转换成布尔公式，再交给 Rust SAT 求解器，如 [Varisat](https://github.com/jix/varisat) | SAT 库不自带位向量、数组与浮点语义。没有可靠编码的查询应返回未知 |
| 路径探索 | `explore_cfg` 根据目标表达式及路径条件决定是否分叉。不同路径的写入必须隔离，未改动的不可变表达式可以共享 | 现有 `ContextDatabase` 是解码上下文。涉及路径相关解码时，分支间同样需要隔离解码效果，具体归属需单独确定 |

对于条件 C 和已有路径约束 Φ，只有证明 `Φ ∧ ¬C` 不可满足，且 Φ 本身可满足，才可认定 C 必真。反向同理。两个方向都可满足时，保留条件及两侧目标。求解结果未知时不能擅自选边。求解器无需参与每一次 `updateIns`。需要证明含内存的条件时，必须保留同一空间同一地址的读值一致性及写入顺序。

此处“纯 Rust”指从 `LiftedInstruction` 到符号状态、表达式化简和可选求解的实现。现有反汇编使用 [Capstone C 绑定](https://docs.rs/capstone-sys/latest/capstone_sys/)，如果要求整个 FFDec 都没有原生依赖，还需要另行决定反汇编方案。本文没有引入新依赖。

## 验收与待定决策

建议在固定入口符号下同时检查最终表达式和具体代入结果。对支持的指令，用同一初始值比较 Rust 符号结果的具体化与 Ghidra 的具体执行结果。比较特殊 Lift 时，控制转移以原指令的实际目标为准，不能要求改写后仍含 CALL 或 BRANCH。

| 用例 | 应验证的结果 |
| --- | --- |
| `RBX = RAX` 后覆盖 RAX | RBX 保持原始 A₀，连续查询不改变状态 |
| 写 AL、AH，再读 AX、RAX | 未覆盖位不变，各别名读取一致 |
| 先写 32 位 `0x11223344`，再向偏移 1 写 `0xaa` | 小端读回 `0x1122aa44` |
| 两次读取未修改的同一符号地址 | 读取表达式等价。中间若有可能别名的写入，不能无条件复用旧值 |
| 连续两条指令都用 unique 偏移 0 | 两次临时值相互隔离 |
| 特殊 JMP、直接 CALL、`call rsp`、`call [rsp]` | 目标和返回地址准确，CALL 只压栈一次 |
| P-code 内部条件跳转、外部条件跳转 | 指令内偏移不被当作机器 VA，受条件控制的写入不能无条件生效 |
| 指令的行为依赖未建模 userop | 报告 VA、操作索引和 userop 名称，不返回虚假的顺序成功 |

独立执行器与 `VM_CONTEXT` 的分工已确定。落地前还需要确定状态键与表达式表示、`lift_instruction` 的返回值，以及控制转移结果的表示。上面的推荐组合保留现有 P-code 类型，额外成本主要来自符号内存写入链和条件表达式的增长。

## 源码对照

- [Miasm 表达式](https://github.com/cea-sec/miasm/blob/master/miasm/expression/expression.py) 与 [化简规则](https://github.com/cea-sec/miasm/blob/master/miasm/expression/simplifications.py) 可用于核对位宽、切片、组合与条件表达式。
- [Ghidra PcodeExecutor](https://github.com/NationalSecurityAgency/ghidra/blob/master/Ghidra/Framework/Emulation/src/main/java/ghidra/pcode/exec/PcodeExecutor.java) 可用于核对执行顺序、地址空间和内部跳转。此次也核对了本机 12.2 源码中的 `PcodeArithmetic.java` 与 `PcodeExecutorStatePiece.java`。
- [FFDec 当前的 P-code 文本输出](../engine/src/pcode/text.rs) 仅用于检查可读性，验收应直接对照表达式和状态。
