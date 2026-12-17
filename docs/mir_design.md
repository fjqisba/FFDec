# FFDec 中层语义 IR 详细设计

初稿：2026-12-16。设计更新：2026-12-17。关联：[总体架构](ir_architecture.md)。

测试状态更新（2026-12-16）：既有测试和历史实验已按用户要求删除。本文保留原设计与历史验收背景，后续测试组织、证据等级和重建顺序以 [测试架构方案](testing_strategy.md) 为准；测试删除不代表撤销语义正确性要求。

**本轮实现：先保留整值，再恢复变量。** `MirFunction` 导入按写入边界划分私有槽，优化时逐边检查整值 Phi，HIR 按活跃性复用变量并内联单次使用的纯运算。没有数据 Phi 的直线函数同样受益。

第 2 节记录源码现状，其余章节描述目标规范，不能把示例当作已有 API 或验收结果。本轮新增 [区间标量化](#65-区间标量化与整值保留)、[跨边整值恢复](#75-跨边整值恢复)、[变量恢复](#141-从-ssa-值恢复局部变量) 和 [验收顺序](#153-标量化与变量恢复的验收顺序)。

快速阅读：[类型](#3-类型常量与目标布局) · [数据结构](#4-核心数据结构和所有权) · [指令](#5-指令分类与精确语义) · [内存](#6-内存state-与槽标量化) · [控制流](#7-控制流phi-和异常边) · [Pass](#10-分析pass-接口和调度) · [示例](#12-文本-mir-示例) · [实施](#15-落地位置与迁移顺序)。

## 1. 边界与设计决策

### 1.1 MIR 是什么

MIR 是 FFDec 自有的、带类型的、基于基本块和显式 SSA 的程序语义图。它位于标准 P-code/Handler 前端与结构化 HIR 之间，不依赖 LLVM，也不复刻 Ghidra HighFunction。

同一种 MIR 承载普通机器码、VMP 解虚拟化结果，以及 OLLVM 平坦化等尚未消除的控制流。MIR 不包含 while/for 等结构化节点；这些属于 HIR。

### 1.2 已选定的设计

| 议题 | 本文选择 | 直接影响 |
|---|---|---|
| SSA 合流 | 显式 Phi，输入按 EdgeId 绑定 | 不同时维护块参数另一套表示 |
| 数据表示 | 函数所有的 arena + 稳定 ID | 不以 Rc 指针或机器地址充当值身份 |
| 整数 | 任意正位宽 Bits，符号性由操作指定 | b1 是条件；b8 是字节；不受现有 u128 限制 |
| 指针 | 地址是 Bits，访存显式携带地址空间 | 不引入未经证明的 C 指针 provenance 或 inbounds 语义 |
| 副作用 | 单一 State SSA 链 | 内存、调用、异常顺序、I/O 等统一排序；暂不按对象分裂状态链 |
| 真实内存 | 显式 Load/Store，不能藏在纯表达式中 | 别名与加载消除有确定的依赖对象 |
| 存储槽 | 前端构造期的存储身份，完成 SSA 后消失 | 私有槽不是最终变量名，也不是通用内存空间 |
| 未知跳转 | 显式 residual 边与目标表达式 | 已观测目标集合不能冒充完备 CFG |
| 异常 | 有副作用操作可异常退出；局部处理用 Invoke | 不引入 LLVM poison，不把分析失败变成程序异常 |
| 多结果 | 一条指令可定义多个 ValueId | 宽乘除、进位、调用与 State 无需伪造 tuple 寄存器 |
| 高级语义 | 保留 Carry、Rotate、Funnel、DivRem 等精确定义 | 不为复用 P-code 而提前拆散已恢复的信息 |
| 输出 | 可读文本 MIR + HIR lowering | 文本是诊断格式，本设计不新增持久化/反序列化协议 |

### 1.3 输入与正确性假设

- 当前回归重点是 Windows x64 和已有 VMP 样本；类型、地址空间和端序不写死为 x64。
- 输入函数必须携带实际入口绑定和可观察输出契约。已知签名可采用 ABI 参数；签名不明时保留明确命名的机器寄存器 live-in/live-out，不能猜参数数量。
- 初始内存来自运行环境，不是默认全零。映像常量折叠必须排除重定位、加载器写入和其他潜在写入。
- 当前默认分析模型是顺序线程执行。volatile、原子和同步事件显式保留；没有并发证明时不进行跨线程假设下的加载合并或重排。
- 不将观察不到的执行状态自动认为不可达。未知指令、缺失目标、缺失异常语义都产生明确的不完整原因。
- 所有优化同时维护正常结果、内存/调用事件与异常行为；仅验证 EAX 相同不足以声明整函数等价。

## 2. 当前源码到设计的差距

当前 [主流程](../engine/src/main.rs) 为 `lift_mir → optimize → lower_hir → to_c`。普通的 Handler 摘要作为导入输入，未分类的 guards 会令导入明确失败。自研 MIR 已接管跨块值传递，不需要从 LLVM 输出逆推变量。

| 当前实现 | 已有能力 | MIR 需要补齐的内容 |
|---|---|---|
| [pcode.rs](../engine/src/pcode.rs) | 标准 Opcode/Varnode、SLEIGH 解码 | 指令内控制流正规化，机器状态到 SSA 的绑定 |
| [Expr](../engine/src/symbolic/expr.rs) | 定宽 DAG、Extract/Concat/Ite、化简 | 显式定义使用、跨块 Phi、严格区分纯值与加载 |
| [HandlerIr](../engine/src/pcode_function/handler_lift.rs) | inputs、块出口 writes、guards、五类终结指令 | 副作用顺序、多出口契约、稳定块/边 ID、SSA |
| [storage.rs](../engine/src/symbolic/storage.rs) | 字节覆盖、别名条件、同基址范围 | 存储身份与 SSA 值分离，通用内存状态链 |
| [jcc.rs](../engine/src/pcode_function/handler_lift/jcc.rs) | VIP 表达式证明、跨块源追踪 | 以 DefUse/Phi 为输入的比较和目标恢复 |
| [switch.rs](../engine/src/pcode_function/handler_lift/switch.rs) | 表项映射、边界和 default 槽安全检查 | SSA/副作用条件下的通用 switch 恢复 |
| [MIR 容器](../engine/src/mir.rs) 与 [类型](../engine/src/mir/types.rs) | Bits/State、稳定 ID、Phi/Pure、五类终结指令 | Effect、多结果语义、异常边与完整契约 |
| [导入](../engine/src/mir/import.rs) | 区间活跃性、按支配边界放置数据 Phi、按 EdgeId 回填、独立 State Phi | 通用真实内存、异常和调用 |
| [优化](../engine/src/mir/passes.rs) | 整值 Phi 重组、平凡 Phi、块内公共子式、纯值化简、返回值 MBA、死代码清理 | 效果依赖 |
| [校验](../engine/src/mir/verify.rs) 与 [解释执行](../engine/src/mir/interpret.rs) | 支配、边、类型校验；按入边同时更新数据 Phi | 当前执行器跳过 State，尚不能验证访存、调用与异常轨迹 |
| [HIR](../engine/src/hir.rs) | Label/Goto、If、Switch、并行复制调度、[变量分组](../engine/src/hir/variables.rs)、表达式内联 | 循环结构化；当前 C 输出上限为 64 位 |

必须保留的区别：Expr::Memory 在原符号执行器中表示未被当前路径写过的初始内存；Handler Lift 又用它表示块入口槽读取。MIR 导入必须由所属上下文解释，不能仅按表达式结构相等合并。

现有 Handler Lift 会拒绝外部写入，Return 只投影指定宽度的整数结果。这些是当前能力边界，不是 MIR 的永久约束。

## 3. 类型、常量与目标布局

### 3.1 语义类型

```rust
enum MirType {
    Bits(NonZeroU32),
    Float(FloatFormat),
    Vector { lanes: NonZeroU32, element: ScalarType },
    State,
    Fault,
}
enum ScalarType { Bits(NonZeroU32), Float(FloatFormat) }
enum FloatFormat { Binary16, Binary32, Binary64, X87Ext80, Binary128 }
```

- Bits(N) 表示 N 位比特串，取值范围 0..2^N−1。signed/unsigned 是操作解释，不是两种 Bits 类型。
- Bits(1) 是唯一的条件类型。前端将 P-code 的字节布尔值显式转成比较或截断；只有已知范围为 0/1 时才能按布尔值直接转换。
- Float 常量保留原始编码，包括 NaN payload、带符号零。浮点计算默认具有 FP 环境效果，见第 5 节。
- Vector 是固定 lane 数的同构值，不是源语言数组。State/Fault 不能作为 lane。
- State 是不可比较、不可算术、不可存入目标内存的语义 token，不占目标栈或寄存器。
- Fault 是异常边传递的不可算术句柄；异常码等需要通过显式 FaultInfo 操作提取。
- 没有 Void 和 Tuple 值。无返回值用空结果列表，多返回值用多个 ValueId。

### 3.2 常量

```rust
struct BitConst { width: NonZeroU32, words: Box<[u64]> }
enum Constant { Bits(BitConst), Float { format: FloatFormat, bits: BitConst }, Vector(Vec<Constant>) }
```

words 按低 limb 在前存储，长度为 ceil(width/64)，最高 limb 未使用位必须清零。目标内存端序与 limb 顺序无关。不允许 State/Fault 常量。构造器按模 2^N 规范化，解析错误与宽度不匹配显式报告。

目前 Expr 的 u128 路径可用于不超过 128 位的化简和证明；更宽的合法 MIR 不能截断交给它。未支持的大位宽运算应报告具体实现缺口，不能产出错误常量。

### 3.3 TargetLayout 与对象

TargetLayout 定义架构标识、每个 AddressSpaceId 的地址位宽、字节序、可寻址单元大小，以及调用约定标识。MIR Load/Store 的地址统一以字节计；SLEIGH 非字节地址空间的缩放在前端显式完成。

对象描述为 ObjectId、类别（Stack/Global/Heap/Imported）、地址空间、可选字节长度、已知对齐和来源。ObjectAddr 生成对应空间宽度的 Bits 地址。

ObjectId 只是被发现的对象身份：不同 ObjectId 不自动推出不别名，除非对象分配或地址范围已经证明互斥。源语言 pointee 类型放在类型恢复分析中，不能改变 Bits 的运算语义。

## 4. 核心数据结构和所有权

以下是字段级结构草案；表中补充类型按对应小节定义。u32 ID 必须检查耗尽，不能回绕。

```rust
struct MirFunction {
    name: String,
    layout: TargetLayout,
    contract: FunctionContract,
    entry: BlockId,
    blocks: Vec<Option<Block>>,
    edges: Vec<Option<Edge>>,
    insts: Vec<Option<Inst>>,
    values: Vec<Option<Value>>,
    objects: Vec<Object>,
    revision: u64,
}
struct Block {
    phis: Vec<InstId>,
    body: Vec<InstId>,
    terminator: Terminator,
    origins: OriginSet,
}
struct Edge { from: BlockId, to: BlockId }
struct Inst { kind: InstKind, results: Vec<ValueId>, origins: OriginSet }
struct Value { ty: MirType, def: ValueDef }
enum ValueDef {
    Parameter(u32),
    Constant(Constant),
    Instruction { inst: InstId, result: u32 },
    EdgeResult { edge: EdgeId, result: u32 },
}
enum InstKind {
    Phi { incoming: Vec<(EdgeId, ValueId)> },
    Pure { op: PureOp, args: Vec<ValueId> },
    Effect { op: EffectOp, state: ValueId, args: Vec<ValueId> },
}
```

### 4.1 唯一状态来源

- MirFunction 拥有 MIR 内容，ID 仅在本函数内有效。删除使用 tombstone，不复用 ID；显式压缩如未来需要，必须返回完整重映射。
- Block 保存指令的执行顺序；Inst 不再复制 parent 字段，指令归属由分析构建。
- Edge 表保存唯一的 from/to；Terminator 引用 EdgeId，不再复制目标 BlockId。前驱列表和后继列表均由边及终结指令推导，不持久维护两套。
- ValueDef 是定义来源；Inst.results 是反向索引，Verifier 必须验证二者一一对应，不能独立编辑。
- 常量是 ValueDef，不占块内执行位置。构造器可按值复用常量，但不要求对全部指令全局 hash-cons。
- OriginSet 是内联去重来源集合：机器地址及 P-code 序号、可选 (VIP,RIP)、前端生成原因。它用于定位，不参与值相等或块身份。
- 不在 MirFunction 中保存 VM_CONTEXT、原路径约束或第二套 StateKey 状态表。前端临时映射构造完成即释放。

### 4.2 FunctionContract

FunctionContract 包含 inputs、outputs、调用约定和异常出口约定。每个输入/输出写明类型、角色（ABI 参数、机器 live-in/live-out、State）和可选原始存储位置。未知签名采用机器契约，不伪造 C 签名。

入口包含且仅包含一个 State 参数；每个正常 Return 必须交出最后的 State。返回地址、RSP、非易失寄存器等是否属于契约必须显式记录。当前只有 EAX/RAX 的结果契约只能声明相应的局部验证范围。

### 4.3 构造与变换接口

```rust
emit_pure(block, op, args) -> Result<Vec<ValueId>>
emit_effect(block, op, state, args) -> Result<Vec<ValueId>>
insert_phi(block, ty) -> Result<(InstId, ValueId)>
set_phi_inputs(phi, incoming) -> Result<()>
set_terminator(block, terminator) -> Result<()>
replace_uses(old, new) -> Result<()>
erase_inst(inst) -> Result<()>
split_edge(edge) -> Result<BlockId>
verify(function) -> Result<()>
```

只有这些编辑入口更新双向索引、revision 和变更集。结果类型由 opcode 契约推导；调用者不能随意给 Add 指定不同宽度结果。Phi 构造期可暂时缺输入，但不能作为完成的 MIR 交给 Pass。

## 5. 指令分类与精确语义

MIR 指令分为 Phi、Pure、Effect 三类，控制流终结指令另列。Pure 必须确定、无异常、无内存观察；不能把“目前没有发现副作用”当作 Pure 的理由。

### 5.1 PureOp：整数和位操作

下表 N/M 是正位宽。除特殊说明，二元整数操作的两输入和结果均为 bN。

| 操作 | 输入 → 输出 | 语义与限制 |
|---|---|---|
| Copy | T → T | T 为数据类型；State/Fault 不允许 |
| Add/Sub/Mul/Neg | bN → bN（按操作元数） | 模 2^N；没有 nsw/nuw 等假定 |
| And/Or/Xor/Not | bN → bN | 逐位计算 |
| ICmp(Eq/Ne/Ult/Ule/Slt/Sle) | bN,bN → b1 | 有符号比较按补码解释；大于形式交换操作数规范化 |
| Select | b1,T,T → T | 选择已求得的数据值；不携带条件执行语义 |
| ZExt/SExt | bN → bM，M>N | 零扩展/符号扩展 |
| Trunc | bN → bM，M<N | 取最低 M 位 |
| Extract(offset,width) | bN → bM | offset 以低位 bit 0 为基准，0≤offset 且 offset+M≤N |
| Insert(offset) | bN,bM → bN | 只覆盖目标对应的 M 位，不是整值赋值 |
| Concat | bN,bM → b(N+M) | 第一个输入为高位，第二个为低位 |
| Shl/LShr | bN,bM → bN | count 为完整无符号整数；count≥N 时结果为零 |
| AShr | bN,bM → bN | 补符号；count≥N 时为全符号位 |
| RotL/RotR | bN,bM → bN | count mod N |
| FunnelL/FunnelR | bN,bN,bM → bN | c=count mod N；左取 concat(a,b)<<c 的高 N 位，右取 concat(a,b)>>c 的低 N 位 |
| PopCount | bN → bN | 置位数，结果零扩展到 N 位 |
| Clz/Ctz | bN → bN | 零输入结果为 N，不含未定义值 |
| ByteSwap | bN → bN | N 为 8 的倍数，反转字节顺序 |
| BitReverse | bN → bN | 反转 N 个 bit |
| AddCarry/SubBorrow | bN,bN,b1 → bN,b1,b1 | 返回结果、无符号进/借位、有符号溢出；均由数学和/差定义 |
| WideMul(U/S) | bN,bN → bN,bN | 返回 low,high，拼接为精确 2N 位乘积 |
| Bitcast | Bits/Float/Vector → 等总位宽数据类型 | 只重解释编码，非数值转换 |
| ObjectAddr(object) | 无 → bA | 在运行环境中读取固定对象基地址；地址与内容无关 |
| FaultInfo(field) | Fault → bN | 读取已捕获异常的码/地址等已定义字段 |

AddCarry 的 carry 是数学无符号和≥2^N，SubBorrow 的 borrow 是无符号 a<b+borrow_in；signed overflow 是符号解释的数学结果超出 [−2^(N−1),2^(N−1)−1]。AF/PF 等其他标志按定义另算，不能冒充 carry 或 overflow。

前端必须保留 x86 的 count & 31/63 等规则，MIR 普通 Shift 不自动添加掩码。SHLD/SHRD 只有在计数域与定义一致时才能转为 Funnel；例如 16 位操作数但计数按 31 掩码时，不能擅自按 16 取模。

Select 不保证未选中分支里的指令不执行。对带异常、调用或加载的表达式，必须保留 CFG 分支或原效果位置，不能移入 Select 的纯操作数树。

### 5.2 向量 PureOp

BuildVector、ExtractLane、InsertLane、Shuffle，以及 LaneMap(op) 表达固定 lane 操作。lane 索引和 Shuffle mask 在这些操作中是常量且必须在范围内；动态索引先显式判界并用控制流表达。

LaneMap 只允许上表中总定义、无副作用的整数操作，比较返回 vector<b1>；位宽改变和每 lane 多结果的规则按 descriptor 固定。浮点 lane 计算通过有 FP 效果的操作表达。不能按宿主 SIMD 的异常或饱和规则猜测目标语义。

### 5.3 EffectOp：状态顺序和异常

所有 Effect 输入当前 State，结果列表中最后一个值为新 State；表中只列数据输入/结果。State 包含可观察内存、外部事件、FP 环境和非确定事件的时序，CPU 通用寄存器仍是普通 SSA 值。

| 操作 | 数据输入 → 数据结果 | 必须携带的参数 |
|---|---|---|
| Load | address → value | space、数据类型、AccessMode、目标对齐要求 |
| Store | address,value → 无 | space、AccessMode、目标对齐要求 |
| DivRem | numerator,divisor → quotient,remainder | U/S、quotient_bits、故障策略 |
| Check | b1 → 无 | 已确认的程序异常种类，不接受“分析范围不足” |
| Call | callee,args/live-ins → results/live-outs | CallSite 与已验证的调用摘要 |
| Nondet | 无 → 数据值 | 架构未定义值的原因与产生点 |
| FpCompute | operands → 浮点/整数结果 | 精确操作、格式、舍入/目标 FP 环境规则 |
| AtomicRmw/CmpXchg/Fence | 按操作 → 原值/成功位等 | 空间、宽度、原子性、内存序、scope |
| Intrinsic | 明确输入 → 明确结果 | 已登记 SemanticId 与精确 descriptor |
| OpaqueEffect | 显式 live-ins → 显式 live-outs | 原始机器片段或 userop 身份；未知效果必须保留 |

每种操作的异常行为由 descriptor 决定，不用调用者可任意设定的 is_pure/may_trap 布尔值覆盖事实。普通 Effect 若发生异常，当前块后续指令不执行，异常及当时 State 从函数异常出口传播；有局部异常后继时必须用 Invoke。

DivRem 使用数学整数求商（有符号向零取整）和余数 r=n−q*d。除数零、商不适配 quotient_bits 时按指定目标故障策略退出；remainder 位宽为 divisor 位宽，signed 模式余数符号随 numerator。支持 N 位或 2N 位被除数，不需要用宿主 i128 溢出来近似。x86 DIV/IDIV 的前端选择对应 divide-error 故障，不能把其他目标未定义行为直接标成同一种异常。

Check false 产生指定程序异常，true 只传递状态。检查必须留在原效果位置；不能将循环内或分支内检查无条件提升到入口。

Nondet 每次动态执行定义一个新的未知但固定的数据值；同次定义的多次使用相同，循环再次执行可不同。不能 CSE 两个 Nondet；它不等于求解器返回 Unknown，也不等于“缺失内存默认值”。

FP 默认读写目标 FP 控制/状态并保持异常规则，不采用 fast-math。尚未实现精确解释的浮点、原子或 Intrinsic 必须保留其节点并报告 UnsupportedSemantic，不能在解释器里用宿主近似值判定验证通过。

OpaqueEffect 是明确的分析边界，不是空操作。Call/Intrinsic 的具体副作用未知时，摘要按未知处理，禁止优化穿越；验证器没有其语义时报告不完整，不能随机生成输出后宣称等价。

### 5.4 操作编码与 descriptor

语义表中的操作不直接沿用外部 sleigh::Opcode。采用下列封闭操作族，参数携带立即数、类型和静态语义，运行时值统一放在 InstKind 的 args 中：

```rust
enum PureOp {
    Copy, Add, Sub, Mul, Neg, And, Or, Xor, Not,
    ICmp(IntPredicate), Select,
    ZExt { bits: NonZeroU32 }, SExt { bits: NonZeroU32 }, Trunc { bits: NonZeroU32 },
    Extract { offset: u32, bits: NonZeroU32 }, Insert { offset: u32 }, Concat,
    Shl, LShr, AShr, RotL, RotR, FunnelL, FunnelR,
    PopCount, Clz, Ctz, ByteSwap, BitReverse,
    AddCarry, SubBorrow, WideMul(Signedness),
    Bitcast(MirType), ObjectAddr(ObjectId), FaultInfo(FaultField),
    BuildVector { lanes: NonZeroU32, element: ScalarType },
    ExtractLane { lane: u32 }, InsertLane { lane: u32 },
    Shuffle { lanes: Vec<u32> }, LaneMap(LaneOp),
}
enum IntPredicate { Eq, Ne, Ult, Ule, Slt, Sle }
enum Signedness { Unsigned, Signed }
enum EffectOp {
    Load(AccessDesc), Store(AccessDesc),
    DivRem { signed: Signedness, quotient_bits: NonZeroU32, fault: DivideFault },
    Check(FaultKind), Call(CallSite), Nondet { ty: MirType, reason: UndefinedReason },
    FpCompute(FpDesc),
    AtomicRmw(AtomicDesc), CmpXchg(CmpXchgDesc), Fence(FenceDesc),
    Intrinsic(SemanticId), OpaqueEffect(OpaqueDesc),
}
struct AccessDesc {
    space: AddressSpaceId,
    ty: MirType,
    mode: AccessMode,
    required_alignment: NonZeroU32,
}
```

参数及结果采用以下固定规则，不能由调用点自行解释：

- PureOp 的 args 顺序与第 5.1 节一致；Subtract/Compare 为 lhs,rhs；Insert 为 base,piece；Select 为 condition,yes,no；Funnel 为 a,b,count。
- Shuffle 有两个同类型向量输入，mask 索引连接后的 lane 序列；每个索引必须小于 2*输入 lane 数，结果 lane 数为 mask 长度且非零。不引入“任意值 lane”特殊索引。
- LaneOp 是允许的标量整数操作及其立即参数，不包含递归 LaneMap 或任意 PureOp。单结果按 lane 合并，多结果如 AddCarry 按结果序号生成三个向量。
- Effect 的 state 不计入 args；Load 为 address，Store 为 address,value，DivRem 为 numerator,divisor，Check 为 condition。所有结果类型由 descriptor 推导，最后补 State。
- AccessDesc.ty 只允许可按整字节存储的数据类型。Ordinary/Volatile/Atomic 不改变数值宽度；普通 Load/Store 的 Atomic 模式只允许合法 load/store 内存序。
- AtomicRmw 的 args 为 address,value；CmpXchg 为 address,expected,desired，返回 old,success,State；success 为 b1。Fence 无数据参数。
- AtomicDesc/CmpXchgDesc 包含 space、Bits 位宽、目标对齐、操作种类、内存序与同步 scope。CmpXchg 分别记录成功/失败内存序与 weak/strong；失败序不得为 release/acq_rel，其他约束由目标 descriptor 校验。FenceDesc 包含目标 fence 种类、序与 scope。
- FpDesc 包含操作（Add/Sub/Mul/Div/Sqrt/Fma/Compare/Convert/Round）、输入/输出格式、比较谓词、目标 FP 规则 SemanticId 和舍入来源（环境或显式模式）。NaN、舍入、非规格化及异常行为由规则定义；不存在默认 fast-math。
- DivideFault 选择已确认的目标故障规则；目标未规定该行为时使用明确的架构未定义规则 SemanticId，不能直接借用 x86。Unknown 不是可执行的 DivideFault。
- Intrinsic 的 SemanticId 指向代码内登记的类型、效果和解释语义定义，不建立动态插件框架。OpaqueDesc 则保存原指令/userop、显式输入输出类型及未知效果范围。
- FaultKind/UndefinedReason/FaultField 是目标语义目录中的标识，必须能回溯到原指令或目标规则；字符串注释不决定语义。

descriptor 至少提供 `infer_results(args_types, layout)`、参数校验、正常/异常效果类别及解释执行分派。Verifier、解释器和打印器共享操作定义，优化器使用其语义；测试期望值不能调用同一解释函数生成。

### 5.5 异常与部分效果

异常不是全程序 UB，也不允许优化器推导任意值。效果操作的 descriptor 定义正常状态和异常状态；可能发生部分写入或部分外部事件的操作必须保留它们。

不能笼统假定 fault_state 等于输入 State。简单算术故障可以如此定义，但复杂指令、调用或设备操作需要对应语义。已捕获异常的机器寄存器恢复也必须由目标异常/展开规则显式绑定；不知道时保留边界并报告不足，不能伪造一个完整 handler 状态。

## 6. 内存、State 与槽标量化

### 6.1 状态链约束

```text
%v, !s1 = load !s0, %p
!s2 = store !s1, %q, %x
%w, !s3 = load !s2, %p
return %w, !s3
```

即使前后地址表达式相同，也不能忽略中间可能别名的写入。普通 Load 也产生新 State，以便直接保留故障与观察顺序；状态值不是“每次内存内容都变化”的声明。

- 非入口块恰有一个 State Phi，单前驱也保留，便于验证边状态；入口直接使用 State 参数，入口不允许回边，循环前增加实际入口块。
- 块内每个 Effect 消费最新 State，产生唯一下一 State；纯操作与 Phi 不改变 State。
- 普通终结指令向每条互斥后继传递同一个最新 State；Invoke 分别产生正常与异常边的 State。
- Return/Trap/Raise/ResidualExit/TailCall 均消费最新 State。
- State Phi 合并路径，不合并内存内容的字节表达式；具体 store-to-load 推导由内存分析完成。

将证明无故障、非 volatile 的 Load 转为已有值时，同时替换它的 State 输出为输入。删除私有死 Store 也须证明不会故障、不会被调用/异常处理观察；仅“函数不再读它”不是充分条件。

### 6.2 访存参数

AccessMode 分为 Ordinary、Volatile、Atomic（含 ordering/scope）。地址必须为该空间地址位宽的 Bits；读写宽度取数据类型的存储位宽，并要求为整字节。端序由空间决定。

目标指令的对齐要求是执行语义；分析推导的已知对齐是事实，两者不能合并成一个可随意增大的 alignment 假定。多字节访问的地址回绕、权限与故障由目标空间规则决定，不能未经证明拆成多个可能具有不同故障行为的 byte Load。

MMIO 和 volatile 保留访问次数及顺序。Atomic 使用目标定义的成功/失败内存序约束，CmpXchg 返回 old、success 和 State；不把自研的单线程解释执行当作并发等价证明。

### 6.3 存储身份及逃逸

前端构造期使用 StorageKey：RootRegister、PrivateSlot(owner,byte_offset,size)、MemoryAddress(space,address)。这不是另一种持久 IR，也不与 SSA 并行维护运行状态。

- P-code unique 是指令局部临时空间，作用域随原指令结束；当前 Handler Lift 借用 unique 表示的工作槽必须映射到 PrivateSlot(VmFrame,...)，不能混为一谈。
- 寄存器部分读写以根寄存器为边界处理。EAX 写入清高位由前端语义产生 ZExt，AH 写入产生 Insert；不能统一把所有窄写视为清零。
- 私有 VSP/工作槽、可证明不逃逸的栈区可标量化。栈地址传给未知调用、未知写入可能别名、动态索引范围未知时，保留真实内存操作。
- 动态地址本身不禁止 SSA，只是它指向的内存不能被任意当成独立变量。

### 6.4 重叠槽算法

1. 收集同一已证明存储对象内所有读写区间的起止字节，按这些端点划分互不重叠的 cell。
2. 每次读取由覆盖 cell 的 SSA 值按端序拼接、提取；每次部分写入拆分成各 cell 的新定义。
3. 对每个 cell 独立建立 Phi/版本；不是给每个历史 Varnode 各建一个互不关联变量。
4. cell 合并只在其定义、前驱选择及拼接关系兼容时进行。不能为了消除两个 32 位 PHI 而猜它们属于同一个 64 位变量。
5. 不可证明范围和别名的访问留在 State 内存链上；不要用枚举任意大下标集合替代内存语义。

例如先写 `[8,12)` 再写 `[9,10)`，分成 `[8,9)`、`[9,10)`、`[10,12)`，最后读 32 位时按端序重组，不能让窄写覆盖整个 32 位值。

### 6.5 区间标量化与整值保留

**目标：一个始终整写的 64 位计数器，即使某处分支只看低 32 位，跨回边也只携带一个 b64 值。** 只读切片不应迫使所有定义永久拆开。相反，只定义了低 32 位的路径绝不能凭空补出高 32 位。

入口是 [import.rs](../engine/src/mir/import.rs) 的 `lift_mir`。沿用现有 `HandlerIr.inputs`、`LiftedBlock.writes` 和终结式，替换函数内的 `Byte → ValueId` 临时环境。区间是导入期间的存储位置，不进入 `MirFunction`，不成为 HIR 的变量身份。

1. **确定对象和范围。** 对每个已证私有的对象分别收集入口绑定、出口写及其右值和终结式里的读。区间用对象内字节半开范围。当前 x64 中，虚拟栈按原 RSP 的有符号相对偏移排序，工作槽独立排序；用更宽的整数计算端点，不能把 `RSP-8` 和 `RSP+0` 之间误判为巨大空洞。真实地址回绕按目标布局处理，无法确定对象或范围就不能提升为私有槽。
2. **按写入边界保留整值。** 先按 §6.4 得到最细分区。移除仅来自读取的内部切点，条件是相邻片段在每一次定义（含入口）中都由同一次完整写覆盖或都不写，且每条需要读取的路径上整段都已定义。保留不同写入、空洞、对象边界及未能证明全宽定义处的切点。无需为未访问的空洞分配字节。
3. **按覆盖关系读写。** 完整读直接返回现有 ValueId，窄读发射 Extract；跨段只拼接与请求相交的切片。写覆盖多个区间时，右值只求一次，再从中提取各段。所有右值和终结式仍按 §9.3 读同一入口环境，最后一起安装出口定义。若同一摘要给出彼此重叠且无法确定先后的出口写，报告冲突，不能按容器遍历顺序覆盖。
4. **显式转换单位。** 对区间 `[a,b)` 内切片 `[p,q)`，位宽为 `8*(q-p)`；小端最低位偏移为 `8*(p-a)`，大端为 `8*(b-q)`。拼接始终为 `Concat(high, low)`。宽度与位偏移转换须检查溢出。当前 Handler 输入只按已知的小端布局导入。

| 同一对象的访问 | 导入结果 | 原因 |
|---|---|---|
| 入口、回边都写 `[0,8)`，读取全宽和 `[0,4)` | 一个 b64 定义，低半读用 Extract | 窄读不定义新版本 |
| 入口写 `[0,8)`，回边只写 `[0,4)` | 低半更新，高半沿用；按实际活跃性建 Phi | 不能给高半补零 |
| 写 `[8,12)` 后覆盖 `[9,10)`，再读全宽 | 小端示例：`0x11223344` 写入字节 `0xAB` 后为 `0x1122AB44` | 两侧仍取旧定义 |
| 两条路径分别只定义低半、高半，汇合读全宽 | 报告缺少定义的入边和区间 | 不能跨互斥路径拼成一个值 |

**活跃性与已定义性是两个问题。** 向后求“是否需要”用并集，向前求“是否必有定义”用交集。设 `Use[B]` 为读取块入口的区间，`Def[B]` 为该块完整写回的区间。对当前没有边上额外定义的 Handler 摘要：

```text
LiveOut[B] = union(LiveIn[S] for B -> S)
LiveIn[B]  = Use[B] ∪ (LiveOut[B] − Def[B])
MustIn[B]  = intersection(MustOut[P] for P -> B)
MustOut[B] = MustIn[B] ∪ Def[B]
```

只处理可达图。合成入口的 MustOut 固定为真实入口绑定，其余块的必定义集合从全集向下收敛，活跃集合从空集向上收敛。用细分区检查合并条件；合并后按实际选取的区间计算活跃性。若读取本身缺定义，报告块、入边、对象与缺失范围；若只是扩宽所需的额外字节缺定义，保留窄区间。循环必须包含入口和所有回边。

## 7. 控制流、Phi 和异常边

### 7.1 终结指令种类

```rust
enum Terminator {
    Jump { edge: EdgeId, state: ValueId },
    Branch { condition: ValueId, yes: EdgeId, no: EdgeId, state: ValueId },
    Switch { index: ValueId, cases: Vec<(BitConst, EdgeId)>, default: EdgeId, state: ValueId },
    Indirect { selectors: Vec<ValueId>, known: Vec<(Vec<BitConst>, EdgeId)>, residual: EdgeId, state: ValueId },
    Invoke { op: EffectOp, args: Vec<ValueId>, state: ValueId, normal: EdgeId, unwind: EdgeId },
    Return { values: Vec<ValueId>, state: ValueId },
    TailCall { site: CallSite, args: Vec<ValueId>, state: ValueId },
    Trap { kind: FaultKind, state: ValueId },
    Raise { fault: ValueId, state: ValueId },
    ResidualExit { reason: ResidualReason, selectors: Vec<ValueId>, live: Vec<ValueId>, state: ValueId },
}
```

- 每块必须恰有一个终结指令，不能隐含 fallthrough。
- Branch.condition 必须是 b1。所有 EdgeId 必须属于当前块，并且每个 arm 使用独立的 EdgeId，即使目的块相同。
- Switch 的 case 常量类型与 index 一致且互异，default 必须存在。允许 case 2、3 指向同一块，但 Phi 仍可区分两条边。
- Indirect 的 selectors 是已计算的目标选择键；普通间接地址是一项 bA，必须纳入的架构模式或上下文可作为其他比特串分量。known 的 key 长度、位宽必须逐项匹配且键唯一。
- 相同 VIP 对应不同 RIP 时，不能按 VIP 单独建立错误映射。能计算额外上下文时把它纳入 selector，否则相应目标保留为 residual。
- Indirect 表示尚未完全解析的选择，不允许只列 known 后将其他输入变成 Trap。residual 边必须进入能保留目标和 live-state 的 ResidualExit 块。
- Return.values 必须精确满足函数契约。TailCall 执行调用并直接转移其正常/异常结果，需核对 ABI 与结果契约，不能只把 Call+Jump 猜成尾调用。
- Trap 是已知程序故障，Raise 继续传播 Fault。ResidualExit 是分析边界，执行结果为 Incomplete，三者严格区分。
- 本设计没有通用 Unreachable 节点。证明不可达的块直接删除；无法证明的默认路径必须保留。

### 7.2 EdgeId 与 PHI

```text
%x = phi b32 [e_left: %a], [e_right: %b]
!s = phi state [e_left: !s1], [e_right: !s2]
```

Phi.incoming 必须恰好包含所有到达块的结构性入边一次。输入值应在对应前驱边上可用，结果定义于目标块入口。普通指令读取 Phi 结果，Phi 不在前驱中执行。

多个 Phi 的更新同时发生。解释器先按选中 EdgeId 求出全部 incoming，再安装全部结果；否则交换和循环回边会读到被提前覆盖的值。

单前驱数据 Phi 可消除，State Phi 按第 6 节保留。循环 Phi 只在所有非自身输入确为同一可用定义时消除；自环且无外部定义不能伪造成零或未初始化常量。

### 7.3 Invoke 与边结果

Invoke 执行一次 EffectOp，正常结果由 normal 边定义为 EdgeResult(normal,result_index)，异常结果由 unwind 边定义为 EdgeResult(unwind,result_index)。

- 正常边数据结果类型同 EffectOp，最后为 State。
- 异常边结果固定为 Fault、State；其 State 包含发生异常前已完成的效果。
- EdgeResult 只允许作为目标块 Phi 的对应 incoming。要在后续指令使用，必须先经 Phi，不能在兄弟边或调用前引用。
- 异常处理所需的额外寄存器/ABI 绑定由前端用显式值或定义明确的语义操作导入。若无法取得完整展开规则，保留函数异常出口，不编造局部 handler。
- 未知调用即使有正常后继也可能永不返回；这属于 CallSite 的返回行为，不能凭拥有 normal 边证明调用终止。

### 7.4 构造 SSA 的具体算法

选择支配边界算法，在已知 CFG 上一次构造完整 SSA；原始未解析目标通过 residual 明确保留。构造过程不是新的长期 IR 层。

1. 前端建立块、边和 StorageKey 的有序读写事件；只在构造函数内持有这些临时数据。给真实入口加无回边入口块。
2. 划分可标量化 cell，求各 cell 的定义块和向上暴露的读取，计算活跃性。
3. 求可达子图的立即支配者、支配树和迭代支配边界，在活跃的合流位置插入 cell Phi。每个非入口块建立 State Phi。
4. 沿支配树重命名。为每个 cell 维护栈，读取栈顶定义，写入压入新定义；分别为每条出边填入后继 Phi。块退出时弹出局部定义。
5. 已定义的机器 live-in 来自输入契约；真实未初始化内存读取走 Load。纯私有临时值在定义前读取表示导入错误，不生成默认 Nondet。
6. 消除平凡数据 Phi，建立 DefUse，运行完整 Verifier。未填满 Phi 不得流入后续 Pass。
7. 新发现 CFG 边时，更新相关 Phi、支配关系和 live-in。若无法局部确定新输入，针对受影响函数从保留的前端输入重新构造，不从旧首次路径值猜测。

此算法建立已表示路径的数据流，不宣称 residual 后的未知程序行为已经被分析。对可能绕过已知入口、重新进入已知块的未知转移，相关优化不得越过 residual 边界。

### 7.5 跨边整值恢复

§6.5 防止导入时主动拆碎整值。已经拆开的值只在存在全宽使用且能逐边证明时重组。例如下面两条 Phi 的 incoming 排列相反：

```text
lo = phi b32 [e0: extract(x,0,32)],  [e2: extract(next,0,32)]
hi = phi b32 [e2: extract(next,32,32)], [e0: extract(x,32,32)]
v  = concat(hi,lo)

等价候选：
v  = phi b64 [e0: x], [e2: next]
```

**判定规则：** 从活跃的 Concat 反查同块数据 Phi，按 EdgeId 配对。每条边上的片段须来自同一可用整值的连续、无重叠、顺序正确的切片，恰好覆盖整宽；各边可来自不同整值。常量片段按相同位序合成为定宽常量。直接回传原 Phi 组的边可绑定新 Phi 自身，但必须有外部定义。循环先为候选建立对应关系，再核对入口和全部回边，不能用首轮常量代替迭代值。

**改写规则：** 在原合流块插入整值 Phi，回填全部边，替换被证明等价的拼接使用。仍有独立用途的窄值先保留；只有新定义在使用点可用且不引入额外拼接时，才改成 Extract。新定义合并原 Phi 和拼接的来源。最后清理死定义并运行 Verifier，不改变 CFG、State 或边身份。

**拒绝条件：** 任一边的高半来自旧值、低半来自新值，或只能依据相邻偏移推测相关性，都保留原 Phi。两条 switch 边即使起点和终点相同也必须分别核对。不得为凑出整值复制加载、调用或可能故障的计算。仅有两个独立窄使用、没有全宽需求时不主动合并。

**跨半部借位的判别例。** 令入口 `x = 0x00000001_00000000`，本轮按 b64 计算 `next = x - 1`。回边有两种不同程序：

| 回边输入 | 下次进入循环时的值 | 可否直接用 next |
|---|---|---|
| `hi(next), lo(next)` | `0x00000000_FFFFFFFF` | 可以，两半属于同一新定义 |
| `hi(x), lo(next)` | `0x00000001_FFFFFFFF` | 不可以，保留旧高半 |

若只检查低 32 位返回值，两种程序都会通过。验收要直接观察 b64，或让下一次迭代根据高半部分支。

## 8. 调用、异常契约与未定义状态

### 8.1 CallSite

CallSite 字段为 callee（Direct(SymbolRef) 或 Indirect）、calling_convention、inputs/outputs 的角色和类型、memory_effects、other_effects、return_behavior、fault_behavior 与来源。未知项必须显式 Unknown。Indirect 的目标地址是 args[0]，其后为输入参数；Direct 的 args 全部为输入参数。CallSite 不再保存一份相同的 ValueId 实参。

memory_effects 取 None/Read/Write/ReadWrite/Unknown，并可附已经证明的访问对象范围；other_effects 包括 I/O、同步、FP 环境等。无内存写并不意味着调用纯净，例如读取设备或不返回。未知调用默认影响所有可达外部内存，并显式返回所有潜在 clobber 的 live-out 寄存器。

ABI 的 caller-saved 集合只能说明哪些值可能被修改，不能证明某个返回寄存器为零；callee-saved 的保留也以适用 ABI 或具体 callee 证明为依据。原始机器契约无法确认 ABI 时使用更保守的 clobber 集。

Call 不直接当 PureOp。只有全部数据依赖、无外部效果、无异常且确定返回均有依据时，才可在专用规则中替换为确定的纯语义；不得只标一个 readonly 属性就删除调用。

### 8.2 四类“未知”

| 情况 | 表达方式 | 禁止做法 |
|---|---|---|
| 入口参数尚未给值 | Parameter | 用零代替 |
| 架构明确不约束的输出位 | Nondet，对每次动态定义固定 | 使用 LLVM undef 式每次 use 重新选择 |
| 分析器不知道值域或求解超时 | 分析结果 Unknown | 往程序插入新值或删除分支 |
| 指令/目标/调用语义未恢复 | OpaqueEffect 或 ResidualExit + 不完整原因 | 当成成功返回或任意程序 Trap |

架构未定义值可使用任意合规取值，但前端必须引用目标语义。不能用 Nondet 补救遗漏副作用，也不能用一个全函数共享 Nondet 表示所有未定义标志。

### 8.3 Guard 与分析域

现有 guards 必须在导入前分类：

- DIV/IDIV 的实际除零和商溢出是程序语义，转入 DivRem 或原位置的 Check。
- 已确认程序存在的范围检查转为 Branch/Check，保留其真实 default 或异常。
- “只扫描到这些只读表项”的 valid 条件属于分析覆盖范围；不满足时走 residual，不能生成除错陷阱。

当前 guards 只保存表达式，没有来源类别和完整执行位置。若仅凭该容器无法恢复顺序，必须从 Handler 序列重新发射效果并补齐来源，不能把所有检查统统放到块首。

## 9. 与现有前端的映射

### 9.1 Expr/P-code 映射

| 来源 | MIR 映射 | 必须保留的条件 |
|---|---|---|
| Const/Input/FlagInput | Constant/Parameter，标志用 b1 | 只有 ABI 或架构约束才可收窄 |
| Expr::Op 的纯整数操作 | 对应 PureOp | 不把全部 Opcode 机械归为 Pure |
| Extract/Concat | bit 偏移的 Extract/Concat | 当前 byte 偏移乘 8，检查溢出 |
| Ite | Select 或 CFG | 分支的副作用与异常不能被提前计算 |
| Handler 块入口 Memory | 对应 cell 的 SSA 读取 | 以块和存储上下文区分，不做全函数结构缓存 |
| 初始符号 Memory | 追溯原始读取点和对应 State 后生成 Load | 不允许将初始快照读取错误绑定到后续 Store 之后的 State |
| 实际 LOAD/STORE | 从执行位置的当前 State 发射 Load/Store | 保留读取发生的顺序和潜在故障 |
| P-code unique 临时值 | 指令局部 SSA 定义 | 不跨原机器指令继承未定义临时值 |
| MULTIEQUAL（若导入分析图） | 按真实边映射 Phi | 不按输入列表位置猜前驱 |
| CALL/CALLIND/RETURN | Call/Invoke/Return/TailCall | 先建立输入输出与副作用契约 |
| BRANCH/CBRANCH/BRANCHIND | Jump/Branch/Indirect | P-code 指令内相对分支先拆为合法块 |
| CALLOTHER | 已登记 Intrinsic 或 OpaqueEffect | 未知 userop 不当 NOP |

纯表达式可在同一个块入口绑定环境内 memoize；跨块 memo 的键必须包含已解析的 SSA 操作数，不能只使用旧 Rc<Expr> 指针。若旧内存摘要已经丢失原始加载位置且无法从指令序列恢复，导入应明确报告缺少效果来源，不能为了保留表达式把 Load 提升到函数入口。

### 9.2 Handler 映射

| Handler | 中层处理 |
|---|---|
| PUSH_IMM/PUSH_SLOT/POP_SLOT | 构造期的栈/cell 读写，最终为常量、SSA 定义和必要 Phi |
| PUSH_VSP/POP_VSP | 真实地址或可证明的私有栈位置；动态恢复不再被强制限制为固定偏移 |
| ADD/NAND/NOR | Add 与 And/Or/Not，交给已验证的化简规则 |
| MUL/IMUL | WideMul，结果 low/high 按真实栈顺序写回 |
| DIV/IDIV | DivRem，商/余数及异常均保留；窄化必须证明高半部关系 |
| SHL/SHR/SHLD/SHRD | 显式 count 掩码，再 Shift 或经过证明的 Funnel |
| LOAD/STORE | 私有对象可标量化，否则显式 Load/Store |
| POP_VIP | Indirect，证明后转为 Branch/Switch/Jump |
| DISPATCH | 只有证明没有残余业务效果才消除 |
| EXIT | 按实际出口映射生成 Return；保留原生片段计算与其他 live-out |
| Unknown | 保留原始语义片段并标明分析边界，缺语义时不能声称 Lift 完整 |

虚拟栈的 8 位值占两字节是前端布局规则，MIR 中的 b8 不因此改成 b16。宽乘法返回 low/high，而现有 Handler 的栈顶可能先存 high；导入时明确重排，不能沿用结果序号推断栈顺序。

### 9.3 块出口 simultaneous writes

现有 LiftedBlock.writes 的右值都引用同一个块入口环境，写回同时生效。导入必须先把全部右值绑定到入口 SSA，再安装出口定义。

例如入口 a=a0、b=b0，出口 a=b、b=a，应导入 a1=b0、b1=a0；若边读边改映射，会错误得到 a1=b0、b1=b0。迁移必须覆盖这个案例。

更一般的真实内存和异常顺序不能从出口摘要倒推；扩展前端时直接按 Handler 执行序列发射效果。旧 HandlerIr 仅作为现有纯返回值样本的迁移输入，不能长期再维持一份平行语义图。

## 10. 分析、Pass 接口和调度

### 10.1 分析结果

| 分析 | 输入依赖 | 结果与使用者 |
|---|---|---|
| CFG/Reachability | 终结指令与边 | 可达块、前驱/后继；仅限已表示路径 |
| Dominators/PostDominators | CFG、出口分类 | SSA、控制依赖和结构化；无限循环与 residual 不视为正常退出 |
| DefUse | 值与指令定义/使用 | 替换、DCE、SSA 验证 |
| Liveness | CFG、DefUse、函数输出契约 | cell Phi 插入、死写判断 |
| KnownBits/ValueRange | DefUse、边谓词 | 移位/索引范围、目标求解、条件简化 |
| Alias/ObjectEscape | 地址运算、调用摘要、对象事实 | 访存转发、私有槽标量化 |
| MemoryDependencies | State 链、Alias、效果描述 | 查找可能 clobber 的写入与调用 |
| Loops/SCC | CFG、支配关系 | 循环分析、CFF 识别、结构化 |
| TypeRecovery | 数据用法、对象和调用契约 | 变量/指针类型候选，主要供 HIR |

值域必须支持保守 Unknown 和模运算回绕；不能用普通线性区间把 0xffffffff+1 分析成越界数学整数。类型候选与 Value 的语义类型分开，类型猜测不能直接作为删除访存的证明。

### 10.2 接口与失效

```rust
trait FunctionPass {
    fn name(&self) -> &str;
    fn requirements(&self) -> AnalysisSet;
    fn run(&self, function: &mut MirFunction, analyses: &AnalysisView) -> Result<PassReport>;
}
struct PassReport { changes: ChangeSet, remarks: Vec<Remark> }
// ChangeSet：Values / Effects / Cfg / Contract / Objects。
// Remark：规则名、来源、改写前后 ID、证明方式或未应用原因。
```

调度器在 Pass 开始前建立只读 AnalysisView。Pass 先收集可用旧分析证明的候选，再集中修改；CFG 改动后的分析不能在同轮被当成新图事实使用。需要二次分析的 Pass 分轮返回，调度器失效并重算。

分析缓存属于单次函数 pipeline 的 AnalysisStore，按 revision 和依赖变更失效，不是 MirFunction 内的第二套程序状态。编辑入口报告真实变更；Pass 不能谎报 preserved 绕过失效。初始实现只需函数级调度，不新增通用插件式 Pass 注册框架。

| 变更 | 至少失效 |
|---|---|
| Values | DefUse、Liveness、ValueRange/KnownBits、TypeRecovery；地址相关修改也失效 Alias/MemoryDependencies |
| Effects/CallSite | MemoryDependencies、Alias/Escape、效果相关活跃性和值域 |
| Cfg | Reachability、Dom/PostDom、Loops、Liveness、路径值域；同时核查/修复 Phi，Phi 改动同时标记 Values 并失效 DefUse |
| Contract/Objects | 参数和输出、Alias/Escape、类型与内存事实等依赖分析 |

仅值替换且不改边时可保留支配树。缓存复用要以依赖表为准，不以“这个 Pass 应该不会影响它”猜测。

### 10.3 建议 Pass 顺序与契约

| 顺序 | Pass | 前置条件与输出保证 |
|---|---|---|
| 1 | Verify + Normalize | 合法 SSA；交换比较、常量和 slice 规范化，不改变副作用 |
| 2 | Copy/ConstantPropagation | 传播有定义的值，不传播未知内存为常量 |
| 3 | KnownBits + ValueRange | 产生保守分析结果，不直接插入 Assume |
| 4 | SimplifyBits/MBA/Flags | 候选经等价证明；重建进位、比较、旋转等 |
| 5 | ResolveIndirect/RecoverJcc | 根据 selector 语义和边谓词证明真实目标，保留 residual |
| 6 | RecoverSwitch/Unflatten | 核对索引域、分派副作用、case 与 default、PHI 状态 |
| 7 | SimplifyCfg | 合并/删边前同步修复 Phi、异常边和来源 |
| 8 | MemoryForward/PromoteSlots | 需要 Alias、故障/逃逸证据，不删除 volatile 或未知效果 |
| 9 | DCE | 从返回契约、控制流和效果根反向切片；可能故障的死值操作仍活跃 |
| 10 | RecoverVariables/Types | 输出可读对象和变量关系，不更改机器定义域 |
| 11 | LowerToHir | 结构化 CFG，SSA 消除与并行复制配合，保留难以结构化的 goto |

2–9 围绕真实变化运行工作列表至局部稳定。规范化规定单向标准形，防止 Add↔Sub 等规则相互振荡；目标集合扩展与 CFG 化简分轮，不承诺所有未知目标最终可解。

若等价求解达到现有求解预算，结果是 Unknown，本候选不改写并记录原因。不得因优化预算耗尽把函数标记为已完全还原，也不在本设计中偷偷增加执行深度限制。

### 10.4 复用当前 MBA 实现

以 SSA ValueId 为原子导出局部纯表达式到 Expr；Phi、Load 的数据结果、Call 结果可作为稳定原子，但不可跨越这些定义展开有副作用计算。不同 SSA 版本是不同原子。

复用当前位宽范围内的化简/BDD 证明后，将候选重新绑定原 ValueId；结果必须在替换点可用且不增加效果。涉及路径条件的证明附边作用域，只能在该条件支配的位置使用。

不会持久保存整个 MIR 的 Expr 镜像。Expr 作为局部求解输入，转换结束后释放；不修改现有 VM_CONTEXT 的状态所有权。

## 11. VMP、CFF 和跳转混淆的具体规则

### 11.1 二目标恢复

当 selector 等价于 select(c,k1,k2)，k1/k2 均唯一映射到具体边，且该等价性覆盖当前块的有效输入域，转为 Branch(c,e1,e2)。

若证明只覆盖 subset，保留域判断和 residual。不能按后继发现顺序决定 yes/no；不能把某一次探索的路径约束当成全部输入约束。被删除的目标计算必须无残余异常或内存观察。

### 11.2 只读跳转表恢复

要求证明表基址、元素宽度/端序、索引值域、每个表项的目标绑定、表内容不受写入影响。保留重复目标和原有越界路径。表加载可能故障时，只有证明在有效域内不会故障才可随取址计算一起删除。

将 default 路径改道经过另一个块时，必须证明新执行的所有效果和 Phi 参数与原路径等价。当前实现仅检查槽搬运还不够覆盖未来通用内存和调用。

### 11.3 CFF 去平坦化

1. 在 SCC 中识别 dispatcher 的状态 selector 和候选状态定义，不以变量名或固定魔数识别。
2. 沿 DefUse/Phi 求每个入边的状态及选择条件，恢复具体业务后继。状态经内存存储时先用 Alias/MemoryDependencies 证明相关读取来源。
3. 对每条准备绕过 dispatcher 的边，证明判定使用的是该次执行的状态，而非初始值；核对 dispatcher 内是否含调用、计数器、异常或其他业务效果。
4. 重定向边时传递原本经过 dispatcher 的 Phi/live-state，修复后继 Phi。只在全部入边已处理且 dispatcher 无其他效果时删除它。
5. 仍无法证明的状态保留原分派路径；这是语义保留，不是“先假定成功再修补”。

多级 dispatcher、加密状态和虚假块用同样的值/效果规则处理，不要求输入匹配 OLLVM 单一模板。VMP 解码和 Handler 识别仍在专用前端。

## 12. 文本 MIR 示例

文本中 `%v` 为数据值，`!s` 为 State，`^fault` 为 Fault，`bb` 为块，`e` 为边。`via e -> bb` 同时声明该边的 from/to，正式存储仍使用 Edge 表。常量在使用处内联打印；Invoke 的 `normal(...)`、`unwind(...)` 声明 EdgeResult。以下是规范示例，不是现有引擎输出。

### 12.1 从 Handler 恢复业务表达式

PUSH x、PUSH y、ADD、PUSH 3、MUL 的纯结果（已确认只使用低半部）：

```text
fn arithmetic(%x:b32, %y:b32, !s0:state) -> (b32,state) {
bb0:
    %sum = add %x, %y
    %r = mul %sum, 3:b32
    return %r, !s0
}
```

虚拟栈和工作槽不出现在最终 MIR。若高半部或标志仍有用途，必须保留 WideMul/相关结果，不能只生成上例。

### 12.2 循环与跨块 PHI

```text
fn accumulate(%n0:b32, %x:b32, !s0:state) -> (b32,state) {
bb0:
    jump via e0 -> bb1, !s0
bb1:
    %n = phi b32 [e0: %n0], [e2: %n1]
    %acc = phi b32 [e0: 0:b32], [e2: %acc1]
    !s1 = phi state [e0: !s0], [e2: !s2]
    %done = icmp.eq %n, 0:b32
    branch %done, via e1 -> bb3, via e3 -> bb2, !s1
bb2:
    !s2 = phi state [e3: !s1]
    %acc1 = add %acc, %x
    %n1 = sub %n, 1:b32
    jump via e2 -> bb1, !s2
bb3:
    !s3 = phi state [e1: !s1]
    return %acc, !s3
}
```

循环中 %acc1 每次执行重新计算；不能用第一次探索时的 acc 代替 Phi。n=0 的路径直接退出，不额外执行一次加法。

### 12.3 加载、别名写入和再次加载

```text
fn memory(%p:b64, %q:b64, %x:b32, !s0:state) -> (b32,state) {
bb0:
    %before, !s1 = load.b32 ram ordinary !s0, %p
    !s2 = store.b32 ram ordinary !s1, %q, %x
    %after, !s3 = load.b32 ram ordinary !s2, %p
    return %after, !s3
}
```

before 未被使用也不能无条件删除其加载，因为原加载可能先发生故障。即使 p!=q，也要考虑多字节范围重叠。

### 12.4 除法、正常边与异常边

```text
fn quotient(%n:b64, %d:b32, !s0:state) -> (b32,state) {
bb0:
    invoke divrem.u qbits=32 fault=x86_divide_error !s0, %n, %d
        normal via e0 -> bb1 (%qe:b32, %re:b32, !se:state)
        unwind via e1 -> bb2 (^fe:fault, !sf:state)
bb1:
    %q = phi b32 [e0: %qe]
    !s1 = phi state [e0: !se]
    return %q, !s1
bb2:
    ^f = phi fault [e1: ^fe]
    !s2 = phi state [e1: !sf]
    raise ^f, !s2
}
```

这里 %qe/%re/!se 只能在 e0 输入中使用。d=0 或商超出 32 位时走 e1，不能当作没有定义的算术值继续返回。

### 12.5 重复 case 与不完整间接目标

switch 的两个 case 可有不同 EdgeId、相同目的块：

```text
switch %x:b32, [2:b32 via e2 -> bb_shared, 3:b32 via e3 -> bb_shared],
    default via ed -> bb_default, !s
```

若 bb_shared 有 Phi，它必须包含 e2、e3 两项；只有 incoming 也一致时，HIR 才可无额外赋值地打印共享 case。以下为不完整目标的局部示例，%p/%live/!s 由前文定义：

```text
bb_dispatch:
    indirect [%p], [0x401000:b64 via ek -> bb_known],
        residual via er -> bb_unknown, !s
bb_unknown:
    !su = phi state [er: !s]
    residual_exit reason=unresolved_target selectors=[%p] live=[%live], !su
```

不能把 bb_unknown 改成 return 0，也不能把输入不在 known 中当成原程序必然崩溃。

### 12.6 CFF 改写时的边状态

```text
%state_next = select %cond, 0x11:b32, 0x22:b32
jump -> dispatcher
dispatcher: switch %state_next { 0x11 -> A, 0x22 -> B, default -> residual }
```

只有 selector 域已证明且 dispatcher 没有需保留的其他效果时，才可改成 `branch %cond -> A, B`。A/B 原 Phi 的 dispatcher 边输入必须替换为对应业务前驱的输入；不能只改箭头而不改数据。

## 13. Verifier 与可观察结果

### 13.1 必须拒绝的非法 IR

1. ID 越界、已删除对象仍被引用、指令属于多个块、结果反向索引不一致。
2. opcode 参数数量或位宽错误；非 b1 条件；不合法 slice/向量 lane；State/Fault 用于算术或访存。
3. 普通使用不被定义支配；块内 use-before-def；Phi 输入不在对应边上可用。
4. Phi 缺少或重复入边；同一 terminator 重复使用 EdgeId；Edge.from 与引用块不一致。
5. Invoke 边结果逃到兄弟路径或未经对应 Phi 使用。
6. State 链断裂、使用旧 State、一个效果结果被跳过、Return 交出错误 State。
7. Switch 重复 key、Indirect key 形状不一致、缺失 residual、正常出口不符合契约。
8. 构造期未解析 cell、悬空 Phi、没有终结指令的块进入 pipeline。
9. Intrinsic/Effect 缺少必需的类型或目标语义 descriptor。OpaqueEffect 可合法存在，但函数不得因此被标为完整。

来源 metadata 缺失应给出诊断；它不是为伪造语义正确性设置的替代条件。Verifier 验证 IR 结构和不变量，不证明每一个优化前后等价。

### 13.2 结果与完整性

分析 API 返回 MIR 和按位置列出的 CoverageIssue：UnresolvedTarget、OpaqueSemantic、UnknownCallContract、UnknownExceptionState、UnsupportedInterpreterOp 等。CoverageIssue 来自实际节点/契约，不能与 MIR 形成互相矛盾的第二套成功标记。

求解结果采用 Proved/Disproved/Unknown；执行验证采用 Returned(values,state)、Faulted(fault,state)、Incomplete(reason,location)。运行被用户取消或受测试预算中止时单列 Stopped，不报告 Returned。

输出中提供：输入输出契约、剩余未知项、各 Pass 的变更摘要、MIR 文本和源地址。零 UNKNOWN Handler 不再被解释为通用反编译完成。

## 14. HIR 接口与 SSA 消除

HIR lowering 读取已验证 MIR、变量/类型分析与来源，不依赖重新生成机器码。数据类型仍以机器精确语义为底，C 风格只是显示方式。

- 结构化使用支配/后支配、循环/SCC 及边语义；不可约图允许标签和 goto。
- Phi 转为前驱边上的并行复制，需要时拆临界边。复制环例如 a←b、b←a 必须引入临时值，不能顺序覆盖。
- State 不打印为普通变量，但由它保证的 Store/Call/Trap 顺序和异常路径必须保留。
- 两个 32 位 Phi 只有在所有前驱均满足同一拼接关系时才可合成 64 位值。相邻偏移只是候选，不是证明。
- 只在支配、使用次数、复杂度和副作用允许时内联表达式；优先输出稳定临时变量，避免重复求值或指数展开 DAG。
- 有符号溢出或超宽移位不能直接打印成会引入 C UB 的普通表达式；必要时使用明确的无符号类型和语义辅助操作。
- 不能识别结构体/数组时保留按字节地址的访问，不强行推断源语言类型。

### 14.1 从 SSA 值恢复局部变量

**把“两个值相等”和“两个值能复用同一个变量”分开。** 前者是 MIR 证明，可以替换使用；后者是 HIR 表达选择，只允许在不同时间存入同一名字。比如计数器的 `n` 与 `n-1` 可以先后写回 `remaining`，但不能在 MIR 中用同一个 ValueId 代替。

在 [lower_hir](../engine/src/hir.rs) 中、拼接 C 字符串之前，基于已校验的最终 MIR 计算本次输出的值到变量映射。不修改 MIR，不向 `MirFunction`、`VM_CONTEXT` 或 `VM_Handler` 增加一套变量状态。变量声明、表达式引用和边复制必须使用同一映射。

1. **按边计算活跃值。** 设 `LiveIn[S]` 为进入 S、执行完 Phi 后仍需的值，`PhiDef[S]` 为 S 的 Phi 结果，`PhiUse[e]` 为边 e 选中的全部数据输入。沿 `e: B → S` 的需求为 `(LiveIn[S] − PhiDef[S]) ∪ PhiUse[e]`。从各出边需求的并集加上终结式使用，逆序扫描正文，每个定义先移除结果再加入操作数；循环求不动点。Phi 输入只在对应边使用，不能把其他 case 的参数也算进来。
2. **建立冲突关系。** 一个定义与写入后仍需保留的其他值冲突；同一块入口同时活跃的不同 Phi 结果也冲突。只把同位宽的 Copy 源/目标、Phi 结果与其入边值作为合并候选。逐组合并前检查两个组中所有成员，不能只看最后加入的一对。参数保留独立名称，常量就地使用，State/Fault 不参与普通变量分组。
3. **处理新旧版本重叠。** 若循环体先算 `next = n - 1`，随后还用旧 `n` 判定分支，就不能提前写成 `n -= 1`。保留 `next`，走回边时再执行 `n = next`。如果分支测试改用 `next == 0`，必须先在 MIR 证明该改写，不能在打印器里猜。
4. **分配名字。** 优先使用已证的参数或调试名称；再根据使用证据命名。仅当同一循环 Phi 以固定步长更新并参与终止判断时命名为 `remaining` 或 `index`；只有回边累积且结果被消费时才选 `acc`。证据不足用 `tmp0`、`tmp1` 等。按入口起的确定性遍历、块内定义顺序分配，同名加序号，规避关键字和参数名。名字不能反馈为化简依据。

### 14.2 边复制和表达式内联

每条边单独生成并行赋值集合，删除同变量自复制。从中选择**目的变量未被其他待执行右值读取**的复制先发射；剩下环时，保存环上一个目的变量的旧值，把所有读取该旧值的右值改为读取临时量，再继续调度。例：`a ← b, b ← a` 发射为 `tmp = a; a = b; b = tmp;`。同一目标变量收到两种不等价来源时，撤销该组变量合并。现有 If/Switch 可以在对应分支内放置复制；只有无法在该边单独放置时才需拆边。

先决定哪些表达式内联，再按实际求值点计算活跃性；内联延长的操作数生命期也要参与冲突判定。只内联同块、单次使用、定义支配使用的纯表达式。共享子式、跨边输入、循环携带值和有序效果保留定义。内联仍要保留每一步截断、补符号和掩码；移位计数未证明小于位宽时沿用定宽 helper。比较的有符号性由 Predicate 决定，不能把某个变量所有使用都改为有符号运算。

### 14.3 可直接评审的输出目标

在 `0x1400018D0` 样本中，优化 MIR 的业务块只有一个 State Phi，没有数据 Phi。原 C 输出使用了 `v54` 至 `v62` 九个临时量。两个低半参数各被使用两次，保留为局部值；其余移位、求和、乘法和异或可以内联。以下为等价示例：

```c
uint32_t recover_1400018d0(uint64_t rcx, uint64_t rdx) {
    uint32_t rcx_lo = (uint32_t)rcx;
    uint32_t rdx_lo = (uint32_t)rdx;
    return (((rcx_lo + rdx_lo) * 3u ^ (rcx_lo >> 2)) + (rdx_lo << 1)) ^ 0x12345678u;
}
```

此例假设 Windows x64 的 32 位无符号运算，保留两个 64 位入口绑定和 32 位返回契约。若乘法后接的是高半提取或算术右移，则不能套用这里的截断位置。直线样本只能检验表达式组织，不能证明循环 Phi 或变量合并正确。

## 15. 落地位置与迁移顺序

### 15.1 模块职责

以下为目标职责划分，已有文件及实际能力见第 2 节。当前槽导入在 `mir/import.rs`，操作定义分布在 `mir.rs` 与 `mir/types.rs`，不要求为对齐目录名而迁移代码。

```text
engine/src/mir.rs                 MirFunction/Value/Inst/Edge 与公开入口
engine/src/mir/types.rs           类型、常量、TargetLayout、对象和契约
engine/src/mir/ops.rs             PureOp/EffectOp/Terminator 及 descriptor
engine/src/mir/build.rs           存储区间划分、SSA 构造与编辑入口
engine/src/mir/verify.rs          类型、支配、边与 State 校验
engine/src/mir/text.rs            可读 MIR 打印和来源
engine/src/mir/analysis.rs        CFG、DefUse、支配、值域、别名依赖
engine/src/mir/passes.rs          Pass 调度、失效、诊断
engine/src/mir/passes/            真实实现复杂后按具体变换拆文件
engine/src/mir/interpret.rs       独立于符号化简器的 MIR 解释执行
engine/src/pcode_function/handler_lift.rs   逐步改为发射 MIR
```

P-code 普通函数前端的实现可放在现有 pcode_function 下，复用其机器语义输入；不要求所有普通代码绕道 HandlerSemantic。原 VM 探索器的 FIFO、(VIP,RIP) 去重、updateIns 和 VM_CONTEXT 归属不在这次中层设计中重构。

### 15.2 阶段和退出标准

| 阶段 | 实际工作 | 结束时必须交付 |
|---|---|---|
| A：语义核心 | IDs/类型/常量/操作/CFG/Verifier/文本 | 可独立构造示例，非法 IR 有精确错误位置 |
| B：SSA 与内存 | cell 分割、Phi、State、Load/Store/DivRem/调用契约 | 循环、别名、异常示例解释结果正确，无法执行语义明确报告 |
| C：现有 Handler 迁移 | 导入入口/出口绑定、同时写回、guards 分类、逐序效果 | 按历史 23 个函数的语义类别重建验证，缺失的样本标为未覆盖 |
| D：自研优化 | 常量/MBA/JCC/switch、内存转发、DCE 与失效机制 | 每条规则有正例与拒绝反例，前后 MIR 可核查 |
| E：通用反混淆 | 普通 P-code 前端、CFF、混合跳转和多级分派 | 受控 OLLVM 多 Pass 组合样本复现并验证真实后继与效果 |
| F：HIR | 变量/类型、结构化、Phi 消除、伪代码 | 已有分支/循环/数组/异常样本有可读且保语义输出 |

旧 HandlerIr 的迁移可以暂时经导入函数验证，但最终由 Handler Lifter 直接发射 MIR，删除重复的长期 IR 容器和原 JCC/switch 槽反向追踪实现。删除发生在对应回归已迁移之后，不能先清空现有能力。

大位宽、浮点、向量、原子和特殊 userop 的格式与效果语义按本文保留；具体目标操作只有在对应 descriptor、解释语义和测试到位后才标记支持。未实现节点保持可诊断，不静默替换。全项目长期目标包括这些类别，阶段交付不重新定义最终范围。

### 15.3 标量化与变量恢复的验收顺序

| 顺序与改动位置 | 交付和判定 | 必须拒绝的反例 |
|---|---|---|
| 1. `mir/import.rs`：区间化 | 用独立字节模型对照大小端、交叉读写、负偏移、同时交换；整写整读的 b64 回边在原始 MIR 中保留整值 | 缺少入口高半定义、不同对象同偏移、未知动态别名 |
| 2. `mir/import.rs`：按 §7.4 放置 Phi | 菱形、零次或多次迭代、双边到同块均通过 Verifier；逐边输入由参考执行核对 | 回边误用首次路径值、重复或缺失 EdgeId、遗漏 State Phi |
| 3. `mir/passes.rs`：整值恢复 | 全宽计数器含跨低 32 位进借位，在合并前后得到相同结果；打乱 incoming 顺序也成立 | 一条回边高低半取自不同迭代，保留原 Phi |
| 4. `hir.rs`：内联与变量分组 | 对照 §14.3 直线函数、共享子式及循环新旧版本；编译生成的 C，和独立参考及 MIR 比较 | 延长生命期后覆盖旧值、C 提升丢失中间截断 |
| 5. `hir.rs`：按边消除 Phi | 交换环、三元环、有重复目标的 switch 在每条边上与并行赋值结果一致 | 合并两个需要不同赋值的 case、在未选中的边执行复制 |

建议沿用 `lift_mir(return_bits)`、`optimize()`、`lower_hir()` 与 `to_c()` 的调用方式。每一步独立评审原始 MIR、优化 MIR 或 C；以语义对照为准，另记录数据 Phi 的位宽分布、Extract/Concat 数量和局部变量数量。仅比较优化前后 MIR 无法发现导入器共同犯下的错误。历史样本不可用时，用手工构造的可复核输入覆盖规则，不把它计入原样本回归。

## 16. 验收矩阵与非 LLVM 验证

解释器直接执行 MIR 的位向量、Phi、内存和效果语义，不调用 Expr 的同一套优化规则来生成期望值。原始二进制使用已有原生/Unicorn 回放作独立对照。外部调用使用明确声明的事件模型或受控实际函数，未知调用不算通过。

| 维度 | 正例 | 必须拒绝或保留的反例 |
|---|---|---|
| 位宽与算术 | b1/b8/b16/b32/b64/b128/b256，边界值、carry/borrow | 错位宽、符号/零扩展混用、大位宽截断 |
| 移位 | count=0、N−1、N、N+1 和架构 mask | 将 16 位 SHLD 的所有计数误当 mod16 |
| 重叠槽 | 32 位写后 8 位覆盖、交叉读取、EAX/AH | 不同 cell 当独立不相干对象 |
| SSA | 菱形合流、循环、并行交换、同块多边到同后继 | 按前驱块而非边绑定、首次路径常量污染回边 |
| 内存 | 已知/未知别名、部分重叠、地址回绕、大小端 | 忽略未知调用 clobber、删除可能 fault 的死 Load |
| 异常 | 除零、宽商溢出、未选中分支不触发异常 | Check 提前、异常边结果泄漏到正常边 |
| Switch | 重复目标、缺项、越界 default、共享块不同 Phi | 用表项数猜完备、default 经过新增副作用 |
| CFF | 循环 state、多级 dispatcher、带业务计数的分派 | 删除有副作用 dispatcher、状态来源未证明仍直连 |
| Nondet/Opaque | 同次定义复用、循环产生新未知值 | CSE 两个 Nondet、Opaque 当 NOP |
| Pass 缓存 | CFG 修改后重算支配/Phi/值域 | 使用旧 revision 的路径事实 |
| HIR | 临界边复制、复制环、不可约控制流 | 错误串行化 Phi、重复执行带效果表达式 |
| 原目标特性 | FP 舍入/NaN、原子访问、userop 描述 | 宿主 FP 近似、无语义节点伪造验证成功 |

每组差分对照至少比较契约中的返回值/live-out、相关内存、外部事件、异常种类与已完成效果。普通非 volatile 内存操作允许优化减少事件数，但最终状态和故障行为必须一致；volatile/I/O/原子观察按其契约核对事件。

原 49 项测试是删除 LLVM 后的既有基线，不能代替新 MIR 测试。历史的 9,932 次返回值对照和 JCC/switch 对照仅作为样本清单，必须在新解释器和新前端下重跑并扩展副作用覆盖。

## 17. 评审时应确认的实现决定

本文已经给出以下具体选择，后续实现应逐项遵循或先更新文档说明变化：

1. 一个 MIR 容器、显式 Phi、按边身份绑定，不同时实现块参数第二套 SSA。
2. Bits 是机器值，源语言类型是分析信息；bit 偏移与原 byte 偏移明确转换。
3. 所有真实观察/异常操作走单一 State 链；不用隐式 Expr::Memory 代替通用加载。
4. DivRem 多结果并保留程序异常，分析 guard 单独处理。
5. 每个未解析分派保留 residual；没有“没枚举到就 unreachable”。
6. 在现有语义和测试上迁移 Handler Lifter，不重写 VM 探索流程。
7. 解释器、Verifier 和逐 Pass 差异与优化一起交付，最终直接生成 HIR/伪代码。
