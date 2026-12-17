# 从机器 MIR 到可读伪代码：以 0x27B058 为验收用例

状态：已接入 FFDec，沿用 FFDecParams。对应 [MIR 设计 §10](mir_design.md#10-分析pass-接口和调度) 与 [样本分析](ollvm_27b058.md)。人工报告只做对照，不作为引擎输入。下方“现状与目标”记录改动前的基线。

## 运行结果与代码入口

使用 Protect::OLLVM、libtersafe.so、链接 VA 0x27B058，输出目录仍为 temp_data/ollvm。以下链接指向本次隔离运行的结果。

| 产物 | 用途 |
|---|---|
| [function.pseudo.c](../temp_data/decompile_pipeline/temp_data/ollvm/function.pseudo.c) | 引擎自动生成的阅读视图：6 个局部声明，0 个 goto、0 个分派 switch，保留两个独立字节读取和所有 8 个调用点 |
| [function.diagnostic.c](../temp_data/decompile_pipeline/temp_data/ollvm/function.diagnostic.c) | 不能直接输出可编译 C 时的机器级视图。保留校验、重定位失配路径、调用输入和未知出口 |
| [passes.txt](../temp_data/decompile_pipeline/temp_data/ollvm/passes.txt) | 每轮各 Pass 的指令、块、边和改写数。该样本第二轮才恢复出两次有符号比较，第三轮稳定 |
| [function.mir](../temp_data/decompile_pipeline/temp_data/ollvm/function.mir) | 356 → 137 条 MIR 指令；22 块 35 边包含表项校验。阅读视图按表项不变的前提将 7 个原生块结构化 |
| [incomplete.txt](../temp_data/decompile_pipeline/temp_data/ollvm/incomplete.txt) | 4 个内部函数没有完整调用原型；未知实参用 ... 表示 |

实现使用纯 Rust，未引入 LLVM。主要阶段：

1. [函数级调度](../engine/src/mir/passes.rs) 按 WholePhi → RecoverCompare → InstCombine → KnownBits → SCCP → SimplifyCFG → GVN → DCE 多轮迭代，直到无变化。MBA 用于返回表达式，随后清理、校验。[数据流实现](../engine/src/mir/dataflow.rs) 在执行时重算事实和支配关系，没有跨轮缓存。
2. [ELF 导入](../engine/src/image.rs) 识别常规 AArch64 PLT/GOT 和 JUMP_SLOT；[SourceView](../engine/src/hir/source.rs) 基于最终 SSA 核对表项、调用和栈槽。仅在阅读视图中使用已知 libc 契约、私有栈和表项初值假设。整槽转发要求前驱写入一致；重叠访问不提升。
3. [结构化](../engine/src/hir/source/regions.rs) 依据实际入边、并行复制和相同后继收缩单入口区域，识别公共测试、提前返回及单头回边。没有实现任意不可约图的结构化，无法收缩的边仍输出 goto。表达式和语句直到 [最后渲染](../engine/src/hir/source/render.rs) 才转成文本。现有严格 C 输出继续独立校验。

验证：20 项 Rust 测试通过；[MIR 对照](../temp_data/decompile_pipeline/driver/src/validate.rs) 验证原始及优化 MIR 的机器事件。[阅读视图对照](../temp_data/decompile_pipeline/validate_output.py) 给引擎的实际输出绑定测试桩，检查调用顺序、关键实参和返回/退出结果。两个层次均匹配 60 组既有 ARM64 模拟轨迹（44 次返回、16 次退出）。仅测试程序用本机 C 编译器编译；不执行真实外部调用。未知内部函数、可写表被改写等情况以诊断视图为准。

## 现状与目标

当前 [FFDec::Go / export](../engine/src/ffdec.rs) 先恢复分派，再调用一次 optimize 和 lower_hir。optimize 内部有迭代，但迭代的主体是整值 Phi、局部纯表达式化简、块内 CSE 和死值清理。末尾的 MBA 处理以返回值为入口，不能代替分支条件恢复。

| 当前输出中的现象 | 产生位置 | 目标 |
|---|---|---|
| 5 处分派变成 5 个校验、5 个条件和 5 个备用 switch | [guard_tables](../engine/src/mir/indirect.rs) | 从已有证明提取条件，不靠反向匹配输出字符串 |
| getpid 也传 x0…x8、sp，多结果列表占一整行 | [call](../engine/src/native/lift.rs) | 分离机器活跃输入、破坏集合和真正的源语言参数 |
| 栈帧保存、恢复及成对常量写入都显示为访存 | [cleanup](../engine/src/mir/passes.rs) 遍历 State 链 | 显示栈对象；只对有证据的保存恢复和私有写入做消隐 |
| 21 个标签、35 个 goto、83 个局部声明 | [lower_hir](../engine/src/hir.rs) 以 DFS 排序并直接生成文本 | 先识别区域和变量，再渲染；这个样本的正常路径不需要 goto |

## 一份机器语义，两种输出

保留 MirFunction 作为唯一机器语义来源。诊断输出继续呈现真实读表、改表后备路径、未知调用和 residual。主伪代码由同一份 MIR 与分析证据生成，不复制一套可变 CFG。不能把“表没有被修改”偷偷写成 MIR 常量。

在 guard_tables 确认目标映射时，保留条件、两条候选边、表槽、保护判断及默认边的关联，供结构化阶段使用。以最终图的 ID 为准；若 Pass 替换了条件或边，需要更新引用或重新核验。dispatch.md 只能作为报告，禁止解析它驱动优化。

可读输出头部列出依赖：表项保持相应 RELA 初值、已识别导入按对应契约执行、常规 ABI 栈帧。条件未满足时以诊断输出为准。若无法把某处分派的两臂、实际地址加载和备用出口对应起来，就在该处保留间接控制流。绝不全局过滤 switch、未知出口或调用。

## Pass 顺序及依赖

1. **ResolveCallContracts**：从 PLT 的实际 GOT 引用关联动态重定位与符号，应用已知 ABI 原型、返回值关系、读写范围和 noreturn。此例可识别 getpid()、memset(dst, 0, 1020)、fork()、_exit(127)。memset 返回 dst，但写入必须保留。未知内部调用用被调函数入口先读后写、调用点赋值及调用后使用交叉核对；未证明的参数保留不确定性。寄存器被破坏不等于函数有多个返回值。
2. **CanonicalizePredicates**：从 Branch、Select、Switch 及返回值反向取纯运算切片。恢复截断、零扩展和有符号比较。对于同一 32 位减法的 N != V，证明后还原为 signed_lt(lhs, rhs)，再把 signed_lt(id, 1) 规范到 id <= 0。不能直接按符号位测试 id - 1，INT_MIN 会溢出。保留比较的位宽和符号，避免 C 输出退回无符号比较。
3. **RecoverDispatch / GuardTables**：沿用现有按入边特化和表项校验。需要原始入边 Phi 的分析先于跨块替换。建图扩边与删边分轮执行，新增落点后重建 SSA。展示时只将已核验的分派归约成条件边，保留两臂顺序和进入合流点的 Phi 复制。
4. **FrameRecovery / PromoteSlots**：相对入口 SP 归一化地址。本例 SP_final = SP_in - 0x440，buf = SP_in - 0x434，长度 0x3fc，末尾恰为 SP_in - 0x38；成对常量写入为 [SP_in - 0x38, SP_in - 0x30)，保存区为 [SP_in - 0x30, SP_in)。三个区间相邻但不重叠。地址交给未知调用后，不能仅凭区间不重叠证明后者不会越过 buf 访问。无法证明私有、无别名、无可观察故障的写入保留在机器 MIR 中；若依赖额外假设才能省略，必须在阅读输出明确列出。
5. **SimplifyCFG / SCCP / InstCombine / GVN / DCE**：根据已知契约和事实传播，合并直线链、消除平凡 Phi、复用支配点纯值、清除死计算。只在相同内存版本或有不写证明时复用读取。两次 obj+0x876 的地址可共享，读取结果不能跨未知调用复用。修改边后修复 Phi、State 和来源并重验，不能复用旧支配关系。
6. **RecoverVariables / StructureRegions**：在有边身份的 CFG 上计算支配、后支配、循环和出口分类。对本例两个调用臂先核对它们的有符号测试、返回值和后继是否一致；把两臂结果在合流点命名为 id，再抽出公共提前返回。两次调用互斥，不能投机执行。第二次读标志后识别可选 fork 区域及内部提前返回，末端共享调用序列只输出一次。一般情况保留循环、真实 switch 和不可约 goto。处理 Phi 时继续沿用现有并行复制调度。
7. **LowerHIR / Render**：延迟字符串化。保留对类型化值、调用、局部对象及条件的引用直到结构化结束；命名和声明位置最后决定。先让现有 If 的分支包含实际语句，避免两臂只有 Goto。按使用点折叠纯表达式；Load/Call 不跨效果移动。名称来自符号、类型和用途，无证据时用 sub_<VA>、field_<offset> 或局部中性名称。

## 调度与验收

函数级固定顺序即可，无需插件注册系统。记录每个 Pass 的输入/输出块数、边数、指令数、命中和放弃原因。纯值改写触发受影响使用者，改边使支配、后支配和 Phi 事实失效，调用摘要变化使内存和活跃性事实失效。仅对有变化的相关 Pass 重跑至稳定。结构化与打印只在机器语义稳定后执行。

按顺序验收三个可独立审阅的结果：

1. **可读控制流**：同一输入自动得到五个分派条件，正常视图没有分派专用 switch、residual、goto；诊断视图仍可追溯五条备用路径。对真实 switch、未知地址、两臂交换及不同目标有反例。
2. **可读数据流**：四个导入有正确名称与实参；识别 1020 字节的数组、两次独立标志读取、32 位有符号判断和 64 位中间结果。没有把 SP、保存寄存器或 clobber 列表当作已知函数的源级参数。
3. **可验证的结构化输出**：复用原有 60 组参考轨迹，并新增结构化语句层对照，不能只测 MIR。机器层比较完整访存和调用；阅读层在列明前提下比较业务调用、可见写入、返回值或退出事件。涵盖 INT_MIN、0、1、fork 返回 -1、调用改变标志、表项改写和未知出口。额外使用布局改变、寄存器改变的合成样本，避免按地址或变量序号匹配。

禁止用本样本 VA、固定栈偏移、伪代码正则替换或人工标注作为识别规则。可读伪代码不等于已验证可重编译的 C。
