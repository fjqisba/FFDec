# FFDec 自研反编译器架构与 IR 分层

记录日期：2026-12-16。

测试状态更新（2026-12-16）：既有测试和历史实验已按用户要求删除，下文测试数量与通过结果均为历史记录。长期回归体系见 [测试架构方案](testing_strategy.md)，尚未实施。

状态：已确认自研反编译器的总体方向，记录三层 IR 方案与实施顺序；具体核心类型、接口和内存模型尚未实施。已完成的代码修改为移除 LLVM 文本后端及直接调用。

## 总体方向

- FFDec 自主完成反混淆、数据流分析、变量恢复、控制流结构化与伪代码输出，不再以 LLVM 优化和重新生成汇编作为主流程或后端。
- 保留 SLEIGH 与标准 P-code 的机器语义，复用现有定宽表达式与已验证的 Handler、JCC、倒计数和 switch 恢复。
- 采用 LIR（机器语义）、MIR（程序数据流）、HIR（可读结构）三个职责层；中层和高层由 FFDec 自研。
- VMP 与普通机器码使用不同的前端处理，在中层共享分析与反混淆 Pass。
- 借鉴 LLVM 的流水线组织、分析失效管理和验证机制，不依赖 LLVM 实现这些能力。

## 中层详细设计

具体类型、操作种类与参数、SSA/PHI、控制流边、内存与异常模型、Pass 接口、文本示例和迁移验收见 [FFDec 中层语义 IR 详细设计](mir_design.md)。该文档定义实现方案，尚未据此新增或重构引擎核心类型。

## 当前代码与本次修改

- `engine/src/pcode.rs` 通过 SLEIGH 提供标准 Raw P-code，并直接复用其 Opcode、Varnode 和地址空间定义。
- `engine/src/symbolic/expr.rs` 提供定宽表达式 DAG、输入、内存、拼接、提取与条件选择。
- `engine/src/pcode_function/handler_lift.rs` 已有 HandlerIr、基本块出口绑定、守卫、返回、条件分支和 switch。
- 当前跨块关系仍以块入口槽读取和同时生效的出口写回表示，并非完整 SSA；此前 PHI 插入和部分标量化由 LLVM 完成。
- 本次删除 `handler_lift/llvm.rs`、模块注册、LLVM 专用返回宽度成员与 main 中的导出调用。返回宽度参数仍决定自研 IR 返回表达式的宽度。
- 一个原先检查 LLVM 文本的断言改为检查 Return 表达式的位宽与数值。`cargo test --locked` 的 49 个测试全部通过。
- 引擎源码、Cargo.toml 和编辑器配置中已无 LLVM 接入。项目没有 llvm-sys/inkwell 依赖。
- `temp_data` 中旧 LLVM 实验、脚本和产物保留为历史资料，不属于当前构建；调用已删除导出 API 的旧实验脚本不能直接继续使用。

移除后仍保留 Handler Lift、JCC、倒计数与密集 switch 恢复；不再导出 LLVM IR，也不再通过该后端提供优化汇编。现有通过的测试不代表已经实现 SSA、通用反编译或伪代码输出。

## 三类产品的层次不能直接按数字对齐

### Ghidra

更准确的称谓是 Raw P-code 与 High P-code，而不是两套完全独立的 low/high 指令语言。
Raw P-code 由机器指令直接翻译而来，操作寄存器、内存与临时值；单条机器指令内部也可能产生控制流。
反编译分析在 P-code 数据流图上建立 SSA，并引入 MULTIEQUAL、INDIRECT、PTRADD、PTRSUB、CAST 等分析操作以及类型、变量等信息。
HighFunction 是相关分析结果的高层模型，不是仅靠更换 opcode 就能得到的输出格式；High P-code 也不是最终 C 风格 AST。
其中 MULTIEQUAL 表达 PHI，INDIRECT 表达可能的间接副作用而非间接跳转；PTRADD/PTRSUB 表达恢复出的数组或结构体指针关系。

### LLVM

通常所说的 LLVM IR 是有类型的 SSA IR。内存中的 IR、文本 `.ll`、二进制 bitcode `.bc` 是同一语义 IR 的表示形式，不是三个抽象层。
编译后端另有 SelectionDAG、Machine IR 等表示；不同指令选择路径并不要求依次经过所有表示。
Module、Function、Loop 是 Pass 的作用范围，也不是 high/middle/low 三种语言。

### Binary Ninja

LLIL 偏向寄存器、标志与机器行为；MLIL 引入变量、类型、调用参数和数据流分析；HLIL 引入更高层控制结构并包含 AST。
实际还有 Lifted IL、Mapped MLIL 和 SSA 形式等，不能把“三层”理解成内部只有三种状态。
值得借鉴的是机器状态、程序数据流、可读结构三种职责的分离。

## IR 分层方案：三层，其中两层由 FFDec 自研

```mermaid
flowchart TD
    A[机器代码] --> B[LIR：标准 P-code]
    B --> C[普通机器状态提升]
    B --> D[VMP 分析与 Handler Lift]
    C --> E[MIR：自研语义 IR]
    D --> E
    E --> F[SSA、内存分析、反混淆与变量恢复]
    F --> G[HIR：自研结构化 IR]
    G --> H[可读伪代码]
```

| 层 | 表示 | 职责 |
|---|---|---|
| LIR | 标准 P-code 与机器语义上下文 | 指令效果、寄存器切片、标志、地址空间、机器来源 |
| MIR | FFDec 语义 IR | 显式值定义、SSA/PHI、内存副作用、调用、任意 CFG、反混淆 |
| HIR | FFDec 结构化 IR | 变量、类型表达、if/loop/switch、表达式组织与伪代码 |

这里的 MIR 是 FFDec 的中层，不是 LLVM Machine IR。SSA 是数据流表示形式，不单独算第四层；类型恢复也是分析过程，不单独算第五层。

普通机器码从 P-code 进入中层。VMP 通过现有 HandlerSemantic 和 Handler Lifter 恢复业务语义后进入同一中层。
HandlerSemantic 是专用前端的语义描述，无需让所有普通函数都经过它，也无需为每种保护器复制一套中层。
VMP 内部分析仍可使用低层数据流；机器代码与 VM 原生片段的效果不能因层次划分而丢失。

三个层次分别回答：机器做了什么、程序计算了什么、如何向人表达。只有底层和结构化输出两层会使复杂分析无处承载；再增加完整独立的 VM/反混淆 IR 则容易复制定义和转换。

## 复用语义，自研容器与分析

底层不修改 SLEIGH 的标准 Opcode，不将 VMP 专属 opcode 塞进标准 P-code，也不 fork Ghidra HighFunction 作为内部基础。
自研中层可复用已有 Expr 的定宽算术、比较、切片、拼接和化简逻辑，但不能直接把路径符号表达式 DAG 宣称为完整 SSA。

中层设计应明确以下约束：

1. 值身份与物理存储身份分开。相同栈偏移在不同时间的值不一定是同一变量，地址和字节宽度不能代替 SSA 定义身份。
2. PHI 输入绑定真实前驱边。循环与合流不能使用首次探索路径的值代替；同一前驱存在多种边时也必须有清晰规则。
3. 内存操作和调用具有顺序与副作用。未知别名和未知调用不能按纯表达式消除；可用内存版本或等效显式依赖表达，但具体结构另行确定。
4. 机器整数运算保留定宽语义。溢出、移位、除法异常、未定义标志与分析未知值分别建模，不直接套用 C 的未定义行为。
5. 知道副作用的操作才能安全重排或删除。未执行分支中的潜在异常不能被提前求值。现有 guards 不能直接冒充通用异常模型。
6. 保留未解析间接跳转、目标求解的完整性信息和原始表达式。一次观测到的目标不是完整目标集合；分析不完整不能变成默认正常返回。
7. 保留来源映射，能从高层表达式追踪到中层、Handler 或原始机器指令。共享运算定义并不要求各层共享同一可变状态容器。
8. 保留有用的语义操作，例如进位、旋转、宽乘除；其效果需要可定义和验证，不能只是好看的名称。

高层结构化可以保留标签、goto 和残余间接转移，避免为了消除 goto 而复制有副作用代码。符号缺失时恢复的是可读的等价表达，不保证找回原始变量名或源代码形态。

## Pass 流水线

借鉴 LLVM 的分析与变换分离、分析失效声明、Verifier 和逐 Pass 可观察性，不引入 LLVM 运行时或工具依赖。

建议流程：

1. 低层语义正规化与初始 CFG/入口出口恢复。
2. VMP 专用语义提取或普通机器状态提升，构建中层值与副作用关系。
3. 建立 SSA、支配关系、内存关系；保留尚未解析的流转。
4. 表达式化简、复制与常量传播、值域与已知位分析、标志恢复、MBA 化简。
5. 间接目标求解、条件恢复、CFF 去平坦化、跳转表恢复与 CFG 清理。
6. CFG 改变后更新或重建受影响的 SSA、支配关系、循环与活跃性，再运行有收益的化简。
7. 栈对象、变量、类型和调用参数恢复；必要时将发现反馈给中层分析。
8. 结构化控制流、SSA 消除与变量合并协调进行，正确处理并行复制，再输出高层 IR 与伪代码。

不把恢复过程写成只能从上到下执行一次的流水线。控制流改变会使既有分析失效；分析和变换需要明确依赖和收敛规则。
首个管理机制应围绕真实 Pass 的依赖设计，避免先复制一个复杂框架。

OLLVM 指令替换主要对应表达式化简；不透明谓词对应路径证明；CFF 对应状态变量数据流和后继恢复。
VMP 的 VIP 分派与 CFF 的 state 分派可共享中层的值传播和目标分析，但 VMP 字节码解密、Handler 识别仍是前端专属工作。不能假定所有 CFF 都能用局部常量替换解除。

## 实施顺序与验收

以下是后续实施顺序，不是已经实现的功能。具体类型、接口和语义约定在对应实施阶段确定；本文记录不表示已经完成这些设计。

1. 先约定中层语义：值、块、PHI、内存/调用副作用、异常与未知流转。通过约定后演进现有 HandlerIr，保留 Handler 来源和现有语义恢复能力。
2. 完成跨块 SSA、重叠槽标量化和基础分析，接管此前交给 LLVM 的职责。先覆盖现有直线、分支、循环和数组样本。
3. 将 JCC/switch 等恢复逐步表达为中层 Pass，再接入普通机器码前端，用受控 OLLVM 样本检验两种前端能否共享分析。
4. 完成变量与类型恢复、控制流结构化、HIR 和伪代码输出；覆盖不可约 CFG、共享出口与仍未解析的间接跳转。
5. 建立自研 IR 解释执行和原始二进制回放的差分验证，不以恢复后指令数减少作为正确性标准。对内存、调用和异常样本同时核对副作用；局部等价证明与随机回放互补，均不能冒充全程序证明。

Verifier 至少覆盖位宽、定义使用、SSA 支配、PHI 前驱一致性、块终结与后继一致性以及副作用依赖。每次变换可查看前后差异和失败原因，不能只给最终伪代码。

## 官方参考

- [Ghidra P-code Reference](https://ghidra.re/ghidra_docs/languages/html/pcoderef.html)
- [Ghidra Additional P-code Operations](https://ghidra.re/ghidra_docs/languages/html/additionalpcode.html)
- [Ghidra HighFunction](https://ghidra.re/ghidra_docs/api/ghidra/program/model/pcode/HighFunction.html)
- [Binary Ninja BNIL Overview](https://docs.binary.ninja/dev/bnil-overview.html)
- [LLVM Language Reference](https://llvm.org/docs/LangRef.html)
- [LLVM Machine IR](https://llvm.org/docs/MIRLangRef.html)
- [LLVM New Pass Manager](https://llvm.org/docs/NewPassManager.html)
