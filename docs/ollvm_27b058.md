# libtersafe.so · 0x27B058 的控制流恢复

**结论**：在跳转表保持装载初值、PLT 绑定到常规 libc 实现的前提下，这个函数先选择一个整数来源，正数才准备缓冲区。随后它根据重新读取的对象标志，直接进入末端处理或先调用 `fork()`。父进程与创建失败的路径都返回；子进程和跳过 fork 的路径执行末端处理，最后调用 `_exit(127)`。仅据此无法给三个内部处理函数确定业务含义，也不能断定原函数的 C 返回类型。

[精简 CFG](../temp_data/ollvm_27b058/normal.svg) · [逐条汇编](../temp_data/ollvm_27b058/temp_data/ollvm/native.raw.dot) · [带校验的完整 CFG](../temp_data/ollvm_27b058/temp_data/ollvm/native.recovered.svg) · [分派证据](../temp_data/ollvm_27b058/temp_data/ollvm/dispatch.md) · [各阶段统计](../temp_data/ollvm_27b058/temp_data/ollvm/passes.txt)

![按 ELF 初值整理的控制流](../temp_data/ollvm_27b058/normal.svg)

## 按寄存器数据流整理的伪代码

这里展示的是人工核对后的正常路径。用 `W0` 表示返回点可观察的低 32 位，省去保存寄存器及构造表索引的栈写入。内部函数实参只列出可追溯的寄存器，未推断完整签名。机器导出的 [诊断伪代码](../temp_data/ollvm_27b058/temp_data/ollvm/function.pseudo.c) 保留调用输入、表读取和未知出口。

```c
obj = X0;
int32_t id = load8(obj + 0x876) == 0
           ? low32(sub_27AF9C(obj, ...))
           : getpid();
if (id < 1)
    return_W0(id);

uint8_t buf[0x3fc];                 // 分配栈帧后的 SP + 0x0c
p = memset(buf, 0, sizeof buf);
value = sub_27B1CC(p, id, buf, 0xff, ...);  // X20 保存整个 X0

if (load8(obj + 0x876) != 0) {
    int32_t r = fork();
    if (r != 0)
        return_W0(r);               // 包括 -1
}
sub_27B29C(...);
sub_27B350(obj, buf, value, ...);
_exit(127);
```

- `0x27B074` 和 `0x27B14C` 的 LDRB 使用同一个对象，中间经过多次调用。第一次读取不能替代第二次。
- `0x27B0BC/0x27B0F8` 比较 W0 与 1，CSEL 使用有符号 LT。`0x27B17C` 比较 W0 与 0，后续选择 EQ。不是两个相同的失败判断。
- `0x27B1AC` 是唯一 RET，之后的 7 条指令仍然可达。最后一条 BL 位于 `0x27B1C8`。按通用调用模型，若它返回则落到范围外；按 libc 的 `_exit` 契约，该边不可达。引擎保留这个区别，没有按地址硬删边。
- 通过 AArch64 PLT 的 ADRP/LDR 指向的 GOT 槽与 `.rela.plt`、`.dynsym` 对照：

| 调用点 | PLT | GOT | 符号 |
|---|---|---|---|
| 0x27B0EC | 0x52CE00 | 0x53CCF0 | getpid |
| 0x27B134 | 0x52CD80 | 0x53CCB0 | memset |
| 0x27B174 | 0x52D400 | 0x53CFF0 | fork |
| 0x27B1C8 | 0x52D430 | 0x53D008 | _exit |

## 为什么旧分析在第一条 BR 停止

本例是两路间接跳转，原生块之间没有循环，不需要强套循环 dispatcher。入口在 X21 中形成表基址 `0x54FDD0`。每次分派先算出两个常量，再 CSEL 选择一个索引，最后 LDR 取表项、BR 跳转。第一组中 `(0xBB40BF5B | 4) ^ 0xBB40BF5B = 4`，另一臂同理得到 8。选中的是索引，不是目标 VA。

| BR 地址 | 选择条件 | true：索引 → VA | false：索引 → VA |
|---|---|---|---|
| 0x27B0AC | 第一次标志为 0 | 4 → 0x27B0B0 | 8 → 0x27B0EC |
| 0x27B0E8 | 内部调用结果 < 1 | 2 → 0x27B19C | 1 → 0x27B128 |
| 0x27B124 | getpid 结果 < 1 | 2 → 0x27B19C | 1 → 0x27B128 |
| 0x27B170 | 第二次标志为 0 | 0 → 0x27B1B0 | 7 → 0x27B174 |
| 0x27B198 | fork 结果 == 0 | 0 → 0x27B1B0 | 6 → 0x27B19C |

索引 3、5 虽也有指向本函数的重定位，但没有任何一个已恢复的选择表达式使用它们。直接扫描整张表会错误增加块或回边。两个槽指向同一返回块也不表示两个选择条件相同。以上特征符合间接分支混淆，不能证明具体编译器版本。

## FFDec 的 Pass 流水线

按 LLVM 的 Pass 思路组织，执行对象是 FFDec 自研 MIR，不需要安装 LLVM。驱动在 [FFDec::Go](../engine/src/ffdec.rs)，没有额外命令行参数。

| 阶段 | 输入、变换和验证条件 | 本次结果 |
|---|---|---|
| [ResolveFunctionRange](../engine/src/image.rs) | 优先函数符号大小；无大小时按 ARM64 ELF 的 PT_GNU_EH_FRAME 定位 FDE，核对 CIE 编码、函数起点和长度 | 链接 VA [0x27B058, 0x27B1CC)，0x174 字节 |
| [DecodeCFG + ResolveIndirectEdges](../engine/src/native.rs) | 先走直接边；对未决 BR 建临时 SSA，按 Select 分臂求槽地址。只跟随对齐、可执行、范围内的 RELATIVE 候选。新增落点后重新分块并求解，直到没有新边 | 旧版止于第 22 条指令。现在覆盖全部 93 条、342 条 P-code、7 块 10 条内部边 |
| [LiftSSA](../engine/src/native/lift.rs) | Load 的实值作为 Switch 索引，不匹配的实际地址送 ResidualExit。State 和普通值均按边构造 Phi，校验可达性、支配和效果顺序 | 14 块 17 边，含合成入口、5 个未知跳转出口和 1 个范围外落点 |
| [RecoverDispatch](../engine/src/mir/unflatten.rs) | 先按入边事实特化、再融合直线块。此时还需要原始 Phi，不能提前全局消除 | 12 块 15 边 |
| [GuardTables](../engine/src/mir/indirect.rs) | 实际读值等于按条件选出的预期地址时，使用还原条件；否则用同一读值走原 Switch。补齐两条路径的 Phi 和 State，再校验 | 5 个原条件 + 5 个地址校验；22 块 35 边 |
| [Optimize](../engine/src/mir/passes.rs) → Verify → [HIR](../engine/src/hir.rs) | 迭代折叠、公共表达式消除、死值清理，最后验证并输出。未知调用不猜契约 | MIR 指令 356 → 165，186 次改写，0 次 MBA 证明 |

实际表在可写的 .data。上图 7 块是便于审阅的初值视图；22 块是含备用路径的执行图。后者保留每次表读取、参数和调用顺序，既能处理表项改指另一已知目标，也能报告未知地址。地址采用链接 VA，模拟运行时指针须使用同一坐标系。当前识别范围为可静态求值的单条件、64 位加载和 AArch64 RELA，不把其他间接跳转自动当作同类。

## 如何复核

在现有 FFDecParams 中指定 Protect::OLLVM、binary_path 指向 libtersafe.so、image_base 为 None、entry_address 为 Some(0x27B058)。运行后查看 temp_data/ollvm/。本次用独立目录，保留原有默认样本和输出。

- 输入 SHA-256：A84CEEEF9E8E94297B4BE283EB7053CC2A9719D30E991C4F6F5B54140687AF53。
- [原始 MIR](../temp_data/ollvm_27b058/temp_data/ollvm/function.raw.mir) → [分派恢复后的 MIR](../temp_data/ollvm_27b058/temp_data/ollvm/function.recovered.mir) → [优化后 MIR](../temp_data/ollvm_27b058/temp_data/ollvm/function.mir)。分派表里的 SSA 编号对应第二份文件。
- [Unicorn 参考执行](../temp_data/ollvm_27b058/reference.py) 只模拟原函数指令，所有 BL 使用模型。两次标志读值各取零和非零；首个调用返回 0、1、INT_MAX、INT_MIN、-1；fork 结果取 0、1、-1。含为覆盖分支而构造的非常规返回值。
- [MIR 事件对照](../temp_data/ollvm_27b058/driver/src/validate.rs) 采用相同读值和调用结果，对照读地址与位宽、写地址与值、调用点、调用目标、ABI 输入以及 W0 或退出事件。60 组、8 条路径，44 次返回、16 次退出；原始与优化 MIR 均匹配。另测表项为另一已知地址、未知地址两种情况。未运行真实 Android 环境，也没有证明内部函数的语义。
- 项目回归：cargo test --manifest-path engine/Cargo.toml --locked --lib --test native --test loader，11 项通过。新增合成 ELF 用例独立于本地 SO。
