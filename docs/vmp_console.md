# MSVC 编译与 VMProtect 命令行虚拟化流程

本文介绍如何把 C/C++ 代码编译为 x64 Release 二进制，再调用 VMProtect_Con.exe 对指定函数进行虚拟化。函数内容可以任意替换；示例中的 test_target、sample 等名称也可以修改，保持源码、构建命令和保护配置一致即可。

以下路径全部为相对路径。命令在 **x64 Native Tools Command Prompt for VS 2022（cmd）** 中执行，起始目录为项目根目录。保护配置已在 VMProtect Ultimate 3.9.4 上验证。

## 1. 准备测试代码

按任务创建目录，将源码保存为 temp_data/vmp_test/sample.cpp：

~~~bat
mkdir temp_data\vmp_test\release
~~~

下面是可直接替换函数体的例子：

~~~cpp
#include <cstdint>
#include <iostream>

// 导出名称方便在 VMP 中选择；禁止内联以保留独立函数。
extern "C" __declspec(dllexport) __declspec(noinline)
std::uint32_t test_target(std::uint32_t x, std::uint32_t y)
{
    // 替换为自己的测试逻辑。
    return (x + y) ^ 0x12345678u;
}

int main()
{
    std::uint32_t x, y;
    if (!(std::cin >> x >> y)) {
        return 1;
    }
    std::cout << test_target(x, y) << '\n';
    return 0;
}
~~~

extern "C" 便于使用稳定的导出名称，dllexport 让 VMP 能按导出名称找到函数，noinline 保留独立函数。确保程序实际调用目标函数，尽量使用运行时输入。

已有工程可以保留自己的业务逻辑、源文件和库依赖。下面的 cl 命令用于独立的单文件样本；多文件工程使用自身的 Release x64 构建方式即可。

## 2. 使用 MSVC 编译 Release 二进制

在 x64 开发者命令提示符中确认 cl.exe、dumpbin.exe 可用，然后执行：

~~~bat
pushd temp_data\vmp_test\release
cl.exe /nologo /O2 /DNDEBUG /MD /EHsc /W4 /std:c++17 /utf-8 /Zi ..\sample.cpp /Fo"sample.obj" /Fd"sample.compiler.pdb" /Fe"sample.exe" /link /DEBUG /INCREMENTAL:NO /MAP:"sample.map" /PDB:"sample.pdb"
popd
~~~

确认编译成功后继续。关键选项：

| 选项 | 作用 |
|---|---|
| /O2 | 启用 Release 优化 |
| /DNDEBUG | 定义 Release 常用宏 |
| /MD | 使用动态 Release C/C++ 运行库 |
| /Zi、链接器 /DEBUG | 生成分析用符号，仍保持优化构建 |
| /MAP | 生成函数映射文件 |
| /INCREMENTAL:NO | 关闭增量链接 |

检查目标导出函数：

~~~bat
dumpbin /exports temp_data\vmp_test\release\sample.exe
~~~

导出表应包含 test_target。可记录其 RVA，分析时使用实际加载基址加 RVA 定位函数；每次重新编译应重新核对。

## 3. 创建 VMP 项目配置

将以下完整内容保存为 temp_data/vmp_test/sample.vmp：

~~~xml
<?xml version="1.0" encoding="UTF-8"?>
<Document>
    <Protection InputFileName="release\sample.exe" OutputFileName="release\sample.vmp.exe" Options="0" CheckKernelDebugger="false" CompressionMode="0" VMCodeSectionName=".vmp">
        <Folders />
        <Procedures>
            <Procedure MapAddress="test_target" IncludedInCompilation="true" Options="0" CompilationType="0" />
        </Procedures>
    </Protection>
    <DLLBox />
    <Script IncludedInCompilation="true"><![CDATA[
function OnBeforeCompilation()
    -- 编译前清零额外保护选项，并检查实际生效值。
    local core = vmprotect.core()
    core:setOptions(ProjectOption.None)
    local options = core:options()
    assert(options == 0, "Expected project options = 0, got " .. tostring(options))
    print("Verified project options = 0: packing/debugger/VM detection disabled")
end
]]></Script>
</Document>
~~~

InputFileName、OutputFileName 相对于 .vmp 文件所在目录。**MapAddress 填写实际导出函数名称**；CompilationType="0" 表示 **Virtualization**。保护多个函数时，在 Procedures 中添加对应的 Procedure。

该配置的额外保护选项如下：

| 配置项 | 设置 |
|---|---|
| 调试器检测 | 关闭 |
| 内核调试器检测 | 关闭 |
| 虚拟工具检测 | 关闭 |
| 压缩输出文件 | 否 |
| 导入、资源和内存保护 | 关闭 |
| 移除调试信息、移除重定位 | 关闭 |
| 函数附加选项 | Options="0" |

已验证的版本载入 Options="0" 的项目时仍会默认附加 StripDebugInfo。因此保留上述脚本，在编译前显式设置 ProjectOption.None，并断言实际值为 0。

## 4. 调用 VMProtect_Con.exe

设置控制台程序的位置。下面的工具路径仅为示例，按实际目录关系修改，仍使用相对路径：

~~~bat
set "VMP_CON=..\tools\VMProtect3.9.4\VMProtect_Con.exe"
~~~

从项目根目录调用：

~~~bat
"%VMP_CON%" temp_data\vmp_test\release\sample.exe temp_data\vmp_test\release\sample.vmp.exe -pf temp_data\vmp_test\sample.vmp -we
~~~

参数依次为输入二进制、输出二进制；-pf 指定保护项目，-we 将警告作为错误处理。

确认退出码为 0，并检查日志：

- 目标函数为 test_target，且保护标记为 [V]。
- 出现脚本输出：Verified project options = 0: packing/debugger/VM detection disabled。
- 编译完成、保存完成。

产物为：

~~~text
temp_data/vmp_test/release/sample.exe       原始 Release 程序
temp_data/vmp_test/release/sample.vmp.exe   函数虚拟化后的程序
~~~

替换代码后，先重新编译原始程序，再运行 VMP；目标函数更名时同步修改 MapAddress。

## 5. 比较保护前后结果

对于上方读取两个整数的例子，用同一输入运行两个程序：

~~~bat
>temp_data\vmp_test\release\input.txt echo 123 4456
temp_data\vmp_test\release\sample.exe <temp_data\vmp_test\release\input.txt >temp_data\vmp_test\release\original.txt
temp_data\vmp_test\release\sample.vmp.exe <temp_data\vmp_test\release\input.txt >temp_data\vmp_test\release\protected.txt
fc /b temp_data\vmp_test\release\original.txt temp_data\vmp_test\release\protected.txt
~~~

分别确认两个程序成功退出，再检查输出一致。其他代码按实际输入方式传递参数，比较返回值、输出或文件结果。

保护日志中的 [V] 确认函数被选择虚拟化，运行比较确认所测输入下行为一致，两项都应检查。需要定位保护后的函数时，再用 dumpbin /exports 查看导出 RVA。

