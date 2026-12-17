use crate::PcodeFunction;
use crate::disasm::Architecture;
use crate::pcode::PcodeLifter;
use crate::{
    image::BinaryImage,
    mir::{EffectOp, InstKind, MirFunction, Terminator},
    native::{self, NativeFunction},
    pcode::Result,
};
use std::rc::Rc;
use std::{
    fmt::Write,
    fs,
    path::{Path, PathBuf},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Protect {
    OLLVM,
    VMP,
}

/// 一次工作的目标参数，通过 Go 传入核心。
#[derive(Debug)]
pub struct FFDecParams {
    pub protect: Protect,
    /// 目标二进制文件路径。
    pub binary_path: PathBuf,
    /// 传运行时地址时，PE 填模块基址，ELF 填加载偏移；None 表示使用链接 VA。
    pub image_base: Option<u64>,
    /// 函数 VA；None 采用文件头入口。没有默认入口的共享库需指定地址。
    pub entry_address: Option<u64>,
}

/// FFDec 核心，统一承接工作入口。
#[derive(Default)]
pub struct FFDec {
    /// 两个前端与符号执行器共享同一份输入映像。
    pub image: Option<Rc<BinaryImage>>,
    /// 当前目标的 Capstone 引擎，直接提供原生解码和指令详情。
    pub disassembler: Option<Rc<capstone::Capstone>>,
    /// 纯 Rust SLEIGH 前端，独立生成 P-code。
    pub lifter: Option<Rc<PcodeLifter>>,
    /// 当前分析函数，入口由本次工作参数确定。
    pub function: Option<PcodeFunction>,
}

impl FFDec {
    pub fn new() -> Self {
        Self::default()
    }

    /// 接收本次工作目标；日志由 main 统一初始化。
    #[allow(non_snake_case)] // 沿用 NeREUS 的 Go 入口命名。
    pub fn Go(&mut self, params: FFDecParams) {
        log::info!("目标文件：{}", params.binary_path.display());
        log::debug!("镜像基址：{:x?}，入口地址：{:x?}", params.image_base, params.entry_address);
        *self = Self::default();
        let image = Rc::new(BinaryImage::open(&params.binary_path).expect("映像加载失败"));
        let (entry, end) = image.entry(params.entry_address, params.image_base).expect("入口解析失败");
        let (cs, lifter) = image.decoders(entry).expect("目标架构初始化失败");
        let disassembler = Rc::new(cs);
        self.image = Some(image.clone());
        self.disassembler = Some(disassembler.clone());
        self.lifter = Some(lifter.clone());
        let base = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().join("temp_data");
        let dir = base.join(match params.protect {
            Protect::OLLVM => "ollvm",
            Protect::VMP => "decompile",
        });
        fs::create_dir_all(&dir).expect("创建输出目录失败");
        if params.protect == Protect::OLLVM && matches!(image.as_ref(),BinaryImage::Elf(e) if e.is_object()) {
            let object_dir = dir.join(params.binary_path.file_stem().unwrap());
            fs::create_dir_all(&object_dir).expect("创建对象输出目录失败");
            if native::object::recover(&image, &disassembler, lifter.clone(), entry, &object_dir).expect("对象分派恢复失败") {
                log::info!("对象分析输出：{}", object_dir.display());
                return;
            }
        }
        log::info!("保护类型：{:?}，输出：{}", params.protect, dir.display());
        // 当前两个默认样本的整数返回值均为 32 位，独立于机器地址宽度。
        let (ir, mut summary) = match params.protect {
            Protect::OLLVM => {
                let code = NativeFunction::decode_with(&image, entry, end, &disassembler, lifter).expect("原生 CFG 解码失败");
                let start = code.entry;
                let (blocks, edges) = code.counts();
                let bound = end.map(|v| format!("{v:#x}")).unwrap_or_else(|| "unknown".to_string());
                let summary = format!(
                    "entry={start:#x} end={bound} instructions={} pcode={} blocks={blocks} edges={edges}",
                    code.instruction_count, code.op_count
                );
                native::write_graph(&dir, "native.raw", &code.dot()).expect("导出原生 CFG 失败");
                (code.lift_mir(32).expect("原生 MIR 导入失败"), summary)
            }
            Protect::VMP => {
                assert!(
                    !matches!(lifter.architecture, Architecture::Arm | Architecture::Thumb),
                    "已识别 {:?}，VMP 尚不支持该架构的保存区",
                    lifter.architecture
                );
                let function = self.function.insert(PcodeFunction::new(entry, image, disassembler, lifter));
                function.explore_cfg();
                let prefix = dir.join(format!("handler_cfg_{:X}", function.entry_address));
                function.write_handler_cfg(prefix).expect("导出 Handler CFG 失败");
                let summary = format!("entry={entry:#x} handlers={}", function.handler_cfg.len());
                (function.lift_mir(32).expect("Handler Lift 失败"), summary)
            }
        };
        log::info!("{summary}");
        fs::write(dir.join("function.raw.mir"), ir.text()).unwrap();
        let ir = if params.protect == Protect::OLLVM {
            // 先按入边特化 CFF，再恢复表驱动分支。通用优化会消去 Phi，必须放在重建之后。
            let (plan, mut dispatch) = ir.analyze_dispatch().expect("分派分析失败");
            let mut recovered = ir.apply_dispatch(plan).expect("重建控制流失败");
            write!(summary, "\nlift-ssa: blocks={} edges={}", ir.blocks.len(), ir.edges.len()).unwrap();
            write!(summary, "\nrecover-dispatch: blocks={} edges={}", recovered.blocks.len(), recovered.edges.len()).unwrap();
            if let Some(BinaryImage::Elf(elf)) = self.image.as_deref() {
                let n = recovered.guard_tables(elf, &mut dispatch).expect("间接分派恢复失败");
                write!(summary, "\nguard-tables: branches={n} blocks={} edges={}", recovered.blocks.len(), recovered.edges.len()).unwrap();
            }
            fs::write(dir.join("function.recovered.mir"), recovered.text()).unwrap();
            fs::write(dir.join("dispatch.md"), dispatch).unwrap();
            recovered
        } else {
            ir
        };
        self.export(ir, &dir, params.protect, &summary).expect("MIR 优化或输出失败");
    }

    fn export(&self, mut f: MirFunction, dir: &Path, protect: Protect, summary: &str) -> Result<()> {
        let report = f.optimize()?;
        let elf = match self.image.as_deref() {
            Some(BinaryImage::Elf(image)) => Some(image),
            _ => None,
        };
        let source = crate::hir::source::SourceView::new(&f, elf);
        let mut coverage = String::new();
        for (i, inst) in f.insts.iter().enumerate() {
            let Some(inst) = inst else { continue };
            if let InstKind::Effect { op: EffectOp::Call { indirect, .. }, args, .. } = &inst.kind {
                if source.import(crate::mir::InstId(i)).is_some() {
                    continue;
                }
                let target = f.constant_value(args[0]).map(|value| value.hex()).unwrap_or_else(|| format!("%{}", args[0].0));
                writeln!(
                    coverage,
                    "{:#x} {} {target}: unknown call contract",
                    inst.origins.first().map_or(0, |origin| origin.0),
                    if *indirect { "call_indirect" } else { "call" }
                )?;
            }
        }
        let outcome = format!(
            "recovered blocks={} edges={} branches={}",
            f.blocks.len(),
            f.edges.len(),
            f.blocks.iter().filter(|b| matches!(b.terminator, Some(Terminator::Branch { .. }))).count()
        );
        log::info!("{outcome}");
        let mut stages = format!(
            "{summary}\n{}\n{outcome}\ninsts={} -> {} rewrites={} mba_proofs={}\n",
            report.stages.join("\n"),
            report.before,
            report.after,
            report.rewrites,
            report.mba_proofs
        );
        fs::write(dir.join("function.mir"), f.text())?;
        if protect == Protect::OLLVM {
            native::write_graph(dir, "native.recovered", &f.native_dot())?;
        }
        let hir = f.lower_hir()?;
        match hir.to_c() {
            Ok(text) => fs::write(dir.join("function.c"), text)?,
            Err(reason) => {
                fs::write(dir.join("function.diagnostic.c"), hir.pseudocode()?)?;
                fs::write(dir.join("incomplete.txt"), format!("{reason}\n{coverage}"))?;
                log::warn!("{reason}");
            }
        }
        fs::write(dir.join("function.pseudo.c"), source.decompile(&mut stages)?)?;
        fs::write(dir.join("passes.txt"), stages)?;
        Ok(())
    }
}
