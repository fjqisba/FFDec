//! 状态快照：直接输出独立 SVG。只遍历 Rc 依赖，不递归展开共享表达式。
use super::{Expr, PcodeSymbolicExecutor, expr};
use crate::StateKey;
use sleigh::CompiledSpec;
use std::{collections::HashMap, fmt::Write, path::{Path, PathBuf}, rc::Rc};

impl PcodeSymbolicExecutor {
    pub(crate) fn write_state_svg(&self, state: &HashMap<StateKey, Rc<Expr>>, spec: &CompiledSpec, stage: &str, address: u64) -> PathBuf {
        let limit = match std::env::var("FFDEC_STATE_DEPTH").as_deref() {
            Ok("full") => None,
            Ok(n) => Some(n.parse().expect("FFDEC_STATE_DEPTH 应为非负整数或 full")),
            Err(std::env::VarError::NotPresent) => Some(32),
            Err(e) => panic!("读取 FFDEC_STATE_DEPTH 失败，{e}"),
        };
        let directory = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().join("temp_data/state_dag");
        std::fs::create_dir_all(&directory).expect("无法创建状态图目录");
        let file = directory.join(format!("{stage}_{address:X}.svg"));
        let svg = self.bindings_svg(state, spec, &format!("{}  /  {address:#x}", stage.to_uppercase()), limit);
        std::fs::write(&file, svg).expect("写入状态 DAG 失败");
        file
    }

    /// 深度只控制视图，所有表达式都保留在文件内，可从任一节点继续查看。
    pub fn bindings_svg(&self, state: &HashMap<StateKey, Rc<Expr>>, spec: &CompiledSpec, title: &str, limit: Option<usize>) -> String {
        let mut nodes = Vec::new();
        let mut ids = HashMap::new();
        let mut depths = HashMap::new();
        let mut pending = Vec::new();
        for (key, value) in state {
            pending.push(value.as_ref());
            if let StateKey::Memory { address, .. } = key { pending.push(address.as_ref()); }
        }
        while let Some(node) = pending.pop() {
            let std::collections::hash_map::Entry::Vacant(slot) = ids.entry(node as *const Expr) else { continue };
            slot.insert(nodes.len());
            nodes.push(node);
            node.depth_in(&mut depths);
            node.children(|child| pending.push(child));
        }
        let id = |v: &Expr| ids[&(v as *const Expr)];
        let depth = |v: &Expr| depths[&(v as *const Expr)];
        let mut bindings = Vec::new();
        for (key, value) in state {
            let (label, addr) = match key {
                StateKey::Register(v) => (expr::register_name(spec, *v), None),
                StateKey::Memory { space, address, size } => (expr::memory_name(spec, *space, *size), Some(address.as_ref())),
            };
            bindings.push((label, addr, value.as_ref()));
        }
        bindings.sort_by_key(|(name, addr, v)| (addr.is_some(), name.clone(), addr.map(depth), depth(v), id(v)));
        let max = depths.values().max().copied().unwrap_or(0);
        let count = nodes.iter().filter(|v| depth(v) > 0).count();
        let cutoff = limit.unwrap_or(max);
        let height = (bindings.len() * 32 + 178).max(940);
        let mut svg = format!(r##"<svg xmlns="http://www.w3.org/2000/svg" width="1520" height="{height}" viewBox="0 0 1520 {height}" data-limit="{cutoff}">
<title>FFDec · {}</title>
<style>
text{{font-family:'Segoe UI','Microsoft YaHei',sans-serif;fill:#172d46}}
.mono{{font-family:Consolas,'Cascadia Mono',monospace}}
.click{{cursor:pointer}} .click:hover rect{{stroke:#0b9185;stroke-width:2}}
.sub{{fill:#506783;font-size:13px}} .title{{font-size:21px;font-weight:650}}
</style>
<defs>
<marker id="tip" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0 0L10 5L0 10Z" fill="#7690aa"/></marker>
<pattern id="dots" width="22" height="22" patternUnits="userSpaceOnUse"><circle cx="3" cy="3" r="1" fill="#d6e0e9"/></pattern>
</defs>
<rect width="100%" height="100%" fill="#f4f7fb"/>
<rect width="1520" height="80" fill="#122b46"/>
<text x="30" y="34" style="fill:#f8fbff;font-size:22px;font-weight:650">FFDec　符号依赖图</text>
<text x="31" y="60" class="mono" style="fill:#8ce1d4;font-size:15px">{}</text>
<text x="1486" y="46" text-anchor="end" style="fill:#d5e7f6;font-size:16px">{} 个绑定　　 {count} 个运算节点　　 最大深度 {max}　　 显示阈值 {}</text>
<g id="overview">
<text x="30" y="118" class="title">状态概览</text>
<text x="305" y="118" class="sub">直接输入 → 运算 → 绑定　　用浏览器打开可选择寄存器、查看内存地址和逐层追踪依赖</text>
"##, xml(title), xml(title), bindings.len(), limit.map_or("全部".to_owned(), |n| n.to_string()));
        // 静态预览保留每个绑定的一跳图；浏览器从同一份节点数据按需绘制多层 DAG。
        let label = |v: &Expr| match v {
            Expr::Const { .. } | Expr::Input(_) | Expr::FlagInput(_) => v.format(spec),
            Expr::Op { opcode, size, .. } => format!("{opcode:?}{}", size * 8),
            Expr::Memory { space, size, .. } => format!("{}_init", expr::memory_name(spec, *space, *size)),
            Expr::Extract { offset, size, .. } => format!("Extract [{}:{}]", (offset+size)*8-1, offset*8),
            Expr::Concat { .. } => "Concat".to_owned(),
            Expr::Ite { .. } => "ITE".to_owned(),
        };
        for (i, (name, addr, v)) in bindings.iter().enumerate() {
            let y = 141 + i * 32;
            let mut args = Vec::new();
            v.children(|c| args.push(label(c)));
            let dest = addr.map_or_else(|| name.clone(), |a| format!("{name}[{} · n{}]", label(a), id(a)));
            let fill = if depth(v) > cutoff { "#fff2dd" } else { "#d9f2ee" };
            writeln!(svg, r##"<g transform="translate(30 {y})" data-name="{}" data-addr="{}" data-value="{}">
<rect width="1460" height="29" rx="5" fill="white"/><path d="M585 14H659 M970 14H1045" stroke="#7690aa" marker-mid="url(#tip)" marker-end="url(#tip)"/>
<rect x="665" width="300" height="29" rx="5" fill="{fill}"/><text class="mono" x="14" y="20">{}</text><text class="mono" x="680" y="20">{}</text><text class="mono" x="1060" y="20">{}</text><text class="sub" x="1440" y="19" text-anchor="end">深度 {}</text></g>"##,
                xml(name), addr.map_or(String::new(), |a| id(a).to_string()), id(v), xml(&args.join(" , ")), xml(&label(v)), xml(&dest), depth(v)).unwrap();
        }
        svg.push_str("</g>\n<defs id=\"expressions\">\n");
        for node in nodes {
            let mut inputs = String::new();
            node.children(|child| write!(inputs, "{} ", id(child)).unwrap());
            let kind = match node {
                Expr::Input(_) | Expr::FlagInput(_) => "input", Expr::Const { .. } => "const",
                Expr::Memory { .. } => "memory", Expr::Ite { .. } => "ite", _ => "op",
            };
            writeln!(svg, r#"<g data-k="{kind}" data-label="{}" data-bits="{}" data-depth="{}" data-in="{}"/>"#,
                xml(&label(node)), node.size() * 8, depth(node), inputs.trim_end()).unwrap();
        }
        svg.push_str("</defs>\n<script><![CDATA[\n");
        svg.push_str(include_str!("dag.js"));
        svg.push_str("\n]]></script>\n</svg>");
        svg
    }
}

fn xml(value: &str) -> String {
    value.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;")
}
