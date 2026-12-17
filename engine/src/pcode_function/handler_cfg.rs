use super::PcodeFunction;
use std::{collections::{HashMap, HashSet}, fmt::Write, fs, path::{Path, PathBuf}};

impl PcodeFunction {
    /// 除展示用的 VM_ENTRY 外，每个节点对应一个基本块，每个 VM_Handler 占一行。
    pub fn handler_cfg_dot(&self) -> String {
        let mut dot = String::from("digraph VM_Handler_CFG {\n");
        dot.push_str(r##"  graph [bgcolor="#f7f9fc", pad=0.25, nodesep=0.28, ranksep=0.28, splines=polyline, ordering=out];
  node [shape=box, style="rounded,filled", fontname="Courier New", fontsize=12, height=0.36, margin="0.14,0.06", color="#94a6bc", fillcolor="white", fontcolor="#152d45"];
  edge [color="#657e96", arrowsize=0.65, penwidth=1.2];
"##);
        // 初始化阶段不属于 Handler 图。仅在导出时补上原函数入口，不能用入度推断入口。
        if self.handler_cfg.values().any(|h| h.is_entry) {
            writeln!(dot, r##"  VM_ENTRY [label="VM_ENTRY\nVA: 0x{:X}", fillcolor="#065f46", color="#064e3b", fontcolor="white", penwidth=2];"##, self.entry_address).unwrap();
            dot.push_str("  { rank=source; VM_ENTRY; }\n");
        }
        let mut edges = String::new();
        for block in self.handler_blocks() {
            let start @ (vip, rip) = block[0];
            let tail = &self.handler_cfg[block.last().unwrap()];
            let count = block.len();
            let mut label = String::new();
            for current in block {
                let h = &self.handler_cfg[&current];
                write!(label, "0x{:X} : 0x{:X}  {}", current.0, current.1, h.semantic).unwrap();
                if matches!(h.semantic, super::HandlerSemantic::PushVsp | super::HandlerSemantic::PopVsp) {
                    write!(label, ".{}", self.lifter.vm_registers().0.size * 8).unwrap();
                }
                if let Some((offset, _)) = h.countdown {
                    write!(label, "  ; JCC (frame+0x{offset:X}) - 1").unwrap();
                } else if h.semantic == super::HandlerSemantic::PopVip {
                    // 图角色与栈操作分开，后继数本身不能证明目标来自跳转表。
                    match h.successors.len() {
                        1 => label.push_str("  ; JMP"),
                        2 => label.push_str("  ; JCC"),
                        n if n > 2 => write!(label, "  ; MULTI ({n})").unwrap(),
                        _ => {}
                    }
                }
                label.push_str("\\l");
            }
            let style = if self.handler_cfg[&start].is_entry {
                writeln!(edges, r##"  VM_ENTRY -> v{vip:X}_r{rip:X} [color="#047857", penwidth=2];"##).unwrap();
                r##", color="#047857", fillcolor="#d1fae5", penwidth=2"##
            } else if tail.is_exit {
                r##", color="#be4057", fillcolor="#ffe4e6", penwidth=2"##
            } else if tail.successors.len() > 1 {
                r##", color="#b45309", fillcolor="#fff1ce", penwidth=2"##
            } else { "" };
            writeln!(dot, r#"  v{vip:X}_r{rip:X} [label="{label}", tooltip="{count} VM instructions"{style}];"#).unwrap();
            // 块尾的后继必为另一个块的入口或本块的回边；条件也从块尾读取。
            for &(v, r) in &tail.successors {
                let style = if let Some((_, zero)) = tail.countdown {
                    if v == zero { r##" [label="zero", color="#be4057", penwidth=1.6]"## }
                    else { r##" [label="nonzero", color="#047857", penwidth=1.6]"## }
                } else if tail.successor_conditions.contains_key(&(v, r)) {
                    r##" [color="#b45309", penwidth=1.6]"##
                } else { "" };
                writeln!(edges, "  v{vip:X}_r{rip:X} -> v{v:X}_r{r:X}{style};").unwrap();
            }
        }
        dot.push_str(&edges);
        dot.push_str("}\n");
        dot
    }

    /// DOT 和 Lift 共用块边界。先从块首走，最后处理没有天然入口的独立环。
    pub(super) fn handler_blocks(&self) -> Vec<Vec<(u64, u64)>> {
        let mut incoming = HashMap::new();
        let mut leaders = HashSet::new();
        for (&key, h) in &self.handler_cfg {
            if h.is_entry { leaders.insert(key); }
            for &next in &h.successors {
                let count = incoming.entry(next).or_insert(0);
                *count += 1;
                if *count > 1 || h.successors.len() != 1 || h.successor_conditions.contains_key(&next) || h.countdown.is_some() || h.is_exit {
                    leaders.insert(next);
                }
            }
        }
        let mut keys: Vec<_> = self.handler_cfg.keys().copied().collect();
        leaders.extend(keys.iter().copied().filter(|k| !incoming.contains_key(k)));
        keys.sort_unstable_by_key(|k| (!leaders.contains(k), *k));
        let mut visited = HashSet::new();
        let mut blocks = Vec::new();
        for start in keys {
            if !visited.insert(start) { continue; }
            let mut block = vec![start];
            while let [next] = self.handler_cfg[block.last().unwrap()].successors.as_slice() {
                if leaders.contains(next) || !visited.insert(*next) { break; }
                block.push(*next);
            }
            blocks.push(block);
        }
        blocks
    }

    /// 按同一个文件名前缀输出 DOT 源文件与 SVG，使用 Rust 的 dot 布局引擎。
    pub fn write_handler_cfg(&self, prefix: impl AsRef<Path>) -> crate::pcode::Result<(PathBuf, PathBuf)> {
        let dot_path = prefix.as_ref().with_extension("dot");
        let svg_path = prefix.as_ref().with_extension("svg");
        if let Some(dir) = dot_path.parent() { fs::create_dir_all(dir)?; }
        let dot = self.handler_cfg_dot();
        fs::write(&dot_path, &dot)?;
        let svg = graphviz_pure::render_dot(&dot, "dot", "svg")?.into_output();
        fs::write(&svg_path, svg)?;
        Ok((dot_path, svg_path))
    }
}
