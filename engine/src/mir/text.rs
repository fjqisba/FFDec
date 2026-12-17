use super::*;
use std::fmt::Write;
impl MirFunction {
    pub fn text(&self) -> String {
        let mut out = format!("fn {} -> b{} ; integer-return contract\n", self.name, self.return_bits);
        for p in &self.parameters {
            writeln!(out, "  %{}: {:?} = input {}", p.value.0, self.values[p.value.0].ty, p.name).unwrap();
        }
        for (i, v) in self.values.iter().enumerate() {
            if let ValueDef::Constant(c) = &v.def {
                writeln!(out, "  %{i}: b{} = {}", c.width, c.hex()).unwrap();
            }
        }
        for (i, b) in self.blocks.iter().enumerate() {
            writeln!(out, "bb{i}: ; {} origins, first={:x?}", b.origins.len(), b.origins.first()).unwrap();
            for id in b.phis.iter().chain(&b.body) {
                let inst = self.insts[id.0].as_ref().unwrap();
                for (k, v) in inst.results.iter().enumerate() {
                    if k != 0 {
                        out.push_str(", ");
                    }
                    write!(out, "  %{}: {:?}", v.0, self.values[v.0].ty).unwrap();
                }
                writeln!(out, " = {:?} ; {:x?}", inst.kind, inst.origins.first()).unwrap();
            }
            writeln!(out, "  {:?}", b.terminator.as_ref().unwrap()).unwrap();
        }
        for (i, e) in self.edges.iter().enumerate() {
            writeln!(out, "edge e{i}: bb{} -> bb{}", e.from.0, e.to.0).unwrap();
        }
        out
    }
}
