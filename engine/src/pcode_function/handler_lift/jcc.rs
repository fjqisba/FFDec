//! 将二目标 POP_VIP 还原成比较。只在块入口值上作全域证明，不使用首次探索的路径约束。
use super::{HandlerIr, Key, Terminator, Value};
use crate::{Expr, pcode::{Opcode::*, Varnode}, symbolic::mba::MbaBudget};
use std::{collections::{HashMap, HashSet}, rc::Rc};

impl HandlerIr<'_> {
    pub(super) fn recover_jcc(&mut self) {
        let mut parents: HashMap<Key, Vec<Key>> = HashMap::new();
        for (&key, block) in &self.blocks {
            let mut edge = |next| parents.entry(next).or_default().push(key);
            match &block.terminator {
                Terminator::Return(_) => {}
                Terminator::Jump(next) => edge(*next),
                Terminator::Branch { yes, no, .. } => { edge(*yes); edge(*no); }
                Terminator::Switch { targets, .. } => targets.iter().copied().for_each(edge),
                Terminator::IndexedSwitch { cases, default, .. } => { edge(*default); cases.iter().copied().for_each(edge); }
            }
        }
        let unique = self.spec.space("unique").unwrap().id;
        let mut replacements = Vec::new();
        for (&key, block) in &self.blocks {
            let Terminator::Switch { vip, targets } = &block.terminator else { continue };
            if targets.len() != 2 || vip.depth() > MbaBudget::default().max_depth { continue; }
            let mut sources: HashMap<Varnode, Option<Value>> = HashMap::new();
            // 优先比较本块的槽；失败时尝试展开跨块标志，或把掩码结果作为比较操作数。
            for (expand, mask) in [(false, false), (true, false), (false, true)] {
                if expand && !sources.values().flatten().any(|v| v.as_const().is_none()) { continue; }
                let mut atoms = Vec::new();
                let mut masked = false;
                let input = rewrite(vip, &mut |node| {
                    let atom = match node.as_ref() {
                        Expr::Memory { space, address, size } => {
                            let slot = Varnode::new(*space, address.as_const()? as u64, *size);
                            let source = sources.entry(slot).or_insert_with(|| self.origin(key, slot, &parents));
                            if let Some(v) = source && (expand || v.as_const().is_some()) { return Some(v.clone()); }
                            node.clone()
                        }
                        _ if mask => {
                            let value = masked_operand(node)?;
                            masked = true;
                            value
                        }
                        _ => return None,
                    };
                    // MBA 仅接受纯值。独立槽视为自由变量，证明成功也适用于可能相关的实际取值。
                    let i = atoms.iter().position(|v| *v == atom).unwrap_or_else(|| {
                        atoms.push(atom);
                        atoms.len()-1
                    });
                    Some(Rc::new(Expr::Input(Varnode::new(unique, i as u64, node.size()))))
                });
                let Some(input) = input else { continue };
                if mask && !masked { continue; }
                // 证明整个 VIP 与 ite(c, vip1, vip2) 等价，再按实际常量绑定边，不能依赖发现顺序。
                let result = input.simplify_mba(None, MbaBudget::default());
                if let Expr::Ite { condition, yes, no } = result.expression.as_ref()
                    && matches!(condition.as_ref(), Expr::Op { opcode: IntEqual | IntNotEqual | IntLess | IntLessEqual | IntSLess | IntSLessEqual, .. })
                    && let Some(&yes) = targets.iter().find(|t| yes.as_const() == Some(t.0 as u128))
                    && let Some(&no) = targets.iter().find(|t| no.as_const() == Some(t.0 as u128))
                    && yes != no
                    && let Some(condition) = rewrite(condition, &mut |node| match node.as_ref() {
                        Expr::Input(v) if v.space == unique => Some(atoms[v.offset as usize].clone()),
                        _ => None,
                    }) {
                    replacements.push((key, Terminator::Branch { condition, yes, no }));
                    break;
                }
            }
        }
        for (key, term) in replacements { self.blocks.get_mut(&key).unwrap().terminator = term; }
    }

    // 反向只穿过整槽复制或未写入的块。回边可能只是把同一个值搬回入口；
    // 遍历所有可达定义，必须至少有一个非循环来源，且每个来源都完全一致。
    fn origin(&self, key: Key, slot: Varnode, parents: &HashMap<Key, Vec<Key>>) -> Option<Value> {
        let mut todo = vec![(key, slot)];
        let mut seen = HashSet::new();
        let mut found = None;
        while let Some((at, slot)) = todo.pop() {
            if !seen.insert((at, slot)) { continue; }
            let incoming = parents.get(&at).into_iter().flatten().copied().map(Some)
                .chain((at == self.entry).then_some(None));
            for parent in incoming {
                let writes = parent.map_or(&self.inputs, |p| &self.blocks[&p].writes);
                let Some((v, value)) = writes.iter().find(|(v, _)| {
                    v.space == slot.space && (slot.offset.wrapping_sub(v.offset) < v.size as u64
                        || v.offset.wrapping_sub(slot.offset) < slot.size as u64)
                }) else {
                    todo.push((parent?, slot));
                    continue;
                };
                let delta = slot.offset.wrapping_sub(v.offset);
                if delta >= v.size as u64 || delta as usize + slot.size > v.size { return None; }
                let value = Expr::extract(value, delta as usize, slot.size);
                if let Expr::Memory { space, address, size } = value.as_ref() {
                    todo.push((parent?, Varnode::new(*space, address.as_const()? as u64, *size)));
                    continue;
                }
                // 复杂式中若有前驱的块入口读，搬到当前块会改变含义。
                let mut memory = HashSet::new();
                super::reads(&value, &mut memory);
                if !memory.is_empty() || found.as_ref().is_some_and(|x| *x != value) { return None; }
                found = Some(value);
            }
        }
        found
    }
}

// 对 ~(~x | k) 应用德摩根律，保留原位宽。只有简单的掩码输入才单独参与比较。
fn masked_operand(node: &Value) -> Option<Value> {
    let (x, mask) = match node.as_ref() {
        Expr::Op { opcode: IntAnd, args, .. } => (&args[0], args[1].as_const()?),
        Expr::Op { opcode: IntNegate, args, .. } => {
            let Expr::Op { opcode: IntOr, args, .. } = args[0].as_ref() else { return None };
            let Expr::Op { opcode: IntNegate, args: inner, .. } = args[0].as_ref() else { return None };
            (&inner[0], !args[1].as_const()?)
        }
        _ => return None,
    };
    if !matches!(x.as_ref(), Expr::Memory { .. } | Expr::Input(_) | Expr::Extract { .. }) { return None; }
    Expr::op(IntAnd, vec![x.clone(), Expr::constant(mask, node.size())], node.size()).ok()
}

// 保留共享 DAG。按原 opcode 重新组合，以便常量槽和切片在进入证明器前折叠。
fn rewrite(root: &Value, replace: &mut impl FnMut(&Value) -> Option<Value>) -> Option<Value> {
    fn visit(node: &Value, memo: &mut HashMap<*const Expr, Value>, replace: &mut impl FnMut(&Value) -> Option<Value>) -> Option<Value> {
        let id = Rc::as_ptr(node);
        if let Some(value) = memo.get(&id) { return Some(value.clone()); }
        let value = if let Some(v) = replace(node) { v } else {
            let mut child = |v| visit(v, memo, replace);
            match node.as_ref() {
                Expr::Op { opcode, args, size } => Expr::op(*opcode, args.iter().map(child).collect::<Option<_>>()?, *size).ok()?,
                Expr::Ite { condition, yes, no } => Expr::ite(child(condition)?, child(yes)?, child(no)?),
                Expr::Concat { high, low } => Expr::concat(child(high)?, child(low)?),
                Expr::Extract { value, offset, size } => Expr::extract(&child(value)?, *offset, *size),
                _ => node.clone(),
            }
        };
        memo.insert(id, value.clone());
        Some(value)
    }
    visit(root, &mut HashMap::new(), replace)
}
