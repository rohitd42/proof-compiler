//! Control-flow facts: an ordering that isolates loops, and register liveness.

use crate::ir::{Function, Op, Reg, Value};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// A weak topological order (Bourdoncle 1993). Every cycle passes through the
/// head of some `Loop`, so executing elements in order and repeating each loop
/// visits everything, including irreducible control flow.
#[derive(Debug, PartialEq)]
pub enum Elem {
    Block(usize),
    Loop { head: usize, body: Vec<Elem>, blocks: Rc<BTreeSet<usize>> },
}

pub struct Cfg {
    pub index: HashMap<String, usize>,
    pub order: Vec<Elem>,
    pub succ: Vec<Vec<usize>>,
    /// Registers whose value is still needed when a block starts (after its phis).
    pub live_in: Vec<BTreeSet<Reg>>,
}

struct Wto<'a> {
    succ: &'a [Vec<usize>],
    dfn: Vec<usize>,
    num: usize,
    stack: Vec<usize>,
}

impl Wto<'_> {
    fn visit(&mut self, v: usize, out: &mut Vec<Elem>) -> usize {
        self.stack.push(v);
        self.num += 1;
        self.dfn[v] = self.num;
        let mut head = self.num;
        let mut is_loop = false;
        for &s in &self.succ[v] {
            let min = if self.dfn[s] == 0 { self.visit(s, out) } else { self.dfn[s] };
            if min <= head {
                head = min;
                is_loop = true;
            }
        }
        if head == self.dfn[v] {
            self.dfn[v] = usize::MAX;
            let mut top = self.stack.pop().unwrap();
            if is_loop {
                let mut blocks = BTreeSet::from([v]);
                while top != v {
                    self.dfn[top] = 0;
                    blocks.insert(top);
                    top = self.stack.pop().unwrap();
                }
                let mut body = vec![];
                for &s in &self.succ[v] {
                    if self.dfn[s] == 0 {
                        self.visit(s, &mut body);
                    }
                }
                body.reverse();
                out.push(Elem::Loop { head: v, body, blocks: Rc::new(blocks) });
            } else {
                out.push(Elem::Block(v));
            }
        }
        head
    }
}

/// Order reachable blocks from block 0. Elements are built back to front.
pub fn order(succ: &[Vec<usize>]) -> Vec<Elem> {
    let mut w = Wto { succ, dfn: vec![0; succ.len()], num: 0, stack: vec![] };
    let mut out = vec![];
    w.visit(0, &mut out);
    out.reverse();
    out
}

fn value_regs(v: &Value, out: &mut BTreeSet<Reg>) {
    match v {
        Value::Reg(r) => {
            out.insert(*r);
        }
        Value::Splat(v) => value_regs(&v.1, out),
        Value::Agg(vs) => vs.iter().for_each(|(_, v)| value_regs(v, out)),
        _ => {}
    }
}

fn op_regs(op: &Op, out: &mut BTreeSet<Reg>) {
    let mut add = |v: &Value| value_regs(v, out);
    match op {
        Op::Bin(_, _, _, a, b) | Op::Icmp(_, _, _, a, b) | Op::FBin(_, _, _, a, b) | Op::Fcmp(_, _, _, a, b) => {
            add(a);
            add(b);
        }
        Op::Cast(_, _, _, v, _) | Op::FNeg(_, _, v) => add(v),
        Op::AtomicRmw { ptr, value, .. } => {
            add(ptr);
            add(value);
        }
        Op::CmpXchg { ptr, expected, new, .. } => {
            add(ptr);
            add(expected);
            add(new);
        }
        Op::Select(a, b, c) | Op::InsertElement(a, b, c) | Op::Shuffle(a, b, c) => {
            add(&a.1);
            add(&b.1);
            add(&c.1);
        }
        Op::Freeze(v) => add(&v.1),
        Op::Gep(_, _, b, idx) => {
            add(&b.1);
            idx.iter().for_each(|i| add(&i.1));
        }
        Op::Load { ptr, .. } => add(ptr),
        Op::Store { value, ptr, .. } => {
            add(value);
            add(ptr);
        }
        Op::Alloca { count, .. } => {
            if let Some(c) = count {
                add(&c.1);
            }
        }
        Op::Call(c) | Op::Invoke(c, ..) => {
            add(&c.callee);
            c.args.iter().for_each(|a| add(&a.2));
        }
        Op::ExtractValue(v, _) => add(&v.1),
        Op::ExtractElement(a, b) => {
            add(&a.1);
            add(&b.1);
        }
        Op::InsertValue(a, b, _) => {
            add(&a.1);
            add(&b.1);
        }
        Op::CondBr(c, ..) => add(c),
        Op::Switch(v, ..) => add(&v.1),
        Op::Ret(Some(v)) => add(&v.1),
        // Phi operands are read on the incoming edge, handled separately.
        Op::Phi(..) | Op::Fence(_) | Op::LandingPad(..) | Op::Resume | Op::Br(_) | Op::Ret(None) | Op::Unreachable | Op::Nop | Op::Unsupported(_) => {}
    }
}

impl Cfg {
    pub fn new(f: &Function) -> Result<Cfg, String> {
        let index: HashMap<String, usize> =
            f.blocks.iter().enumerate().map(|(i, b)| (b.name.clone(), i)).collect();
        let mut succ = vec![];
        for b in &f.blocks {
            let mut s = vec![];
            for name in b.successors() {
                s.push(*index.get(name).ok_or_else(|| format!("jump to missing block %{name}"))?);
            }
            succ.push(s);
        }
        let live_in = liveness(f, &succ);
        Ok(Cfg { index, order: order(&succ), live_in, succ })
    }
}

impl Cfg {
    /// Blocks where every trip around the loop headed by `head` can be interrupted
    /// exactly once, in execution order. Starts with the head itself.
    pub fn cut_points(&self, head: usize) -> Vec<usize> {
        fn find(elems: &[Elem], head: usize) -> Option<(&[Elem], &BTreeSet<usize>)> {
            elems.iter().find_map(|e| match e {
                Elem::Loop { head: h, body, blocks } if *h == head => Some((body.as_slice(), &**blocks)),
                Elem::Loop { body, .. } => find(body, head),
                Elem::Block(_) => None,
            })
        }
        let Some((body, blocks)) = find(&self.order, head) else { return vec![] };
        let returns_without = |skip: usize| {
            let mut seen = BTreeSet::new();
            let mut todo = vec![head];
            while let Some(b) = todo.pop() {
                for &s in self.succ[b].iter().filter(|s| blocks.contains(s) && **s != skip) {
                    if s == head {
                        return true;
                    }
                    if seen.insert(s) {
                        todo.push(s);
                    }
                }
            }
            false
        };
        // Blocks of inner loops run several times per trip, so they do not count.
        let direct = body.iter().filter_map(|e| match e {
            Elem::Block(b) => Some(*b),
            Elem::Loop { .. } => None,
        });
        std::iter::once(head).chain(direct.filter(|b| !returns_without(*b))).collect()
    }

    /// Loop heads in program order, outer loops before the loops inside them.
    /// The blocks of the loop headed by `head`.
    pub fn loop_blocks(&self, head: usize) -> BTreeSet<usize> {
        fn find(elems: &[Elem], head: usize) -> Option<&BTreeSet<usize>> {
            elems.iter().find_map(|e| match e {
                Elem::Loop { head: h, blocks, .. } if *h == head => Some(&**blocks),
                Elem::Loop { body, .. } => find(body, head),
                Elem::Block(_) => None,
            })
        }
        find(&self.order, head).cloned().unwrap_or_default()
    }

    pub fn loop_heads(&self) -> Vec<usize> {
        fn walk(elems: &[Elem], out: &mut Vec<usize>) {
            for e in elems {
                if let Elem::Loop { head, body, .. } = e {
                    out.push(*head);
                    walk(body, out);
                }
            }
        }
        let mut out = vec![];
        walk(&self.order, &mut out);
        out
    }
}

fn liveness(f: &Function, succ: &[Vec<usize>]) -> Vec<BTreeSet<Reg>> {
    let n = f.blocks.len();
    let mut uses = vec![BTreeSet::new(); n];
    let mut defs = vec![BTreeSet::new(); n];
    // Values a block hands to its successors' phis.
    let mut phi_out: HashMap<&str, BTreeSet<Reg>> = HashMap::new();
    for (i, b) in f.blocks.iter().enumerate() {
        for inst in &b.insts {
            let mut used = BTreeSet::new();
            op_regs(&inst.op, &mut used);
            uses[i].extend(used.difference(&defs[i]).copied().collect::<Vec<_>>());
            if let Op::Phi(_, incoming) = &inst.op {
                for (v, from) in incoming {
                    value_regs(v, phi_out.entry(from).or_default());
                }
                // A phi's own value is set on the edge, so it is live on entry.
                uses[i].extend(inst.dst);
            }
            defs[i].extend(inst.dst);
        }
    }
    let phis: Vec<BTreeSet<Reg>> = f
        .blocks
        .iter()
        .map(|b| b.insts.iter().filter(|i| matches!(i.op, Op::Phi(..))).filter_map(|i| i.dst).collect())
        .collect();
    let mut live: Vec<BTreeSet<Reg>> = uses.clone();
    loop {
        let mut changed = false;
        for i in (0..n).rev() {
            let mut out = phi_out.get(f.blocks[i].name.as_str()).cloned().unwrap_or_default();
            for &s in &succ[i] {
                out.extend(live[s].difference(&phis[s]));
            }
            for r in out {
                if !defs[i].contains(&r) {
                    changed |= live[i].insert(r);
                }
            }
        }
        if !changed {
            return live;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shape(es: &[Elem]) -> String {
        es.iter()
            .map(|e| match e {
                Elem::Block(b) => b.to_string(),
                Elem::Loop { head, body, .. } => format!("({head} {})", shape(body)),
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    #[test]
    fn diamond_joins_last() {
        let o = shape(&order(&[vec![1, 2], vec![3], vec![3], vec![]]));
        assert!(o.starts_with('0') && o.ends_with('3'), "{o}");
    }

    #[test]
    fn nested_loops() {
        // 0 -> 1 -> 2 <-> 3, 2 -> 1, 1 -> 4
        assert_eq!(shape(&order(&[vec![1], vec![2, 4], vec![3, 1], vec![2], vec![]])), "0 (1 (2 3)) 4");
    }

    #[test]
    fn irreducible_cycle_has_a_head() {
        let o = shape(&order(&[vec![1, 2], vec![2], vec![1]]));
        assert!(o.contains('('), "{o}");
    }

    #[test]
    fn loop_values_stay_live() {
        let m = crate::parser::parse_module("define i32 @f(i32 %n, i32 %unused) {\nentry:\n  br label %l\nl:\n  %i = phi i32 [ 0, %entry ], [ %j, %l ]\n  %j = add i32 %i, 1\n  %c = icmp eq i32 %j, %n\n  br i1 %c, label %x, label %l\nx:\n  ret i32 %j\n}\n").unwrap();
        let f = &m.functions["f"];
        let cfg = Cfg::new(f).unwrap();
        let names = |b: usize| cfg.live_in[b].iter().map(|&r| f.reg_names[r].as_str()).collect::<BTreeSet<_>>();
        assert_eq!(names(1), BTreeSet::from(["i", "n"]));
        assert_eq!(names(2), BTreeSet::from(["j"]));
    }
}
