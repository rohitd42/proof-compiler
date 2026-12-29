//! Compilers like to test whether a loop goes on at its end. This moves the test
//! to the start of the next trip, so that all trips look the same and leaving the
//! loop does no work of its own.

use crate::cfg::Cfg;
use crate::ir::*;

fn cfg_preds(cfg: &Cfg, f: &Function, to: usize) -> Vec<String> {
    f.blocks.iter().enumerate().filter(|(i, _)| cfg.succ[*i].contains(&to)).map(|(_, b)| b.name.clone()).collect()
}

/// The same function with its only loop's test first, or nothing if the loop is
/// not of that form.
pub(super) fn test_first(f: &Function) -> Option<Function> {
    let calls_itself = |i: &Inst| i.op.as_call().is_some_and(|c| matches!(&c.callee, Value::Global(n) if *n == f.name));
    if f.blocks.iter().flat_map(|b| &b.insts).any(calls_itself) {
        return None;
    }
    let cfg = Cfg::new(f).ok()?;
    let [head] = cfg.loop_heads()[..] else { return None };
    let inside = cfg.loop_blocks(head);
    let latches: Vec<usize> = inside.iter().copied().filter(|&b| cfg.succ[b].contains(&head)).collect();
    let [latch] = latches[..] else { return None };
    let Op::CondBr(cond, yes, no) = &f.blocks[latch].insts.last()?.op else { return None };
    let (cond, yes, no) = (cond.clone(), yes.clone(), no.clone());
    let head_name = f.blocks[head].name.clone();
    let latch_name = f.blocks[latch].name.clone();
    let exit = if yes == head_name { &no } else { &yes };
    if *exit == head_name || inside.contains(cfg.index.get(exit)?) {
        return None;
    }

    let mut out = f.clone();
    let test = format!("{head_name}.test");
    let go = out.reg_names.len();
    out.reg_names.push(format!("{head_name}.again"));

    // The variables of the loop now belong to the test.
    let (phis, rest): (Vec<Inst>, Vec<Inst>) = out.blocks[head].insts.drain(..).partition(|i| matches!(i.op, Op::Phi(..)));
    out.blocks[head].insts = rest;
    let enters = Value::Bool(yes == head_name);
    let flags = cfg_preds(&cfg, f, head).into_iter().map(|from| (if from == latch_name { cond.clone() } else { enters.clone() }, from)).collect();
    let mut insts = phis;
    insts.push(Inst { dst: Some(go), op: Op::Phi(Type::Int(1), flags) });

    // After the last trip the loop's variables hold what that trip computed.
    let from_latch = |incoming: &[(Value, String)]| incoming.iter().find(|(_, from)| *from == latch_name).map(|(v, _)| v.clone());
    let mut holds: Vec<(Value, usize)> = vec![];
    for i in &insts {
        if let (Some(dst), Op::Phi(_, incoming)) = (i.dst, &i.op) {
            holds.extend(from_latch(incoming).map(|v| (v, dst)));
        }
    }
    let exit_at = cfg.index[exit];
    for inst in &mut out.blocks[exit_at].insts {
        let Op::Phi(ty, incoming) = &mut inst.op else { break };
        for (v, from) in incoming.iter_mut().filter(|(_, from)| *from == latch_name) {
            *from = test.clone();
            if !matches!(v, Value::Reg(_)) {
                continue;
            }
            let var = holds.iter().find(|(w, _)| w == v).map(|h| h.1).unwrap_or_else(|| {
                let dst = out.reg_names.len();
                out.reg_names.push(format!("{head_name}.last{dst}"));
                let all = cfg_preds(&cfg, f, head).into_iter().map(|p| (if p == latch_name { v.clone() } else { Value::Zero }, p)).collect();
                insts.push(Inst { dst: Some(dst), op: Op::Phi(ty.clone(), all) });
                holds.push((v.clone(), dst));
                dst
            });
            *v = Value::Reg(var);
        }
    }

    for (i, b) in out.blocks.iter_mut().enumerate() {
        let Some(last) = b.insts.last_mut() else { continue };
        if i == latch {
            last.op = Op::Br(test.clone());
            continue;
        }
        let turn = |to: &mut String| {
            if *to == head_name {
                *to = test.clone();
            }
        };
        match &mut last.op {
            Op::Br(t) => turn(t),
            Op::CondBr(_, t, f) | Op::Invoke(_, t, f) => {
                turn(t);
                turn(f);
            }
            Op::Switch(_, d, cases) => {
                turn(d);
                cases.iter_mut().for_each(|(_, t)| turn(t));
            }
            _ => {}
        }
    }
    insts.push(Inst { dst: None, op: Op::CondBr(Value::Reg(go), yes, no) });
    out.blocks.push(Block { name: test, insts });
    Some(out)
}
