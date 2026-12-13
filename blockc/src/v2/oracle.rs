//! Independent source checker. No resolver symbols, numeric IR, emitter or verifier.
use super::{
    syntax::{Access::*, Program, Statement},
    Result,
};
use std::collections::BTreeSet;

pub struct SpecTypeOracle;
fn register(x: &str) -> Result<usize> {
    let n = x
        .strip_prefix('%')
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n < 32)
        .ok_or_else(|| format!("invalid scalar register {x}"))?;
    Ok(n)
}
fn reduction(s: &str) -> Result<()> {
    if matches!(s, "add" | "mul" | "min" | "max" | "and" | "or" | "xor") {
        Ok(())
    } else {
        Err(format!("unknown reduction {s}"))
    }
}
impl SpecTypeOracle {
    pub fn check(p: &Program<'_>) -> Result<()> {
        let cols = &p.regions;
        let ro = cols.iter().filter(|c| c.access == Ro).count();
        let outs = cols.iter().filter(|c| c.access == Out).count();
        if ro > 8 {
            return Err("more than 8 RO".into());
        }
        if outs > 8 {
            return Err("more than 8 OUT".into());
        }
        if cols.len() - ro > 12 {
            return Err("more than 12 RW".into());
        }
        if cols.is_empty() || cols.len() > 16 {
            return Err("expected 1..16 regions".into());
        }
        if cols.windows(2).any(|v| v[0].access > v[1].access) {
            return Err("declare ro, out, scratch in order".into());
        }
        if !(1..=8).contains(&p.chunks.len()) || p.chunks.iter().any(Vec::is_empty) {
            return Err("expected 1..8 nonempty chunks".into());
        }
        let mut mapped = BTreeSet::new();
        let mut initialized = BTreeSet::new();
        for (i, c) in cols.iter().enumerate() {
            if cols[..i].iter().any(|r| r.name == c.name) {
                return Err(format!("duplicate region {}", c.name));
            }
            if c.capacity > 4096 {
                return Err(format!("capacity exceeds 4096 for {}", c.name));
            }
            if !matches!(c.ty, "q16" | "i64") {
                return Err(format!("invalid column type {}", c.ty));
            }
            if c.access == Ro {
                initialized.insert(c.name);
            }
            if p.steady && c.access == Ro {
                let edge = c
                    .from
                    .ok_or_else(|| format!("missing feedback for {}", c.name))?;
                if !mapped.insert(edge) {
                    return Err(format!("duplicate feedback {edge}"));
                }
                if !cols.iter().any(|o| {
                    o.name == edge && o.access == Out && o.ty == c.ty && o.capacity == c.capacity
                }) {
                    return Err(format!("incompatible feedback {edge}"));
                }
            } else if c.from.is_some() {
                return Err("only steady ro can declare feedback".into());
            }
        }
        let mut regs = [false; 32];
        for stmt in p.chunks.iter().flatten() {
            Self::check_statement(p, stmt, &mut initialized, &mut regs, &mapped)
                .map_err(|e| format!("line {}: {e}", stmt.line))?;
        }
        for r in cols {
            if r.access == Out && !initialized.contains(r.name) {
                return Err(format!("unwritten output {}", r.name));
            }
        }
        if let Some(r) = p.export {
            if !regs[register(r)?] {
                return Err("undefined scalar export".into());
            }
        }
        Ok(())
    }

    fn check_statement<'s>(
        p: &Program<'s>,
        s: &Statement<'s>,
        ready: &mut BTreeSet<&'s str>,
        regs: &mut [bool; 32],
        mapped: &BTreeSet<&str>,
    ) -> Result<()> {
        let lookup = |x: &str| {
            p.regions
                .iter()
                .find(|c| c.name == x)
                .ok_or_else(|| format!("unknown region {x}"))
        };
        let write = |x: &str| {
            let c = lookup(x)?;
            if c.access == Ro {
                Err(format!("write to RO {x}"))
            } else {
                Ok(c.ty)
            }
        };
        let read = |x: &str| {
            let c = lookup(x)?;
            if !ready.contains(x) {
                Err(format!("read before write {x}"))
            } else {
                Ok(c.ty)
            }
        };
        let int = |x: &str| {
            if read(x)? == "i64" {
                Ok(())
            } else {
                Err(format!("expected integer index {x}"))
            }
        };
        let d = s.dest;
        if let ("reduce", [op, x]) = (s.op, s.args.as_slice()) {
            reduction(op)?;
            read(x)?;
            regs[register(d)?] = true;
            return Ok(());
        }
        let ty = write(d)?;
        match (s.op, s.args.as_slice()) {
            ("const", [k]) => {
                k.parse::<i64>().map_err(|_| "invalid i64 literal")?;
            }
            ("iota", []) if ty == "i64" => {}
            ("copy" | "neg" | "abs" | "not" | "lognot" | "popcnt" | "bitrev32", [x]) => {
                if read(x)? != ty && s.op == "copy" {
                    return Err("copy changes column type".into());
                }
            }
            ("<<" | ">>" | ">>>", [x, k]) => {
                read(x)?;
                if !k.parse::<u64>().is_ok_and(|v| v < 64) {
                    return Err("shift must be 0..63".into());
                }
            }
            (
                "add" | "sub" | "mul" | "and" | "or" | "xor" | "min" | "max" | "qmul" | "eq" | "ne"
                | "lt" | "le" | "ltu" | "div" | "rem" | "divu" | "remu",
                [x, y],
            ) => {
                let a = read(x)?;
                let b = if y.parse::<i64>().is_ok() {
                    a
                } else {
                    read(y)?
                };
                if s.op == "qmul" && (a != "q16" || b != "q16" || ty != "q16") {
                    return Err("qmul requires q16 operands".into());
                }
                if matches!(s.op, "eq" | "ne" | "lt" | "le" | "ltu") && ty != "i64" {
                    return Err("comparison requires i64 destination".into());
                }
            }
            ("select", [pred, t, f]) => {
                int(pred)?;
                if read(t)? != ty || read(f)? != ty {
                    return Err("select type mismatch".into());
                }
            }
            ("scan", [op, x]) => {
                reduction(op)?;
                if read(x)? != ty {
                    return Err("scan type mismatch".into());
                }
            }
            ("gather", [table, idx]) => {
                if d == *table || d == *idx {
                    return Err("gather alias".into());
                }
                int(idx)?;
                if read(table)? != ty {
                    return Err("gather type mismatch".into());
                }
            }
            ("compact", [src, pred, r]) => {
                if d == *src || d == *pred {
                    return Err("compact alias".into());
                }
                if mapped.contains(d) {
                    return Err("feedback cannot shrink".into());
                }
                if read(src)? != ty {
                    return Err("compact type mismatch".into());
                }
                int(pred)?;
                regs[register(r)?] = true;
            }
            ("scatter" | "scatter_add", [_, _])
            | ("scatter_combine", [_, _, _])
            | ("scatter_fetch_add", [_, _, _]) => {
                let args = &s.args;
                let start = usize::from(s.op == "scatter_combine");
                if start == 1 {
                    reduction(args[0])?;
                }
                let (x, v) = (args[start], args[start + 1]);
                if d == x || d == v {
                    return Err("scatter destination alias".into());
                }
                if s.op == "scatter_fetch_add" {
                    let prev = args[2];
                    if prev == d || prev == x || prev == v {
                        return Err("scatter previous alias".into());
                    }
                    if write(prev)? != ty {
                        return Err("previous type mismatch".into());
                    }
                }
                int(x)?;
                if read(v)? != ty {
                    return Err("scatter value type mismatch".into());
                }
                // A sparse overwrite can leave a hole just like an empty
                // accumulation. Both destinations need a previous value.
                read(d)?;
                if s.op == "scatter_fetch_add" {
                    ready.insert(args[2]);
                }
            }
            _ => {
                return Err(format!(
                    "unknown operation or invalid arguments to {}",
                    s.op
                ))
            }
        }
        ready.insert(d);
        Ok(())
    }
}
