use super::{
    syntax::{Access, Program, Statement},
    Result,
};
use block_ir_v2::{BinOpV1 as B, CmpOp as C, LayoutV2, OpV1, OpV2, RedOp as R, UnOpV1 as U};
use std::collections::BTreeMap;

pub struct Resolved<'s> {
    symbols: BTreeMap<&'s str, u8>,
    pub layout: LayoutV2,
    pub out_mask: u16,
    // In input order. Each entry is the output region consumed on the next beat.
    pub feedback: Vec<u8>,
    pub export: Option<u8>,
}
impl Resolved<'_> {
    fn id(&self, name: &str) -> Result<u8> {
        self.symbols
            .get(name)
            .copied()
            .ok_or_else(|| format!("unresolved column {name}"))
    }
}
fn scalar(x: &str) -> Result<u8> {
    x.strip_prefix('%')
        .and_then(|n| n.parse::<u8>().ok())
        .filter(|&r| r < 32)
        .ok_or_else(|| format!("invalid register {x}"))
}
pub fn resolve_v2<'s>(p: &Program<'s>) -> Result<Resolved<'s>> {
    let mut r = Resolved {
        symbols: BTreeMap::new(),
        layout: LayoutV2 {
            offsets: std::array::from_fn(|i| i * 4096),
            region_lens: [0; 16],
            ro_mask: 0,
            rw_mask: 0,
        },
        out_mask: 0,
        feedback: Vec::new(),
        export: p.export.map(scalar).transpose()?,
    };
    for (i, c) in p.regions.iter().enumerate() {
        if i >= 16 || c.capacity > 4096 || r.symbols.insert(c.name, i as u8).is_some() {
            return Err(format!("invalid declaration {}", c.name));
        }
        let bit = 1u16 << i;
        r.layout.region_lens[i] = c.capacity;
        match c.access {
            Access::Ro => r.layout.ro_mask |= bit,
            Access::Out => {
                r.layout.rw_mask |= bit;
                r.out_mask |= bit;
            }
            Access::Scratch => r.layout.rw_mask |= bit,
        }
    }
    for c in &p.regions {
        if let Some(name) = c.from {
            let id = r.id(name)?;
            if (r.out_mask >> id) & 1 == 0 {
                return Err("feedback must point to a declared output".into());
            }
            r.feedback.push(id);
        }
    }
    Ok(r)
}
fn red(op: &str) -> Result<R> {
    Ok(match op {
        "add" => R::Add,
        "mul" => R::Mul,
        "min" => R::MinS,
        "max" => R::MaxS,
        "and" => R::And,
        "or" => R::Or,
        "xor" => R::Xor,
        _ => return Err(format!("invalid reduction {op}")),
    })
}
fn lower(s: &Statement<'_>, r: &Resolved<'_>) -> Result<OpV2> {
    use OpV2::*;
    let col = |x: &str| r.id(x);
    let [x, y, z] = std::array::from_fn(|i| s.args.get(i).copied().unwrap_or(""));
    if s.op == "reduce" {
        return Ok(Reduce {
            dst_reg: scalar(s.dest)?,
            src: col(y)?,
            op: red(x)?,
        });
    }
    let dst = col(s.dest)?;
    if r.layout.rw_mask & (1 << dst) == 0 {
        return Err("destination is not writable".into());
    }
    Ok(match s.op {
        "iota" => Iota { dst },
        "const" => MapConst {
            dst,
            val: x.parse().map_err(|_| "invalid constant")?,
        },
        "copy" => Copy { dst, src: col(x)? },
        "abs" | "neg" | "not" | "lognot" | "popcnt" | "bitrev32" => MapUn {
            dst,
            src: col(x)?,
            op: match s.op {
                "abs" => U::Abs,
                "neg" => U::Neg,
                "not" => U::BitNot,
                "lognot" => U::LogNot,
                "popcnt" => U::Popcnt,
                _ => U::BitRev32,
            },
        },
        "<<" | ">>" | ">>>" => {
            let src = col(x)?;
            let shift = y
                .parse::<u8>()
                .ok()
                .filter(|&n| n <= 63)
                .ok_or("shift outside 0..63")?;
            match s.op {
                "<<" => ShlImm { dst, src, shift },
                ">>" => SarImm { dst, src, shift },
                _ => ShrImm { dst, src, shift },
            }
        }
        "select" => Select {
            dst,
            cond: col(x)?,
            t: col(y)?,
            f: col(z)?,
        },
        "gather" => Gather {
            dst,
            table: col(x)?,
            idx: col(y)?,
        },
        "scatter" => Legacy {
            op: OpV1::Scatter {
                dst,
                idx: col(x)?,
                val: col(y)?,
            },
        },
        "scatter_add" => ScatterCombine {
            dst,
            idx: col(x)?,
            val: col(y)?,
            op: R::Add,
        },
        "scatter_combine" => ScatterCombine {
            dst,
            idx: col(y)?,
            val: col(z)?,
            op: red(x)?,
        },
        "scatter_fetch_add" => ScatterFetchAdd {
            dst,
            idx: col(x)?,
            val: col(y)?,
            prev_dst: col(z)?,
        },
        "compact" => Compact {
            dst,
            src: col(x)?,
            pred: col(y)?,
            dst_len_reg: scalar(z)?,
        },
        "scan" => Scan {
            dst,
            src: col(y)?,
            op: red(x)?,
        },
        name => {
            let op = match name {
                "add" => B::Add,
                "sub" => B::Sub,
                "mul" => B::Mul,
                "div" => B::DivS,
                "rem" => B::RemS,
                "divu" => B::DivU,
                "remu" => B::RemU,
                "min" => B::MinS,
                "max" => B::MaxS,
                "and" => B::And,
                "or" => B::Or,
                "xor" => B::Xor,
                "qmul" => B::Q16MulWide,
                "eq" => B::Eq,
                "ne" => B::Ne,
                "lt" => B::LtS,
                "le" => B::LeS,
                "ltu" => B::LtU,
                _ => return Err(format!("unknown operation {name}")),
            };
            let a = col(x)?;
            if let Ok(imm) = y.parse::<i64>() {
                MapBinImm {
                    dst,
                    src: a,
                    op,
                    imm,
                }
            } else {
                let b = col(y)?;
                match op {
                    B::Q16MulWide => Q16Mul { dst, a, b },
                    B::Eq => MapCmp {
                        dst,
                        a,
                        b,
                        op: C::Eq,
                    },
                    B::Ne => MapCmp {
                        dst,
                        a,
                        b,
                        op: C::Ne,
                    },
                    B::LtS => MapCmp {
                        dst,
                        a,
                        b,
                        op: C::LtS,
                    },
                    B::LeS => MapCmp {
                        dst,
                        a,
                        b,
                        op: C::LeS,
                    },
                    B::LtU => MapCmp {
                        dst,
                        a,
                        b,
                        op: C::LtU,
                    },
                    _ => MapBin { dst, a, b, op },
                }
            }
        }
    })
}
pub fn lower_v2(p: &Program<'_>, r: &Resolved<'_>) -> Result<Vec<OpV2>> {
    p.chunks
        .iter()
        .flatten()
        .map(|s| lower(s, r).map_err(|e| format!("line {}: {e}", s.line)))
        .collect()
}
