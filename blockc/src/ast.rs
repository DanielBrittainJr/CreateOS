//! Layer 2 Spanned AST, canonical parenthesized pretty-printer, and direct AST
//! reference evaluator (Reynolds Interpreter III / 3-way differential oracle).

use std::collections::HashMap;

use crate::span::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramAst {
    pub items: Vec<TopItem>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TopItem {
    Schema(SchemaDecl),
    Block(BlockDecl),
    Beat(BeatDecl),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaDecl {
    pub name: String,
    pub name_span: Span,
    pub fields: Vec<SchemaField>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaField {
    pub name: String,
    pub name_span: Span,
    pub ty_span: Span,
    pub slot: Option<(u64, Span)>,
    pub is_export: bool,
    pub is_pre: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockDecl {
    pub name: String,
    pub name_span: Span,
    pub in_ports: Vec<(String, Span)>,
    pub out_port: (String, Span),
    pub domain: Option<(u64, Span)>,
    pub cap: Option<(Vec<(String, Span)>, Span)>,
    pub budget: Option<(u64, Span)>,
    pub lets: Vec<LetStmt>,
    pub ret_expr: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LetStmt {
    pub name: String,
    pub name_span: Span,
    pub rhs: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BeatDecl {
    pub name: String,
    pub name_span: Span,
    pub steps: Vec<(String, Span)>,
    pub span: Span,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,    // -x  => 0u64.wrapping_sub(x)
    BitNot, // ~x  => x ^ u64::MAX
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    Sar,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    IntLit(u64),
    Ident(String),
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Call {
        name: String,
        args: Vec<Expr>,
    },
}

impl Expr {
    /// Canonical fully-parenthesized S-expression dump to inspect exact precedence & associativity.
    pub fn to_sexp(&self) -> String {
        match &self.kind {
            ExprKind::IntLit(v) => v.to_string(),
            ExprKind::Ident(s) => s.clone(),
            ExprKind::Unary { op, expr } => {
                let sym = match op {
                    UnaryOp::Neg => "-",
                    UnaryOp::BitNot => "~",
                };
                format!("({sym} {})", expr.to_sexp())
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    BinOp::Xor => "^",
                    BinOp::And => "&",
                    BinOp::Or => "|",
                    BinOp::Shl => "<<",
                    BinOp::Shr => ">>",
                    BinOp::Sar => ">>>",
                    BinOp::Eq => "==",
                    BinOp::Ne => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                };
                format!("({sym} {} {})", lhs.to_sexp(), rhs.to_sexp())
            }
            ExprKind::Call { name, args } => {
                let parts: Vec<String> = args.iter().map(|a| a.to_sexp()).collect();
                format!("({name} {})", parts.join(" "))
            }
        }
    }

    /// Direct AST row evaluator over named column values + lexical `let` bindings.
    pub fn eval(&self, env: &HashMap<String, u64>) -> Result<u64, String> {
        match &self.kind {
            ExprKind::IntLit(v) => Ok(*v),
            ExprKind::Ident(name) => env
                .get(name)
                .copied()
                .ok_or_else(|| format!("AST eval: unbound identifier `{name}`")),
            ExprKind::Unary { op, expr } => {
                let v = expr.eval(env)?;
                Ok(match op {
                    UnaryOp::Neg => 0u64.wrapping_sub(v),
                    UnaryOp::BitNot => v ^ u64::MAX,
                })
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let a = lhs.eval(env)?;
                let b = rhs.eval(env)?;
                Ok(match op {
                    BinOp::Add => a.wrapping_add(b),
                    BinOp::Sub => a.wrapping_sub(b),
                    BinOp::Mul => a.wrapping_mul(b),
                    BinOp::Xor => a ^ b,
                    BinOp::And => a & b,
                    BinOp::Or => a | b,
                    BinOp::Shl => {
                        if b >= 64 {
                            return Err(format!("AST eval: shift amount {b} >= 64"));
                        }
                        a.wrapping_shl(b as u32)
                    }
                    BinOp::Shr => {
                        if b >= 64 {
                            return Err(format!("AST eval: shift amount {b} >= 64"));
                        }
                        a.wrapping_shr(b as u32)
                    }
                    BinOp::Sar => {
                        if b >= 64 {
                            return Err(format!("AST eval: shift amount {b} >= 64"));
                        }
                        ((a as i64) >> (b as u32)) as u64
                    }
                    BinOp::Eq => if a == b { 1 } else { 0 },
                    BinOp::Ne => if a != b { 1 } else { 0 },
                    BinOp::Lt => if a < b { 1 } else { 0 },
                    BinOp::Le => if a <= b { 1 } else { 0 },
                    BinOp::Gt => if a > b { 1 } else { 0 },
                    BinOp::Ge => if a >= b { 1 } else { 0 },
                })
            }
            ExprKind::Call { name, args } => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(a.eval(env)?);
                }
                let res = match (name.as_str(), vals.as_slice()) {
                    ("select", &[c, t, f]) => if c != 0 { t } else { f },
                    ("shl", &[x, k]) => {
                        if k >= 64 { return Err(format!("AST eval: shl imm {k} >= 64")); }
                        x.wrapping_shl(k as u32)
                    }
                    ("shr", &[x, k]) => {
                        if k >= 64 { return Err(format!("AST eval: shr imm {k} >= 64")); }
                        x.wrapping_shr(k as u32)
                    }
                    ("sar", &[x, k]) => {
                        if k >= 64 { return Err(format!("AST eval: sar imm {k} >= 64")); }
                        ((x as i64) >> (k as u32)) as u64
                    }
                    ("slt", &[a, b]) => if (a as i64) < (b as i64) { 1 } else { 0 },
                    ("sgt", &[a, b]) => if (a as i64) > (b as i64) { 1 } else { 0 },
                    ("sle", &[a, b]) => if (a as i64) <= (b as i64) { 1 } else { 0 },
                    ("sge", &[a, b]) => if (a as i64) >= (b as i64) { 1 } else { 0 },
                    ("min", &[a, b]) => if a < b { a } else { b },
                    ("max", &[a, b]) => if a > b { a } else { b },
                    ("smin", &[a, b]) => if (a as i64) < (b as i64) { a } else { b },
                    ("smax", &[a, b]) => if (a as i64) > (b as i64) { a } else { b },
                    ("abs", &[x]) => if (x as i64) < 0 { 0u64.wrapping_sub(x) } else { x },
                    ("clamp", &[x, lo, hi]) => {
                        let m = if x > lo { x } else { lo };
                        if m < hi { m } else { hi }
                    }
                    ("sclamp", &[x, lo, hi]) => {
                        let m = if (x as i64) > (lo as i64) { x } else { lo };
                        if (m as i64) < (hi as i64) { m } else { hi }
                    }
                    ("q16_mul", &[a, b]) => ((a.wrapping_mul(b) as i64) >> 16) as u64,
                    _ => return Err(format!("AST eval: unknown builtin `{name}` with {} args", vals.len())),
                };
                Ok(res)
            }
        }
    }
}

impl BlockDecl {
    /// Evaluate a block directly on the AST for a single row (3-way differential oracle).
    pub fn eval_row(&self, col_values: &HashMap<String, u64>) -> Result<u64, String> {
        let mut env = col_values.clone();
        for stmt in &self.lets {
            let v = stmt.rhs.eval(&env)?;
            env.insert(stmt.name.clone(), v);
        }
        self.ret_expr.eval(&env)
    }
}

impl ProgramAst {
    /// Canonical human-readable AST dump (Landin Level 4).
    pub fn dump(&self) -> String {
        let mut out = String::new();
        for item in &self.items {
            match item {
                TopItem::Schema(s) => {
                    out.push_str(&format!("schema {} {{\n", s.name));
                    for f in &s.fields {
                        out.push_str(&format!("  {}: u64", f.name));
                        if let Some((slot, _)) = f.slot {
                            out.push_str(&format!(" @ {slot}"));
                        }
                        if f.is_export {
                            out.push_str(" export");
                        }
                        if f.is_pre {
                            out.push_str(" pre");
                        }
                        out.push('\n');
                    }
                    out.push_str("}\n");
                }
                TopItem::Block(b) => {
                    let ins: Vec<&str> = b.in_ports.iter().map(|(n, _)| n.as_str()).collect();
                    out.push_str(&format!(
                        "block {}(in {}) -> (out {})",
                        b.name,
                        ins.join(", "),
                        b.out_port.0
                    ));
                    if let Some((d, _)) = b.domain {
                        out.push_str(&format!(" domain {d}"));
                    }
                    if let Some((caps, _)) = &b.cap {
                        let cs: Vec<&str> = caps.iter().map(|(n, _)| n.as_str()).collect();
                        out.push_str(&format!(" cap {{ {} }}", cs.join(", ")));
                    }
                    if let Some((bg, _)) = b.budget {
                        out.push_str(&format!(" budget <= {bg}"));
                    }
                    out.push_str(" {\n");
                    for l in &b.lets {
                        out.push_str(&format!("  let {} = {};\n", l.name, l.rhs.to_sexp()));
                    }
                    out.push_str(&format!("  {}\n}}\n", b.ret_expr.to_sexp()));
                }
                TopItem::Beat(bt) => {
                    out.push_str(&format!("beat {} {{\n", bt.name));
                    for (step, _) in &bt.steps {
                        out.push_str(&format!("  {step};\n"));
                    }
                    out.push_str("}\n");
                }
            }
        }
        out
    }
}
