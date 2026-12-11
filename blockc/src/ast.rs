//! Layer 2 Spanned AST, canonical parenthesized pretty-printer, and direct AST
//! reference evaluator (Reynolds Interpreter III / 3-way differential oracle).

use std::collections::HashMap;

use crate::span::Span;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ColType {
    U64,
    I64,
}

impl ColType {
    pub fn as_str(self) -> &'static str {
        match self {
            ColType::U64 => "u64",
            ColType::I64 => "i64",
        }
    }

    pub fn is_signed(self) -> bool {
        matches!(self, ColType::I64)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramAst {
    pub items: Vec<TopItem>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TopItem {
    Const(ConstDecl),
    Schema(SchemaDecl),
    Block(BlockDecl),
    Beat(BeatDecl),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstDecl {
    pub name: String,
    pub name_span: Span,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaDecl {
    pub name: String,
    pub name_span: Span,
    pub is_table: bool,
    pub fields: Vec<SchemaField>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaField {
    pub name: String,
    pub name_span: Span,
    pub col_type: ColType,
    pub ty_span: Span,
    pub slot: Option<(u64, Span)>,
    pub is_export: bool,
    pub is_pre: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockV1Meta {
    pub row_name: String,
    pub row_span: Span,
    pub table_name: String,
    pub table_span: Span,
    /// Columns declared via `read <row>.<col>` (current-beat reads).
    pub read_curr: Vec<(String, Span)>,
    /// Columns declared via `read prev(<row>.<col>)` (previous-beat reads).
    pub read_prev: Vec<(String, Span)>,
    /// True if output column was declared via `update <row>.<col>` (reads prev + writes curr).
    pub is_update: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockDecl {
    pub name: String,
    pub name_span: Span,
    pub in_ports: Vec<(String, Span)>,
    pub out_port: (String, Span),
    pub v1: Option<BlockV1Meta>,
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
    Field {
        row: String,
        col: String,
    },
    Prev {
        row: String,
        col: String,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    If {
        cond: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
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
            ExprKind::Field { row, col } => format!("{row}.{col}"),
            ExprKind::Prev { row, col } => format!("(prev {row}.{col})"),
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
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => format!(
                "(if {} {} {})",
                cond.to_sexp(),
                then_expr.to_sexp(),
                else_expr.to_sexp()
            ),
            ExprKind::Call { name, args } => {
                let parts: Vec<String> = args.iter().map(|a| a.to_sexp()).collect();
                format!("({name} {})", parts.join(" "))
            }
        }
    }

    /// Direct AST row evaluator over named column values + lexical `let` bindings (v0 compatible).
    pub fn eval(&self, env: &HashMap<String, u64>) -> Result<u64, String> {
        let empty_consts = HashMap::new();
        let empty_signed = HashMap::new();
        let (v, _) = self.eval_typed(env, env, &empty_consts, &empty_signed, &empty_signed)?;
        Ok(v)
    }

    /// Type-aware AST evaluator supporting `const`, `i64` signed comparisons, `Field`, `Prev`, and `If`.
    pub fn eval_typed(
        &self,
        curr_env: &HashMap<String, u64>,
        prev_env: &HashMap<String, u64>,
        consts: &HashMap<String, (u64, bool)>,
        col_signed: &HashMap<String, bool>,
        local_signed: &HashMap<String, bool>,
    ) -> Result<(u64, bool), String> {
        match &self.kind {
            ExprKind::IntLit(v) => Ok((*v, false)),
            ExprKind::Ident(name) => {
                if let Some(&v) = curr_env.get(name) {
                    let s = local_signed
                        .get(name)
                        .or_else(|| col_signed.get(name))
                        .copied()
                        .unwrap_or(false);
                    Ok((v, s))
                } else if let Some(&(v, s)) = consts.get(name) {
                    Ok((v, s))
                } else {
                    Err(format!("AST eval: unbound identifier `{name}`"))
                }
            }
            ExprKind::Field { col, .. } => {
                let v = curr_env
                    .get(col)
                    .copied()
                    .ok_or_else(|| format!("AST eval: unbound column `{col}`"))?;
                let s = col_signed.get(col).copied().unwrap_or(false);
                Ok((v, s))
            }
            ExprKind::Prev { col, .. } => {
                let v = prev_env
                    .get(col)
                    .copied()
                    .ok_or_else(|| format!("AST eval: unbound prev column `{col}`"))?;
                let s = col_signed.get(col).copied().unwrap_or(false);
                Ok((v, s))
            }
            ExprKind::Unary { op, expr } => {
                let (v, s) = expr.eval_typed(curr_env, prev_env, consts, col_signed, local_signed)?;
                Ok(match op {
                    UnaryOp::Neg => (0u64.wrapping_sub(v), true),
                    UnaryOp::BitNot => (v ^ u64::MAX, s),
                })
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let (a, sa) = lhs.eval_typed(curr_env, prev_env, consts, col_signed, local_signed)?;
                let (b, sb) = rhs.eval_typed(curr_env, prev_env, consts, col_signed, local_signed)?;
                let signed = sa || sb;
                let res = match op {
                    BinOp::Add => (a.wrapping_add(b), signed),
                    BinOp::Sub => (a.wrapping_sub(b), signed),
                    BinOp::Mul => (a.wrapping_mul(b), signed),
                    BinOp::Xor => (a ^ b, signed),
                    BinOp::And => (a & b, signed),
                    BinOp::Or => (a | b, signed),
                    BinOp::Shl => {
                        if b >= 64 {
                            return Err(format!("AST eval: shift amount {b} >= 64"));
                        }
                        (a.wrapping_shl(b as u32), sa)
                    }
                    BinOp::Shr => {
                        if b >= 64 {
                            return Err(format!("AST eval: shift amount {b} >= 64"));
                        }
                        (a.wrapping_shr(b as u32), false)
                    }
                    BinOp::Sar => {
                        if b >= 64 {
                            return Err(format!("AST eval: shift amount {b} >= 64"));
                        }
                        (((a as i64) >> (b as u32)) as u64, true)
                    }
                    BinOp::Eq => (if a == b { 1 } else { 0 }, false),
                    BinOp::Ne => (if a != b { 1 } else { 0 }, false),
                    BinOp::Lt => {
                        let cmp = if signed { (a as i64) < (b as i64) } else { a < b };
                        (if cmp { 1 } else { 0 }, false)
                    }
                    BinOp::Le => {
                        let cmp = if signed { (a as i64) <= (b as i64) } else { a <= b };
                        (if cmp { 1 } else { 0 }, false)
                    }
                    BinOp::Gt => {
                        let cmp = if signed { (a as i64) > (b as i64) } else { a > b };
                        (if cmp { 1 } else { 0 }, false)
                    }
                    BinOp::Ge => {
                        let cmp = if signed { (a as i64) >= (b as i64) } else { a >= b };
                        (if cmp { 1 } else { 0 }, false)
                    }
                };
                Ok(res)
            }
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let (c, _) = cond.eval_typed(curr_env, prev_env, consts, col_signed, local_signed)?;
                let (t, st) =
                    then_expr.eval_typed(curr_env, prev_env, consts, col_signed, local_signed)?;
                let (e, se) =
                    else_expr.eval_typed(curr_env, prev_env, consts, col_signed, local_signed)?;
                Ok((if c != 0 { t } else { e }, st || se))
            }
            ExprKind::Call { name, args } => {
                let mut vals = Vec::with_capacity(args.len());
                let mut any_signed = false;
                for a in args {
                    let (v, s) =
                        a.eval_typed(curr_env, prev_env, consts, col_signed, local_signed)?;
                    vals.push(v);
                    any_signed |= s;
                }
                let (res, out_signed) = match (name.as_str(), vals.as_slice()) {
                    ("select", &[c, t, f]) => (if c != 0 { t } else { f }, any_signed),
                    ("shl", &[x, k]) => {
                        if k >= 64 {
                            return Err(format!("AST eval: shl imm {k} >= 64"));
                        }
                        (x.wrapping_shl(k as u32), any_signed)
                    }
                    ("shr", &[x, k]) => {
                        if k >= 64 {
                            return Err(format!("AST eval: shr imm {k} >= 64"));
                        }
                        (x.wrapping_shr(k as u32), false)
                    }
                    ("sar", &[x, k]) => {
                        if k >= 64 {
                            return Err(format!("AST eval: sar imm {k} >= 64"));
                        }
                        (((x as i64) >> (k as u32)) as u64, true)
                    }
                    ("slt", &[a, b]) => (if (a as i64) < (b as i64) { 1 } else { 0 }, false),
                    ("sgt", &[a, b]) => (if (a as i64) > (b as i64) { 1 } else { 0 }, false),
                    ("sle", &[a, b]) => (if (a as i64) <= (b as i64) { 1 } else { 0 }, false),
                    ("sge", &[a, b]) => (if (a as i64) >= (b as i64) { 1 } else { 0 }, false),
                    ("min", &[a, b]) => (if a < b { a } else { b }, false),
                    ("max", &[a, b]) => (if a > b { a } else { b }, false),
                    ("smin", &[a, b]) => (if (a as i64) < (b as i64) { a } else { b }, true),
                    ("smax", &[a, b]) => (if (a as i64) > (b as i64) { a } else { b }, true),
                    ("abs", &[x]) => (
                        if (x as i64) < 0 {
                            0u64.wrapping_sub(x)
                        } else {
                            x
                        },
                        true,
                    ),
                    ("clamp", &[x, lo, hi]) => {
                        let m = if x > lo { x } else { lo };
                        (if m < hi { m } else { hi }, false)
                    }
                    ("sclamp", &[x, lo, hi]) => {
                        let m = if (x as i64) > (lo as i64) { x } else { lo };
                        (if (m as i64) < (hi as i64) { m } else { hi }, true)
                    }
                    ("q16_mul", &[a, b]) => (((a.wrapping_mul(b) as i64) >> 16) as u64, true),
                    _ => {
                        return Err(format!(
                            "AST eval: unknown builtin `{name}` with {} args",
                            vals.len()
                        ))
                    }
                };
                Ok((res, out_signed))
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

    /// Evaluate a v0/v1 block with explicit current-beat and previous-beat state, constants, and column types.
    pub fn eval_row_v1(
        &self,
        curr_cols: &HashMap<String, u64>,
        prev_cols: &HashMap<String, u64>,
        consts: &HashMap<String, (u64, bool)>,
        col_signed: &HashMap<String, bool>,
    ) -> Result<u64, String> {
        let mut env = curr_cols.clone();
        // Inside an `update` block, reading the target column sees `prev_cols`, and
        // any column declared via `read prev(...)` sees `prev_cols`.
        if let Some(v1) = &self.v1 {
            if v1.is_update {
                if let Some(&pv) = prev_cols.get(&self.out_port.0) {
                    env.insert(self.out_port.0.clone(), pv);
                }
            }
            for (cname, _) in &v1.read_prev {
                if let Some(&pv) = prev_cols.get(cname) {
                    env.insert(cname.clone(), pv);
                }
            }
        }
        let mut local_signed: HashMap<String, bool> = HashMap::new();
        for stmt in &self.lets {
            let (v, s) = stmt
                .rhs
                .eval_typed(&env, prev_cols, consts, col_signed, &local_signed)?;
            env.insert(stmt.name.clone(), v);
            local_signed.insert(stmt.name.clone(), s);
        }
        let (ret, _) = self
            .ret_expr
            .eval_typed(&env, prev_cols, consts, col_signed, &local_signed)?;
        Ok(ret)
    }
}

impl ProgramAst {
    /// Evaluate a named beat for `num_beats` directly on the high-level AST for a single row
    /// (3-way silicon differential oracle for single-name `update` / `prev` v1 semantics!).
    pub fn eval_beat_row(
        &self,
        beat_name: &str,
        initial_cols: &HashMap<String, u64>,
        num_beats: usize,
    ) -> Result<HashMap<String, u64>, String> {
        let mut consts: HashMap<String, (u64, bool)> = HashMap::new();
        let mut col_signed: HashMap<String, bool> = HashMap::new();
        let mut blocks: HashMap<String, &BlockDecl> = HashMap::new();
        let mut target_beat: Option<&BeatDecl> = None;
        let empty: HashMap<String, u64> = HashMap::new();
        let empty_b: HashMap<String, bool> = HashMap::new();

        for item in &self.items {
            match item {
                TopItem::Const(c) => {
                    let (v, s) = c.expr.eval_typed(&empty, &empty, &consts, &col_signed, &empty_b)?;
                    consts.insert(c.name.clone(), (v, s));
                }
                TopItem::Schema(sc) => {
                    for f in &sc.fields {
                        col_signed.insert(f.name.clone(), f.col_type.is_signed());
                    }
                }
                TopItem::Block(b) => {
                    blocks.insert(b.name.clone(), b);
                }
                TopItem::Beat(bt) => {
                    if bt.name == beat_name {
                        target_beat = Some(bt);
                    }
                }
            }
        }

        let bt = target_beat.ok_or_else(|| format!("AST eval: beat `{beat_name}` not found"))?;
        let mut state = initial_cols.clone();
        for _ in 0..num_beats {
            let prev = state.clone();
            for (bname, _) in &bt.steps {
                let b = blocks
                    .get(bname)
                    .ok_or_else(|| format!("AST eval: unknown block `{bname}`"))?;
                let val = b.eval_row_v1(&state, &prev, &consts, &col_signed)?;
                state.insert(b.out_port.0.clone(), val);
            }
        }
        Ok(state)
    }

    /// Canonical human-readable AST dump (Landin Level 4).
    pub fn dump(&self) -> String {
        let mut out = String::new();
        for item in &self.items {
            match item {
                TopItem::Const(c) => {
                    out.push_str(&format!("const {} = {}\n", c.name, c.expr.to_sexp()));
                }
                TopItem::Schema(s) => {
                    let kw = if s.is_table { "table" } else { "schema" };
                    out.push_str(&format!("{kw} {} {{\n", s.name));
                    for f in &s.fields {
                        out.push_str(&format!("  {}: {}", f.name, f.col_type.as_str()));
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
                    if let Some(v1) = &b.v1 {
                        out.push_str(&format!(
                            "block {} for each {} in {}",
                            b.name, v1.row_name, v1.table_name
                        ));
                    } else {
                        let ins: Vec<&str> = b.in_ports.iter().map(|(n, _)| n.as_str()).collect();
                        out.push_str(&format!(
                            "block {}(in {}) -> (out {})",
                            b.name,
                            ins.join(", "),
                            b.out_port.0
                        ));
                    }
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
                    if let Some(v1) = &b.v1 {
                        for (c, _) in &v1.read_curr {
                            out.push_str(&format!("  read   {}.{c}\n", v1.row_name));
                        }
                        for (c, _) in &v1.read_prev {
                            out.push_str(&format!("  read   prev({}.{c})\n", v1.row_name));
                        }
                        let wkw = if v1.is_update { "update" } else { "write " };
                        out.push_str(&format!("  {wkw} {}.{}\n", v1.row_name, b.out_port.0));
                    }
                    for l in &b.lets {
                        out.push_str(&format!("  let {} = {};\n", l.name, l.rhs.to_sexp()));
                    }
                    if let Some(v1) = &b.v1 {
                        out.push_str(&format!(
                            "  {}.{} = {}\n}}\n",
                            v1.row_name,
                            b.out_port.0,
                            b.ret_expr.to_sexp()
                        ));
                    } else {
                        out.push_str(&format!("  {}\n}}\n", b.ret_expr.to_sexp()));
                    }
                }
                TopItem::Beat(bt) => {
                    out.push_str(&format!("beat {} {{\n", bt.name));
                    for (step, _) in &bt.steps {
                        out.push_str(&format!("  run {step}\n"));
                    }
                    out.push_str("}\n");
                }
            }
        }
        out
    }
}
