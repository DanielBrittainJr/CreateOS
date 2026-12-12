//! LL(1) recursive-descent declaration parser + Pratt expression parser for Block Language v0/v1.
//!
//! Enforces compile-time limits (`MAX_AST_DEPTH = 32`, `MAX_BLOCKS_PER_FILE = 64`,
//! `MAX_BEAT_LEN = 32`, `MAX_CONSTS_PER_FILE = 64`), strict EOF checking, and clear
//! diagnostics for reserved keywords and operators.

use crate::ast::{
    BeatDecl, BeatScalarAgg, BeatScalarExport, BinOp, BlockDecl, BlockV1Meta, ColType, ConstDecl, Expr, ExprKind, LetStmt,
    ProgramAst, SchemaDecl, SchemaField, TopItem, UnaryOp,
};
use crate::lexer::{Token, TokenKind};
use crate::span::{Diagnostic, Span};

pub const MAX_AST_DEPTH: usize = 32;
pub const MAX_BLOCKS_PER_FILE: usize = 64;
pub const MAX_BEATS_PER_FILE: usize = 32;
pub const MAX_CONSTS_PER_FILE: usize = 64;
pub const MAX_BEAT_LEN: usize = 32;
pub const MAX_LETS_PER_BLOCK: usize = 64;
pub const MAX_CALL_ARGS: usize = 8;

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("token stream must contain Eof"))
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn eat_optional_semi(&mut self) -> Option<Span> {
        if self.peek().kind == TokenKind::Semi {
            Some(self.advance().span)
        } else {
            None
        }
    }

    fn expect(&mut self, expected: &TokenKind, what: &str) -> Result<Token, Diagnostic> {
        let tok = self.peek().clone();
        if &tok.kind == expected {
            self.advance();
            Ok(tok)
        } else {
            Err(unexpected_token_diag(&tok, what))
        }
    }

    fn expect_ident(&mut self, what: &str) -> Result<(String, Span), Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Ident(name) => {
                self.advance();
                Ok((name, tok.span))
            }
            TokenKind::ReservedKw(kw) => Err(Diagnostic::error(
                "E0106",
                format!("reserved keyword `{kw}` cannot be used as {what}"),
                tok.span,
            )),
            _ => Err(unexpected_token_diag(&tok, what)),
        }
    }

    fn expect_int(&mut self, what: &str) -> Result<(u64, Span), Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::IntLit(v) => {
                self.advance();
                Ok((v, tok.span))
            }
            _ => Err(unexpected_token_diag(&tok, what)),
        }
    }

    pub fn parse_program(&mut self) -> Result<ProgramAst, Diagnostic> {
        let mut items = Vec::new();
        let mut const_count = 0usize;
        let mut block_count = 0usize;
        let mut beat_count = 0usize;

        while self.peek().kind != TokenKind::Eof {
            let item = match &self.peek().kind {
                TokenKind::KwConst => {
                    const_count += 1;
                    if const_count > MAX_CONSTS_PER_FILE {
                        return Err(Diagnostic::error(
                            "E0111",
                            format!("const count exceeds MAX_CONSTS_PER_FILE ({MAX_CONSTS_PER_FILE})"),
                            self.peek().span,
                        ));
                    }
                    TopItem::Const(self.parse_const()?)
                }
                TokenKind::KwSchema | TokenKind::KwTable => TopItem::Schema(self.parse_schema()?),
                TokenKind::KwBlock => {
                    block_count += 1;
                    if block_count > MAX_BLOCKS_PER_FILE {
                        return Err(Diagnostic::error(
                            "E0107",
                            format!("block count exceeds MAX_BLOCKS_PER_FILE ({MAX_BLOCKS_PER_FILE})"),
                            self.peek().span,
                        ));
                    }
                    TopItem::Block(self.parse_block()?)
                }
                TokenKind::KwBeat => {
                    beat_count += 1;
                    if beat_count > MAX_BEATS_PER_FILE {
                        return Err(Diagnostic::error(
                            "E0109",
                            format!("beat count exceeds MAX_BEATS_PER_FILE ({MAX_BEATS_PER_FILE})"),
                            self.peek().span,
                        ));
                    }
                    TopItem::Beat(self.parse_beat()?)
                }
                _ => {
                    return Err(unexpected_token_diag(
                        self.peek(),
                        "`const`, `table`, `schema`, `block`, `beat`, or end of file",
                    ));
                }
            };
            items.push(item);
        }

        self.expect(&TokenKind::Eof, "end of file")?;
        Ok(ProgramAst { items })
    }

    fn parse_const(&mut self) -> Result<ConstDecl, Diagnostic> {
        let kw = self.expect(&TokenKind::KwConst, "`const`")?;
        let (name, name_span) = self.expect_ident("constant name")?;
        self.expect(&TokenKind::Eq, "`=`")?;
        let (expr, _) = self.parse_expr(0, 0)?;
        let end = self.eat_optional_semi().unwrap_or(expr.span);
        Ok(ConstDecl {
            name,
            name_span,
            expr,
            span: kw.span.merge(end),
        })
    }

    fn parse_schema(&mut self) -> Result<SchemaDecl, Diagnostic> {
        let (kw, is_table) = match self.peek().kind {
            TokenKind::KwTable => (self.advance(), true),
            TokenKind::KwSchema => (self.advance(), false),
            _ => return Err(unexpected_token_diag(self.peek(), "`table` or `schema`")),
        };
        let what_name = if is_table { "table name" } else { "schema name" };
        let (name, name_span) = self.expect_ident(what_name)?;
        self.expect(&TokenKind::LBrace, "`{`")?;

        let mut fields = Vec::new();
        if self.peek().kind == TokenKind::RBrace {
            return Err(Diagnostic::error(
                "E0102",
                "table/schema must declare at least one column field",
                self.peek().span,
            ));
        }

        while self.peek().kind != TokenKind::RBrace {
            fields.push(self.parse_schema_field()?);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
        }

        let rbrace = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(SchemaDecl {
            name,
            name_span,
            is_table,
            fields,
            span: kw.span.merge(rbrace.span),
        })
    }

    fn parse_schema_field(&mut self) -> Result<SchemaField, Diagnostic> {
        let (name, name_span) = self.expect_ident("column name")?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let (col_type, ty_span) = match self.peek().kind {
            TokenKind::KwU64 => (ColType::U64, self.advance().span),
            TokenKind::KwI64 => (ColType::I64, self.advance().span),
            TokenKind::KwQ16 => (ColType::Q16, self.advance().span),
            _ => {
                return Err(unexpected_token_diag(
                    self.peek(),
                    "column type `u64`, `i64`, or `q16`",
                ));
            }
        };
        let mut end_span = ty_span;

        let slot = if self.peek().kind == TokenKind::At {
            self.advance();
            let (slot_idx, slot_span) = self.expect_int("slot index `0..=7`")?;
            end_span = slot_span;
            Some((slot_idx, slot_span))
        } else {
            None
        };

        let mut is_export = false;
        let mut is_pre = false;
        loop {
            match self.peek().kind {
                TokenKind::KwExport => {
                    let sp = self.advance().span;
                    if is_export {
                        return Err(Diagnostic::error(
                            "E0103",
                            "duplicate `export` attribute on column field",
                            sp,
                        ));
                    }
                    is_export = true;
                    end_span = sp;
                }
                TokenKind::KwPre => {
                    let sp = self.advance().span;
                    if is_pre {
                        return Err(Diagnostic::error(
                            "E0103",
                            "duplicate `pre` attribute on column field",
                            sp,
                        ));
                    }
                    is_pre = true;
                    end_span = sp;
                }
                _ => break,
            }
        }

        Ok(SchemaField {
            name,
            name_span,
            col_type,
            ty_span,
            slot,
            is_export,
            is_pre,
            span: name_span.merge(end_span),
        })
    }

    fn parse_block_clauses(
        &mut self,
    ) -> Result<
        (
            Option<(u64, Span)>,
            Option<(Vec<(String, Span)>, Span)>,
            Option<(u64, Span)>,
        ),
        Diagnostic,
    > {
        let mut domain = None;
        let mut cap = None;
        let mut budget = None;
        loop {
            match self.peek().kind {
                TokenKind::KwDomain => {
                    let sp = self.advance().span;
                    if domain.is_some() {
                        return Err(Diagnostic::error(
                            "E0103",
                            "duplicate `domain` clause on block",
                            sp,
                        ));
                    }
                    let (d, d_sp) = self.expect_int("domain id (`0..=255`)")?;
                    domain = Some((d, sp.merge(d_sp)));
                }
                TokenKind::KwCap => {
                    let sp = self.advance().span;
                    if cap.is_some() {
                        return Err(Diagnostic::error(
                            "E0103",
                            "duplicate `cap` clause on block",
                            sp,
                        ));
                    }
                    self.expect(&TokenKind::LBrace, "`{`")?;
                    let mut list = Vec::new();
                    while self.peek().kind != TokenKind::RBrace {
                        list.push(self.expect_ident("capability column name")?);
                        if self.peek().kind == TokenKind::Comma {
                            self.advance();
                        } else {
                            break;
                        }
                    }
                    let rb = self.expect(&TokenKind::RBrace, "`}` or `,`")?;
                    cap = Some((list, sp.merge(rb.span)));
                }
                TokenKind::KwBudget => {
                    let sp = self.advance().span;
                    if budget.is_some() {
                        return Err(Diagnostic::error(
                            "E0103",
                            "duplicate `budget` clause on block",
                            sp,
                        ));
                    }
                    self.expect(&TokenKind::Le, "`<=`")?;
                    let (b, b_sp) = self.expect_int("budget limit (`1..=32`)")?;
                    budget = Some((b, sp.merge(b_sp)));
                }
                _ => break,
            }
        }
        Ok((domain, cap, budget))
    }

    fn parse_block(&mut self) -> Result<BlockDecl, Diagnostic> {
        let kw = self.expect(&TokenKind::KwBlock, "`block`")?;
        let (name, name_span) = self.expect_ident("block name")?;

        if self.peek().kind == TokenKind::KwFor {
            return self.parse_v1_block(kw.span, name, name_span);
        }

        // Classic v0 syntax: `(in ...) -> (out ...)`
        self.expect(&TokenKind::LParen, "`(` or `for each`")?;
        let mut in_ports = Vec::new();
        if self.peek().kind == TokenKind::KwIn {
            self.advance();
            loop {
                in_ports.push(self.expect_ident("input column name")?);
                if self.peek().kind == TokenKind::Comma {
                    self.advance();
                    if self.peek().kind == TokenKind::RParen {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;

        self.expect(&TokenKind::Arrow, "`->`")?;
        self.expect(&TokenKind::LParen, "`(`")?;
        self.expect(&TokenKind::KwOut, "`out`")?;
        let out_port = self.expect_ident("output column name")?;
        self.expect(&TokenKind::RParen, "`)`")?;

        let (domain, cap, budget) = self.parse_block_clauses()?;

        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut lets = Vec::new();
        while self.peek().kind == TokenKind::KwLet {
            if lets.len() >= MAX_LETS_PER_BLOCK {
                return Err(Diagnostic::error(
                    "E0110",
                    format!("let binding count exceeds MAX_LETS_PER_BLOCK ({MAX_LETS_PER_BLOCK})"),
                    self.peek().span,
                ));
            }
            let lkw = self.advance();
            let (lname, lname_span) = self.expect_ident("local variable name")?;
            self.expect(&TokenKind::Eq, "`=`")?;
            let (rhs, _) = self.parse_expr(0, 0)?;
            let semi = self.expect(&TokenKind::Semi, "`;`")?;
            lets.push(LetStmt {
                name: lname,
                name_span: lname_span,
                rhs,
                span: lkw.span.merge(semi.span),
            });
        }

        let (ret_expr, _) = self.parse_expr(0, 0)?;
        let rbrace = self.expect(&TokenKind::RBrace, "`}`")?;

        Ok(BlockDecl {
            name,
            name_span,
            in_ports,
            out_port,
            v1: None,
            domain,
            cap,
            budget,
            lets,
            ret_expr,
            span: kw.span.merge(rbrace.span),
        })
    }

    fn parse_row_col_ref(
        &mut self,
        expected_row: &str,
    ) -> Result<(String, Span), Diagnostic> {
        let (row, row_sp) = self.expect_ident("row variable name")?;
        if row != expected_row {
            return Err(Diagnostic::error(
                "E0102",
                format!("expected row binding `{expected_row}`, found `{row}`"),
                row_sp,
            ));
        }
        self.expect(&TokenKind::Dot, "`.`")?;
        let (col, col_sp) = self.expect_ident("column name")?;
        Ok((col, row_sp.merge(col_sp)))
    }

    fn parse_v1_block(
        &mut self,
        kw_span: Span,
        name: String,
        name_span: Span,
    ) -> Result<BlockDecl, Diagnostic> {
        self.expect(&TokenKind::KwFor, "`for`")?;
        self.expect(&TokenKind::KwEach, "`each`")?;
        let (row_name, row_span) = self.expect_ident("row binding name")?;
        self.expect(&TokenKind::KwIn, "`in`")?;
        let (table_name, table_span) = self.expect_ident("table name")?;

        let (domain, cap, budget) = self.parse_block_clauses()?;

        self.expect(&TokenKind::LBrace, "`{`")?;

        // 1. Parse column contract header (`read`, `read prev(...)`, `write`, `update`)
        let mut read_curr: Vec<(String, Span)> = Vec::new();
        let mut read_prev: Vec<(String, Span)> = Vec::new();
        let mut out_port: Option<(String, Span)> = None;
        let mut is_update = false;

        loop {
            match self.peek().kind {
                TokenKind::KwRead => {
                    self.advance();
                    if self.peek().kind == TokenKind::KwPrev {
                        let pkw = self.advance();
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let (col, col_sp) = self.parse_row_col_ref(&row_name)?;
                        let rp = self.expect(&TokenKind::RParen, "`)`")?;
                        read_prev.push((col, pkw.span.merge(col_sp).merge(rp.span)));
                    } else {
                        let (col, col_sp) = self.parse_row_col_ref(&row_name)?;
                        read_curr.push((col, col_sp));
                    }
                    self.eat_optional_semi();
                }
                TokenKind::KwWrite | TokenKind::KwUpdate => {
                    let wtok = self.advance();
                    let upd = wtok.kind == TokenKind::KwUpdate;
                    if out_port.is_some() {
                        return Err(Diagnostic::error(
                            "E0103",
                            format!("block `{name}` may only declare one `write` or `update` column"),
                            wtok.span,
                        ));
                    }
                    let (col, col_sp) = self.parse_row_col_ref(&row_name)?;
                    out_port = Some((col, col_sp));
                    is_update = upd;
                    self.eat_optional_semi();
                }
                _ => break,
            }
        }

        let out_port = out_port.ok_or_else(|| {
            Diagnostic::error(
                "E0102",
                format!("block `{name}` must declare a `write` or `update` target column"),
                name_span,
            )
        })?;
        let target_col = out_port.0.clone();

        // 2. Parse v1 body statements (`let`, `<row>.<col> = <expr>`, `if <cond> { ... } [else ...]`)
        let mut lets: Vec<LetStmt> = Vec::new();
        let mut current_ret: Option<Expr> = None;
        let mut target_override: Option<String> = None;
        let mut synth_idx = 0usize;

        while self.peek().kind != TokenKind::RBrace {
            // If we already assigned to the target column and another statement follows,
            // materialize the previous value into a synthetic `let` so subsequent reads of
            // `<row>.<target_col>` see the newly assigned value (SSA chaining!).
            if let Some(prev_expr) = current_ret.take() {
                if lets.len() >= MAX_LETS_PER_BLOCK {
                    return Err(Diagnostic::error(
                        "E0110",
                        format!("let binding count exceeds MAX_LETS_PER_BLOCK ({MAX_LETS_PER_BLOCK})"),
                        prev_expr.span,
                    ));
                }
                let sname = format!("__assign_{synth_idx}");
                synth_idx += 1;
                let sp = prev_expr.span;
                lets.push(LetStmt {
                    name: sname.clone(),
                    name_span: sp,
                    rhs: prev_expr,
                    span: sp,
                });
                target_override = Some(sname);
            }

            match self.peek().kind {
                TokenKind::KwLet => {
                    if lets.len() >= MAX_LETS_PER_BLOCK {
                        return Err(Diagnostic::error(
                            "E0110",
                            format!("let binding count exceeds MAX_LETS_PER_BLOCK ({MAX_LETS_PER_BLOCK})"),
                            self.peek().span,
                        ));
                    }
                    let lkw = self.advance();
                    let (lname, lname_span) = self.expect_ident("local variable name")?;
                    self.expect(&TokenKind::Eq, "`=`")?;
                    let (raw_rhs, _) = self.parse_expr(0, 0)?;
                    let end = self.eat_optional_semi().unwrap_or(raw_rhs.span);
                    let rhs = substitute_field(&raw_rhs, &row_name, &target_col, &target_override);
                    lets.push(LetStmt {
                        name: lname,
                        name_span: lname_span,
                        rhs,
                        span: lkw.span.merge(end),
                    });
                }
                TokenKind::KwIf => {
                    let expr = self.parse_v1_if_stmt(
                        &row_name,
                        &target_col,
                        is_update,
                        &target_override,
                        0,
                    )?;
                    self.eat_optional_semi();
                    current_ret = Some(expr);
                }
                TokenKind::Ident(_) => {
                    let (col, col_sp) = self.parse_row_col_ref(&row_name)?;
                    if col != target_col {
                        return Err(Diagnostic::error(
                            "E0102",
                            format!(
                                "cannot assign to `{row_name}.{col}`; block `{name}` targets `{row_name}.{target_col}`"
                            ),
                            col_sp,
                        ));
                    }
                    self.expect(&TokenKind::Eq, "`=`")?;
                    let (raw_rhs, _) = self.parse_expr(0, 0)?;
                    self.eat_optional_semi();
                    let rhs = substitute_field(&raw_rhs, &row_name, &target_col, &target_override);
                    current_ret = Some(rhs);
                }
                _ => {
                    return Err(unexpected_token_diag(
                        self.peek(),
                        "`let`, `if`, assignment, or `}`",
                    ));
                }
            }
        }

        let rbrace = self.expect(&TokenKind::RBrace, "`}`")?;
        let ret_expr = current_ret.ok_or_else(|| {
            Diagnostic::error(
                "E0102",
                format!(
                    "block `{name}` must assign a value to `{row_name}.{target_col}`"
                ),
                rbrace.span,
            )
        })?;

        let mut in_ports = Vec::with_capacity(read_curr.len() + read_prev.len());
        in_ports.extend(read_curr.iter().cloned());
        in_ports.extend(read_prev.iter().cloned());

        Ok(BlockDecl {
            name,
            name_span,
            in_ports,
            out_port,
            v1: Some(BlockV1Meta {
                row_name,
                row_span,
                table_name,
                table_span,
                read_curr,
                read_prev,
                is_update,
            }),
            domain,
            cap,
            budget,
            lets,
            ret_expr,
            span: kw_span.merge(rbrace.span),
        })
    }

    fn parse_v1_if_stmt(
        &mut self,
        row_name: &str,
        target_col: &str,
        is_update: bool,
        target_override: &Option<String>,
        depth: usize,
    ) -> Result<Expr, Diagnostic> {
        if depth > MAX_AST_DEPTH {
            return Err(Diagnostic::error(
                "E0104",
                format!("expression AST height exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                self.peek().span,
            ));
        }
        let if_kw = self.expect(&TokenKind::KwIf, "`if`")?;
        let (raw_cond, _) = self.parse_expr(0, depth + 1)?;
        let cond = substitute_field(&raw_cond, row_name, target_col, target_override);

        self.expect(&TokenKind::LBrace, "`{`")?;
        let (tcol, tcol_sp) = self.parse_row_col_ref(row_name)?;
        if tcol != target_col {
            return Err(Diagnostic::error(
                "E0102",
                format!("expected assignment to `{row_name}.{target_col}`, found `{row_name}.{tcol}`"),
                tcol_sp,
            ));
        }
        self.expect(&TokenKind::Eq, "`=`")?;
        let (raw_then, _) = self.parse_expr(0, depth + 1)?;
        self.eat_optional_semi();
        let then_rb = self.expect(&TokenKind::RBrace, "`}`")?;
        let then_expr = substitute_field(&raw_then, row_name, target_col, target_override);

        let (else_expr, end_span) = if self.peek().kind == TokenKind::KwElse {
            self.advance();
            if self.peek().kind == TokenKind::KwIf {
                let nested = self.parse_v1_if_stmt(
                    row_name,
                    target_col,
                    is_update,
                    target_override,
                    depth + 1,
                )?;
                let sp = nested.span;
                (nested, sp)
            } else {
                self.expect(&TokenKind::LBrace, "`{`")?;
                let (ecol, ecol_sp) = self.parse_row_col_ref(row_name)?;
                if ecol != target_col {
                    return Err(Diagnostic::error(
                        "E0102",
                        format!("expected assignment to `{row_name}.{target_col}`, found `{row_name}.{ecol}`"),
                        ecol_sp,
                    ));
                }
                self.expect(&TokenKind::Eq, "`=`")?;
                let (raw_else, _) = self.parse_expr(0, depth + 1)?;
                self.eat_optional_semi();
                let else_rb = self.expect(&TokenKind::RBrace, "`}`")?;
                let ee = substitute_field(&raw_else, row_name, target_col, target_override);
                (ee, else_rb.span)
            }
        } else if let Some(ov) = target_override {
            (
                Expr {
                    kind: ExprKind::Ident(ov.clone()),
                    span: then_rb.span,
                },
                then_rb.span,
            )
        } else if is_update {
            (
                Expr {
                    kind: ExprKind::Field {
                        row: row_name.to_string(),
                        col: target_col.to_string(),
                    },
                    span: then_rb.span,
                },
                then_rb.span,
            )
        } else {
            return Err(Diagnostic::error(
                "E0102",
                format!(
                    "`if` statement without `else` requires `{row_name}.{target_col}` to be an `update` column or previously assigned"
                ),
                then_rb.span,
            ));
        };

        Ok(Expr {
            kind: ExprKind::If {
                cond: Box::new(cond),
                then_expr: Box::new(then_expr),
                else_expr: Box::new(else_expr),
            },
            span: if_kw.span.merge(end_span),
        })
    }

    fn parse_scalar_export(&mut self) -> Result<BeatScalarExport, Diagnostic> {
        let start = self.expect(&TokenKind::KwExport, "`export`")?.span;
        let (name, name_span) = self.expect_ident("scalar export name")?;
        self.expect(&TokenKind::Eq, "`=`")?;
        let (agg_name, agg_span) = self.expect_ident("`count_rows` or `sum_rows`")?;
        let agg = match agg_name.as_str() {
            "count_rows" => BeatScalarAgg::CountRows,
            "sum_rows" => BeatScalarAgg::SumRows,
            _ => {
                return Err(Diagnostic::error(
                    "E0102",
                    format!("unknown aggregate `{agg_name}`, expected count_rows or sum_rows"),
                    agg_span,
                ))
            }
        };
        self.expect(&TokenKind::LParen, "`(`")?;
        self.expect(&TokenKind::KwFor, "`for`")?;
        self.expect(&TokenKind::KwEach, "`each`")?;
        let (row_name, row_span) = self.expect_ident("row binding name")?;
        self.expect(&TokenKind::KwIn, "`in`")?;
        let (table_name, table_span) = self.expect_ident("table name")?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut lets = Vec::new();
        while self.peek().kind == TokenKind::KwLet {
            let kw = self.advance();
            if lets.len() >= MAX_LETS_PER_BLOCK {
                return Err(Diagnostic::error("E0110", "too many export let bindings", kw.span));
            }
            let (name, name_span) = self.expect_ident("local variable name")?;
            self.expect(&TokenKind::Eq, "`=`")?;
            let (rhs, _) = self.parse_expr(0, 0)?;
            let end = self.eat_optional_semi().unwrap_or(rhs.span);
            lets.push(LetStmt { name, name_span, rhs, span: kw.span.merge(end) });
        }
        let (expr, _) = self.parse_expr(0, 0)?;
        self.eat_optional_semi();
        self.expect(&TokenKind::RBrace, "`}`")?;
        let end = self.expect(&TokenKind::RParen, "`)`")?;
        let span = start.merge(self.eat_optional_semi().unwrap_or(end.span));
        Ok(BeatScalarExport {
            name,
            name_span,
            agg,
            row_name,
            row_span,
            table_name,
            table_span,
            lets,
            expr,
            span,
        })
    }

    fn parse_beat(&mut self) -> Result<BeatDecl, Diagnostic> {
        let kw = self.expect(&TokenKind::KwBeat, "`beat`")?;
        let (name, name_span) = self.expect_ident("beat name")?;
        self.expect(&TokenKind::LBrace, "`{`")?;

        let mut steps = Vec::new();
        let mut scalar_export = None;
        while self.peek().kind != TokenKind::RBrace {
            if self.peek().kind == TokenKind::KwExport {
                if scalar_export.is_some() {
                    return Err(Diagnostic::error("E0103", "duplicate beat export", self.peek().span));
                }
                scalar_export = Some(self.parse_scalar_export()?);
                continue;
            }
            if scalar_export.is_some() {
                return Err(Diagnostic::error(
                    "E0102",
                    "beat export must follow all steps",
                    self.peek().span,
                ));
            }
            if steps.len() >= MAX_BEAT_LEN {
                return Err(Diagnostic::error(
                    "E0108",
                    format!("beat length exceeds MAX_BEAT_LEN ({MAX_BEAT_LEN})"),
                    self.peek().span,
                ));
            }
            let has_run = if self.peek().kind == TokenKind::KwRun {
                self.advance();
                true
            } else {
                false
            };
            let step = self.expect_ident("block name in beat")?;
            if has_run {
                self.eat_optional_semi();
            } else {
                self.expect(&TokenKind::Semi, "`;`")?;
            }
            steps.push(step);
        }

        let rbrace = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(BeatDecl { name, name_span, steps, scalar_export, span: kw.span.merge(rbrace.span) })
    }

    /// Parse a parenthesized argument list (supports optional trailing comma and bounds `MAX_CALL_ARGS`).
    fn parse_call_args(&mut self, depth: usize) -> Result<(Vec<Expr>, usize, Token), Diagnostic> {
        let mut args = Vec::new();
        let mut max_arg_h = 0usize;
        while self.peek().kind != TokenKind::RParen {
            if args.len() >= MAX_CALL_ARGS {
                return Err(Diagnostic::error(
                    "E0104",
                    format!("builtin argument count exceeds MAX_CALL_ARGS ({MAX_CALL_ARGS})"),
                    self.peek().span,
                ));
            }
            let (arg, arg_h) = self.parse_expr(0, depth + 1)?;
            if arg_h > max_arg_h {
                max_arg_h = arg_h;
            }
            args.push(arg);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        let rparen = self.expect(&TokenKind::RParen, "`)` or `,`")?;
        Ok((args, max_arg_h, rparen))
    }

    /// Pratt expression parser with strict compile-time recursion & AST-height guards (`MAX_AST_DEPTH = 32`).
    fn parse_expr(&mut self, min_bp: u8, depth: usize) -> Result<(Expr, usize), Diagnostic> {
        if depth > MAX_AST_DEPTH {
            return Err(Diagnostic::error(
                "E0104",
                format!("expression nesting depth exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                self.peek().span,
            ));
        }

        // Prefix / atom
        let tok = self.peek().clone();
        let (mut lhs, mut lhs_h) = match tok.kind {
            TokenKind::IntLit(v) => {
                self.advance();
                (
                    Expr {
                        kind: ExprKind::IntLit(v),
                        span: tok.span,
                    },
                    0usize,
                )
            }
            TokenKind::FixedLit(v) => {
                self.advance();
                (
                    Expr {
                        kind: ExprKind::FixedLit(v),
                        span: tok.span,
                    },
                    0usize,
                )
            }
            TokenKind::KwIf => {
                self.advance();
                let (cond, cond_h) = self.parse_expr(0, depth + 1)?;
                self.expect(&TokenKind::LBrace, "`{`")?;
                let (then_expr, then_h) = self.parse_expr(0, depth + 1)?;
                self.expect(&TokenKind::RBrace, "`}`")?;
                self.expect(&TokenKind::KwElse, "`else`")?;
                let (else_expr, else_h, end_sp) = if self.peek().kind == TokenKind::KwIf {
                    let (e, eh) = self.parse_expr(0, depth + 1)?;
                    let sp = e.span;
                    (e, eh, sp)
                } else {
                    self.expect(&TokenKind::LBrace, "`{`")?;
                    let (e, eh) = self.parse_expr(0, depth + 1)?;
                    let rb = self.expect(&TokenKind::RBrace, "`}`")?;
                    (e, eh, rb.span)
                };
                let h = cond_h.max(then_h).max(else_h) + 1;
                if h > MAX_AST_DEPTH {
                    return Err(Diagnostic::error(
                        "E0104",
                        format!("expression AST height exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                        tok.span.merge(end_sp),
                    ));
                }
                (
                    Expr {
                        kind: ExprKind::If {
                            cond: Box::new(cond),
                            then_expr: Box::new(then_expr),
                            else_expr: Box::new(else_expr),
                        },
                        span: tok.span.merge(end_sp),
                    },
                    h,
                )
            }
            TokenKind::KwPrev => {
                self.advance();
                self.expect(&TokenKind::LParen, "`(`")?;
                let (row, _) = self.expect_ident("row variable name")?;
                self.expect(&TokenKind::Dot, "`.`")?;
                let (col, _) = self.expect_ident("column name")?;
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                (
                    Expr {
                        kind: ExprKind::Prev { row, col },
                        span: tok.span.merge(rp.span),
                    },
                    0usize,
                )
            }
            TokenKind::KwSelect => {
                self.advance();
                self.expect(&TokenKind::LParen, "`(`")?;
                let (args, max_arg_h, rparen) = self.parse_call_args(depth)?;
                let h = max_arg_h + 1;
                if h > MAX_AST_DEPTH {
                    return Err(Diagnostic::error(
                        "E0104",
                        format!("expression AST height exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                        tok.span.merge(rparen.span),
                    ));
                }
                (
                    Expr {
                        kind: ExprKind::Call {
                            name: "select".to_string(),
                            args,
                        },
                        span: tok.span.merge(rparen.span),
                    },
                    h,
                )
            }
            TokenKind::Ident(name) => {
                self.advance();
                if self.peek().kind == TokenKind::Dot {
                    self.advance();
                    let (col, col_sp) = self.expect_ident("column name")?;
                    (
                        Expr {
                            kind: ExprKind::Field { row: name, col },
                            span: tok.span.merge(col_sp),
                        },
                        0usize,
                    )
                } else if self.peek().kind == TokenKind::LParen {
                    self.advance();
                    let (args, max_arg_h, rparen) = self.parse_call_args(depth)?;
                    let h = max_arg_h + 1;
                    if h > MAX_AST_DEPTH {
                        return Err(Diagnostic::error(
                            "E0104",
                            format!("expression AST height exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                            tok.span.merge(rparen.span),
                        ));
                    }
                    (
                        Expr {
                            kind: ExprKind::Call { name, args },
                            span: tok.span.merge(rparen.span),
                        },
                        h,
                    )
                } else {
                    (
                        Expr {
                            kind: ExprKind::Ident(name),
                            span: tok.span,
                        },
                        0usize,
                    )
                }
            }
            TokenKind::Minus => {
                self.advance();
                let (rhs, rhs_h) = self.parse_expr(70, depth + 1)?;
                let sp = tok.span.merge(rhs.span);
                let h = rhs_h + 1;
                if h > MAX_AST_DEPTH {
                    return Err(Diagnostic::error(
                        "E0104",
                        format!("expression AST height exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                        sp,
                    ));
                }
                (
                    Expr {
                        kind: ExprKind::Unary {
                            op: UnaryOp::Neg,
                            expr: Box::new(rhs),
                        },
                        span: sp,
                    },
                    h,
                )
            }
            TokenKind::Tilde => {
                self.advance();
                let (rhs, rhs_h) = self.parse_expr(70, depth + 1)?;
                let sp = tok.span.merge(rhs.span);
                let h = rhs_h + 1;
                if h > MAX_AST_DEPTH {
                    return Err(Diagnostic::error(
                        "E0104",
                        format!("expression AST height exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                        sp,
                    ));
                }
                (
                    Expr {
                        kind: ExprKind::Unary {
                            op: UnaryOp::BitNot,
                            expr: Box::new(rhs),
                        },
                        span: sp,
                    },
                    h,
                )
            }
            TokenKind::LParen => {
                self.advance();
                let (inner, inner_h) = self.parse_expr(0, depth + 1)?;
                let rparen = self.expect(&TokenKind::RParen, "`)`")?;
                (
                    Expr {
                        kind: inner.kind,
                        span: tok.span.merge(rparen.span),
                    },
                    inner_h,
                )
            }
            TokenKind::ReservedOp(op) => {
                return Err(Diagnostic::error(
                    "E0105",
                    format!("unsupported operator `{op}` in Block Language"),
                    tok.span,
                ));
            }
            TokenKind::ReservedKw(kw) => {
                return Err(Diagnostic::error(
                    "E0106",
                    format!("reserved keyword `{kw}` is not supported yet"),
                    tok.span,
                ));
            }
            _ => {
                return Err(unexpected_token_diag(&tok, "expression"));
            }
        };

        // Infix loop (exact binding powers; enforces constructed AST height during construction!)
        loop {
            let next = self.peek().clone();
            let Some((op, l_bp, r_bp)) = infix_binding_power(&next.kind) else {
                if let TokenKind::ReservedOp(rop) = next.kind {
                    return Err(Diagnostic::error(
                        "E0105",
                        format!("unsupported operator `{rop}` in Block Language"),
                        next.span,
                    ));
                }
                break;
            };
            if l_bp < min_bp {
                break;
            }
            self.advance();
            let (rhs, rhs_h) = self.parse_expr(r_bp, depth + 1)?;
            let sp = lhs.span.merge(rhs.span);
            let h = lhs_h.max(rhs_h) + 1;
            if h > MAX_AST_DEPTH {
                return Err(Diagnostic::error(
                    "E0104",
                    format!("expression AST height exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                    sp,
                ));
            }
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
            lhs_h = h;
        }

        Ok((lhs, lhs_h))
    }
}

/// Replace `row_name.target_col` field reads with a synthetic local identifier when
/// chaining sequential assignments inside a v1 block (e.g. `ball.y = ...; if ball.y < 0 { ball.y = 0 }`).
fn substitute_field(
    expr: &Expr,
    row_name: &str,
    target_col: &str,
    override_local: &Option<String>,
) -> Expr {
    let Some(local_name) = override_local else {
        return expr.clone();
    };
    let kind = match &expr.kind {
        ExprKind::Field { row, col } if row == row_name && col == target_col => {
            ExprKind::Ident(local_name.clone())
        }
        ExprKind::IntLit(v) => ExprKind::IntLit(*v),
        ExprKind::FixedLit(v) => ExprKind::FixedLit(*v),
        ExprKind::Ident(s) => ExprKind::Ident(s.clone()),
        ExprKind::Field { row, col } => ExprKind::Field {
            row: row.clone(),
            col: col.clone(),
        },
        ExprKind::Prev { row, col } => ExprKind::Prev {
            row: row.clone(),
            col: col.clone(),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(substitute_field(inner, row_name, target_col, override_local)),
        },
        ExprKind::Binary { op, lhs, rhs } => ExprKind::Binary {
            op: *op,
            lhs: Box::new(substitute_field(lhs, row_name, target_col, override_local)),
            rhs: Box::new(substitute_field(rhs, row_name, target_col, override_local)),
        },
        ExprKind::If {
            cond,
            then_expr,
            else_expr,
        } => ExprKind::If {
            cond: Box::new(substitute_field(cond, row_name, target_col, override_local)),
            then_expr: Box::new(substitute_field(
                then_expr,
                row_name,
                target_col,
                override_local,
            )),
            else_expr: Box::new(substitute_field(
                else_expr,
                row_name,
                target_col,
                override_local,
            )),
        },
        ExprKind::Call { name, args } => ExprKind::Call {
            name: name.clone(),
            args: args
                .iter()
                .map(|a| substitute_field(a, row_name, target_col, override_local))
                .collect(),
        },
    };
    Expr {
        kind,
        span: expr.span,
    }
}

/// Exact Pratt precedence table (Stage B2):
///   `==`/`!=`/`<`/`<=`/`>`/`>=` (10/11) < `|` (20/21) < `^` (30/31) < `&` (40/41)
///   < `<<`/`>>`/`>>>` (45/46) < `+`/`-` (50/51) < `*` (60/61) < unary `-`/`~` (70).
fn infix_binding_power(kind: &TokenKind) -> Option<(BinOp, u8, u8)> {
    match kind {
        TokenKind::EqEq => Some((BinOp::Eq, 10, 11)),
        TokenKind::BangEq => Some((BinOp::Ne, 10, 11)),
        TokenKind::Lt => Some((BinOp::Lt, 10, 11)),
        TokenKind::Le => Some((BinOp::Le, 10, 11)),
        TokenKind::Gt => Some((BinOp::Gt, 10, 11)),
        TokenKind::Ge => Some((BinOp::Ge, 10, 11)),
        TokenKind::Pipe => Some((BinOp::Or, 20, 21)),
        TokenKind::Caret => Some((BinOp::Xor, 30, 31)),
        TokenKind::Amp => Some((BinOp::And, 40, 41)),
        TokenKind::Shl => Some((BinOp::Shl, 45, 46)),
        TokenKind::Shr => Some((BinOp::Shr, 45, 46)),
        TokenKind::Sar => Some((BinOp::Sar, 45, 46)),
        TokenKind::Plus => Some((BinOp::Add, 50, 51)),
        TokenKind::Minus => Some((BinOp::Sub, 50, 51)),
        TokenKind::Star => Some((BinOp::Mul, 60, 61)),
        _ => None,
    }
}

fn unexpected_token_diag(tok: &Token, expected: &str) -> Diagnostic {
    match tok.kind {
        TokenKind::ReservedOp(op) => Diagnostic::error(
            "E0105",
            format!("unsupported operator `{op}` in Block Language (expected {expected})"),
            tok.span,
        ),
        TokenKind::ReservedKw(kw) => Diagnostic::error(
            "E0106",
            format!("reserved keyword `{kw}` cannot be used here (expected {expected})"),
            tok.span,
        ),
        _ => Diagnostic::error(
            "E0101",
            format!("unexpected {}; expected {expected}", tok.kind.describe()),
            tok.span,
        ),
    }
}

pub fn parse(src: &str) -> Result<ProgramAst, Diagnostic> {
    let tokens = crate::lexer::tokenize(src)?;
    let mut parser = Parser::new(tokens);
    parser.parse_program()
}
