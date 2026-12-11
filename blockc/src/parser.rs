//! LL(1) recursive-descent declaration parser + Pratt expression parser for Block Language v0.
//!
//! Enforces compile-time limits (`MAX_AST_DEPTH = 32`, `MAX_BLOCKS_PER_FILE = 64`,
//! `MAX_BEAT_LEN = 32`), strict EOF checking, and clear diagnostics for reserved
//! v1/v2 keywords and operators.

use crate::ast::{
    BeatDecl, BinOp, BlockDecl, Expr, ExprKind, LetStmt, ProgramAst, SchemaDecl, SchemaField,
    TopItem, UnaryOp,
};
use crate::lexer::{Token, TokenKind};
use crate::span::{Diagnostic, Span};

pub const MAX_AST_DEPTH: usize = 32;
pub const MAX_BLOCKS_PER_FILE: usize = 64;
pub const MAX_BEATS_PER_FILE: usize = 32;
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
                format!("reserved v1/v2 keyword `{kw}` cannot be used as {what} in Block Language v0"),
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
        let mut block_count = 0usize;
        let mut beat_count = 0usize;

        while self.peek().kind != TokenKind::Eof {
            let item = match &self.peek().kind {
                TokenKind::KwSchema => TopItem::Schema(self.parse_schema()?),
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
                        "`schema`, `block`, `beat`, or end of file",
                    ));
                }
            };
            items.push(item);
        }

        // Strict EOF assertion
        self.expect(&TokenKind::Eof, "end of file")?;
        Ok(ProgramAst { items })
    }

    fn parse_schema(&mut self) -> Result<SchemaDecl, Diagnostic> {
        let kw = self.expect(&TokenKind::KwSchema, "`schema`")?;
        let (name, name_span) = self.expect_ident("schema name")?;
        self.expect(&TokenKind::LBrace, "`{`")?;

        let mut fields = Vec::new();
        if self.peek().kind == TokenKind::RBrace {
            return Err(Diagnostic::error(
                "E0102",
                "schema must declare at least one column field",
                self.peek().span,
            ));
        }

        loop {
            if self.peek().kind == TokenKind::RBrace {
                break;
            }
            fields.push(self.parse_schema_field()?);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }

        let rbrace = self.expect(&TokenKind::RBrace, "`}` or `,`")?;
        Ok(SchemaDecl {
            name,
            name_span,
            fields,
            span: kw.span.merge(rbrace.span),
        })
    }

    fn parse_schema_field(&mut self) -> Result<SchemaField, Diagnostic> {
        let (name, name_span) = self.expect_ident("column name")?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let ty_tok = self.expect(&TokenKind::KwU64, "type `u64`")?;
        let mut end_span = ty_tok.span;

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
                            "duplicate `export` attribute on schema field",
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
                            "duplicate `pre` attribute on schema field",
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
            ty_span: ty_tok.span,
            slot,
            is_export,
            is_pre,
            span: name_span.merge(end_span),
        })
    }

    fn parse_block(&mut self) -> Result<BlockDecl, Diagnostic> {
        let kw = self.expect(&TokenKind::KwBlock, "`block`")?;
        let (name, name_span) = self.expect_ident("block name")?;

        // Input port list: `(` ( `in` Ident (`,` Ident)* )? `)`
        self.expect(&TokenKind::LParen, "`(`")?;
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

        // Output port: `->` `(` `out` Ident `)`
        self.expect(&TokenKind::Arrow, "`->`")?;
        self.expect(&TokenKind::LParen, "`(`")?;
        self.expect(&TokenKind::KwOut, "`out`")?;
        let out_port = self.expect_ident("output column name")?;
        self.expect(&TokenKind::RParen, "`)`")?;

        // Optional clauses: `domain N`, `cap { ... }`, `budget <= N` (disjoint LL(1) FIRST sets)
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

        // Body: `{` LetStmt* Expr `}`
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
            domain,
            cap,
            budget,
            lets,
            ret_expr,
            span: kw.span.merge(rbrace.span),
        })
    }

    fn parse_beat(&mut self) -> Result<BeatDecl, Diagnostic> {
        let kw = self.expect(&TokenKind::KwBeat, "`beat`")?;
        let (name, name_span) = self.expect_ident("beat name")?;
        self.expect(&TokenKind::LBrace, "`{`")?;

        let mut steps = Vec::new();
        while self.peek().kind != TokenKind::RBrace {
            if steps.len() >= MAX_BEAT_LEN {
                return Err(Diagnostic::error(
                    "E0108",
                    format!("beat length exceeds MAX_BEAT_LEN ({MAX_BEAT_LEN})"),
                    self.peek().span,
                ));
            }
            let step = self.expect_ident("block name in beat")?;
            self.expect(&TokenKind::Semi, "`;`")?;
            steps.push(step);
        }

        let rbrace = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(BeatDecl {
            name,
            name_span,
            steps,
            span: kw.span.merge(rbrace.span),
        })
    }

    /// Parse a parenthesized argument list (supports optional trailing comma and bounds `MAX_CALL_ARGS`).
    fn parse_call_args(&mut self, depth: usize) -> Result<(Vec<Expr>, usize, Token), Diagnostic> {
        let mut args = Vec::new();
        let mut max_arg_h = 0usize;
        while self.peek().kind != TokenKind::RParen {
            if args.len() >= MAX_CALL_ARGS {
                return Err(Diagnostic::error(
                    "E0111",
                    format!("call argument count exceeds MAX_CALL_ARGS ({MAX_CALL_ARGS})"),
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
                if self.peek().kind == TokenKind::RParen {
                    break;
                }
            } else {
                break;
            }
        }
        let rparen = self.expect(&TokenKind::RParen, "`)`")?;
        Ok((args, max_arg_h, rparen))
    }

    /// Pratt expression parser with strict recursion AND constructed AST-height bounding (`MAX_AST_DEPTH = 32`).
    fn parse_expr(&mut self, min_bp: u8, depth: usize) -> Result<(Expr, usize), Diagnostic> {
        if depth > MAX_AST_DEPTH {
            return Err(Diagnostic::error(
                "E0104",
                format!("expression nesting depth exceeds MAX_AST_DEPTH ({MAX_AST_DEPTH})"),
                self.peek().span,
            ));
        }

        // Prefix / primary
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
            TokenKind::KwSelect => {
                self.advance();
                self.expect(&TokenKind::LParen, "`(` after `select`")?;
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
                if self.peek().kind == TokenKind::LParen {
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
                    format!("unsupported operator `{op}` in Block Language v0"),
                    tok.span,
                ));
            }
            TokenKind::ReservedKw(kw) => {
                return Err(Diagnostic::error(
                    "E0106",
                    format!("reserved v1/v2 keyword `{kw}` is not supported in Block Language v0"),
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
                        format!("unsupported operator `{rop}` in Block Language v0"),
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
            format!("unsupported operator `{op}` in Block Language v0 (expected {expected})"),
            tok.span,
        ),
        TokenKind::ReservedKw(kw) => Diagnostic::error(
            "E0106",
            format!("reserved v1/v2 keyword `{kw}` cannot be used here (expected {expected})"),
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
