//! Single-pass, zero-backtracking, maximal-munch lexer for Block Language v0.
//!
//! Enforces compile-time DoS guards (`MAX_SOURCE_BYTES`, `MAX_TOKENS`),
//! host-independent overflow-checked `u64` literals (rejecting leading zeros),
//! and explicit recognition of reserved v1/v2 keywords and multi-char operators
//! so invalid inputs like `a -- b`, `a += b`, or `a === b` fail cleanly.

use crate::span::{Diagnostic, Span};

pub const MAX_SOURCE_BYTES: usize = 65_536;
pub const MAX_TOKENS: usize = 4_096;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    // v0 Active Keywords
    KwSchema,
    KwBlock,
    KwBeat,
    KwLet,
    KwIn,
    KwOut,
    KwExport,
    KwPre,
    KwDomain,
    KwCap,
    KwBudget,
    KwU64,
    KwI64,
    KwQ16,
    KwSelect,

    // v1 Active Surface Keywords
    KwTable,
    KwConst,
    KwFor,
    KwEach,
    KwRead,
    KwWrite,
    KwUpdate,
    KwPrev,
    KwRun,
    KwIf,
    KwElse,

    // Reserved v1/v2 Keywords (rejected as identifiers in v0/v1)
    ReservedKw(&'static str),

    // Identifiers & Literals
    Ident(String),
    IntLit(u64),
    FixedLit(u64),

    // v0 Operators & Punctuation
    Plus,      // +
    Minus,     // -
    Star,      // *
    Caret,     // ^
    Amp,       // &
    Pipe,      // |
    Tilde,     // ~
    Eq,        // =
    EqEq,      // ==
    BangEq,    // !=
    Lt,        // <
    Le,        // <=
    Gt,        // >
    Ge,        // >=
    Shl,       // <<
    Shr,       // >>
    Sar,       // >>>
    Arrow,     // ->
    LParen,    // (
    RParen,    // )
    LBrace,    // {
    RBrace,    // }
    Comma,     // ,
    Colon,     // :
    Semi,      // ;
    At,        // @
    Dot,       // .

    // Reserved v1/v2 Operators & Punctuation (maximal-munch conflict guards)
    ReservedOp(&'static str),

    Eof,
}

impl TokenKind {
    pub fn describe(&self) -> String {
        match self {
            TokenKind::KwSchema => "`schema`".into(),
            TokenKind::KwBlock => "`block`".into(),
            TokenKind::KwBeat => "`beat`".into(),
            TokenKind::KwLet => "`let`".into(),
            TokenKind::KwIn => "`in`".into(),
            TokenKind::KwOut => "`out`".into(),
            TokenKind::KwExport => "`export`".into(),
            TokenKind::KwPre => "`pre`".into(),
            TokenKind::KwDomain => "`domain`".into(),
            TokenKind::KwCap => "`cap`".into(),
            TokenKind::KwBudget => "`budget`".into(),
            TokenKind::KwU64 => "`u64`".into(),
            TokenKind::KwI64 => "`i64`".into(),
            TokenKind::KwQ16 => "`q16`".into(),
            TokenKind::KwSelect => "`select`".into(),
            TokenKind::KwTable => "`table`".into(),
            TokenKind::KwConst => "`const`".into(),
            TokenKind::KwFor => "`for`".into(),
            TokenKind::KwEach => "`each`".into(),
            TokenKind::KwRead => "`read`".into(),
            TokenKind::KwWrite => "`write`".into(),
            TokenKind::KwUpdate => "`update`".into(),
            TokenKind::KwPrev => "`prev`".into(),
            TokenKind::KwRun => "`run`".into(),
            TokenKind::KwIf => "`if`".into(),
            TokenKind::KwElse => "`else`".into(),
            TokenKind::ReservedKw(k) => format!("reserved keyword `{k}`"),
            TokenKind::Ident(s) => format!("identifier `{s}`"),
            TokenKind::IntLit(v) => format!("integer literal `{v}`"),
            TokenKind::FixedLit(v) => format!("fixed-point literal `{:.4}`", (*v as i64) as f64 / 65536.0),
            TokenKind::Plus => "`+`".into(),
            TokenKind::Minus => "`-`".into(),
            TokenKind::Star => "`*`".into(),
            TokenKind::Caret => "`^`".into(),
            TokenKind::Amp => "`&`".into(),
            TokenKind::Pipe => "`|`".into(),
            TokenKind::Tilde => "`~`".into(),
            TokenKind::Eq => "`=`".into(),
            TokenKind::EqEq => "`==`".into(),
            TokenKind::BangEq => "`!=`".into(),
            TokenKind::Lt => "`<`".into(),
            TokenKind::Le => "`<=`".into(),
            TokenKind::Gt => "`>`".into(),
            TokenKind::Ge => "`>=`".into(),
            TokenKind::Shl => "`<<`".into(),
            TokenKind::Shr => "`>>`".into(),
            TokenKind::Sar => "`>>>`".into(),
            TokenKind::Arrow => "`->`".into(),
            TokenKind::LParen => "`(`".into(),
            TokenKind::RParen => "`)`".into(),
            TokenKind::LBrace => "`{`".into(),
            TokenKind::RBrace => "`}`".into(),
            TokenKind::Comma => "`,`".into(),
            TokenKind::Colon => "`:`".into(),
            TokenKind::Semi => "`;`".into(),
            TokenKind::At => "`@`".into(),
            TokenKind::Dot => "`.`".into(),
            TokenKind::ReservedOp(op) => format!("unsupported v1 operator/token `{op}`"),
            TokenKind::Eof => "end of file".into(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    cursor: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            cursor: 0,
        }
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.cursor).copied()
    }

    #[inline]
    fn peek_next(&self) -> Option<u8> {
        self.bytes.get(self.cursor + 1).copied()
    }

    fn peek_third(&self) -> Option<u8> {
        self.bytes.get(self.cursor + 2).copied()
    }

    #[inline]
    fn advance(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.cursor += 1;
        Some(b)
    }

    fn skip_ws_and_comments(&mut self) -> Result<(), Diagnostic> {
        loop {
            while let Some(b) = self.peek() {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                    self.cursor += 1;
                } else {
                    break;
                }
            }
            if self.peek() == Some(b'/') && self.peek_next() == Some(b'/') {
                self.cursor += 2;
                while let Some(b) = self.peek() {
                    self.cursor += 1;
                    if b == b'\n' {
                        break;
                    }
                }
                continue;
            }
            if self.peek() == Some(b'/') && self.peek_next() == Some(b'*') {
                let open_start = self.cursor;
                self.cursor += 2;
                let mut closed = false;
                while self.cursor < self.bytes.len() {
                    if self.peek() == Some(b'*') && self.peek_next() == Some(b'/') {
                        self.cursor += 2;
                        closed = true;
                        break;
                    }
                    self.cursor += 1;
                }
                if !closed {
                    return Err(Diagnostic::error(
                        "E0002",
                        "unterminated block comment `/* ... */`",
                        Span::from_usize(open_start, open_start + 2),
                    ));
                }
                continue;
            }
            break;
        }
        Ok(())
    }

    pub fn next_token(&mut self) -> Result<Token, Diagnostic> {
        self.skip_ws_and_comments()?;
        let start = self.cursor;
        let Some(b) = self.peek() else {
            return Ok(Token {
                kind: TokenKind::Eof,
                span: Span::from_usize(start, start),
            });
        };

        // Identifiers & keywords: [A-Za-z_][A-Za-z0-9_]*
        if b.is_ascii_alphabetic() || b == b'_' {
            self.cursor += 1;
            while let Some(c) = self.peek() {
                if c.is_ascii_alphanumeric() || c == b'_' {
                    self.cursor += 1;
                } else {
                    break;
                }
            }
            let text = &self.src[start..self.cursor];
            let kind = match_keyword_or_ident(text);
            return Ok(Token {
                kind,
                span: Span::from_usize(start, self.cursor),
            });
        }

        // Integer literals
        if b.is_ascii_digit() {
            return self.lex_int(start);
        }

        // Operators & punctuation (maximal munch: 3-char, then 2-char tokens checked first)
        let next = self.peek_next();
        let third = self.peek_third();
        match (b, next, third) {
            (b'>', Some(b'>'), Some(b'>')) => {
                self.cursor += 3;
                return Ok(Token {
                    kind: TokenKind::Sar,
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'=', Some(b'='), Some(b'=')) => {
                self.cursor += 3;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("==="),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'!', Some(b'='), Some(b'=')) => {
                self.cursor += 3;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("!=="),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'<', Some(b'<'), Some(b'=')) => {
                self.cursor += 3;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("<<="),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'>', Some(b'>'), Some(b'=')) => {
                self.cursor += 3;
                return Ok(Token {
                    kind: TokenKind::ReservedOp(">>="),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            _ => {}
        }
        match (b, next) {
            (b'-', Some(b'>')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::Arrow,
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'<', Some(b'=')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::Le,
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'>', Some(b'=')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::Ge,
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'=', Some(b'=')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::EqEq,
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'!', Some(b'=')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::BangEq,
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'<', Some(b'<')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::Shl,
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'>', Some(b'>')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::Shr,
                    span: Span::from_usize(start, self.cursor),
                });
            }
            // Maximal-munch conflict guards for reserved 2-char operators
            (b'-', Some(b'-')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("--"),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'+', Some(b'+')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("++"),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'&', Some(b'&')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("&&"),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'|', Some(b'|')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("||"),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'+', Some(b'=')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("+="),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'-', Some(b'=')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("-="),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            (b'*', Some(b'=')) => {
                self.cursor += 2;
                return Ok(Token {
                    kind: TokenKind::ReservedOp("*="),
                    span: Span::from_usize(start, self.cursor),
                });
            }
            _ => {}
        }

        // Single-char operators & punctuation
        self.advance();
        let kind = match b {
            b'+' => TokenKind::Plus,
            b'-' => TokenKind::Minus,
            b'*' => TokenKind::Star,
            b'^' => TokenKind::Caret,
            b'&' => TokenKind::Amp,
            b'|' => TokenKind::Pipe,
            b'~' => TokenKind::Tilde,
            b'=' => TokenKind::Eq,
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            b',' => TokenKind::Comma,
            b':' => TokenKind::Colon,
            b';' => TokenKind::Semi,
            b'@' => TokenKind::At,
            b'<' => TokenKind::Lt,
            b'>' => TokenKind::Gt,
            b'!' => TokenKind::ReservedOp("!"),
            b'.' => TokenKind::Dot,
            b'[' => TokenKind::ReservedOp("["),
            b']' => TokenKind::ReservedOp("]"),
            b'/' => TokenKind::ReservedOp("/"),
            b'%' => TokenKind::ReservedOp("%"),
            other => {
                let ch_desc = if other.is_ascii_graphic() {
                    format!("`{}`", other as char)
                } else {
                    format!("byte {other:#04x}")
                };
                return Err(Diagnostic::error(
                    "E0003",
                    format!("unexpected character {ch_desc}"),
                    Span::from_usize(start, self.cursor),
                ));
            }
        };

        Ok(Token {
            kind,
            span: Span::from_usize(start, self.cursor),
        })
    }

    fn lex_int(&mut self, start: usize) -> Result<Token, Diagnostic> {
        let first = self.advance().unwrap();
        // Hex `0x...` or Binary `0b...`
        if first == b'0' {
            match self.peek() {
                Some(b'x') => {
                    self.cursor += 1;
                    return self.lex_radix_digits(start, 16, "hexadecimal");
                }
                Some(b'b') => {
                    self.cursor += 1;
                    return self.lex_radix_digits(start, 2, "binary");
                }
                Some(b'X') | Some(b'B') => {
                    self.cursor += 1;
                    while let Some(c) = self.peek() {
                        if c.is_ascii_alphanumeric() || c == b'_' {
                            self.cursor += 1;
                        } else {
                            break;
                        }
                    }
                    return Err(Diagnostic::error(
                        "E0004",
                        "radix prefix must be lowercase `0x` or `0b`",
                        Span::from_usize(start, self.cursor),
                    ));
                }
                Some(c) if c.is_ascii_digit() || c == b'_' => {
                    while let Some(d) = self.peek() {
                        if d.is_ascii_alphanumeric() || d == b'_' {
                            self.cursor += 1;
                        } else {
                            break;
                        }
                    }
                    return Err(Diagnostic::error(
                        "E0005",
                        "leading zeros are not allowed in integer literals (octal literals are forbidden)",
                        Span::from_usize(start, self.cursor),
                    ));
                }
                Some(b'.') if self.peek_next().is_some_and(|d| d.is_ascii_digit()) => {
                    return self.lex_fixed_fraction(start, 0);
                }
                Some(c) if c.is_ascii_alphabetic() => {
                    while let Some(d) = self.peek() {
                        if d.is_ascii_alphanumeric() || d == b'_' {
                            self.cursor += 1;
                        } else {
                            break;
                        }
                    }
                    return Err(Diagnostic::error(
                        "E0004",
                        format!("invalid suffix on integer literal `{}`", &self.src[start..self.cursor]),
                        Span::from_usize(start, self.cursor),
                    ));
                }
                _ => {
                    return Ok(Token {
                        kind: TokenKind::IntLit(0),
                        span: Span::from_usize(start, self.cursor),
                    });
                }
            }
        }

        // Decimal: [1-9](_?[0-9])*
        let mut val: u64 = (first - b'0') as u64;
        let mut prev_underscore = false;
        let mut overflow = false;
        while let Some(c) = self.peek() {
            if c == b'_' {
                if prev_underscore {
                    self.consume_ident_tail();
                    return Err(Diagnostic::error(
                        "E0004",
                        "consecutive underscores are not allowed in integer literal",
                        Span::from_usize(start, self.cursor),
                    ));
                }
                prev_underscore = true;
                self.cursor += 1;
            } else if c.is_ascii_digit() {
                prev_underscore = false;
                let digit = (c - b'0') as u64;
                match val.checked_mul(10).and_then(|v| v.checked_add(digit)) {
                    Some(v) => val = v,
                    None => overflow = true,
                }
                self.cursor += 1;
            } else if c.is_ascii_alphabetic() {
                self.consume_ident_tail();
                return Err(Diagnostic::error(
                    "E0004",
                    format!(
                        "invalid character in decimal integer literal `{}`",
                        &self.src[start..self.cursor]
                    ),
                    Span::from_usize(start, self.cursor),
                ));
            } else {
                break;
            }
        }

        if prev_underscore {
            return Err(Diagnostic::error(
                "E0004",
                "trailing underscore is not allowed in integer literal",
                Span::from_usize(start, self.cursor),
            ));
        }
        if overflow {
            return Err(Diagnostic::error(
                "E0006",
                format!(
                    "integer literal `{}` overflows u64 (max 18446744073709551615)",
                    &self.src[start..self.cursor]
                ),
                Span::from_usize(start, self.cursor),
            ));
        }

        if self.peek() == Some(b'.') && self.peek_next().is_some_and(|d| d.is_ascii_digit()) {
            return self.lex_fixed_fraction(start, val);
        }
        Ok(Token {
            kind: TokenKind::IntLit(val),
            span: Span::from_usize(start, self.cursor),
        })
    }

    /// Parse `.frac_digits` following an integer part into exact deterministic Q16.16 (`1.0 == 65536`).
    fn lex_fixed_fraction(&mut self, start: usize, int_part: u64) -> Result<Token, Diagnostic> {
        self.cursor += 1; // consume '.'
        let mut frac_num: u128 = 0;
        let mut frac_digits: u32 = 0;
        let mut prev_underscore = false;
        let mut too_many_digits = false;

        while let Some(c) = self.peek() {
            if c == b'_' {
                if prev_underscore {
                    self.consume_ident_tail();
                    return Err(Diagnostic::error(
                        "E0004",
                        "consecutive underscores are not allowed in fixed-point literal",
                        Span::from_usize(start, self.cursor),
                    ));
                }
                prev_underscore = true;
                self.cursor += 1;
            } else if c.is_ascii_digit() {
                prev_underscore = false;
                if frac_digits < 18 {
                    frac_num = frac_num * 10 + (c - b'0') as u128;
                    frac_digits += 1;
                } else {
                    too_many_digits = true;
                }
                self.cursor += 1;
            } else if c.is_ascii_alphabetic() {
                self.consume_ident_tail();
                return Err(Diagnostic::error(
                    "E0004",
                    format!(
                        "invalid character in fixed-point literal `{}`",
                        &self.src[start..self.cursor]
                    ),
                    Span::from_usize(start, self.cursor),
                ));
            } else {
                break;
            }
        }

        if prev_underscore {
            return Err(Diagnostic::error(
                "E0004",
                "trailing underscore is not allowed in fixed-point literal",
                Span::from_usize(start, self.cursor),
            ));
        }
        if too_many_digits {
            return Err(Diagnostic::error(
                "E0006",
                format!(
                    "fixed-point literal `{}` has more than 18 fractional digits",
                    &self.src[start..self.cursor]
                ),
                Span::from_usize(start, self.cursor),
            ));
        }

        let denom: u128 = 10u128.pow(frac_digits);
        let scaled_int = (int_part as u128) * 65536u128;
        let scaled_frac = (frac_num * 65536u128 + (denom / 2)) / denom;
        let total = scaled_int + scaled_frac;
        if total > (i64::MAX as u128) {
            return Err(Diagnostic::error(
                "E0006",
                format!(
                    "fixed-point literal `{}` overflows Q16.16 signed 64-bit range",
                    &self.src[start..self.cursor]
                ),
                Span::from_usize(start, self.cursor),
            ));
        }

        Ok(Token {
            kind: TokenKind::FixedLit(total as u64),
            span: Span::from_usize(start, self.cursor),
        })
    }

    fn lex_radix_digits(
        &mut self,
        start: usize,
        radix: u64,
        radix_name: &str,
    ) -> Result<Token, Diagnostic> {
        let mut val: u64 = 0;
        let mut saw_digit = false;
        let mut prev_underscore = false;
        let mut overflow = false;

        while let Some(c) = self.peek() {
            if c == b'_' {
                if !saw_digit || prev_underscore {
                    self.consume_ident_tail();
                    return Err(Diagnostic::error(
                        "E0004",
                        format!("misplaced underscore in {radix_name} integer literal"),
                        Span::from_usize(start, self.cursor),
                    ));
                }
                prev_underscore = true;
                self.cursor += 1;
            } else if let Some(d) = decode_digit(c, radix) {
                saw_digit = true;
                prev_underscore = false;
                match val.checked_mul(radix).and_then(|v| v.checked_add(d)) {
                    Some(v) => val = v,
                    None => overflow = true,
                }
                self.cursor += 1;
            } else if c.is_ascii_alphanumeric() {
                self.consume_ident_tail();
                return Err(Diagnostic::error(
                    "E0004",
                    format!(
                        "invalid digit in {radix_name} integer literal `{}`",
                        &self.src[start..self.cursor]
                    ),
                    Span::from_usize(start, self.cursor),
                ));
            } else {
                break;
            }
        }

        if !saw_digit {
            return Err(Diagnostic::error(
                "E0004",
                format!("expected at least one digit in {radix_name} integer literal"),
                Span::from_usize(start, self.cursor),
            ));
        }
        if prev_underscore {
            return Err(Diagnostic::error(
                "E0004",
                format!("trailing underscore is not allowed in {radix_name} integer literal"),
                Span::from_usize(start, self.cursor),
            ));
        }
        if overflow {
            return Err(Diagnostic::error(
                "E0006",
                format!(
                    "{radix_name} integer literal `{}` overflows u64",
                    &self.src[start..self.cursor]
                ),
                Span::from_usize(start, self.cursor),
            ));
        }

        Ok(Token {
            kind: TokenKind::IntLit(val),
            span: Span::from_usize(start, self.cursor),
        })
    }

    fn consume_ident_tail(&mut self) {
        while let Some(c) = self.peek() {
            if c.is_ascii_alphanumeric() || c == b'_' {
                self.cursor += 1;
            } else {
                break;
            }
        }
    }
}

fn decode_digit(b: u8, radix: u64) -> Option<u64> {
    let v = match b {
        b'0'..=b'9' => (b - b'0') as u64,
        b'a'..=b'f' => (b - b'a' + 10) as u64,
        b'A'..=b'F' => (b - b'A' + 10) as u64,
        _ => return None,
    };
    if v < radix {
        Some(v)
    } else {
        None
    }
}

fn match_keyword_or_ident(text: &str) -> TokenKind {
    match text {
        // v0 Active Keywords
        "schema" => TokenKind::KwSchema,
        "block" => TokenKind::KwBlock,
        "beat" => TokenKind::KwBeat,
        "let" => TokenKind::KwLet,
        "in" => TokenKind::KwIn,
        "out" => TokenKind::KwOut,
        "export" => TokenKind::KwExport,
        "pre" => TokenKind::KwPre,
        "domain" => TokenKind::KwDomain,
        "cap" => TokenKind::KwCap,
        "budget" => TokenKind::KwBudget,
        "u64" => TokenKind::KwU64,
        "i64" => TokenKind::KwI64,
        "q16" => TokenKind::KwQ16,
        "select" => TokenKind::KwSelect,

        // v1 Active Surface Keywords
        "table" => TokenKind::KwTable,
        "const" => TokenKind::KwConst,
        "for" => TokenKind::KwFor,
        "each" => TokenKind::KwEach,
        "read" => TokenKind::KwRead,
        "write" => TokenKind::KwWrite,
        "update" => TokenKind::KwUpdate,
        "prev" => TokenKind::KwPrev,
        "run" => TokenKind::KwRun,
        "if" => TokenKind::KwIf,
        "else" => TokenKind::KwElse,

        // Reserved v1/v2 Keywords
        "fn" => TokenKind::ReservedKw("fn"),
        "region" => TokenKind::ReservedKw("region"),
        "type" => TokenKind::ReservedKw("type"),
        "ro" => TokenKind::ReservedKw("ro"),
        "wo" => TokenKind::ReservedKw("wo"),
        "inout" => TokenKind::ReservedKw("inout"),
        "own" => TokenKind::ReservedKw("own"),
        "requires" => TokenKind::ReservedKw("requires"),
        "ensures" => TokenKind::ReservedKw("ensures"),
        "u32" => TokenKind::ReservedKw("u32"),
        "i32" => TokenKind::ReservedKw("i32"),
        "u8" => TokenKind::ReservedKw("u8"),
        "bool" => TokenKind::ReservedKw("bool"),
        "wrapping" => TokenKind::ReservedKw("wrapping"),
        "saturating" => TokenKind::ReservedKw("saturating"),
        "checked" => TokenKind::ReservedKw("checked"),
        "match" => TokenKind::ReservedKw("match"),
        "repeat" => TokenKind::ReservedKw("repeat"),
        "while" => TokenKind::ReservedKw("while"),
        "reduce" => TokenKind::ReservedKw("reduce"),
        "scan" => TokenKind::ReservedKw("scan"),
        "segscan" => TokenKind::ReservedKw("segscan"),
        "compact" => TokenKind::ReservedKw("compact"),
        "gather" => TokenKind::ReservedKw("gather"),
        "scatter" => TokenKind::ReservedKw("scatter"),
        "true" => TokenKind::ReservedKw("true"),
        "false" => TokenKind::ReservedKw("false"),

        _ => TokenKind::Ident(text.to_string()),
    }
}

/// Tokenize an entire `.block` source buffer while enforcing `MAX_SOURCE_BYTES` and `MAX_TOKENS`.
pub fn tokenize(src: &str) -> Result<Vec<Token>, Diagnostic> {
    if src.len() > MAX_SOURCE_BYTES {
        return Err(Diagnostic::error(
            "E0001",
            format!(
                "source size {} bytes exceeds MAX_SOURCE_BYTES ({MAX_SOURCE_BYTES})",
                src.len()
            ),
            Span::new(0, 0),
        ));
    }

    let mut lexer = Lexer::new(src);
    let mut tokens = Vec::new();
    loop {
        let tok = lexer.next_token()?;
        let is_eof = tok.kind == TokenKind::Eof;
        tokens.push(tok);
        if is_eof {
            break;
        }
        // `tokens` does not include Eof yet; non-EOF token count must not exceed MAX_TOKENS.
        if tokens.len() > MAX_TOKENS {
            let sp = tokens.last().map(|t| t.span).unwrap_or_default();
            return Err(Diagnostic::error(
                "E0007",
                format!("token count exceeds MAX_TOKENS ({MAX_TOKENS})"),
                sp,
            ));
        }
    }
    Ok(tokens)
}
