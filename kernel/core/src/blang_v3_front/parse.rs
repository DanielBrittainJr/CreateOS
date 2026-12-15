use super::*;

// Parse in evaluation order. Lowering can consume these nodes in one forward
// pass and reuse a node's four words for its value after visiting its children.
pub(super) const NAME: u32 = 0;
pub(super) const INDEX: u32 = 1;
pub(super) const BINARY: u32 = 2;
pub(super) const CALL: u32 = 3;
pub(super) const IF: u32 = 4;

pub(super) struct Tokens<'a, 's> {
    pub src: &'s str,
    pub tokens: &'a [u32],
    pub nodes: &'a mut [[u32; 4]; MAX_EXPRS],
    pub args: &'a mut [u16; MAX_ARGS],
    pub expected: &'a mut &'static str,
    pub at: usize,
    pub used: usize,
    pub fault: usize,
}
impl<'s> Tokens<'_, 's> {
    pub fn span(&self) -> Span {
        Span(
            self.tokens
                .get(self.at)
                .copied()
                .unwrap_or(self.src.len() as u32 * 65537),
        )
    }
    pub fn peek(&self) -> &'s str {
        self.span().text(self.src)
    }
    pub fn take(&mut self) -> Check<&'s str> {
        self.fault = self.span().start();
        let s = self.peek();
        ensure(!s.is_empty(), "unexpected end")?;
        self.at += 1;
        Ok(s)
    }
    pub fn eat(&mut self, x: &str) -> bool {
        if self.peek() != x {
            return false;
        }
        self.fault = self.span().start();
        self.at += 1;
        true
    }
    pub fn need(&mut self, x: &'static str) -> Check<()> {
        if self.eat(x) {
            return Ok(());
        }
        self.fault = self.span().start();
        *self.expected = x;
        Err("token expected")
    }
    pub fn id(&mut self) -> Check<Span> {
        let span = self.span();
        let t = self.take()?;
        ensure(
            t.as_bytes()[0].is_ascii_alphabetic()
                && !t.contains('.')
                && !matches!(
                    t,
                    "const"
                        | "let"
                        | "for"
                        | "each"
                        | "if"
                        | "else"
                        | "table"
                        | "input"
                        | "output"
                        | "repeat"
                        | "while"
                        | "carry"
                        | "export"
                        | "beat"
                ),
            "invalid identifier",
        )?;
        Ok(span)
    }
    pub fn ty(&mut self) -> Check<Ty> {
        match self.take()? {
            "i64" => Ok(Long),
            "q16" => Ok(Fixed),
            "u32" => Ok(Word),
            "u8" => Ok(Byte),
            _ => Err("unknown type"),
        }
    }
    fn node(&mut self, words: [u32; 4]) -> Check<u32> {
        ensure(self.used < MAX_EXPRS, "expression limit")?;
        let i = self.used;
        self.nodes[i] = words;
        self.used += 1;
        Ok(i as u32)
    }
    pub fn expr(&mut self, min: u8, depth: u8) -> Check<u32> {
        ensure(depth < 32, "expression nesting")?;
        let d = depth + 1;
        let mut e = if self.eat("(") {
            let x = self.expr(0, d)?;
            self.need(")")?;
            x
        } else if self.eat("if") {
            self.need("(")?;
            let c = self.expr(0, d)?;
            self.need(")")?;
            self.need("{")?;
            let t = self.expr(0, d)?;
            self.need("}")?;
            self.need("else")?;
            self.need("{")?;
            let f = self.expr(0, d)?;
            self.need("}")?;
            self.node([IF, c, t, f])?
        } else {
            let neg = self.eat("-");
            let name = self.span().0 | ((neg as u32) << 31);
            self.take()?;
            if self.eat("[") {
                let i = self.expr(0, d)?;
                self.need("]")?;
                self.node([INDEX, name, i, 0])?
            } else if self.eat("(") {
                // Each child has one parent. Link siblings by node index,
                // so nested calls cannot interleave their argument lists.
                let (mut first, mut prev, mut len) = (0, 0, 0);
                if !self.eat(")") {
                    loop {
                        let x = self.expr(0, d)?;
                        ensure((x as usize) < MAX_ARGS, "argument limit")?;
                        if len == 0 {
                            first = x;
                        } else {
                            self.args[prev] = x as u16;
                        }
                        prev = x as usize;
                        len += 1;
                        if self.eat(")") {
                            break;
                        }
                        self.need(",")?;
                    }
                }
                self.node([CALL, name, first, len])?
            } else {
                self.node([NAME, name, 0, 0])?
            }
        };
        let mut count = 0;
        loop {
            let prec = match self.peek() {
                "||" | "|" => 1,
                "^" => 2,
                "&&" | "&" => 3,
                "==" | "!=" => 4,
                "<" | "<=" | ">" | ">=" => 5,
                "<<" | ">>" => 6,
                "+" | "-" => 7,
                "*" | "/" | "%" => 8,
                _ => break,
            };
            if prec < min {
                break;
            }
            count += 1;
            ensure(count <= 32, "expression too long")?;
            let op = self.span().0;
            self.take()?;
            let rhs = self.expr(prec + 1, d)?;
            e = self.node([BINARY, op, e, rhs])?;
        }
        Ok(e)
    }
}

// A separate sign preserves the spelling "- 1" without allocating a token.
pub(crate) fn literal(s: &str, negative: bool) -> Check<(i64, Option<Ty>)> {
    let (v, ty) = if let Some((whole, frac)) = s.split_once('.') {
        ensure(
            !frac.is_empty() && frac.len() <= 9 && frac.bytes().all(|b| b.is_ascii_digit()),
            "q16 fraction",
        )?;
        let den = 10u64.pow(frac.len() as u32);
        let whole = whole.parse::<u64>().map_err(|_| "q16 whole")?;
        let frac = frac.parse::<u64>().map_err(|_| "fraction")?;
        let r = (frac * 65536 + den / 2) / den;
        (
            whole
                .checked_mul(65536)
                .and_then(|n| n.checked_add(r))
                .ok_or("q16 overflow")?,
            Some(Fixed),
        )
    } else {
        (s.parse::<u64>().map_err(|_| "unknown value")?, None)
    };
    ensure(
        v <= (i64::MAX as u64) + u64::from(negative),
        if ty.is_some() {
            "q16 overflow"
        } else {
            "unknown value"
        },
    )?;
    Ok((
        if negative {
            (v as i64).wrapping_neg()
        } else {
            v as i64
        },
        ty,
    ))
}
