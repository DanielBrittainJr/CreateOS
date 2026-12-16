use super::*;

// Parse in evaluation order. Lowering can consume these nodes in one forward
// pass and reuse a node's four words for its value after visiting its children.
pub(super) const NAME: u32 = 0;
pub(super) const INDEX: u32 = 1;
pub(super) const BINARY: u32 = 2;
pub(super) const CALL: u32 = 3;
pub(super) const IF: u32 = 4;

pub(super) struct Tokens<'a, 's> {
    pub src: &'s [u8],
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
    pub fn peek(&self) -> &'s [u8] {
        self.span().bytes(self.src)
    }
    pub fn take(&mut self) -> Check<&'s [u8]> {
        self.fault = self.span().start();
        let s = self.peek();
        ensure(!s.is_empty(), "unexpected end")?;
        self.at += 1;
        Ok(s)
    }
    pub fn eat(&mut self, x: &str) -> bool {
        if self.peek() != x.as_bytes() {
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
            t[0].is_ascii_alphabetic()
                && !t.iter().any(|&c| c == b'.')
                && !matches!(
                    t,
                    b"const"
                        | b"let"
                        | b"for"
                        | b"each"
                        | b"if"
                        | b"else"
                        | b"table"
                        | b"input"
                        | b"output"
                        | b"repeat"
                        | b"while"
                        | b"carry"
                        | b"export"
                        | b"beat"
                ),
            "invalid identifier",
        )?;
        Ok(span)
    }
    pub fn ty(&mut self) -> Check<Ty> {
        match self.take()? {
            b"i64" => Ok(Long),
            b"q16" => Ok(Fixed),
            b"u32" => Ok(Word),
            b"u8" => Ok(Byte),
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
        ensure(depth < 12, "expression nesting")?;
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
                b"||" | b"|" => 1,
                b"^" => 2,
                b"&&" | b"&" => 3,
                b"==" | b"!=" => 4,
                b"<" | b"<=" | b">" | b">=" => 5,
                b"<<" | b">>" => 6,
                b"+" | b"-" => 7,
                b"*" | b"/" | b"%" => 8,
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

fn decimal(s: &[u8]) -> Option<u64> {
    let digits = s.strip_prefix(b"+").unwrap_or(s);
    if digits.is_empty() {
        return None;
    }
    let mut n = 0u64;
    for &d in digits {
        if !d.is_ascii_digit() {
            return None;
        }
        n = n.checked_mul(10)?.checked_add(u64::from(d - b'0'))?;
    }
    Some(n)
}

// A separate sign preserves the spelling "- 1" without allocating a token.
pub(crate) fn literal(s: impl AsRef<[u8]>, negative: bool) -> Check<(i64, Option<Ty>)> {
    let s = s.as_ref();
    let (v, ty) = if let Some(i) = s.iter().position(|&d| d == b'.') {
        let (whole, frac) = (&s[..i], &s[i + 1..]);
        ensure(
            !frac.is_empty() && frac.len() <= 9 && frac.iter().all(u8::is_ascii_digit),
            "q16 fraction",
        )?;
        let mut den = 1u64;
        for _ in frac {
            den *= 10;
        }
        let whole = decimal(whole).ok_or("q16 whole")?;
        let frac = decimal(frac).ok_or("fraction")?;
        let r = (frac * 65536 + den / 2).checked_div(den).ok_or("q16 fraction")?;
        (
            whole
                .checked_mul(65536)
                .and_then(|n| n.checked_add(r))
                .ok_or("q16 overflow")?,
            Some(Fixed),
        )
    } else {
        (decimal(s).ok_or("unknown value")?, None)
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
