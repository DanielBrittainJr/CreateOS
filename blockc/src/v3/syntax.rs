use super::*;
pub(super) enum Expr {
    Name(String),
    Index(String, Box<Expr>),
    Call(String, Vec<Expr>),
    Bin(String, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
}
pub(super) struct Tokens<'a> {
    tokens: Vec<&'a str>,
    at: usize,
}
impl<'a> Tokens<'a> {
    pub fn new(mut s: &'a str) -> Result<Self> {
        let mut tokens = vec![];
        ensure(
            s.len() <= 1_000_000 && s.is_ascii(),
            "expected ASCII source",
        )?;
        while !s.is_empty() {
            let x = s.as_bytes()[0];
            if x.is_ascii_whitespace() {
                s = &s[1..];
                continue;
            }
            if s.starts_with("//") {
                s = s.split_once('\n').map_or("", |p| p.1);
                continue;
            }
            let n = if x.is_ascii_alphanumeric() || x == b'_' {
                s.bytes()
                    .take_while(|c| c.is_ascii_alphanumeric() || matches!(*c, b'_' | b'.'))
                    .count()
            } else if ["==", "!=", "<=", ">=", "<<", ">>", "&&", "||"]
                .iter()
                .any(|t| s.starts_with(t))
            {
                2
            } else {
                ensure(b";,{}()[]:+-*/%&|^=<>".contains(&x), "unknown punctuation")?;
                1
            };
            tokens.push(&s[..n]);
            s = &s[n..];
        }
        Ok(Self { tokens, at: 0 })
    }
    pub fn peek(&self) -> &'a str {
        self.tokens.get(self.at).copied().unwrap_or("")
    }
    pub fn take(&mut self) -> Result<&'a str> {
        let t = self.peek();
        ensure(!t.is_empty(), "unexpected end")?;
        self.at += 1;
        Ok(t)
    }
    pub fn eat(&mut self, x: &str) -> bool {
        if self.peek() == x {
            self.at += 1;
            true
        } else {
            false
        }
    }
    pub fn need(&mut self, x: &str) -> Result<()> {
        if self.eat(x) {
            Ok(())
        } else {
            Err(format!(
                "token {} expected {x} got {}",
                self.at,
                self.peek()
            ))
        }
    }
    pub fn id(&mut self) -> Result<String> {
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
        Ok(t.into())
    }
    pub fn ty(&mut self) -> Result<Ty> {
        match self.take()? {
            "i64" => Ok(Long),
            "q16" => Ok(Fixed),
            "u32" => Ok(Word),
            "u8" => Ok(Byte),
            _ => Err("unknown type".into()),
        }
    }
    pub fn expr(&mut self, min: u8, depth: u8) -> Result<Expr> {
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
            Expr::If(Box::new(c), Box::new(t), Box::new(f))
        } else {
            let name = if self.eat("-") {
                format!("-{}", self.take()?)
            } else {
                self.take()?.into()
            };
            if self.eat("[") {
                let i = self.expr(0, d)?;
                self.need("]")?;
                Expr::Index(name, Box::new(i))
            } else if self.eat("(") {
                let mut args = vec![];
                if !self.eat(")") {
                    loop {
                        args.push(self.expr(0, d)?);
                        if self.eat(")") {
                            break;
                        }
                        self.need(",")?;
                    }
                }
                Expr::Call(name, args)
            } else {
                Expr::Name(name)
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
            let op = self.take()?.into();
            let rhs = self.expr(prec + 1, d)?;
            e = Expr::Bin(op, Box::new(e), Box::new(rhs));
        }
        Ok(e)
    }
}
pub fn literal(s: &str) -> Result<(i64, Option<Ty>)> {
    if let Some((whole, frac)) = s.trim_start_matches('-').split_once('.') {
        ensure(
            !frac.is_empty() && frac.len() <= 9 && frac.bytes().all(|b| b.is_ascii_digit()),
            "q16 fraction",
        )?;
        let den = 10i128.pow(frac.len() as u32);
        let n = whole.parse::<u64>().map_err(|_| "q16 whole")? as i128 * den
            + frac.parse::<i128>().map_err(|_| "fraction")?;
        let signed = (n * 65536 + den / 2) / den * if s.starts_with('-') { -1 } else { 1 };
        Ok((
            i64::try_from(signed).map_err(|_| "q16 overflow")?,
            Some(Fixed),
        ))
    } else {
        Ok((s.parse().map_err(|_| format!("unknown value {s}"))?, None))
    }
}
