//! The V2 grammar is separate from V0/V1. No fallback to a different grammar.
use super::Result;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Access {
    Ro,
    Out,
    Scratch,
}
pub struct Region<'s> {
    pub name: &'s str,
    pub access: Access,
    pub ty: &'s str,
    pub capacity: usize,
    pub from: Option<&'s str>,
}
pub struct Statement<'s> {
    pub line: usize,
    pub dest: &'s str,
    pub op: &'s str,
    pub args: Vec<&'s str>,
}
pub struct Program<'s> {
    pub name: &'s str,
    pub steady: bool,
    pub regions: Vec<Region<'s>>,
    pub chunks: Vec<Vec<Statement<'s>>>,
    pub export: Option<&'s str>,
}

struct Tokens<'s> {
    items: Vec<(usize, &'s str)>,
    at: usize,
}
fn lex(source: &str) -> Result<Tokens<'_>> {
    if source.len() > 1024 * 1024 {
        return Err("V2 source exceeds 1 MiB".into());
    }
    let mut items = Vec::new();
    for (row, raw) in source.lines().enumerate() {
        let mut s = raw.split("//").next().unwrap().trim_start();
        while !s.is_empty() {
            let bytes = s.as_bytes();
            let n = match bytes[0] {
                b'{' | b'}' | b'=' | b';' => 1,
                b'<' if s.starts_with("<<") => 2,
                b'>' if s.starts_with(">>>") => 3,
                b'>' if s.starts_with(">>") => 2,
                b'%' | b'-' if bytes.get(1).is_some_and(u8::is_ascii_digit) => {
                    1 + bytes[1..].iter().take_while(|c| c.is_ascii_digit()).count()
                }
                c if c.is_ascii_alphanumeric() || c == b'_' => bytes
                    .iter()
                    .take_while(|c| c.is_ascii_alphanumeric() || **c == b'_')
                    .count(),
                _ => return Err(format!("line {}: invalid token", row + 1)),
            };
            items.push((row + 1, &s[..n]));
            s = s[n..].trim_start();
        }
    }
    Ok(Tokens { items, at: 0 })
}
impl<'s> Tokens<'s> {
    fn line(&self) -> usize {
        self.items
            .get(self.at)
            .or(self.items.last())
            .map_or(1, |x| x.0)
    }
    fn peek(&self) -> Option<&'s str> {
        self.items.get(self.at).map(|x| x.1)
    }
    fn next(&mut self) -> Result<&'s str> {
        let word = self
            .peek()
            .ok_or_else(|| format!("line {}: unexpected end of file", self.line()))?;
        self.at += 1;
        Ok(word)
    }
    fn take(&mut self, s: &str) -> bool {
        if self.peek() == Some(s) {
            self.at += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, s: &str) -> Result<()> {
        if self.take(s) {
            Ok(())
        } else {
            Err(format!(
                "line {}: expected {s}, got {:?}",
                self.line(),
                self.peek()
            ))
        }
    }
    fn ident(&mut self) -> Result<&'s str> {
        let line = self.line();
        let v = self.next()?;
        if !v.as_bytes()[0].is_ascii_alphabetic() && !v.starts_with('_') {
            return Err(format!("line {line}: expected identifier, got {v}"));
        }
        Ok(v)
    }
}
pub fn parse(source: &str) -> Result<Program<'_>> {
    let mut t = lex(source)?;
    t.expect("v2")?;
    let name = t.ident()?;
    let steady = t.take("steady");
    if !steady {
        t.expect("once")?;
    }
    t.expect("{")?;
    let mut regions = Vec::new();
    while let Some("ro" | "out" | "scratch") = t.peek() {
        let access = match t.next()? {
            "ro" => Access::Ro,
            "out" => Access::Out,
            _ => Access::Scratch,
        };
        let name = t.ident()?;
        let ty = t.ident()?;
        let capacity = t
            .next()?
            .parse()
            .map_err(|_| format!("invalid capacity for {name}"))?;
        let from = if t.take("from") {
            Some(t.ident()?)
        } else {
            None
        };
        t.expect(";")?;
        regions.push(Region {
            name,
            access,
            ty,
            capacity,
            from,
        });
    }
    let mut chunks = Vec::new();
    while t.take("chunk") {
        t.expect("{")?;
        let mut stmts = Vec::new();
        while !t.take("}") {
            let line = t.line();
            let dest = t.next()?;
            t.expect("=")?;
            let op = t.next()?;
            let mut args = Vec::new();
            while !t.take(";") {
                if args.len() >= 3 {
                    return Err(format!(
                        "line {line}: too many arguments or missing semicolon"
                    ));
                }
                args.push(t.next()?);
            }
            stmts.push(Statement {
                line,
                dest,
                op,
                args,
            });
        }
        chunks.push(stmts);
    }
    let export = if t.take("export") {
        let r = t.next()?;
        t.expect(";")?;
        Some(r)
    } else {
        None
    };
    t.expect("}")?;
    if t.peek().is_some() {
        return Err(format!("line {}: trailing source", t.line()));
    }
    Ok(Program {
        name,
        steady,
        regions,
        chunks,
        export,
    })
}
