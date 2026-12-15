use super::*;

// Offsets refer to the caller's immutable source. Zero is the empty span.
// The top bit is available for a separate minus token (including "- 1").
#[derive(Clone, Copy, Default)]
pub struct Span(pub(super) u32);
impl Span {
    pub(super) const TEMP: Self = Span(u32::MAX);
    pub(super) fn start(self) -> usize {
        self.0 as u16 as usize
    }
    pub fn text(self, src: &str) -> &str {
        if self.0 == Self::TEMP.0 {
            return "$tmp";
        }
        src.get(self.start()..((self.0 >> 16) & 32767) as usize)
            .unwrap_or("")
    }
}

pub(super) fn location(s: &[u8], offset: usize, msg: &'static str) -> CompileErr {
    let mut line = 1;
    let mut col = 1;
    for &ch in s.iter().take(offset.min(MAX_SRC)) {
        if ch == b'\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    CompileErr { msg, line, col }
}

pub(super) fn scan<'a>(s: &'a [u8], tok: &mut [u32; MAX_TOKENS]) -> Result<(&'a str, usize), CompileErr> {
    if s.len() > MAX_SRC {
        return Err(location(s, MAX_SRC, "source limit"));
    }
    if let Some(i) = s.iter().position(|b| !b.is_ascii()) {
        return Err(location(s, i, "expected ASCII source"));
    }
    let src = core::str::from_utf8(s).map_err(|e| location(s, e.valid_up_to(), "expected ASCII source"))?;
    let (mut i, mut n) = (0, 0);
    while i < s.len() {
        let c = s[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if s[i..].starts_with(b"//") {
            while i < s.len() && s[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if n == MAX_TOKENS {
            return Err(location(s, i, "token limit"));
        }
        let start = i;
        if c.is_ascii_alphanumeric() || c == b'_' {
            while i < s.len() && (s[i].is_ascii_alphanumeric() || matches!(s[i], b'_' | b'.')) {
                i += 1;
            }
        } else if [b"==", b"!=", b"<=", b">=", b"<<", b">>", b"&&", b"||"]
            .iter()
            .any(|t| s[i..].starts_with(*t))
        {
            i += 2;
        } else if b";,{}()[]:+-*/%&|^=<>".contains(&c) {
            i += 1;
        } else {
            return Err(location(s, i, "unknown punctuation"));
        }
        tok[n] = start as u32 | ((i as u32) << 16);
        n += 1;
    }
    Ok((src, n))
}
