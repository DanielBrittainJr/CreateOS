//! Source spans and deterministic diagnostic rendering for Block Language v0.
//!
//! Diagnostics and source spans stay strictly off the verified execution path
//! (`BlockIr` / `EmittedBlock` never store spans or source strings).

use std::fmt;

/// Half-open byte offset range `[start, end)` into UTF-8 `.block` source text.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    #[inline]
    pub const fn new(start: u32, end: u32) -> Self {
        Self { start, end }
    }

    #[inline]
    pub fn from_usize(start: usize, end: usize) -> Self {
        Self {
            start: start as u32,
            end: end as u32,
        }
    }

    #[inline]
    pub const fn merge(self, other: Span) -> Span {
        let s = if self.start <= other.start {
            self.start
        } else {
            other.start
        };
        let e = if self.end >= other.end {
            self.end
        } else {
            other.end
        };
        Span { start: s, end: e }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub span: Span,
}

impl Diagnostic {
    pub fn error(code: &'static str, message: impl Into<String>, span: Span) -> Self {
        Self {
            severity: Severity::Error,
            code,
            message: message.into(),
            span,
        }
    }

    pub fn warning(code: &'static str, message: impl Into<String>, span: Span) -> Self {
        Self {
            severity: Severity::Warning,
            code,
            message: message.into(),
            span,
        }
    }

    /// Render a single-line source diagnostic with 1-based `line:col` and caret underline.
    pub fn render(&self, filename: &str, src: &str) -> String {
        let (line, col, line_text) = line_col_and_slice(src, self.span.start as usize);
        let sev = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        let mut out = format!(
            "{sev}[{}]: {}\n  --> {filename}:{line}:{col}\n",
            self.code, self.message
        );
        let line_num_str = line.to_string();
        let pad = " ".repeat(line_num_str.len());
        out.push_str(&format!("{pad} |\n{line_num_str} | {line_text}\n{pad} | "));

        let caret_offset = col.saturating_sub(1);
        let raw_len = self.span.end.saturating_sub(self.span.start) as usize;
        let max_on_line = line_text.len().saturating_sub(caret_offset).max(1);
        let caret_len = raw_len.clamp(1, max_on_line);
        for _ in 0..caret_offset {
            out.push(' ');
        }
        for _ in 0..caret_len {
            out.push('^');
        }
        out
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sev = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        write!(
            f,
            "{sev}[{}] ({}..{}): {}",
            self.code, self.span.start, self.span.end, self.message
        )
    }
}

/// Convert a byte offset in `src` to 1-based `(line, col, line_slice)`.
pub fn line_col_and_slice(src: &str, byte_offset: usize) -> (usize, usize, &str) {
    let clamped = byte_offset.min(src.len());
    let bytes = src.as_bytes();
    let mut line = 1usize;
    let mut line_start = 0usize;
    let mut i = 0usize;
    while i < clamped {
        if bytes[i] == b'\n' {
            line += 1;
            line_start = i + 1;
        }
        i += 1;
    }
    let mut line_end = line_start;
    while line_end < bytes.len() && bytes[line_end] != b'\n' && bytes[line_end] != b'\r' {
        line_end += 1;
    }
    let col = clamped.saturating_sub(line_start) + 1;
    let slice = src.get(line_start..line_end).unwrap_or("");
    (line, col, slice)
}
