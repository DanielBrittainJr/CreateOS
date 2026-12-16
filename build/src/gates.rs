//! CreateOS v2 — M0 Mechanical Source & Binary Gates (Gates 2, 5, 5b, 6, 8).
//! Pure Rust stdlib (zero external crates, zero Python).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::json_lock::ToolLock;

// ===========================================================================
// Rust Source Lexer / Stripper (preserves exact line numbers)
// ===========================================================================

pub fn strip_rust_comments_and_strings(raw: &str) -> String {
    // Complete Rust lexical comment + string/char literal stripper.
    // Handles:
    //   - `//` line comments and nested `/* ... */` block comments
    //   - Raw strings in ALL Rust prefixes: `r"..."`, `r#"..."#`, `br"..."`, `br#"..."#`,
    //     `cr"..."`, `cr#"..."#` (eliminating `br"\"` string-blindness bypasses!)
    //   - Normal, byte, and C strings: `"..."`, `b"..."`, `c"..."`
    //   - Char and byte-char literals (distinguishing lifetimes like `'a` vs `'x'` / `'\n'` / `b'x'`)
    //   - Raw identifiers (`r#ident` -> `ident`) so `r#assume` / `r#unsafe` cannot evade scanning
    let bytes = raw.as_bytes();
    let n = bytes.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;

    while i < n {
        let ch = bytes[i];
        let nxt = if i + 1 < n { bytes[i + 1] } else { 0 };

        // 1. Line comment `// ...`
        if ch == b'/' && nxt == b'/' {
            while i < n && bytes[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
            continue;
        }

        // 2. Nested block comment `/* ... */`
        if ch == b'/' && nxt == b'*' {
            let mut depth = 1usize;
            out.push(b' ');
            out.push(b' ');
            i += 2;
            while i < n && depth > 0 {
                if bytes[i] == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
                    depth += 1;
                    out.push(b' ');
                    out.push(b' ');
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < n && bytes[i + 1] == b'/' {
                    depth -= 1;
                    out.push(b' ');
                    out.push(b' ');
                    i += 2;
                } else {
                    out.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
            }
            continue;
        }

        // 3. Raw strings (`r`, `br`, `cr` followed by 0+ `#` and `"`) or raw identifier (`r#ident`)
        let raw_prefix_len = if i == 0 || !is_ident_char(bytes[i - 1]) {
            if (ch == b'b' || ch == b'c') && nxt == b'r' {
                Some(2usize)
            } else if ch == b'r' {
                Some(1usize)
            } else {
                None
            }
        } else {
            None
        };

        if let Some(plen) = raw_prefix_len {
            let mut j = i + plen;
            let mut hashes = 0usize;
            while j < n && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < n && bytes[j] == b'"' {
                // Valid raw string literal (`r"..."`, `br#"..."#`, `cr#"..."#`, etc.)
                for _ in i..=j {
                    out.push(b' ');
                }
                i = j + 1;
                let mut end_seq = Vec::with_capacity(1 + hashes);
                end_seq.push(b'"');
                for _ in 0..hashes {
                    end_seq.push(b'#');
                }
                while i < n && !bytes[i..].starts_with(&end_seq) {
                    out.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
                if i < n {
                    for _ in 0..end_seq.len() {
                        out.push(b' ');
                    }
                    i += end_seq.len();
                }
                continue;
            } else if plen == 1 && hashes == 1 && j < n && is_ident_char(bytes[j]) {
                // Raw identifier `r#ident` -> emit spaces for `r#` so `ident` is scanned normally
                out.push(b' ');
                out.push(b' ');
                i = j;
                continue;
            }
        }

        // 4. Byte / C normal string prefixes (`b"..."`, `c"..."`)
        if (ch == b'b' || ch == b'c') && nxt == b'"' && (i == 0 || !is_ident_char(bytes[i - 1])) {
            out.push(b' ');
            i += 1;
            continue;
        }

        // 5. Byte char literal `b'...'`
        if ch == b'b' && nxt == b'\'' && (i == 0 || !is_ident_char(bytes[i - 1])) {
            out.push(b' ');
            i += 1;
            continue;
        }

        // 6. Normal double-quoted string `"..."`
        if ch == b'"' {
            out.push(b' ');
            i += 1;
            while i < n && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < n {
                    out.push(b' ');
                    out.push(if bytes[i + 1] == b'\n' { b'\n' } else { b' ' });
                    i += 2;
                } else {
                    out.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
            }
            if i < n {
                out.push(b' ');
                i += 1;
            }
            continue;
        }

        // 7. Char literal `'x'`, `'\n'`, `'\u{...}'` (avoiding lifetimes `'a`)
        if ch == b'\'' {
            if i + 1 < n && bytes[i + 1] == b'\\' {
                out.push(b' ');
                out.push(b' ');
                i += 2;
                if i < n {
                    out.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
                while i < n && bytes[i] != b'\'' && bytes[i] != b'\n' {
                    out.push(b' ');
                    i += 1;
                }
                if i < n && bytes[i] == b'\'' {
                    out.push(b' ');
                    i += 1;
                }
                continue;
            } else if i + 1 < n {
                if let Some(first_ch) = raw[i + 1..].chars().next() {
                    let clen = first_ch.len_utf8();
                    let close_idx = i + 1 + clen;
                    if first_ch != '\n' && close_idx < n && bytes[close_idx] == b'\'' {
                        for _ in i..=close_idx {
                            out.push(b' ');
                        }
                        i = close_idx + 1;
                        continue;
                    }
                }
            }
        }

        out.push(ch);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Token-aware honest inline-assembly line counter.
/// Immune to split-line `asm\n!(...)`, comments between `asm` and `!`, all 3 Rust macro
/// delimiters (`(...)`, `{...}`, `[...]`), and `asm!(` inside comments or string literals.
pub fn count_honest_asm_lines(raw: &str) -> usize {
    let cleaned = strip_rust_comments_and_strings(raw);
    let cb = cleaned.as_bytes();
    let rb = raw.as_bytes();
    let n = cb.len();
    let mut total = 0usize;
    let mut i = 0usize;

    while i < n {
        let mut kw_end = None;
        for kw in ["global_asm", "naked_asm", "asm"] {
            let kb = kw.as_bytes();
            if i + kb.len() <= n
                && &cb[i..i + kb.len()] == kb
                && (i == 0 || !is_ident_char(cb[i - 1]))
                && (i + kb.len() == n || !is_ident_char(cb[i + kb.len()]))
            {
                kw_end = Some(i + kb.len());
                break;
            }
        }
        if let Some(mut j) = kw_end {
            while j < n && cb[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < n && cb[j] == b'!' {
                j += 1;
                while j < n && cb[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < n && matches!(cb[j], b'(' | b'{' | b'[') {
                    let open = cb[j];
                    let close = match open {
                        b'(' => b')',
                        b'{' => b'}',
                        _ => b']',
                    };
                    let body_start = j + 1;
                    let mut k = body_start;
                    let mut depth = 1usize;
                    while k < n && depth > 0 {
                        if cb[k] == open {
                            depth += 1;
                        } else if cb[k] == close {
                            depth -= 1;
                        }
                        k += 1;
                    }
                    let body_end = k.saturating_sub(1).min(rb.len());
                    if body_start <= body_end {
                        if let Ok(block) = core::str::from_utf8(&rb[body_start..body_end]) {
                            for ln in block.lines() {
                                let s = ln.trim();
                                if !s.is_empty()
                                    && !s.starts_with("//")
                                    && s != "r#\""
                                    && s != "\"#"
                                    && s != "r\""
                                    && s != "\""
                                {
                                    // MED-2: Count semicolon-separated instructions on a single line!
                                    let mut parts = 0usize;
                                    for part in s.split(';') {
                                        let pt = part.trim().trim_matches('"').trim();
                                        if !pt.is_empty() && !pt.starts_with("//") {
                                            parts += 1;
                                        }
                                    }
                                    total += parts.max(1);
                                }
                            }
                        }
                    }
                    i = k;
                    continue;
                }
            }
        }
        i += 1;
    }
    total
}

// ===========================================================================
// Gate 2: Token-Stream Trust-Attribute / Escape-Hatch / Float / Asm Scanner
//   Immune to `br"\"` / `cr"\"` raw strings, split-line `assume\n(false)` /
//   `asm\n!(`, multi-line `use ... as ...`, and `r#ident` raw identifiers.
// ===========================================================================

pub fn scan_trust_file(
    path: &Path,
    ban_floats: bool,
    ban_std: bool,
    allow_rules: &BTreeSet<&str>,
) -> Result<(Vec<String>, usize), String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    Ok(scan_trust_str(
        &path.display().to_string(),
        &raw,
        ban_floats,
        ban_std,
        allow_rules,
    ))
}

pub fn scan_trust_str(
    label: &str,
    raw: &str,
    ban_floats: bool,
    ban_std: bool,
    allow_rules: &BTreeSet<&str>,
) -> (Vec<String>, usize) {
    let cleaned = strip_rust_comments_and_strings(raw);
    let raw_lines: Vec<&str> = raw.lines().collect();
    let asm_lines = count_honest_asm_lines(raw);
    let toks = tokenize_rust(&cleaned);
    let mut violations = Vec::new();
    let mut seen: BTreeSet<(usize, &'static str)> = BTreeSet::new();

    let mut push_hit = |line: usize, tag: &'static str, msg: &str| {
        if !allow_rules.contains(tag) && seen.insert((line, tag)) {
            let raw_ln = raw_lines.get(line.saturating_sub(1)).copied().unwrap_or("").trim();
            violations.push(format!("{label}:{line}: {msg}: {raw_ln}"));
        }
    };

    let tn = toks.len();
    let mut attr_depth = 0usize;
    let mut in_use_stmt = false;
    let mut use_line = 0usize;
    for k in 0..tn {
        let t = toks[k].text.as_str();
        let ln = toks[k].line;
        let next = if k + 1 < tn { toks[k + 1].text.as_str() } else { "" };
        let next2 = if k + 2 < tn { toks[k + 2].text.as_str() } else { "" };

        // Single-pass Θ(t) `use ... as ...;` tracking (eliminates O(t^2) repeated lookahead)
        if in_use_stmt {
            if t == ";" {
                in_use_stmt = false;
            } else if t == "as" {
                push_hit(use_line, "use_alias", "forbidden `use_alias`");
            }
        }

        // Track `#[ ... ]` and `#![ ... ]` attribute brackets for linker/path attribute bans.
        if t == "#" && (next == "[" || (next == "!" && next2 == "[")) && attr_depth == 0 {
            attr_depth = 1;
        } else if attr_depth > 0 {
            if t == "[" {
                if k > 0 && toks[k - 1].text != "#" && !(k > 1 && toks[k - 2].text == "#" && toks[k - 1].text == "!") {
                    attr_depth += 1;
                }
            } else if t == "]" {
                attr_depth -= 1;
            }
        }

        if attr_depth > 0 {
            match t {
                "no_mangle" | "export_name" | "link_section" | "link_name" => {
                    push_hit(ln, "linker_attr", "forbidden linker attribute");
                }
                "path" if next == "=" => {
                    push_hit(ln, "path_attr", "forbidden `#[path = ...]` attribute");
                }
                "external" => {
                    push_hit(ln, "external", "forbidden `external` inside attribute");
                }
                "rlimit" | "spinoff_prover" | "spinoff_all" | "loop_isolation" => {
                    push_hit(ln, "rlimit_escape", "forbidden Verus rlimit/spinoff/loop_isolation override");
                }
                _ => {}
            }
        }

        match t {
            // HIGH-4: Ban ANY `assume`/`admit` token (closes `(assume)(false)` & `let f = assume;`)
            "assume" => push_hit(ln, "assume", "forbidden `assume`"),
            "admit" => push_hit(ln, "admit", "forbidden `admit`"),
            // HIGH-4: Catch BOTH `#[verifier::external*]` AND `#[verifier(external*)]`
            "verifier" | "verus"
                if (next == "::" || next == "(")
                    && matches!(
                        next2,
                        "external"
                            | "external_body"
                            | "external_fn_specification"
                            | "external_type_specification"
                            | "external_trait_specification"
                            | "external_trait_extension"
                            | "external_derive"
                            | "assume_termination"
                            | "admit"
                    ) =>
            {
                push_hit(ln, "external", "forbidden Verus external/trust escape");
            }
            "external_body" => push_hit(ln, "external_body", "forbidden `external_body`"),
            "external_fn_specification" => {
                push_hit(ln, "external_fn_specification", "forbidden `external_fn_specification`");
            }
            "assume_specification" => {
                push_hit(ln, "assume_specification", "forbidden `assume_specification`");
            }
            "external_type_specification" => {
                push_hit(ln, "external_type_specification", "forbidden `external_type_specification`");
            }
            "external_trait_specification" => {
                push_hit(ln, "external_trait_specification", "forbidden `external_trait_specification`");
            }
            "external_trait_extension" => {
                push_hit(ln, "external_trait_extension", "forbidden `external_trait_extension`");
            }
            "external_derive" => {
                push_hit(ln, "external_derive", "forbidden `external_derive`");
            }
            "assume_termination" => {
                push_hit(ln, "assume_termination", "forbidden `assume_termination`");
            }
            "exec_allows_no_decreases_clause" => {
                push_hit(ln, "exec_allows_no_decreases_clause", "forbidden `exec_allows_no_decreases_clause`");
            }
            "verus_keep_ghost"
            | "verus_keep_ghost_body"
            | "verus_in_verification"
            | "verus_verify_core" => {
                push_hit(ln, "verus_keep_ghost", "forbidden Verus internal cfg flag");
            }
            "cut_for" => push_hit(ln, "cut_for", "forbidden `cut_for`"),
            "broadcast" => push_hit(ln, "broadcast", "forbidden Verus `broadcast` axiom/group"),
            "axiom" => push_hit(ln, "axiom", "forbidden Verus `axiom` declaration"),
            "verus_verify" => push_hit(ln, "verus_verify", "forbidden `verus_verify` attribute"),
            "verus_spec" => push_hit(ln, "verus_spec", "forbidden `verus_spec` attribute"),
            "rlimit" | "spinoff_prover" | "spinoff_all" | "loop_isolation" => {
                push_hit(ln, "rlimit_escape", "forbidden Verus rlimit/spinoff/loop_isolation override");
            }
            "integer_ring" => push_hit(ln, "integer_ring", "forbidden Verus `integer_ring` solver"),
            "include" | "include_str" | "include_bytes" if next == "!" => {
                push_hit(ln, "include_macro", "forbidden `include_macro`");
            }
            "mod" if next != "{" && next2 == ";" => {
                push_hit(ln, "mod_file", "forbidden out-of-line `mod <name>;` (not hashed or scanned)");
            }
            "macro_rules" if next == "!" => push_hit(ln, "macro_rules", "forbidden `macro_rules`"),
            "unsafe" => push_hit(ln, "unsafe", "forbidden `unsafe`"),
            "forget" | "ManuallyDrop" => {
                push_hit(ln, "mem_forget", "forbidden `forget` / `ManuallyDrop` (can skip secret Drop scrub)");
            }
            "MaybeUninit" => {
                push_hit(ln, "maybe_uninit", "forbidden `MaybeUninit` outside HAL (can skip secret Drop scrub)");
            }
            "physical_ps2"
            | "from_verified_receipts"
            | "from_verified_aem"
            | "from_verified_display_barrier"
            | "mint_hw_vspace_receipt"
            | "mint_hw_spec_receipt"
            | "mint_hw_display_receipt"
            | "mint_hw_dma_receipt"
            | "mint_hw_hid_receipt" => {
                push_hit(ln, "hal_sealed_token", "forbidden HAL-only sealed token constructor outside HAL/Verus crate");
            }
            "asm" | "global_asm" | "naked_asm" if next == "!" => push_hit(ln, "asm", "forbidden `asm`"),
            "use" => {
                in_use_stmt = true;
                use_line = ln;
            }
            "std" if ban_std && next == "::" => push_hit(ln, "std", "forbidden `std`"),
            "extern" if ban_std && next == "crate" && next2 == "std" => {
                push_hit(ln, "std", "forbidden `std`");
            }
            "f32" | "f64" if ban_floats => {
                push_hit(ln, "floats", "forbidden kernel float type");
            }
            _ => {}
        }
    }

    (violations, asm_lines)
}

// ===========================================================================
// Gate 8: Total Public Edge API Scanner
//   1. Zero `requires` clauses on any `pub` exec `fn` in verified code.
//   2. Zero `pub` fields on any struct with a `#[verifier::type_invariant]`.
// ===========================================================================

#[derive(Debug, Clone)]
struct Tok {
    text: String,
    line: usize,
}

fn tokenize_rust(cleaned: &str) -> Vec<Tok> {
    let bytes = cleaned.as_bytes();
    let n = bytes.len();
    let mut toks = Vec::new();
    let mut i = 0;
    let mut line = 1usize;
    while i < n {
        let c = bytes[i];
        if c == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if is_ident_char(c) {
            let start = i;
            while i < n && is_ident_char(bytes[i]) {
                i += 1;
            }
            toks.push(Tok {
                text: cleaned[start..i].to_string(),
                line,
            });
        } else if c == b':' && i + 1 < n && bytes[i + 1] == b':' {
            toks.push(Tok { text: "::".into(), line });
            i += 2;
        } else if c == b'-' && i + 1 < n && bytes[i + 1] == b'>' {
            toks.push(Tok { text: "->".into(), line });
            i += 2;
        } else {
            toks.push(Tok {
                text: (c as char).to_string(),
                line,
            });
            i += 1;
        }
    }
    toks
}

pub fn scan_gate8_totality_file(path: &Path) -> Result<Vec<String>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    Ok(scan_gate8_totality_str(&path.display().to_string(), &raw))
}

pub fn scan_gate8_totality_str(label: &str, raw: &str) -> Vec<String> {
    let cleaned = strip_rust_comments_and_strings(raw);
    let toks = tokenize_rust(&cleaned);
    let mut violations = Vec::new();

    // Pass 1: Find all struct names that have #[verifier::type_invariant]
    let mut invariant_structs: BTreeSet<String> = BTreeSet::new();
    let mut current_impl_struct: Option<String> = None;
    let mut impl_brace_depth: usize = 0;
    let mut brace_depth: usize = 0;
    let mut paren_depth: usize = 0;

    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i].text;
        let prev = if i > 0 { toks[i - 1].text.as_str() } else { "" };
        if t == "(" {
            paren_depth += 1;
        } else if t == ")" {
            paren_depth = paren_depth.saturating_sub(1);
        } else if t == "{" {
            brace_depth += 1;
        } else if t == "}" {
            if brace_depth > 0 {
                brace_depth -= 1;
            }
            if current_impl_struct.is_some() && brace_depth < impl_brace_depth {
                current_impl_struct = None;
            }
        } else if t == "impl"
            && paren_depth == 0
            && matches!(prev, "" | "}" | ";" | "]" | "{" | "unsafe" | "default")
        {
            // Strict allow-list for item-level `impl` blocks (blocks `-> &'a impl T`,
            // `-> &mut impl T`, `-> [impl T; 2]`, and advances `i` in single-pass Θ(t)).
            let mut j = i + 1;
            if j < toks.len() && toks[j].text == "<" {
                let mut g = 1usize;
                j += 1;
                while j < toks.len() && g > 0 {
                    if toks[j].text == "<" {
                        g += 1;
                    } else if toks[j].text == ">" {
                        g -= 1;
                    }
                    j += 1;
                }
            }
            // MED-1: Resolve last path segment before `{`/`<`/`where` (handles `impl crate::Foo` & `impl Trait for crate::Foo`)
            let mut ty: Option<String> = None;
            let mut gen_depth = 0usize;
            while j < toks.len() && toks[j].text != "{" && toks[j].text != ";" && toks[j].text != ")" {
                let w = toks[j].text.as_str();
                if w == "<" {
                    gen_depth += 1;
                } else if w == ">" {
                    gen_depth = gen_depth.saturating_sub(1);
                } else if gen_depth == 0 {
                    if w == "where" {
                        while j < toks.len() && toks[j].text != "{" && toks[j].text != ";" {
                            j += 1;
                        }
                        break;
                    } else if w.chars().next().map_or(false, |c| c.is_ascii_alphabetic())
                        && w != "for"
                        && w != "const"
                    {
                        ty = Some(toks[j].text.clone());
                    }
                }
                j += 1;
            }
            if j < toks.len() && toks[j].text == "{" {
                if let Some(tname) = ty {
                    current_impl_struct = Some(tname);
                    impl_brace_depth = brace_depth + 1;
                }
            }
            // Advance directly to `j` (stopping before `{`/`;`/`)` so it is processed next) -> Θ(t)
            if j > i + 1 {
                i = j - 1;
            }
        } else if t == "type_invariant" {
            if let Some(ref ty) = current_impl_struct {
                invariant_structs.insert(ty.clone());
            } else {
                let mut j = i + 1;
                while j < toks.len() && j < i + 10 {
                    if toks[j].text == "struct" && j + 1 < toks.len() {
                        invariant_structs.insert(toks[j + 1].text.clone());
                        break;
                    }
                    j += 1;
                }
            }
        }
        i += 1;
    }

    // Pass 2: Enforce zero `requires` on `pub` exec `fn`, `pub trait` exec methods, and
    // `impl <Trait> for <Type>` exec methods (NEON-7), plus private fields on invariant structs.
    let mut p2_brace_depth = 0usize;
    let mut p2_paren_depth = 0usize;
    let mut trait_block_depth: Option<usize> = None;
    i = 0;
    while i < toks.len() {
        let cur_t = toks[i].text.as_str();
        let prev_t = if i > 0 { toks[i - 1].text.as_str() } else { "" };
        if cur_t == "(" {
            p2_paren_depth += 1;
        } else if cur_t == ")" {
            p2_paren_depth = p2_paren_depth.saturating_sub(1);
        } else if cur_t == "{" {
            p2_brace_depth += 1;
        } else if cur_t == "}" {
            if trait_block_depth == Some(p2_brace_depth) {
                trait_block_depth = None;
            }
            p2_brace_depth = p2_brace_depth.saturating_sub(1);
        }

        // Detect `pub trait ... {` or item-level `impl ... for ... {` in single-pass Θ(t)
        let is_p2_pub_trait = cur_t == "pub"
            && i + 1 < toks.len()
            && toks[i + 1].text == "trait";
        let is_p2_item_impl = cur_t == "impl"
            && p2_paren_depth == 0
            && matches!(prev_t, "" | "}" | ";" | "]" | "{" | "unsafe" | "default");
        if trait_block_depth.is_none() && (is_p2_pub_trait || is_p2_item_impl) {
            let mut j = i + 1;
            let mut ad = 0usize;
            let mut saw_for = false;
            while j < toks.len() && toks[j].text != "{" && toks[j].text != ";" {
                let w = toks[j].text.as_str();
                if w == "<" {
                    ad += 1;
                } else if w == ">" {
                    ad = ad.saturating_sub(1);
                } else if ad == 0 && w == "for" {
                    saw_for = true;
                }
                j += 1;
            }
            if j < toks.len() && toks[j].text == "{" && (is_p2_pub_trait || saw_for) {
                trait_block_depth = Some(p2_brace_depth + 1);
            }
            if j > i + 1 {
                i = j - 1;
            }
            i += 1;
            continue;
        }

        let check_fn_at = |fn_idx: usize, decl_line: usize, kind: &str, out: &mut Vec<String>| {
            let fn_name = toks.get(fn_idx + 1).map(|t| t.text.as_str()).unwrap_or("<anon>");
            let mut k = fn_idx + 1;
            let mut pdepth = 0usize;
            let mut adepth = 0usize;
            while k < toks.len() {
                let w = toks[k].text.as_str();
                match w {
                    "(" => pdepth += 1,
                    ")" => {
                        pdepth = pdepth.saturating_sub(1);
                        if pdepth == 0 {
                            adepth = 0;
                        }
                    }
                    "->" | "where" if pdepth == 0 => adepth = 0,
                    "<" => adepth += 1,
                    ">" => adepth = adepth.saturating_sub(1),
                    "{" | "}" | ";" if pdepth == 0 => break,
                    "requires" if pdepth == 0 && adepth == 0 => {
                        out.push(format!(
                            "{label}:{}: Gate 8 violation: `{kind} {fn_name}` (line {decl_line}) has a `requires` clause; public exec edge API must be total",
                            toks[k].line
                        ));
                        break;
                    }
                    _ => {}
                }
                k += 1;
            }
        };

        if cur_t == "pub" {
            let pub_line = toks[i].line;
            if i + 1 < toks.len() && toks[i + 1].text == "(" {
                i += 1;
                continue;
            }
            let mut j = i + 1;
            let mut is_spec_or_proof = false;
            let mut found_fn = false;
            while j < toks.len() && j < i + 8 {
                let w = toks[j].text.as_str();
                if matches!(
                    w,
                    "spec" | "proof" | "open" | "closed" | "broadcast" | "uninterp"
                ) {
                    is_spec_or_proof = true;
                } else if w == "fn" {
                    found_fn = true;
                    break;
                } else if matches!(w, "const" | "unsafe" | "extern" | "async" | "exec") {
                    // valid exec modifier (including Verus `pub exec fn`, NEON-12)
                } else {
                    break;
                }
                j += 1;
            }
            if found_fn && !is_spec_or_proof {
                check_fn_at(j, pub_line, "pub fn", &mut violations);
            }
        } else if cur_t == "fn" && trait_block_depth == Some(p2_brace_depth) {
            // Method inside `pub trait` or `impl Trait for Type` (never prefixed with `pub`!)
            let mut is_spec_or_proof = false;
            let mut b = i;
            let mut steps = 0usize;
            while b > 0 && steps < 6 {
                b -= 1;
                steps += 1;
                let pw = toks[b].text.as_str();
                if matches!(pw, "spec" | "proof" | "open" | "closed" | "broadcast" | "uninterp") {
                    is_spec_or_proof = true;
                    break;
                }
                if !matches!(pw, "const" | "unsafe" | "extern" | "async" | "exec") {
                    break;
                }
            }
            if !is_spec_or_proof {
                check_fn_at(i, toks[i].line, "trait fn", &mut violations);
            }
        }

        if toks[i].text == "struct" && i + 1 < toks.len() {
            let sname = toks[i + 1].text.clone();
            if invariant_structs.contains(&sname) {
                let mut k = i + 2;
                while k < toks.len() && !matches!(toks[k].text.as_str(), "{" | "(" | ";") {
                    k += 1;
                }
                if k < toks.len() && matches!(toks[k].text.as_str(), "{" | "(") {
                    let open = toks[k].text.as_str();
                    let close = if open == "{" { "}" } else { ")" };
                    let mut depth = 1usize;
                    k += 1;
                    while k < toks.len() && depth > 0 {
                        let w = toks[k].text.as_str();
                        if w == open {
                            depth += 1;
                        } else if w == close {
                            depth -= 1;
                        } else if depth == 1 && w == "pub" {
                            violations.push(format!(
                                "{label}:{}: Gate 8 violation: `#[verifier::type_invariant]` struct `{sname}` has a `pub` field",
                                toks[k].line
                            ));
                        }
                        k += 1;
                    }
                }
            }
        }

        i += 1;
    }

    violations
}

// ===========================================================================
// Gate 5 (Hardened): Post-Link .efi SIMD / AVX / SSE / MMX / x87 Scanner
// Gate 5b (New):     Privileged-Instruction Census & .kpti <= 4096 B Gate
// ===========================================================================

fn has_simd_fp_register(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    let b = lower.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        if i + 5 <= n
            && &b[i..i + 3] == b"st("
            && (b'0'..=b'7').contains(&b[i + 3])
            && b[i + 4] == b')'
            && (i == 0 || !is_ident_char(b[i - 1]))
        {
            return true;
        }
        if i == 0 || !is_ident_char(b[i - 1]) {
            for (pref, max_idx) in [("xmm", 31u32), ("ymm", 31), ("zmm", 31), ("mm", 7)] {
                let pb = pref.as_bytes();
                if i + pb.len() < n && &b[i..i + pb.len()] == pb {
                    let mut j = i + pb.len();
                    let dstart = j;
                    while j < n && b[j].is_ascii_digit() {
                        j += 1;
                    }
                    if j > dstart
                        && (j - dstart) <= 2
                        && (j == n || !is_ident_char(b[j]))
                    {
                        if let Ok(num) = lower[dstart..j].parse::<u32>() {
                            if num <= max_idx {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    false
}

fn is_simd_fp_mnemonic(mnem: &str) -> bool {
    let m = mnem.to_ascii_lowercase();
    if m.starts_with('v') && m.len() >= 3 && m != "verw" && m != "verr" {
        return true;
    }
    const EXACT: &[&str] = &[
        "movaps", "movups", "movapd", "movupd", "movdqa", "movdqu", "movss", "movsd",
        "movlps", "movhps", "movlpd", "movhpd", "movlhps", "movhlps", "movntps", "movntpd", "movntdq",
        "addps", "addpd", "addss", "addsd", "subps", "subpd", "subss", "subsd",
        "mulps", "mulpd", "mulss", "mulsd", "divps", "divpd", "divss", "divsd",
        "sqrtps", "sqrtpd", "sqrtss", "sqrtsd", "xorps", "xorpd", "andps", "andpd", "orps", "orpd",
        "pxor", "pand", "pandn", "por", "emms", "femms",
        // MXCSR / FXSAVE / XSAVE (*64 included — Fable Pass #2 catch)
        "ldmxcsr", "stmxcsr",
        "fxsave", "fxsave64", "fxrstor", "fxrstor64",
        "xsave", "xsave64", "xrstor", "xrstor64",
        "xsaveopt", "xsaveopt64", "xsavec", "xsavec64",
        "xsaves", "xsaves64", "xrstors", "xrstors64",
        "xgetbv", "xsetbv",
        // x87 (including memory-only x87 ops — Fable Pass #2 catch)
        "fld", "fst", "fstp", "fadd", "faddp", "fiadd",
        "fmul", "fmulp", "fimul", "fdiv", "fdivp", "fidiv", "fdivr", "fdivrp", "fidivr",
        "fsub", "fsubp", "fisub", "fsubr", "fsubrp", "fisubr",
        "fninit", "finit", "fldcw", "fnstcw", "fstcw", "fnstsw", "fstsw",
        "fnstenv", "fstenv", "fldenv", "fnsave", "fsave", "frstor",
        "fnclex", "fclex", "fwait", "wait",
        "fild", "fist", "fistp", "fisttp", "fbld", "fbstp",
        "fld1", "fldz", "fldpi", "fldl2t", "fldl2e", "fldlg2", "fldln2",
        "fchs", "fabs", "fsqrt", "fsin", "fcos", "fsincos", "fptan", "fpatan",
        "fxch", "ftst", "fxam", "frndint", "fscale", "fprem", "fprem1",
        "f2xm1", "fyl2x", "fyl2xp1", "fdecstp", "fincstp", "ffree", "ffreep", "fxtract", "fnop",
    ];
    if EXACT.contains(&m.as_str()) {
        return true;
    }
    const PREFIXES: &[&str] = &["pshuf", "punpck", "fcom", "fucom", "ficom", "fcmov"];
    for p in PREFIXES {
        if m.starts_with(p) {
            return true;
        }
    }
    false
}

pub fn parse_objdump_insn(line: &str) -> Option<(&str, &str)> {
    let colon = line.find(':')?;
    let after_colon = &line[colon + 1..];
    let tab1 = after_colon.find('\t')?;
    let insn_part = after_colon[tab1 + 1..].trim();
    if insn_part.is_empty() {
        return None;
    }
    let mut rest = insn_part;
    loop {
        let mut parts = rest.splitn(2, |c: char| c.is_ascii_whitespace());
        let first = parts.next()?;
        let tail = parts.next().unwrap_or("").trim();
        if matches!(
            first,
            "lock"
                | "rep"
                | "repe"
                | "repz"
                | "repne"
                | "repnz"
                | "data16"
                | "addr32"
                | "rex64"
                | "rex.w"
                | "notrack"
                | "bnd"
                | "xacquire"
                | "xrelease"
                | "cs"
                | "ds"
                | "es"
                | "fs"
                | "gs"
                | "ss"
        ) && !tail.is_empty()
        {
            rest = tail;
            continue;
        }
        return Some((first, tail));
    }
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct EfiDisasmAudit {
    pub simd_hits: Vec<String>,
    pub banned_priv_hits: Vec<String>,
    pub priv_census: BTreeMap<String, usize>,
    pub kpti_vsize: Option<u32>,
    pub kpti_xrstor64_count: usize,
    pub kpti_xsave64_count: usize,
    pub text_xsetbv_count: usize,
}

pub fn audit_efi_disasm_str(
    disasm: &str,
    allow_max_ldmxcsr: usize,
    allow_kpti_xrstor: bool,
    kpti_vsize: Option<u32>,
) -> EfiDisasmAudit {
    const BANNED_PRIV: &[&str] = &[
        "syscall", "sysret", "sysretq", "swapgs", "popfq", "popf",
        "std", "stac", "sysenter", "sysexit", "sysexitq", "clts", "invd",
        "lmsw", "invpcid", "wrpkru", "rdpkru",
        "wrfsbase", "wrgsbase", "rdfsbase", "rdgsbase",
        "vmcall", "vmxon", "vmxoff", "vmlaunch", "vmresume", "vmread", "vmwrite",
        "vmptrld", "vmptrst", "vmclear", "vmfunc", "invept", "invvpid",
    ];
    const CENSUS_OPS: &[&str] = &[
        "cld", "clac", "verw", "wbinvd", "wrmsr", "rdmsr",
        "lgdt", "lidt", "ltr", "lldt", "iretq", "cli", "sti", "hlt",
    ];

    let mut simd_hits = Vec::new();
    let mut banned_priv_hits = Vec::new();
    let mut priv_census: BTreeMap<String, usize> = BTreeMap::new();
    let mut ldmxcsr_seen = 0usize;
    let mut kpti_xrstor_seen = 0usize;
    let mut kpti_xsave_seen = 0usize;
    let mut xsetbv_seen = 0usize;
    let mut current_section = String::new();

    for line in disasm.lines() {
        let trimmed = line.trim();
        if let Some(sec) = trimmed.strip_prefix("Disassembly of section ") {
            current_section = sec.trim_end_matches(':').to_string();
            continue;
        }
        let (mnem, ops) = match parse_objdump_insn(line) {
            Some(x) => x,
            None => continue,
        };
        let ml = mnem.to_ascii_lowercase();
        let ol = ops.to_ascii_lowercase();

        if has_simd_fp_register(line) || is_simd_fp_mnemonic(&ml) {
            let allowed_ldmxcsr = allow_max_ldmxcsr > 0
                && ldmxcsr_seen < allow_max_ldmxcsr
                && ml == "ldmxcsr"
                && !has_simd_fp_register(line);
            let allowed_kpti_xrstor = allow_kpti_xrstor
                && current_section == ".kpti"
                && kpti_xrstor_seen == 0
                && !has_simd_fp_register(line)
                && ml == "xrstor64";
            let allowed_kpti_xsave = allow_kpti_xrstor
                && current_section == ".kpti"
                && kpti_xsave_seen == 0
                && !has_simd_fp_register(line)
                && ml == "xsave64";
            let allowed_xsetbv = allow_kpti_xrstor
                && current_section == ".text"
                && xsetbv_seen == 0
                && !has_simd_fp_register(line)
                && ml == "xsetbv";
            if allowed_ldmxcsr {
                ldmxcsr_seen += 1;
            } else if allowed_kpti_xrstor {
                kpti_xrstor_seen += 1;
                *priv_census.entry(ml.clone()).or_insert(0) += 1;
            } else if allowed_kpti_xsave {
                kpti_xsave_seen += 1;
                *priv_census.entry(ml.clone()).or_insert(0) += 1;
            } else if allowed_xsetbv {
                xsetbv_seen += 1;
                *priv_census.entry(ml.clone()).or_insert(0) += 1;
            } else {
                simd_hits.push(format!("[{}] {}", current_section, trimmed));
            }
        }

        if BANNED_PRIV.contains(&ml.as_str())
            || (current_section == ".kpti" && matches!(ml.as_str(), "(bad)" | "<unknown>"))
        {
            banned_priv_hits.push(format!("[{}] {}", current_section, trimmed));
        } else if CENSUS_OPS.contains(&ml.as_str()) {
            *priv_census.entry(ml.clone()).or_insert(0) += 1;
        } else if ml == "mov"
            && (ol.contains("cr0") || ol.contains("cr2") || ol.contains("cr3") || ol.contains("cr4"))
        {
            *priv_census.entry("mov_cr".to_string()).or_insert(0) += 1;
        }
    }

    match kpti_vsize {
        Some(sz) if sz == 0 || sz > 4096 => {
            banned_priv_hits.push(format!(
                ".kpti section virtual size {sz}B outside (0, 4096]B (1-page KPTI trampoline ceiling)"
            ));
        }
        None if allow_kpti_xrstor => {
            banned_priv_hits.push("missing .kpti section when KPTI is required".to_string());
        }
        _ => {}
    }
    if allow_kpti_xrstor && kpti_xrstor_seen != 1 {
        banned_priv_hits.push(format!(
            "expected exactly 1 xrstor64 in .kpti, found {kpti_xrstor_seen}"
        ));
    }
    if allow_kpti_xrstor && xsetbv_seen != 1 {
        banned_priv_hits.push(format!(
            "expected exactly 1 xsetbv in .text, found {xsetbv_seen}"
        ));
    }

    EfiDisasmAudit {
        simd_hits,
        banned_priv_hits,
        priv_census,
        kpti_vsize,
        kpti_xrstor64_count: kpti_xrstor_seen,
        kpti_xsave64_count: kpti_xsave_seen,
        text_xsetbv_count: xsetbv_seen,
    }
}

pub fn audit_efi_disasm(
    lock: &ToolLock,
    efi_path: &Path,
    allow_max_ldmxcsr: usize,
    allow_kpti_xrstor: bool,
) -> Result<EfiDisasmAudit, String> {
    let kpti_vsize = read_pe_section_vsize(efi_path, ".kpti")?;
    let objdump = &lock.objdump_exe()?.path;
    let out = Command::new(objdump)
        .args(["-d", "--x86-asm-syntax=intel"])
        .arg(efi_path)
        .output()
        .map_err(|e| format!("failed to run llvm-objdump: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "llvm-objdump failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let disasm = String::from_utf8_lossy(&out.stdout);
    Ok(audit_efi_disasm_str(
        &disasm,
        allow_max_ldmxcsr,
        allow_kpti_xrstor,
        kpti_vsize,
    ))
}

// ===========================================================================
// Gate 6: PE32+ .pdata / .xdata UNWIND_CODE Stack-Frame Gate
// ===========================================================================

fn rd_u16(b: &[u8], off: usize) -> Result<u16, String> {
    let s = b.get(off..off + 2).ok_or_else(|| format!("PE EOF at {off}"))?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}

fn rd_u32(b: &[u8], off: usize) -> Result<u32, String> {
    let s = b.get(off..off + 4).ok_or_else(|| format!("PE EOF at {off}"))?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

struct PeSection {
    name: String,
    vrva: u32,
    vsize: u32,
    rptr: u32,
    rsize: u32,
    chars: u32,
}

fn parse_pe_sections(data: &[u8]) -> Result<(u32, u32, Vec<PeSection>), String> {
    let pe_off = rd_u32(data, 0x3C)? as usize;
    if data.get(pe_off..pe_off + 4) != Some(b"PE\0\0") {
        return Err("not a PE image".into());
    }
    let machine = rd_u16(data, pe_off + 4)?;
    if machine != 0x8664 {
        return Err(format!("unexpected PE machine 0x{machine:x}"));
    }
    let nsec = rd_u16(data, pe_off + 6)? as usize;
    let opt_size = rd_u16(data, pe_off + 20)? as usize;
    let opt_off = pe_off + 24;
    let magic = rd_u16(data, opt_off)?;
    if magic != 0x20B {
        return Err(format!("not PE32+ (magic=0x{magic:x})"));
    }
    let dd_off = opt_off + 112;
    let exc_rva = rd_u32(data, dd_off + 3 * 8)?;
    let exc_size = rd_u32(data, dd_off + 3 * 8 + 4)?;

    let sec_off = opt_off + opt_size;
    let mut secs = Vec::with_capacity(nsec);
    for i in 0..nsec {
        let s = sec_off + i * 40;
        let raw_name = data.get(s..s + 8).ok_or("truncated section header")?;
        let end = raw_name.iter().position(|&c| c == 0).unwrap_or(8);
        let name = String::from_utf8_lossy(&raw_name[..end]).into_owned();
        let vsize = rd_u32(data, s + 8)?;
        let vrva = rd_u32(data, s + 12)?;
        let rsize = rd_u32(data, s + 16)?;
        let rptr = rd_u32(data, s + 20)?;
        let chars = rd_u32(data, s + 36)?;
        secs.push(PeSection { name, vrva, vsize, rptr, rsize, chars });
    }
    Ok((exc_rva, exc_size, secs))
}

pub fn read_pe_section_vsize(efi_path: &Path, sec_name: &str) -> Result<Option<u32>, String> {
    let data = fs::read(efi_path)
        .map_err(|e| format!("failed to read {}: {e}", efi_path.display()))?;
    let (_, _, secs) = parse_pe_sections(&data)?;
    Ok(secs.into_iter().find(|s| s.name == sec_name).map(|s| s.vsize))
}

#[derive(Debug, Clone)]
pub struct StackGateReport {
    pub entry_count: usize,
    pub max_single_frame_bytes: u32,
    pub violations: Vec<String>,
    frames: Vec<(u32, u32)>, // (begin RVA, unwind bytes)
}

pub fn inspect_efi_stack(
    efi_path: &Path,
    max_single_frame_bytes: u32,
) -> Result<StackGateReport, String> {
    let data = fs::read(efi_path)
        .map_err(|e| format!("failed to read {}: {e}", efi_path.display()))?;
    let (exc_rva, exc_size, secs) = parse_pe_sections(&data)?;

    let rva_to_off = |rva: u32| -> Option<usize> {
        for s in &secs {
            let span = s.vsize.max(s.rsize);
            if rva >= s.vrva && rva < s.vrva.saturating_add(span) {
                return Some((s.rptr + (rva - s.vrva)) as usize);
            }
        }
        None
    };

    let mut entry_count = 0usize;
    let mut max_bytes = 0u32;
    let mut frames = Vec::new();
    let mut violations = Vec::new();

    if exc_rva != 0 && exc_size != 0 {
        let poff = rva_to_off(exc_rva)
            .ok_or_else(|| format!("exception directory RVA 0x{exc_rva:x} unmapped"))?;
        let count = (exc_size / 12) as usize;
        for i in 0..count {
            let beg = rd_u32(&data, poff + i * 12)?;
            let end = rd_u32(&data, poff + i * 12 + 4)?;
            let uw = rd_u32(&data, poff + i * 12 + 8)?;
            let uoff = match rva_to_off(uw) {
                Some(x) => x,
                None => {
                    violations.push(format!(
                        "fn[{i}] 0x{beg:x}..0x{end:x}: unwind RVA 0x{uw:x} unmapped"
                    ));
                    continue;
                }
            };
            let ver_flags = *data.get(uoff).ok_or("truncated UNWIND_INFO")?;
            let ncodes = *data.get(uoff + 2).ok_or("truncated UNWIND_INFO")? as usize;
            let flags = ver_flags >> 3;

            let mut codes = Vec::with_capacity(ncodes);
            for j in 0..ncodes {
                codes.push(rd_u16(&data, uoff + 4 + 2 * j)?);
            }
            let mut sb = 0u32;
            let mut j = 0usize;
            while j < ncodes {
                let c = codes[j];
                let op = (c >> 8) & 0xF;
                let info = ((c >> 12) & 0xF) as u32;
                match op {
                    0 => {
                        sb = sb.saturating_add(8);
                        j += 1;
                    }
                    1 => {
                        if info == 0 {
                            if j + 1 < ncodes {
                                sb = sb.saturating_add((codes[j + 1] as u32) * 8);
                            }
                            j += 2;
                        } else {
                            if j + 2 < ncodes {
                                let lo = codes[j + 1] as u32;
                                let hi = codes[j + 2] as u32;
                                sb = sb.saturating_add(lo | (hi << 16));
                            }
                            j += 3;
                        }
                    }
                    2 => {
                        sb = sb.saturating_add(info * 8 + 8);
                        j += 1;
                    }
                    4 | 8 => j += 2,
                    6 => j += 1,
                    5 | 7 | 9 => j += 3,
                    10 => {
                        sb = sb.saturating_add(if info == 1 { 48 } else { 40 });
                        j += 1;
                    }
                    _ => j += 1,
                }
            }

            if (flags & 4) != 0 {
                violations.push(format!(
                    "fn[{i}] 0x{beg:x}..0x{end:x}: chained UNWIND_INFO not supported (must audit)"
                ));
            }
            entry_count += 1;
            frames.push((beg, sb));
            if sb > max_bytes {
                max_bytes = sb;
            }
            if sb > max_single_frame_bytes {
                violations.push(format!(
                    "fn[{i}] 0x{beg:x}..0x{end:x}: frame {sb}B exceeds ceiling {max_single_frame_bytes}B"
                ));
            }
        }
    }

    if entry_count == 0 {
        violations.push("no .pdata unwind entries found (missing unwind table)".into());
    }

    Ok(StackGateReport {
        entry_count,
        max_single_frame_bytes: max_bytes,
        violations,
        frames,
    })
}

/// The MSVC map's third field is Rva+Base. Match function starts exactly:
/// a nearest preceding symbol might belong to a different function entirely.
fn map_functions(map: &str) -> Result<BTreeMap<u32, &str>, String> {
    let base = map.lines()
        .find_map(|l| l.trim().strip_prefix("Preferred load address is "))
        .and_then(|s| u64::from_str_radix(s.trim(), 16).ok())
        .ok_or("missing preferred load address in link map")?;
    let mut names = BTreeMap::new();
    for line in map.lines() {
        let mut fields = line.split_whitespace();
        let (Some(addr), Some(symbol), Some(va)) = (fields.next(), fields.next(), fields.next()) else {
            continue;
        };
        if !addr.contains(':') { continue; }
        if let Some(rva) = u64::from_str_radix(va, 16).ok()
            .and_then(|v| v.checked_sub(base)).and_then(|v| u32::try_from(v).ok())
        {
            names.entry(rva).or_insert(symbol);
        }
    }
    Ok(names)
}

// Read simple Rust v0 paths and inherent methods. Preserve the original
// linker name for generics and other encodings we do not recognize.
fn rust_frame_name(symbol: &str) -> Option<String> {
    let (prefix, path) = symbol.strip_prefix("_RNv")?.split_once("Cs")?;
    if !(prefix.is_empty() || prefix == "Nt" || prefix.starts_with('M')) {
        return None;
    }
    let (_, mut rest) = path.split_once('_')?;
    let mut parts = Vec::new();
    while !rest.is_empty() {
        if let Some(backref) = rest.strip_prefix("NtB") {
            rest = backref.split_once('_')?.1;
        }
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        let len = rest[..digits].parse::<usize>().ok()?;
        let body = &rest[digits..];
        let body = body.strip_prefix('_').unwrap_or(body);
        let name = body.get(..len)?;
        if name.is_empty() || !name.is_ascii() { return None; }
        parts.push(name);
        rest = &body[len..];
    }
    (parts.len() >= 2).then(|| parts.join("::"))
}

pub fn largest_frames(report: &StackGateReport, map: &str) -> Result<Vec<(u32, u32, String)>, String> {
    let names = map_functions(map)?;
    let mut frames = report.frames.clone();
    frames.sort_unstable_by_key(|&(rva, size)| (std::cmp::Reverse(size), rva));
    frames.into_iter().take(10).map(|(rva, size)| {
        let name = names.get(&rva).ok_or_else(|| format!("Gate 6a: no map symbol at RVA 0x{rva:x}"))?;
        Ok((rva, size, rust_frame_name(name).unwrap_or_else(|| name.to_string())))
    }).collect()
}

pub fn print_largest_frames(report: &StackGateReport, map_path: &Path) -> Result<(), String> {
    let map = fs::read_to_string(map_path).map_err(|e| format!("reading {}: {e}", map_path.display()))?;
    println!("  [Gate 6a] Top 10 .pdata single stack frames");
    for (rva, size, name) in largest_frames(report, &map)? {
        println!("    {size:4} B  RVA 0x{rva:08x}  {name}");
    }
    Ok(())
}

pub fn check_map_no_cxx_frame_handler(map_path: &Path) -> Result<(), String> {
    if !map_path.exists() {
        return Err(format!("missing link map {}", map_path.display()));
    }
    let text = fs::read_to_string(map_path)
        .map_err(|e| format!("failed to read {}: {e}", map_path.display()))?;
    if text.contains("__CxxFrameHandler3") {
        return Err(format!(
            "__CxxFrameHandler3 survived in {} (dead panic stub was NOT stripped!)",
            map_path.display()
        ));
    }
    Ok(())
}

// ===========================================================================
// Gate 5c (Step 18): Post-Link Secret-Hygiene, Constant-Time Disasm,
//                    Stack-Scrub Floor & PE32+ W^X Binary Gate
// ===========================================================================

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct SecretHygieneReport {
    pub wx_sections: Vec<String>,
    pub explicit_zero_calls: usize,
    pub scrub_stack_frame_bytes: u32,
    pub scrub_stack_calls_zero: bool,
    pub ct_eq_insns: usize,
    pub ct_eq_16_insns: usize,
    pub violations: Vec<String>,
}

fn parse_map_symbols_with_base(map: &str) -> Result<(u64, BTreeMap<u32, String>), String> {
    let base = map
        .lines()
        .find_map(|l| l.trim().strip_prefix("Preferred load address is "))
        .and_then(|s| u64::from_str_radix(s.trim(), 16).ok())
        .ok_or("Gate 5c: missing preferred load address in link map")?;
    let mut names = BTreeMap::new();
    for line in map.lines() {
        let mut fields = line.split_whitespace();
        let (Some(addr), Some(symbol), Some(va)) = (fields.next(), fields.next(), fields.next()) else {
            continue;
        };
        if !addr.contains(':') {
            continue;
        }
        if let Some(rva) = u64::from_str_radix(va, 16)
            .ok()
            .and_then(|v| v.checked_sub(base))
            .and_then(|v| u32::try_from(v).ok())
        {
            names.entry(rva).or_insert_with(|| symbol.to_string());
        }
    }
    Ok((base, names))
}

fn parse_objdump_addr(line: &str) -> Option<u64> {
    let colon = line.find(':')?;
    let hex = line[..colon].trim();
    if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u64::from_str_radix(hex, 16).ok()
}

fn parse_call_target_va(ops: &str) -> Option<u64> {
    // Handles `call 0x140001234 <sym>` or `call 140001234` from llvm-objdump Intel syntax.
    let tok = ops.split_whitespace().next()?;
    let hex = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")).unwrap_or(tok);
    if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u64::from_str_radix(hex, 16).ok()
}

/// Pure-string Gate 5c verifier (directly unit-testable with negative controls in `selftest.rs`).
pub fn audit_efi_secret_hygiene_str(
    disasm: &str,
    map_text: &str,
    pdata_frames: &[(u32, u32)],
    wx_sections: Vec<String>,
) -> Result<SecretHygieneReport, String> {
    const CT_BANNED_OPS: &[&str] = &[
        "div", "idiv", "bsf", "bsr", "tzcnt", "lzcnt",
        "call", "callq", "jmp", "jmpq",
        "je", "jne", "jz", "jnz", "jl", "jle", "jg", "jge",
        "ja", "jae", "jb", "jbe", "jc", "jnc", "js", "jns", "jo", "jno",
        "jp", "jpe", "jnp", "jpo", "jcxz", "jecxz", "jrcxz",
        "loop", "loope", "loopne", "loopz", "loopnz",
    ];

    let (base, syms) = parse_map_symbols_with_base(map_text)?;
    let mut violations = Vec::new();

    for sec in &wx_sections {
        violations.push(format!("Gate 5c PE32+ W^X violation: writable+executable section `{sec}`"));
    }

    // Immune to identical-RVA map aliases: end_rva is ALWAYS the next strictly greater RVA!
    let find_sym = |exact: &str| -> Option<(u32, u32)> {
        for (&rva, name) in &syms {
            if name == exact {
                let end_rva = syms
                    .iter()
                    .find(|(&nrva, _)| nrva > rva)
                    .map(|(&nrva, _)| nrva)
                    .unwrap_or(rva.saturating_add(0x4000));
                return Some((rva, end_rva));
            }
        }
        None
    };

    let zero_sym = find_sym("hal_explicit_zero");
    let scrub_sym = find_sym("hal_scrub_stack_below");
    let ct_sym = find_sym("ct_eq_32");
    let ct16_sym = find_sym("ct_eq_16");
    let all_scrub_sym = find_sym("hal_scrub_all_secret_cells");
    let verify_sym = find_sym("hal_verify_passphrase_ct");
    let lease_scrub_sym = find_sym("scrub_now");

    if zero_sym.is_none() {
        violations.push("Gate 5c: missing `hal_explicit_zero` symbol in link map".into());
    }
    if scrub_sym.is_none() {
        violations.push("Gate 5c: missing `hal_scrub_stack_below` symbol in link map".into());
    }
    if ct_sym.is_none() {
        violations.push("Gate 5c: missing `ct_eq_32` symbol in link map".into());
    }
    if all_scrub_sym.is_none() {
        violations.push("Gate 5c: missing `hal_scrub_all_secret_cells` symbol in link map".into());
    }
    if verify_sym.is_none() {
        violations.push("Gate 5c: missing `hal_verify_passphrase_ct` symbol in link map".into());
    }
    if lease_scrub_sym.is_none() {
        violations.push("Gate 5c: missing `scrub_now` symbol in link map".into());
    }

    // Check `.pdata` stack frame floor for `hal_scrub_stack_below` (must be in [3072, 4096] B).
    let mut scrub_frame_bytes = 0u32;
    if let Some((srva, _)) = scrub_sym {
        if let Some(&(_, sz)) = pdata_frames.iter().find(|&&(r, _)| r == srva) {
            scrub_frame_bytes = sz;
            if sz < 3072 || sz > 4096 {
                violations.push(format!(
                    "Gate 5c: `hal_scrub_stack_below` .pdata frame {sz}B outside [3072, 4096]B"
                ));
            }
        } else {
            violations.push(format!(
                "Gate 5c: `hal_scrub_stack_below` (RVA 0x{srva:x}) missing from .pdata unwind table"
            ));
        }
    }

    let zero_va = zero_sym.map(|(r, _)| base.wrapping_add(r as u64));
    let scrub_va = scrub_sym.map(|(r, _)| base.wrapping_add(r as u64));
    let ct_va = ct_sym.map(|(r, _)| base.wrapping_add(r as u64));
    let to_range = |s: Option<(u32, u32)>| s.map(|(a, b)| (base.wrapping_add(a as u64), base.wrapping_add(b as u64)));
    let zero_range = to_range(zero_sym);
    let scrub_range = to_range(scrub_sym);
    let ct_range = to_range(ct_sym);
    let ct16_range = to_range(ct16_sym);
    let all_scrub_range = to_range(all_scrub_sym);
    let verify_range = to_range(verify_sym);
    let lease_scrub_range = to_range(lease_scrub_sym);

    let in_range = |addr: u64, r: Option<(u64, u64)>| r.is_some_and(|(a, b)| addr >= a && addr < b);

    let mut explicit_zero_calls = 0usize;
    let mut scrub_stack_calls_zero = false;
    let mut all_scrub_calls_zero = false;
    let mut lease_scrub_calls_zero = false;
    let mut verify_zero_calls = 0usize;
    let mut verify_calls_ct = false;
    let mut verify_calls_scrub_stack = false;
    let mut ct_eq_insns = 0usize;
    let mut ct_saw_ret = false;
    let mut ct_eq_16_insns = 0usize;
    let mut ct16_saw_ret = false;
    let mut zero_insns = 0usize;

    for line in disasm.lines() {
        let Some(addr) = parse_objdump_addr(line) else {
            continue;
        };
        let Some((mnem, ops)) = parse_objdump_insn(line) else {
            continue;
        };
        let ml = mnem.to_ascii_lowercase();

        if in_range(addr, zero_range) && ml != "int3" && ml != "nop" {
            zero_insns += 1;
        }

        // Count per-function `call` / `jmp` (tail-call) sites targeting `hal_explicit_zero`,
        // `ct_eq_32`, and `hal_scrub_stack_below`!
        if matches!(ml.as_str(), "call" | "callq" | "jmp" | "jmpq") {
            let target = parse_call_target_va(ops);
            if zero_va.is_some() && target == zero_va {
                explicit_zero_calls += 1;
                if in_range(addr, scrub_range) {
                    scrub_stack_calls_zero = true;
                }
                if in_range(addr, all_scrub_range) {
                    all_scrub_calls_zero = true;
                }
                if in_range(addr, lease_scrub_range) {
                    lease_scrub_calls_zero = true;
                }
                if in_range(addr, verify_range) {
                    verify_zero_calls += 1;
                }
            }
            if ct_va.is_some() && target == ct_va && in_range(addr, verify_range) {
                verify_calls_ct = true;
            }
            if scrub_va.is_some() && target == scrub_va && in_range(addr, verify_range) {
                verify_calls_scrub_stack = true;
            }
        }

        // Audit EVERY non-padding instruction across the ENTIRE `ct_eq_32` symbol range!
        if in_range(addr, ct_range) {
            if ml == "int3" || ml == "nop" {
                continue;
            }
            if ct_saw_ret {
                violations.push(format!(
                    "Gate 5c: unexpected executable instruction after `ret` in `ct_eq_32`: {}",
                    line.trim()
                ));
            }
            ct_eq_insns += 1;
            if has_simd_fp_register(line) || is_simd_fp_mnemonic(&ml) {
                violations.push(format!(
                    "Gate 5c: disallowed SIMD/FP op in `ct_eq_32`: {}",
                    line.trim()
                ));
            }
            if CT_BANNED_OPS.contains(&ml.as_str()) {
                violations.push(format!(
                    "Gate 5c: disallowed variable-time/branch/call/jmp op `{ml}` in `ct_eq_32`: {}",
                    line.trim()
                ));
            }
            if ml == "ret" || ml == "retq" {
                ct_saw_ret = true;
            }
        }

        // Gate 5c v2: Audit EVERY non-padding instruction across `ct_eq_16` when present!
        if in_range(addr, ct16_range) {
            if ml == "int3" || ml == "nop" {
                continue;
            }
            if ct16_saw_ret {
                violations.push(format!(
                    "Gate 5c v2: unexpected executable instruction after `ret` in `ct_eq_16`: {}",
                    line.trim()
                ));
            }
            ct_eq_16_insns += 1;
            if has_simd_fp_register(line) || is_simd_fp_mnemonic(&ml) {
                violations.push(format!(
                    "Gate 5c v2: disallowed SIMD/FP op in `ct_eq_16`: {}",
                    line.trim()
                ));
            }
            if CT_BANNED_OPS.contains(&ml.as_str()) {
                violations.push(format!(
                    "Gate 5c v2: disallowed variable-time/branch/call/jmp op `{ml}` in `ct_eq_16`: {}",
                    line.trim()
                ));
            }
            if ml == "ret" || ml == "retq" {
                ct16_saw_ret = true;
            }
        }
    }

    if zero_sym.is_some() && zero_insns == 0 {
        violations.push("Gate 5c: `hal_explicit_zero` body is empty in disassembly".into());
    }
    if zero_sym.is_some() && explicit_zero_calls < 6 {
        violations.push(format!(
            "Gate 5c: expected >=6 retained calls to `hal_explicit_zero` (anti-DSE), found {explicit_zero_calls}"
        ));
    }
    if scrub_sym.is_some() && !scrub_stack_calls_zero {
        violations.push("Gate 5c: `hal_scrub_stack_below` does not call `hal_explicit_zero`".into());
    }
    if all_scrub_sym.is_some() && !all_scrub_calls_zero {
        violations.push("Gate 5c: `hal_scrub_all_secret_cells` does not call `hal_explicit_zero`".into());
    }
    if lease_scrub_sym.is_some() && !lease_scrub_calls_zero {
        violations.push("Gate 5c: `SecretLease::scrub_now` does not call `hal_explicit_zero`".into());
    }
    if verify_sym.is_some() && verify_zero_calls < 4 {
        violations.push(format!(
            "Gate 5c: `hal_verify_passphrase_ct` must zero all 4 secret buffers (`padded`, `iter_buf`, `digest`, `got`), found {verify_zero_calls} calls"
        ));
    }
    if verify_sym.is_some() && !verify_calls_ct {
        violations.push("Gate 5c: `hal_verify_passphrase_ct` does not call `ct_eq_32`".into());
    }
    if verify_sym.is_some() && !verify_calls_scrub_stack {
        violations.push("Gate 5c: `hal_verify_passphrase_ct` does not call `hal_scrub_stack_below`".into());
    }
    if ct_sym.is_some() && (ct_eq_insns == 0 || !ct_saw_ret) {
        violations.push("Gate 5c: `ct_eq_32` missing instructions or `ret` in disassembly".into());
    }
    if ct16_sym.is_some() && (ct_eq_16_insns == 0 || !ct16_saw_ret) {
        violations.push("Gate 5c v2: `ct_eq_16` missing instructions or `ret` in disassembly".into());
    }

    Ok(SecretHygieneReport {
        wx_sections,
        explicit_zero_calls,
        scrub_stack_frame_bytes: scrub_frame_bytes,
        scrub_stack_calls_zero,
        ct_eq_insns,
        ct_eq_16_insns,
        violations,
    })
}

/// Run Gate 5c directly on a linked `BOOTX64.EFI` + its MSVC `.map` and Gate 6 `StackGateReport`.
pub fn audit_efi_secret_hygiene(
    lock: &ToolLock,
    efi_path: &Path,
    map_path: &Path,
    stack_rep: &StackGateReport,
) -> Result<SecretHygieneReport, String> {
    let pe_bytes = fs::read(efi_path)
        .map_err(|e| format!("Gate 5c: failed to read {}: {e}", efi_path.display()))?;
    let (_, _, secs) = parse_pe_sections(&pe_bytes)?;
    let wx_sections: Vec<String> = secs
        .into_iter()
        .filter(|s| (s.chars & 0xA000_0000) == 0xA000_0000)
        .map(|s| s.name)
        .collect();

    let map_text = fs::read_to_string(map_path)
        .map_err(|e| format!("Gate 5c: failed to read {}: {e}", map_path.display()))?;

    let objdump = &lock.objdump_exe()?.path;
    let out = Command::new(objdump)
        .args(["-d", "--x86-asm-syntax=intel"])
        .arg(efi_path)
        .output()
        .map_err(|e| format!("Gate 5c: failed to run llvm-objdump: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "Gate 5c: llvm-objdump failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let disasm = String::from_utf8_lossy(&out.stdout);
    audit_efi_secret_hygiene_str(&disasm, &map_text, &stack_rep.frames, wx_sections)
}

/// Phase 0 Production Binary Zero-Bloat & Section Coverage Report (`createos-prod.efi`).
#[derive(Debug, Clone)]
pub struct ProdBloatReport {
    pub text_vsize: u32,
    pub rdata_vsize: u32,
    pub data_vsize: u32,
    pub kpti_vsize: u32,
    pub file_bytes: u64,
    pub symbol_count: usize,
}

/// Enforces `createos-prod.efi` zero-bloat separation:
///   1. `.text` virtual size `<= max_text_bytes` (`256,000` B = `250 KiB`).
///   2. `.kpti` present and `<= 4,096` B; `0` W+X sections.
///   3. Link map contains required prod symbols (`efi_main`, `run_prod_kernel`, `enter_prod_nucleus`)
///      and ZERO monolith/UI/font/parser/verify/legacy-domain symbols.
pub fn check_prod_map_zero_bloat(
    efi_path: &Path,
    map_path: &Path,
    max_text_bytes: u32,
) -> Result<ProdBloatReport, String> {
    let pe_bytes = fs::read(efi_path)
        .map_err(|e| format!("ProdBloat: failed reading {}: {e}", efi_path.display()))?;
    let file_bytes = pe_bytes.len() as u64;
    let (_, _, secs) = parse_pe_sections(&pe_bytes)?;

    let mut text_vsize = 0u32;
    let mut rdata_vsize = 0u32;
    let mut data_vsize = 0u32;
    let mut kpti_vsize = 0u32;
    for s in &secs {
        if (s.chars & 0xA000_0000) == 0xA000_0000 {
            return Err(format!("ProdBloat: W+X section `{}` in {}", s.name, efi_path.display()));
        }
        match s.name.as_str() {
            ".text" => text_vsize = s.vsize,
            ".rdata" => rdata_vsize = s.vsize,
            ".data" => data_vsize = s.vsize,
            ".kpti" => kpti_vsize = s.vsize,
            _ => {}
        }
    }
    if text_vsize == 0 || text_vsize > max_text_bytes {
        return Err(format!(
            "ProdBloat: {} .text virtual size {}B exceeds ceiling {}B",
            efi_path.display(),
            text_vsize,
            max_text_bytes
        ));
    }
    if kpti_vsize == 0 || kpti_vsize > 4096 {
        return Err(format!(
            "ProdBloat: {} .kpti virtual size {}B outside 1..=4096B",
            efi_path.display(),
            kpti_vsize
        ));
    }

    let map = fs::read_to_string(map_path)
        .map_err(|e| format!("ProdBloat: failed reading {}: {e}", map_path.display()))?;
    if !["Preferred load address", "efi_main", ".text"]
        .iter()
        .all(|s| map.contains(s))
    {
        return Err(format!("ProdBloat: malformed link map {}", map_path.display()));
    }

    let forbidden = [
        "studio",
        "studio_fonts",
        "console",
        "console_font",
        "blang_v3_front",
        "beat_v1",
        "beat_v1l",
        "selftest",
        "DOM1_PT",
        "DOM2_PT",
        "V1_PT",
        "V1L_PT",
        "V1L_PAGES",
        "V1L_PARITY",
        "block_ir",
        "block_emit",
        "system_isolation_v1",
        "system_isolation_v2",
        "kernel_core",
    ];
    let mut symbol_count = 0usize;
    for line in map.lines() {
        let Some((section, offset)) = line
            .split_whitespace()
            .next()
            .and_then(|s| s.split_once(':'))
        else {
            continue;
        };
        if section.is_empty()
            || offset.is_empty()
            || !section
                .bytes()
                .chain(offset.bytes())
                .all(|b| b.is_ascii_hexdigit())
        {
            continue;
        }
        symbol_count += 1;
        let has = |s: &str| {
            line.match_indices(s).any(|(i, _)| {
                let prefix = &line[..i];
                let digits = prefix.trim_end_matches(|c: char| c.is_ascii_digit());
                let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
                prefix[digits.len()..].parse::<usize>() == Ok(s.len())
                    || (!prefix.ends_with(ident) && !line[i + s.len()..].starts_with(ident))
                    || (prefix.ends_with("lib") && line[i + s.len()..].starts_with([':', '.']))
            })
        };
        if line.contains("__divti3")
            || line.contains("__chkstk")
            || line.contains("ntdll")
            || forbidden.iter().any(|n| has(n))
        {
            return Err(format!(
                "ProdBloat: forbidden monolith/verify symbol in {}: {}",
                map_path.display(),
                line.trim()
            ));
        }
    }
    for required in ["efi_main", "run_prod_kernel", "enter_prod_nucleus"] {
        if !map.contains(required) {
            return Err(format!(
                "ProdBloat: missing required production symbol `{required}` in {}",
                map_path.display()
            ));
        }
    }
    Ok(ProdBloatReport {
        text_vsize,
        rdata_vsize,
        data_vsize,
        kpti_vsize,
        file_bytes,
        symbol_count,
    })
}

/// Gate 2 zero-drift rule: bans `#[cfg(feature = "verify")]` / `cfg(verify)` inside shared
/// `kernel/hal` and `kernel/prod_core` so verify and prod binaries never diverge on silicon walls.
pub fn check_no_verify_cfg_drift(files: &[std::path::PathBuf]) -> Result<(), String> {
    for f in files {
        let raw = fs::read_to_string(f)
            .map_err(|e| format!("ZeroDrift: failed reading {}: {e}", f.display()))?;
        let cleaned = strip_rust_comments_and_strings(&raw);
        let compact: String = cleaned.chars().filter(|c| !c.is_whitespace()).collect();
        if compact.contains("cfg(verify)") || compact.contains("feature=\"verify\"") || raw.contains("feature = \"verify\"") || raw.contains("feature=\"verify\"") {
            return Err(format!(
                "ZeroDrift: forbidden verify feature cfg detected in {}",
                f.display()
            ));
        }
    }
    Ok(())
}

// ===========================================================================
// Phase 3: Post-Link Z3 `QF_BV` Binary Equivalence (`Micro-asmrefine`)
//
// Modeled directly on seL4 `SEL4GraphRefine.thy`: decodes actual linked x86-64
// machine instructions from `llvm-objdump -d --x86-asm-syntax=intel` under a
// strict closed-world decoder (any unrecognized instruction/operand fails
// closed!) and proves via pinned `z3.exe` (`QF_BV`, `unsat`):
//   1. `ct_eq_32`: address-independent straight-line execution, `rsp_exit == rsp_0`,
//      and `al_exit == 1 <==> forall i in 0..32. A[i] == B[i]`.
//   2. `ct_eq_16`: address-independent straight-line execution, `rsp_exit == rsp_0`,
//      and `al_exit == 1 <==> forall i in 0..16. A[i] == B[i]`.
//   3. `hal_scrub_stack_below`: `rsp_exit == rsp_0`, stack alloc `>= 0xC30`,
//      and live `call hal_explicit_zero` passes `rcx <= rsp_0 - 8`, `rdx >= 0xC00`,
//      and `rcx + rdx <= rsp_0` (defeats fake `.pdata` / truncated scrub!).
// ===========================================================================

#[derive(Debug, Clone)]
pub struct MicroAsmRefineReport {
    pub ct_eq_32_proved: bool,
    pub ct_eq_32_insns: usize,
    pub ct_eq_16_proved: bool,
    pub ct_eq_16_insns: usize,
    pub scrub_stack_proved: bool,
    pub scrub_stack_insns: usize,
    pub scrub_stack_bytes: u64,
    pub elapsed_ms: u128,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SymBase {
    Stack,
    InputA,
    InputB,
}

#[derive(Debug, Clone)]
enum SymVal {
    Addr(SymBase, i64),
    Bv(String),
}

impl SymVal {
    fn as_bv(&self) -> Result<String, String> {
        match self {
            SymVal::Bv(s) => Ok(s.clone()),
            SymVal::Addr(b, off) => Err(format!(
                "Micro-asmrefine: unexpected pointer arithmetic on {:?}({off}) as data BV",
                b
            )),
        }
    }
}

fn canonical_reg64(tok: &str) -> Option<(&'static str, u8)> {
    match tok.trim().to_ascii_lowercase().as_str() {
        "rax" => Some(("rax", 64)),
        "eax" => Some(("rax", 32)),
        "al" => Some(("rax", 8)),
        "rcx" => Some(("rcx", 64)),
        "ecx" => Some(("rcx", 32)),
        "cl" => Some(("rcx", 8)),
        "rdx" => Some(("rdx", 64)),
        "edx" => Some(("rdx", 32)),
        "dl" => Some(("rdx", 8)),
        "rbx" => Some(("rbx", 64)),
        "ebx" => Some(("rbx", 32)),
        "rsp" => Some(("rsp", 64)),
        "rbp" => Some(("rbp", 64)),
        "rsi" => Some(("rsi", 64)),
        "esi" => Some(("rsi", 32)),
        "rdi" => Some(("rdi", 64)),
        "edi" => Some(("rdi", 32)),
        "r8" => Some(("r8", 64)),
        "r8d" => Some(("r8", 32)),
        "r9" => Some(("r9", 64)),
        "r9d" => Some(("r9", 32)),
        "r10" => Some(("r10", 64)),
        "r10d" => Some(("r10", 32)),
        "r11" => Some(("r11", 64)),
        "r11d" => Some(("r11", 32)),
        "r12" => Some(("r12", 64)),
        "r13" => Some(("r13", 64)),
        "r14" => Some(("r14", 64)),
        "r15" => Some(("r15", 64)),
        _ => None,
    }
}

fn parse_intel_imm(s: &str) -> Option<i64> {
    let t = s.trim();
    if let Some(neg) = t.strip_prefix('-') {
        let v = parse_intel_imm(neg)?;
        return v.checked_neg();
    }
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok().map(|v| v as i64)
    } else {
        t.parse::<i64>().ok()
    }
}

fn bv64_lit(v: u64) -> String {
    format!("#x{:016x}", v)
}

fn parse_mem_expr(op: &str) -> Option<(&'static str, i64)> {
    let s = op.trim();
    let lb = s.find('[')?;
    let rb = s.rfind(']')?;
    let inner = s[lb + 1..rb].trim();
    if let Some(plus) = inner.find('+') {
        let (reg_s, disp_s) = (&inner[..plus], &inner[plus + 1..]);
        let (r, w) = canonical_reg64(reg_s)?;
        if w != 64 {
            return None;
        }
        let disp = parse_intel_imm(disp_s)?;
        Some((r, disp))
    } else if let Some(minus) = inner.find('-') {
        let (reg_s, disp_s) = (&inner[..minus], &inner[minus + 1..]);
        let (r, w) = canonical_reg64(reg_s)?;
        if w != 64 {
            return None;
        }
        let disp = parse_intel_imm(disp_s)?;
        Some((r, -disp))
    } else {
        let (r, w) = canonical_reg64(inner)?;
        if w != 64 {
            return None;
        }
        Some((r, 0))
    }
}

fn split_two_ops(ops: &str) -> Result<(&str, &str), String> {
    let comma = ops
        .find(',')
        .ok_or_else(|| format!("Micro-asmrefine: expected 2 operands in `{ops}`"))?;
    Ok((ops[..comma].trim(), ops[comma + 1..].trim()))
}

fn load_input_qword(prefix: &str, off: i64, limit: usize) -> Result<String, String> {
    if off < 0 || (off as usize) + 8 > limit {
        return Err(format!(
            "Micro-asmrefine: out-of-bounds read {prefix}[{off}..{}] (limit {limit})",
            off + 8
        ));
    }
    let o = off as usize;
    Ok(format!(
        "(concat {p}{b7} {p}{b6} {p}{b5} {p}{b4} {p}{b3} {p}{b2} {p}{b1} {p}{b0})",
        p = prefix,
        b7 = o + 7,
        b6 = o + 6,
        b5 = o + 5,
        b4 = o + 4,
        b3 = o + 3,
        b2 = o + 2,
        b1 = o + 1,
        b0 = o,
    ))
}

fn run_z3_unsat(z3_exe: &Path, smt: &str, label: &str) -> Result<(), String> {
    let mut child = Command::new(z3_exe)
        .args(["-smt2", "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("Micro-asmrefine ({label}): failed spawning z3: {e}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(smt.as_bytes())
            .map_err(|e| format!("Micro-asmrefine ({label}): failed writing SMT to z3: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("Micro-asmrefine ({label}): z3 wait failed: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let first = stdout.lines().next().unwrap_or("").trim();
    if first != "unsat" {
        return Err(format!(
            "Micro-asmrefine ({label}) FAILED: expected `unsat`, got `{first}` (stdout=`{}`, stderr=`{}`)",
            stdout.trim(),
            stderr.trim()
        ));
    }
    Ok(())
}

fn collect_fn_insns(disasm: &str, start_va: u64, end_va: u64) -> Vec<(u64, String, String)> {
    let mut out = Vec::new();
    for line in disasm.lines() {
        let Some(addr) = parse_objdump_addr(line) else {
            continue;
        };
        if addr < start_va || addr >= end_va {
            continue;
        }
        if let Some((mnem, ops)) = parse_objdump_insn(line) {
            out.push((addr, mnem.to_ascii_lowercase(), ops.to_string()));
        }
    }
    out
}

fn verify_ct_eq_n_z3(
    z3_exe: &Path,
    label: &str,
    insns: &[(u64, String, String)],
    n_bytes: usize,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err(format!("Micro-asmrefine ({label}): empty disassembly range"));
    }
    let mut regs: BTreeMap<&'static str, SymVal> = BTreeMap::new();
    regs.insert("rsp", SymVal::Addr(SymBase::Stack, 0));
    regs.insert("rcx", SymVal::Addr(SymBase::InputA, 0));
    regs.insert("rdx", SymVal::Addr(SymBase::InputB, 0));
    for r in ["rax", "rbx", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"] {
        regs.insert(r, SymVal::Bv(format!("init_{r}")));
    }
    let mut stack: BTreeMap<i64, SymVal> = BTreeMap::new();
    let mut zf_expr: Option<String> = None;
    let mut defs: Vec<String> = Vec::new();
    let mut temp_id = 0usize;
    let mut saw_ret = false;
    let mut exec_count = 0usize;

    let mut fresh_bv = |expr: String| -> SymVal {
        let name = format!("t_{temp_id}");
        temp_id += 1;
        defs.push(format!("(define-fun {name} () (_ BitVec 64) {expr})"));
        SymVal::Bv(name)
    };

    let resolve_addr = |regs: &BTreeMap<&'static str, SymVal>, base_r: &str, disp: i64| -> Result<(SymBase, i64), String> {
        match regs.get(base_r) {
            Some(SymVal::Addr(b, off)) => Ok((*b, off + disp)),
            _ => Err(format!(
                "Micro-asmrefine ({label}): address-independence violation — memory base `{base_r}` is secret/non-pointer"
            )),
        }
    };

    let read_op = |op: &str,
                   regs: &BTreeMap<&'static str, SymVal>,
                   stack: &BTreeMap<i64, SymVal>|
     -> Result<SymVal, String> {
        let t = op.trim();
        if t.contains('[') {
            let (base_r, disp) = parse_mem_expr(t)
                .ok_or_else(|| format!("Micro-asmrefine ({label}): unsupported mem operand `{t}`"))?;
            let (base, off) = resolve_addr(regs, base_r, disp)?;
            match base {
                SymBase::InputA => Ok(SymVal::Bv(load_input_qword("a", off, n_bytes)?)),
                SymBase::InputB => Ok(SymVal::Bv(load_input_qword("b", off, n_bytes)?)),
                SymBase::Stack => stack
                    .get(&off)
                    .cloned()
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): read of uninitialized stack slot {off}")),
            }
        } else if let Some((r, w)) = canonical_reg64(t) {
            let v = regs
                .get(r)
                .cloned()
                .ok_or_else(|| format!("Micro-asmrefine ({label}): unknown reg `{r}`"))?;
            if w == 64 {
                Ok(v)
            } else if w == 32 {
                let bv = v.as_bv()?;
                Ok(SymVal::Bv(format!("((_ zero_extend 32) ((_ extract 31 0) {bv}))")))
            } else {
                let bv = v.as_bv()?;
                Ok(SymVal::Bv(format!("((_ zero_extend 56) ((_ extract 7 0) {bv}))")))
            }
        } else if let Some(imm) = parse_intel_imm(t) {
            Ok(SymVal::Bv(bv64_lit(imm as u64)))
        } else {
            Err(format!("Micro-asmrefine ({label}): unsupported operand `{t}`"))
        }
    };

    for &(addr, ref mnem, ref ops) in insns {
        if saw_ret {
            if mnem == "int3" || mnem == "nop" {
                continue;
            }
            return Err(format!(
                "Micro-asmrefine ({label}): executable instruction `{mnem} {ops}` after `ret` at 0x{addr:x}"
            ));
        }
        exec_count += 1;
        match mnem.as_str() {
            "nop" => {}
            "ret" | "retq" => {
                saw_ret = true;
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad sub dst `{dst}`"))?;
                let imm = parse_intel_imm(src)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad sub imm `{src}`"))?;
                if w == 64 && matches!(regs.get(r), Some(SymVal::Addr(_, _))) {
                    if let Some(SymVal::Addr(b, off)) = regs.get(r).cloned() {
                        regs.insert(r, SymVal::Addr(b, off - imm));
                    }
                } else {
                    let lv = regs.get(r).unwrap().as_bv()?;
                    let nv = fresh_bv(format!("(bvsub {lv} {})", bv64_lit(imm as u64)));
                    regs.insert(r, nv);
                }
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad add dst `{dst}`"))?;
                let imm = parse_intel_imm(src)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad add imm `{src}`"))?;
                if w == 64 && matches!(regs.get(r), Some(SymVal::Addr(_, _))) {
                    if let Some(SymVal::Addr(b, off)) = regs.get(r).cloned() {
                        regs.insert(r, SymVal::Addr(b, off + imm));
                    }
                } else {
                    let lv = regs.get(r).unwrap().as_bv()?;
                    let nv = fresh_bv(format!("(bvadd {lv} {})", bv64_lit(imm as u64)));
                    regs.insert(r, nv);
                }
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad lea dst `{dst}`"))?;
                if w != 64 {
                    return Err(format!("Micro-asmrefine ({label}): non-64 lea dst `{dst}`"));
                }
                let (base_r, disp) = parse_mem_expr(src)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad lea src `{src}`"))?;
                let (b, off) = resolve_addr(&regs, base_r, disp)?;
                regs.insert(r, SymVal::Addr(b, off));
            }
            "mov" | "movzx" => {
                let (dst, src) = split_two_ops(ops)?;
                let val = read_op(src, &regs, &stack)?;
                if dst.contains('[') {
                    let (base_r, disp) = parse_mem_expr(dst)
                        .ok_or_else(|| format!("Micro-asmrefine ({label}): bad mov dst `{dst}`"))?;
                    let (b, off) = resolve_addr(&regs, base_r, disp)?;
                    if b != SymBase::Stack {
                        return Err(format!(
                            "Micro-asmrefine ({label}): forbidden write to non-stack base {:?}!",
                            b
                        ));
                    }
                    stack.insert(off, val);
                } else {
                    let (r, w) = canonical_reg64(dst)
                        .ok_or_else(|| format!("Micro-asmrefine ({label}): bad mov dst `{dst}`"))?;
                    if w == 64 {
                        regs.insert(r, val);
                    } else if w == 32 {
                        let bv = val.as_bv()?;
                        let nv = fresh_bv(format!("((_ zero_extend 32) ((_ extract 31 0) {bv}))"));
                        regs.insert(r, nv);
                    } else {
                        return Err(format!("Micro-asmrefine ({label}): unsupported 8-bit mov dst `{dst}`"));
                    }
                }
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad xor dst `{dst}`"))?;
                if let Some((sr, sw)) = canonical_reg64(src) {
                    if r == sr && w == sw {
                        regs.insert(r, SymVal::Bv(bv64_lit(0)));
                        zf_expr = Some("true".into());
                        continue;
                    }
                }
                let lv = regs.get(r).unwrap().as_bv()?;
                let rv = read_op(src, &regs, &stack)?.as_bv()?;
                let nv = if w == 64 {
                    fresh_bv(format!("(bvxor {lv} {rv})"))
                } else if w == 32 {
                    fresh_bv(format!(
                        "((_ zero_extend 32) (bvxor ((_ extract 31 0) {lv}) ((_ extract 31 0) {rv})))"
                    ))
                } else {
                    return Err(format!("Micro-asmrefine ({label}): bad xor width `{dst}`"));
                };
                let nbv = nv.as_bv()?;
                zf_expr = Some(format!("(= {nbv} {})", bv64_lit(0)));
                regs.insert(r, nv);
            }
            "or" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad or dst `{dst}`"))?;
                let lv = regs.get(r).unwrap().as_bv()?;
                let rv = read_op(src, &regs, &stack)?.as_bv()?;
                let nv = if w == 64 {
                    fresh_bv(format!("(bvor {lv} {rv})"))
                } else if w == 32 {
                    fresh_bv(format!(
                        "((_ zero_extend 32) (bvor ((_ extract 31 0) {lv}) ((_ extract 31 0) {rv})))"
                    ))
                } else {
                    return Err(format!("Micro-asmrefine ({label}): bad or width `{dst}`"));
                };
                let nbv = nv.as_bv()?;
                zf_expr = Some(format!("(= {nbv} {})", bv64_lit(0)));
                regs.insert(r, nv);
            }
            "and" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad and dst `{dst}`"))?;
                let lv = regs.get(r).unwrap().as_bv()?;
                let rv = read_op(src, &regs, &stack)?.as_bv()?;
                let nv = if w == 64 {
                    fresh_bv(format!("(bvand {lv} {rv})"))
                } else {
                    return Err(format!("Micro-asmrefine ({label}): bad and width `{dst}`"));
                };
                let nbv = nv.as_bv()?;
                zf_expr = Some(format!("(= {nbv} {})", bv64_lit(0)));
                regs.insert(r, nv);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let lv = read_op(lhs, &regs, &stack)?.as_bv()?;
                let rv = read_op(rhs, &regs, &stack)?.as_bv()?;
                zf_expr = Some(format!("(= {lv} {rv})"));
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let lv = read_op(lhs, &regs, &stack)?.as_bv()?;
                let rv = read_op(rhs, &regs, &stack)?.as_bv()?;
                zf_expr = Some(format!("(= (bvand {lv} {rv}) {})", bv64_lit(0)));
            }
            "sete" | "setz" => {
                if ops.trim().to_ascii_lowercase() != "al" {
                    return Err(format!("Micro-asmrefine ({label}): unsupported sete target `{ops}`"));
                }
                let zf = zf_expr
                    .clone()
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): sete before flag-setting op"))?;
                let nv = fresh_bv(format!(
                    "(ite {zf} #x0000000000000001 #x0000000000000000)"
                ));
                regs.insert("rax", nv);
            }
            "setne" | "setnz" => {
                if ops.trim().to_ascii_lowercase() != "al" {
                    return Err(format!("Micro-asmrefine ({label}): unsupported setne target `{ops}`"));
                }
                let zf = zf_expr
                    .clone()
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): setne before flag-setting op"))?;
                let nv = fresh_bv(format!(
                    "(ite {zf} #x0000000000000000 #x0000000000000001)"
                ));
                regs.insert("rax", nv);
            }
            other => {
                return Err(format!(
                    "Micro-asmrefine ({label}): closed-world decoder rejected `{other} {ops}` at 0x{addr:x}"
                ));
            }
        }
    }

    if !saw_ret {
        return Err(format!("Micro-asmrefine ({label}): function never reached `ret`"));
    }
    match regs.get("rsp") {
        Some(SymVal::Addr(SymBase::Stack, 0)) => {}
        other => {
            return Err(format!(
                "Micro-asmrefine ({label}): stack pointer imbalance at ret: {:?}",
                other
            ));
        }
    }
    let rax_bv = regs.get("rax").unwrap().as_bv()?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for i in 0..n_bytes {
        smt.push_str(&format!("(declare-const a{i} (_ BitVec 8))\n"));
        smt.push_str(&format!("(declare-const b{i} (_ BitVec 8))\n"));
    }
    for r in ["rax", "rbx", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"] {
        smt.push_str(&format!("(declare-const init_{r} (_ BitVec 64))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str("(define-fun all_eq () Bool (and");
    for i in 0..n_bytes {
        smt.push_str(&format!(" (= a{i} b{i})"));
    }
    smt.push_str("))\n");
    smt.push_str(&format!(
        "(assert (not (= ((_ extract 0 0) {rax_bv}) (ite all_eq #b1 #b0))))\n"
    ));
    smt.push_str("(check-sat)\n");

    run_z3_unsat(z3_exe, &smt, label)?;
    Ok(exec_count)
}

fn verify_scrub_stack_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
) -> Result<(usize, u64), String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (hal_scrub_stack_below): empty disassembly range".into());
    }
    let mut regs: BTreeMap<&'static str, SymVal> = BTreeMap::new();
    regs.insert("rsp", SymVal::Addr(SymBase::Stack, 0));
    for r in ["rax", "rcx", "rdx", "rbx", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"] {
        regs.insert(r, SymVal::Bv(format!("init_{r}")));
    }
    let mut stack: BTreeMap<i64, SymVal> = BTreeMap::new();
    let mut min_rsp_off: i64 = 0;
    let mut saw_ret = false;
    let mut exec_count = 0usize;
    let mut zero_call_args: Option<(i64, u64)> = None;

    for &(addr, ref mnem, ref ops) in insns {
        if saw_ret {
            if mnem == "int3" || mnem == "nop" {
                continue;
            }
            return Err(format!(
                "Micro-asmrefine (hal_scrub_stack_below): op `{mnem} {ops}` after `ret` at 0x{addr:x}"
            ));
        }
        exec_count += 1;
        match mnem.as_str() {
            "nop" => {}
            "ret" | "retq" => saw_ret = true,
            "push" => {
                let (r, w) = canonical_reg64(ops)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad push `{ops}`"))?;
                if w != 64 {
                    return Err(format!("Micro-asmrefine (scrub): non-64 push `{ops}`"));
                }
                let SymVal::Addr(SymBase::Stack, cur_off) = regs["rsp"] else {
                    return Err("Micro-asmrefine (scrub): non-stack rsp on push".into());
                };
                let next_off = cur_off - 8;
                if next_off < min_rsp_off {
                    min_rsp_off = next_off;
                }
                let v = regs[r].clone();
                stack.insert(next_off, v);
                regs.insert("rsp", SymVal::Addr(SymBase::Stack, next_off));
            }
            "pop" => {
                let (r, w) = canonical_reg64(ops)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad pop `{ops}`"))?;
                if w != 64 {
                    return Err(format!("Micro-asmrefine (scrub): non-64 pop `{ops}`"));
                }
                let SymVal::Addr(SymBase::Stack, cur_off) = regs["rsp"] else {
                    return Err("Micro-asmrefine (scrub): non-stack rsp on pop".into());
                };
                let v = stack
                    .get(&cur_off)
                    .cloned()
                    .unwrap_or_else(|| SymVal::Bv(format!("pop_{r}")));
                regs.insert(r, v);
                regs.insert("rsp", SymVal::Addr(SymBase::Stack, cur_off + 8));
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad sub `{ops}`"))?;
                let imm = parse_intel_imm(src)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad sub imm `{src}`"))?;
                if r == "rsp" && w == 64 {
                    let SymVal::Addr(SymBase::Stack, cur_off) = regs["rsp"] else {
                        return Err("Micro-asmrefine (scrub): non-stack rsp".into());
                    };
                    let next_off = cur_off - imm;
                    if next_off < min_rsp_off {
                        min_rsp_off = next_off;
                    }
                    regs.insert("rsp", SymVal::Addr(SymBase::Stack, next_off));
                } else {
                    return Err(format!("Micro-asmrefine (scrub): unexpected sub `{ops}`"));
                }
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad add `{ops}`"))?;
                let imm = parse_intel_imm(src)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad add imm `{src}`"))?;
                if r == "rsp" && w == 64 {
                    let SymVal::Addr(SymBase::Stack, cur_off) = regs["rsp"] else {
                        return Err("Micro-asmrefine (scrub): non-stack rsp".into());
                    };
                    regs.insert("rsp", SymVal::Addr(SymBase::Stack, cur_off + imm));
                } else {
                    return Err(format!("Micro-asmrefine (scrub): unexpected add `{ops}`"));
                }
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad lea dst `{dst}`"))?;
                let (base_r, disp) = parse_mem_expr(src)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad lea src `{src}`"))?;
                if w != 64 {
                    return Err(format!("Micro-asmrefine (scrub): non-64 lea `{ops}`"));
                }
                let SymVal::Addr(b, off) = regs[base_r] else {
                    return Err(format!("Micro-asmrefine (scrub): lea base `{base_r}` not addr"));
                };
                regs.insert(r, SymVal::Addr(b, off + disp));
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let val = if src.contains('[') {
                    let (base_r, disp) = parse_mem_expr(src)
                        .ok_or_else(|| format!("Micro-asmrefine (scrub): bad mov src `{src}`"))?;
                    let SymVal::Addr(SymBase::Stack, off) = regs[base_r] else {
                        return Err("Micro-asmrefine (scrub): mov load from non-stack".into());
                    };
                    stack
                        .get(&(off + disp))
                        .cloned()
                        .ok_or_else(|| format!("Micro-asmrefine (scrub): uninit stack load {}", off + disp))?
                } else if let Some((sr, _)) = canonical_reg64(src) {
                    regs[sr].clone()
                } else if let Some(imm) = parse_intel_imm(src) {
                    SymVal::Bv(bv64_lit(imm as u64))
                } else {
                    return Err(format!("Micro-asmrefine (scrub): bad mov src `{src}`"));
                };
                if dst.contains('[') {
                    let (base_r, disp) = parse_mem_expr(dst)
                        .ok_or_else(|| format!("Micro-asmrefine (scrub): bad mov dst `{dst}`"))?;
                    let SymVal::Addr(SymBase::Stack, off) = regs[base_r] else {
                        return Err("Micro-asmrefine (scrub): mov store to non-stack".into());
                    };
                    stack.insert(off + disp, val);
                } else {
                    let (dr, _) = canonical_reg64(dst)
                        .ok_or_else(|| format!("Micro-asmrefine (scrub): bad mov dst `{dst}`"))?;
                    regs.insert(dr, val);
                }
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad xor `{ops}`"))?;
                let (sr, sw) = canonical_reg64(src)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): bad xor `{ops}`"))?;
                if dr == sr && dw == sw {
                    regs.insert(dr, SymVal::Bv(bv64_lit(0)));
                } else {
                    return Err(format!("Micro-asmrefine (scrub): unexpected xor `{ops}`"));
                }
            }
            "call" | "callq" => {
                let target = parse_call_target_va(ops)
                    .ok_or_else(|| format!("Micro-asmrefine (scrub): indirect/bad call `{ops}`"))?;
                if target == zero_va {
                    let SymVal::Addr(SymBase::Stack, buf_off) = regs["rcx"] else {
                        return Err("Micro-asmrefine (scrub): hal_explicit_zero rcx is not a stack pointer!".into());
                    };
                    let len_bv = regs["rdx"].as_bv()?;
                    let hex = len_bv
                        .strip_prefix("#x")
                        .ok_or_else(|| format!("Micro-asmrefine (scrub): non-constant scrub length `{len_bv}`"))?;
                    let len_u64 = u64::from_str_radix(hex, 16)
                        .map_err(|_| format!("Micro-asmrefine (scrub): bad length hex `{len_bv}`"))?;
                    zero_call_args = Some((buf_off, len_u64));
                }
                for vr in ["rax", "rcx", "rdx", "r8", "r9", "r10", "r11"] {
                    regs.insert(vr, SymVal::Bv(format!("postcall_{vr}")));
                }
            }
            other => {
                return Err(format!(
                    "Micro-asmrefine (hal_scrub_stack_below): closed-world decoder rejected `{other} {ops}` at 0x{addr:x}"
                ));
            }
        }
    }

    if !saw_ret {
        return Err("Micro-asmrefine (hal_scrub_stack_below): missing `ret`".into());
    }
    if !matches!(regs.get("rsp"), Some(SymVal::Addr(SymBase::Stack, 0))) {
        return Err("Micro-asmrefine (hal_scrub_stack_below): stack pointer imbalance at ret".into());
    }
    let Some((buf_off, scrub_len)) = zero_call_args else {
        return Err("Micro-asmrefine (hal_scrub_stack_below): missing call to `hal_explicit_zero`!".into());
    };
    let max_alloc = (-min_rsp_off) as u64;

    let smt = format!(
        "(set-logic QF_BV)\n\
         (declare-const rsp0 (_ BitVec 64))\n\
         (assert (bvuge rsp0 #x0000000000004000))\n\
         (assert (bvule rsp0 #x00007ffffffff000))\n\
         (define-fun max_alloc () (_ BitVec 64) {})\n\
         (define-fun buf_ptr () (_ BitVec 64) (bvadd rsp0 {}))\n\
         (define-fun scrub_len () (_ BitVec 64) {})\n\
         (define-fun buf_end () (_ BitVec 64) (bvadd buf_ptr scrub_len))\n\
         (assert (not (and\n\
           (bvuge max_alloc #x0000000000000c30)\n\
           (bvuge scrub_len #x0000000000000c00)\n\
           (bvule buf_ptr (bvsub rsp0 #x0000000000000008))\n\
           (bvule buf_end rsp0)\n\
           (bvuge buf_ptr (bvsub rsp0 max_alloc))\n\
         )))\n\
         (check-sat)\n",
        bv64_lit(max_alloc),
        bv64_lit(buf_off as u64),
        bv64_lit(scrub_len),
    );
    run_z3_unsat(z3_exe, &smt, "hal_scrub_stack_below")?;
    Ok((exec_count, scrub_len))
}

/// Pure-string Z3 `QF_BV` post-link binary equivalence verifier (unit-testable with `G5c-N7`/`G5c-N10`).
pub fn verify_micro_asmrefine_str(
    z3_exe: &Path,
    disasm: &str,
    map_text: &str,
    require_ct16: bool,
) -> Result<MicroAsmRefineReport, String> {
    let t0 = std::time::Instant::now();
    let (base, syms) = parse_map_symbols_with_base(map_text)?;
    let find_range = |exact: &str| -> Option<(u64, u64)> {
        for (&rva, name) in &syms {
            if name == exact {
                let end_rva = syms
                    .iter()
                    .find(|(&nrva, _)| nrva > rva)
                    .map(|(&nrva, _)| nrva)
                    .unwrap_or(rva.saturating_add(0x4000));
                return Some((base.wrapping_add(rva as u64), base.wrapping_add(end_rva as u64)));
            }
        }
        None
    };

    let (ct32_s, ct32_e) =
        find_range("ct_eq_32").ok_or("Micro-asmrefine: missing `ct_eq_32` in link map")?;
    let (zero_va, _) = find_range("hal_explicit_zero")
        .ok_or("Micro-asmrefine: missing `hal_explicit_zero` in link map")?;
    let (scrub_s, scrub_e) = find_range("hal_scrub_stack_below")
        .ok_or("Micro-asmrefine: missing `hal_scrub_stack_below` in link map")?;

    let ct32_insns = collect_fn_insns(disasm, ct32_s, ct32_e);
    let ct_eq_32_insns = verify_ct_eq_n_z3(z3_exe, "ct_eq_32", &ct32_insns, 32)?;

    let (ct_eq_16_proved, ct_eq_16_insns) = if let Some((ct16_s, ct16_e)) = find_range("ct_eq_16") {
        let ct16_insns = collect_fn_insns(disasm, ct16_s, ct16_e);
        let n = verify_ct_eq_n_z3(z3_exe, "ct_eq_16", &ct16_insns, 16)?;
        (true, n)
    } else if require_ct16 {
        return Err("Micro-asmrefine: required `ct_eq_16` missing in link map".into());
    } else {
        (false, 0)
    };

    let scrub_insns = collect_fn_insns(disasm, scrub_s, scrub_e);
    let (scrub_stack_insns, scrub_stack_bytes) = verify_scrub_stack_z3(z3_exe, &scrub_insns, zero_va)?;

    Ok(MicroAsmRefineReport {
        ct_eq_32_proved: true,
        ct_eq_32_insns,
        ct_eq_16_proved,
        ct_eq_16_insns,
        scrub_stack_proved: true,
        scrub_stack_insns,
        scrub_stack_bytes,
        elapsed_ms: t0.elapsed().as_millis(),
    })
}

/// Runs post-link Z3 `QF_BV` `Micro-asmrefine` directly on a linked PE32+ `BOOTX64.EFI` + `.map`.
pub fn verify_micro_asmrefine(
    lock: &ToolLock,
    efi_path: &Path,
    map_path: &Path,
    require_ct16: bool,
) -> Result<MicroAsmRefineReport, String> {
    let map_text = fs::read_to_string(map_path)
        .map_err(|e| format!("Micro-asmrefine: failed reading {}: {e}", map_path.display()))?;
    let objdump = &lock.objdump_exe()?.path;
    let out = Command::new(objdump)
        .args(["-d", "--x86-asm-syntax=intel"])
        .arg(efi_path)
        .output()
        .map_err(|e| format!("Micro-asmrefine: llvm-objdump failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "Micro-asmrefine: llvm-objdump error: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let disasm = String::from_utf8_lossy(&out.stdout);
    let z3 = &lock.z3_exe()?.path;
    verify_micro_asmrefine_str(z3, &disasm, &map_text, require_ct16)
}
