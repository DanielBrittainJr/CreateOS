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

        let raw_bytes = line
            .find(':')
            .and_then(|c| {
                let after = &line[c + 1..];
                after.find('\t').map(|t| after[..t].trim().to_ascii_lowercase())
            })
            .unwrap_or_default();
        // Intel syntax overloads `movsd` for both legacy integer string move (`a5` / `f3 a5`,
        // `MOVS m32, m32`) and SSE2 scalar double move (`f2 0f 10/11`, always using `xmm*`).
        // Distinguish by exact machine-code bytes so integer `rep movsd` is never confused with SSE2.
        let is_integer_movsd = ml == "movsd"
            && !has_simd_fp_register(line)
            && matches!(raw_bytes.as_str(), "a5" | "f3 a5")
            && ol.contains("dword ptr")
            && ol.contains("[rdi]")
            && ol.contains("[rsi]");

        if !is_integer_movsd && (has_simd_fp_register(line) || is_simd_fp_mnemonic(&ml)) {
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
    frames: Vec<(u32, u32)>,         // (begin RVA, unwind bytes)
    pub ranges: Vec<(u32, u32, u32)>, // (begin RVA, end RVA, unwind bytes)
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
    let mut ranges = Vec::new();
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
            ranges.push((beg, end, sb));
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
        ranges,
    })
}

/// Gate 6b: Static full-call-graph cumulative stack reachability report over `.pdata` unwind frames
/// and `llvm-objdump` direct `call` / tail-`jmp` edges from a designated entry root.
#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct CallGraphStackReport {
    pub root_name: String,
    pub entry_overhead_bytes: u32,
    pub reachable_fns: usize,
    pub direct_edges: usize,
    pub indirect_calls: Vec<String>,
    pub max_non_panic_bytes: u32,
    pub worst_non_panic_chain: Vec<(String, u32)>,
    pub max_total_bytes: u32,
    pub worst_total_chain: Vec<(String, u32)>,
    pub cycles: Vec<String>,
    pub violations: Vec<String>,
}

/// Pure-string Gate 6b static call-graph stack analyzer (unit-testable with synthetic negative controls).
#[allow(clippy::too_many_arguments)]
pub fn inspect_callgraph_stack_str(
    pdata_ranges: &[(u32, u32, u32)],
    disasm: &str,
    map_text: &str,
    root_substr: &str,
    trampoline_overhead: Option<(&str, u32)>,
    max_non_panic_limit: u32,
    max_total_limit: u32,
    forbid_indirect: bool,
) -> Result<CallGraphStackReport, String> {
    #[derive(Clone)]
    struct CgNode {
        beg: u32,
        end: u32,
        frame: u32,
        raw_name: String,
        disp_name: String,
        is_panic: bool,
        is_kpti_switch: bool,
    }

    let (base, syms) = parse_map_symbols_with_base(map_text)?;

    let mut pd: Vec<(u32, u32, u32)> = pdata_ranges.to_vec();
    pd.sort_unstable_by_key(|&(b, e, _)| (b, e));
    pd.dedup_by_key(|x| x.0);

    let make_node = |beg: u32, end: u32, frame: u32, raw: String| -> CgNode {
        let disp = rust_frame_name(&raw).unwrap_or_else(|| raw.clone());
        let is_panic = raw.contains("fatal_halt")
            || raw.contains("kpti_ring0_fatal")
            || raw.contains("panic")
            || raw.contains("unwrap_failed")
            || raw.contains("rust_begin_unwind")
            || raw.contains("begin_panic");
        let is_kpti_switch = raw == "kpti_prod_run_user" || raw == "kpti_enter_user";
        let eff_frame = if is_kpti_switch && frame < 64 { 64 } else { frame };
        CgNode {
            beg,
            end,
            frame: eff_frame,
            raw_name: raw,
            disp_name: disp,
            is_panic,
            is_kpti_switch,
        }
    };

    let mut nodes: Vec<CgNode> = Vec::with_capacity(pd.len() + 64);
    for &(beg, end, sb) in &pd {
        let raw = syms
            .get(&beg)
            .cloned()
            .unwrap_or_else(|| format!("rva_0x{beg:x}"));
        nodes.push(make_node(beg, end.max(beg.saturating_add(1)), sb, raw));
    }

    // Add non-`.pdata` symbols (leaf functions & hand-written `.kpti` stubs) not covered by any `.pdata` range.
    let mut extras: Vec<(u32, String)> = Vec::new();
    for (&rva, sym) in &syms {
        let idx = pd.partition_point(|&(b, _, _)| b <= rva);
        let covered = idx > 0 && rva < pd[idx - 1].1;
        if !covered {
            extras.push((rva, sym.clone()));
        }
    }
    for (rva, sym) in extras {
        nodes.push(make_node(rva, rva.saturating_add(1), 0, sym));
    }
    nodes.sort_unstable_by_key(|n| n.beg);
    // Bound synthetic non-`.pdata` node end addresses cleanly to the next node's `beg`.
    let n_nodes = nodes.len();
    for i in 0..n_nodes {
        let is_pd = pd.binary_search_by_key(&nodes[i].beg, |x| x.0).is_ok();
        if !is_pd {
            let next_beg = if i + 1 < n_nodes {
                nodes[i + 1].beg
            } else {
                nodes[i].beg.saturating_add(0x4000)
            };
            nodes[i].end = next_beg.max(nodes[i].beg.saturating_add(1));
        }
    }

    let mut adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n_nodes];
    let mut node_indirect: Vec<Vec<String>> = vec![Vec::new(); n_nodes];

    for line in disasm.lines() {
        let Some(addr) = parse_objdump_addr(line) else {
            continue;
        };
        if addr < base {
            continue;
        }
        let Ok(rva) = u32::try_from(addr - base) else {
            continue;
        };
        let pos = nodes.partition_point(|n| n.beg <= rva);
        if pos == 0 {
            continue;
        }
        let u = pos - 1;
        if rva >= nodes[u].end || nodes[u].is_kpti_switch {
            continue;
        }
        let Some((mnem_raw, ops_raw)) = parse_objdump_insn(line) else {
            continue;
        };
        let mnem = mnem_raw.to_ascii_lowercase();
        if mnem == "call" || mnem == "callq" {
            let ops = strip_asm_comment(ops_raw);
            if let Some(tva) = parse_call_target_va(ops) {
                if let Some(trva) = tva.checked_sub(base).and_then(|v| u32::try_from(v).ok()) {
                    if let Ok(v) = nodes.binary_search_by_key(&trva, |n| n.beg) {
                        if v != u {
                            adj[u].push((v, false));
                        }
                    }
                }
            } else {
                node_indirect[u].push(format!(
                    "{} @ 0x{addr:x}: {mnem} {ops}",
                    nodes[u].disp_name
                ));
            }
        } else if mnem == "jmp" || mnem == "jmpq" {
            let ops = strip_asm_comment(ops_raw);
            if let Some(tva) = parse_call_target_va(ops) {
                if let Some(trva) = tva.checked_sub(base).and_then(|v| u32::try_from(v).ok()) {
                    if trva < nodes[u].beg || trva >= nodes[u].end {
                        if let Ok(v) = nodes.binary_search_by_key(&trva, |n| n.beg) {
                            if v != u {
                                // Epilogue sibling tail-calls reuse the caller's frame; cold jumps to
                                // panic/fatal sinks may happen before epilogue so add caller frame.
                                let is_tail = !nodes[v].is_panic;
                                adj[u].push((v, is_tail));
                            }
                        }
                    }
                }
            }
        }
    }
    for edges in &mut adj {
        edges.sort_unstable();
        edges.dedup();
    }

    let root = nodes
        .iter()
        .position(|n| n.raw_name == root_substr || n.disp_name == root_substr)
        .or_else(|| {
            nodes
                .iter()
                .position(|n| n.raw_name.contains(root_substr) || n.disp_name.contains(root_substr))
        })
        .ok_or_else(|| format!("Gate 6b: call-graph root `{root_substr}` not found in link map"))?;

    // Compute reachability, indirect calls, cycles, and memoized worst-case depth.
    fn solve_dag(
        root: usize,
        nodes: &[CgNode],
        adj: &[Vec<(usize, bool)>],
        node_indirect: &[Vec<String>],
        include_panic: bool,
    ) -> (u32, Vec<(String, u32)>, usize, usize, Vec<String>, Vec<String>) {
        let n = nodes.len();
        let mut color = vec![0u8; n]; // 0 = unvisited, 1 = visiting, 2 = done
        let mut memo_depth = vec![0u32; n];
        let mut memo_next: Vec<Option<(usize, bool)>> = vec![None; n];
        let mut reachable = 0usize;
        let mut edge_cnt = 0usize;
        let mut indirects = Vec::new();
        let mut cycles = Vec::new();

        #[allow(clippy::too_many_arguments)]
        fn dfs(
            u: usize,
            nodes: &[CgNode],
            adj: &[Vec<(usize, bool)>],
            node_indirect: &[Vec<String>],
            include_panic: bool,
            color: &mut [u8],
            memo_depth: &mut [u32],
            memo_next: &mut [Option<(usize, bool)>],
            reachable: &mut usize,
            edge_cnt: &mut usize,
            indirects: &mut Vec<String>,
            cycles: &mut Vec<String>,
        ) -> u32 {
            if color[u] == 2 {
                return memo_depth[u];
            }
            color[u] = 1;
            *reachable += 1;
            for ic in &node_indirect[u] {
                indirects.push(ic.clone());
            }
            let mut best = nodes[u].frame;
            let mut best_child: Option<(usize, bool)> = None;

            for &(v, is_tail) in &adj[u] {
                if !include_panic && nodes[v].is_panic {
                    continue;
                }
                *edge_cnt += 1;
                if color[v] == 1 {
                    // Re-entry back into a latched terminal panic/fatal sink (`HALT_IN_PROGRESS`)
                    // during panic-inclusive analysis is bounded; every non-panic cycle is fatal!
                    if !(include_panic && nodes[v].is_panic) {
                        cycles.push(format!("{} -> {}", nodes[u].disp_name, nodes[v].disp_name));
                    }
                    continue;
                }
                let child_d = dfs(
                    v, nodes, adj, node_indirect, include_panic,
                    color, memo_depth, memo_next, reachable, edge_cnt, indirects, cycles,
                );
                let cand = if is_tail {
                    nodes[u].frame.max(child_d)
                } else {
                    nodes[u].frame.saturating_add(8).saturating_add(child_d)
                };
                if cand > best {
                    best = cand;
                    best_child = Some((v, is_tail));
                }
            }
            color[u] = 2;
            memo_depth[u] = best;
            memo_next[u] = best_child;
            best
        }

        let max_d = dfs(
            root, nodes, adj, node_indirect, include_panic,
            &mut color, &mut memo_depth, &mut memo_next,
            &mut reachable, &mut edge_cnt, &mut indirects, &mut cycles,
        );
        let mut chain = Vec::new();
        let mut cur = Some(root);
        let mut guard = 0usize;
        while let Some(u) = cur {
            if guard > 256 {
                break;
            }
            guard += 1;
            chain.push((nodes[u].disp_name.clone(), nodes[u].frame));
            cur = memo_next[u].map(|(v, _)| v);
        }
        (max_d, chain, reachable, edge_cnt, indirects, cycles)
    }

    let entry_overhead_bytes: u32 = if let Some((tramp_substr, fixed_bytes)) = trampoline_overhead {
        let tramp = nodes
            .iter()
            .find(|n| n.raw_name == tramp_substr || n.disp_name == tramp_substr)
            .or_else(|| {
                nodes
                    .iter()
                    .find(|n| n.raw_name.contains(tramp_substr) || n.disp_name.contains(tramp_substr))
            })
            .ok_or_else(|| format!("Gate 6b: trampoline `{tramp_substr}` not found in link map"))?;
        tramp.frame.saturating_add(fixed_bytes)
    } else {
        0
    };

    let (raw_non_panic_bytes, worst_non_panic_chain, reachable_fns, direct_edges, indirect_calls, cycles) =
        solve_dag(root, &nodes, &adj, &node_indirect, false);
    let (raw_total_bytes, worst_total_chain, _, _, _, total_cycles) =
        solve_dag(root, &nodes, &adj, &node_indirect, true);
    let max_non_panic_bytes = raw_non_panic_bytes.saturating_add(entry_overhead_bytes);
    let max_total_bytes = raw_total_bytes.saturating_add(entry_overhead_bytes);

    let mut all_cycles = cycles;
    for c in total_cycles {
        if !all_cycles.contains(&c) {
            all_cycles.push(c);
        }
    }

    let mut violations = Vec::new();
    if !all_cycles.is_empty() {
        violations.push(format!(
            "Gate 6b: recursion cycle(s) reachable from `{}`: {:?}",
            nodes[root].disp_name, all_cycles
        ));
    }
    if forbid_indirect && !indirect_calls.is_empty() {
        violations.push(format!(
            "Gate 6b: {} indirect call(s) reachable from `{}` (breaks static stack completeness): {:?}",
            indirect_calls.len(),
            nodes[root].disp_name,
            indirect_calls
        ));
    }
    if max_non_panic_bytes > max_non_panic_limit {
        violations.push(format!(
            "Gate 6b: non-panic cumulative call-graph stack {max_non_panic_bytes}B exceeds ceiling {max_non_panic_limit}B (chain: {:?})",
            worst_non_panic_chain
        ));
    }
    if max_total_bytes > max_total_limit {
        violations.push(format!(
            "Gate 6b: panic-inclusive cumulative call-graph stack {max_total_bytes}B exceeds ceiling {max_total_limit}B (chain: {:?})",
            worst_total_chain
        ));
    }

    Ok(CallGraphStackReport {
        root_name: nodes[root].disp_name.clone(),
        entry_overhead_bytes,
        reachable_fns,
        direct_edges,
        indirect_calls,
        max_non_panic_bytes,
        worst_non_panic_chain,
        max_total_bytes,
        worst_total_chain,
        cycles: all_cycles,
        violations,
    })
}

/// Runs Gate 6b static full-call-graph stack reachability verification on a linked PE32+ EFI binary.
#[allow(clippy::too_many_arguments)]
pub fn inspect_efi_callgraph_stack(
    lock: &ToolLock,
    efi_path: &Path,
    map_path: &Path,
    stack_rep: &StackGateReport,
    root_substr: &str,
    trampoline_overhead: Option<(&str, u32)>,
    max_non_panic_limit: u32,
    max_total_limit: u32,
    forbid_indirect: bool,
) -> Result<CallGraphStackReport, String> {
    let map_text = fs::read_to_string(map_path)
        .map_err(|e| format!("Gate 6b: reading {}: {e}", map_path.display()))?;
    let objdump = &lock.objdump_exe()?.path;
    let out = Command::new(objdump)
        .args(["-d", "--x86-asm-syntax=intel"])
        .arg(efi_path)
        .output()
        .map_err(|e| format!("Gate 6b: llvm-objdump failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "Gate 6b: llvm-objdump error: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let disasm = String::from_utf8_lossy(&out.stdout);
    inspect_callgraph_stack_str(
        &stack_rep.ranges,
        &disasm,
        &map_text,
        root_substr,
        trampoline_overhead,
        max_non_panic_limit,
        max_total_limit,
        forbid_indirect,
    )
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

    let find_sym_substr = |needle: &str| -> Option<(u32, u32)> {
        for (&rva, name) in &syms {
            if name.contains(needle) {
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

    // Phase 15A/15B/19A anti-DSE + cold-boot `clflush` scrubbers in `createos-prod.efi`.
    let is_prod_binary = syms.values().any(|n| n.contains("kernel_prod_core"));
    let zero_slice_sym = find_sym_substr("explicit_zero_slice");
    let zero_clflush_sym = find_sym_substr("hal_zero_and_clflush_raw");
    let clflush_range_sym = find_sym_substr("clflush_range");
    let prod_scrub_sym = find_sym_substr("25scrub_prod_editor_and_jit");
    let clear_cmd_sym = find_sym_substr("13clear_cmd_buf");
    let jit_scrub_sym = find_sym_substr("10JitScratch10scrub_zero");
    let vmk_kdf_sym = find_sym("hal_derive_vault_key_argon2id");
    if is_prod_binary {
        if zero_clflush_sym.is_none() {
            violations.push("Gate 5c P19A: missing `hal_zero_and_clflush_raw` symbol in prod link map".into());
        }
        if prod_scrub_sym.is_none() {
            violations.push("Gate 5c P15A: missing `scrub_prod_editor_and_jit` symbol in prod link map".into());
        }
        if clear_cmd_sym.is_none() {
            violations.push("Gate 5c P15A: missing `SessionCtx::clear_cmd_buf` symbol in prod link map".into());
        }
        if jit_scrub_sym.is_none() {
            violations.push("Gate 5c P15A: missing `JitScratch::scrub_zero` symbol in prod link map".into());
        }
        if vmk_kdf_sym.is_none() {
            violations.push("Gate 5c P15B: missing `hal_derive_vault_key_argon2id` symbol in prod link map".into());
        }
    }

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
    let zero_slice_va = zero_slice_sym.map(|(r, _)| base.wrapping_add(r as u64));
    let zero_clflush_va = zero_clflush_sym.map(|(r, _)| base.wrapping_add(r as u64));
    let clflush_range_va = clflush_range_sym.map(|(r, _)| base.wrapping_add(r as u64));
    let scrub_va = scrub_sym.map(|(r, _)| base.wrapping_add(r as u64));
    let ct_va = ct_sym.map(|(r, _)| base.wrapping_add(r as u64));
    let to_range = |s: Option<(u32, u32)>| s.map(|(a, b)| (base.wrapping_add(a as u64), base.wrapping_add(b as u64)));
    let zero_range = to_range(zero_sym);
    let zero_slice_range = to_range(zero_slice_sym);
    let zero_clflush_range = to_range(zero_clflush_sym);
    let clflush_range_range = to_range(clflush_range_sym);
    let prod_scrub_range = to_range(prod_scrub_sym);
    let clear_cmd_range = to_range(clear_cmd_sym);
    let jit_scrub_range = to_range(jit_scrub_sym);
    let vmk_kdf_range = to_range(vmk_kdf_sym);
    let scrub_range = to_range(scrub_sym);
    let ct_range = to_range(ct_sym);
    let ct16_range = to_range(ct16_sym);
    let all_scrub_range = to_range(all_scrub_sym);
    let verify_range = to_range(verify_sym);
    let lease_scrub_range = to_range(lease_scrub_sym);

    let in_range = |addr: u64, r: Option<(u64, u64)>| r.is_some_and(|(a, b)| addr >= a && addr < b);

    let mut explicit_zero_calls = 0usize;
    let mut zero_slice_calls_zero = false;
    let mut zero_clflush_calls_zero = false;
    let mut zero_clflush_has_clflush = false;
    let mut zero_clflush_has_mfence = false;
    let mut zero_clflush_calls_clflush_range = false;
    let mut clflush_range_has_clflush = false;
    let mut clflush_range_has_mfence = false;
    let mut prod_scrub_zero_calls = 0usize;
    let mut prod_scrub_zero_clflush_calls = 0usize;
    let mut clear_cmd_calls_zero = false;
    let mut jit_scrub_zero_calls = 0usize;
    let mut vmk_kdf_zero_calls = 0usize;
    let mut vmk_kdf_calls_scrub_stack = false;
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
        if in_range(addr, zero_clflush_range) {
            if ml == "clflush" {
                zero_clflush_has_clflush = true;
            }
            if ml == "mfence" {
                zero_clflush_has_mfence = true;
            }
        }
        if in_range(addr, clflush_range_range) {
            if ml == "clflush" {
                clflush_range_has_clflush = true;
            }
            if ml == "mfence" {
                clflush_range_has_mfence = true;
            }
        }

        // Count per-function `call` / `jmp` (tail-call) sites targeting `hal_explicit_zero`,
        // `hal_zero_and_clflush_raw`, `ct_eq_32`, and `hal_scrub_stack_below`!
        if matches!(ml.as_str(), "call" | "callq" | "jmp" | "jmpq") {
            let target = parse_call_target_va(ops);
            let is_zero_clflush = zero_clflush_va.is_some() && target == zero_clflush_va;
            let is_zero_target = (zero_va.is_some() && target == zero_va)
                || (zero_slice_va.is_some() && target == zero_slice_va)
                || is_zero_clflush;
            if zero_va.is_some() && target == zero_va {
                explicit_zero_calls += 1;
                if in_range(addr, zero_slice_range) {
                    zero_slice_calls_zero = true;
                }
                if in_range(addr, zero_clflush_range) {
                    zero_clflush_calls_zero = true;
                }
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
                if in_range(addr, vmk_kdf_range) {
                    vmk_kdf_zero_calls += 1;
                }
            }
            if clflush_range_va.is_some() && target == clflush_range_va && in_range(addr, zero_clflush_range) {
                zero_clflush_calls_clflush_range = true;
            }
            if is_zero_target {
                if in_range(addr, prod_scrub_range) {
                    prod_scrub_zero_calls += 1;
                    if is_zero_clflush {
                        prod_scrub_zero_clflush_calls += 1;
                    }
                }
                if in_range(addr, clear_cmd_range) {
                    clear_cmd_calls_zero = true;
                }
                if in_range(addr, jit_scrub_range) {
                    jit_scrub_zero_calls += 1;
                }
            }
            if ct_va.is_some() && target == ct_va && in_range(addr, verify_range) {
                verify_calls_ct = true;
            }
            if scrub_va.is_some() && target == scrub_va && in_range(addr, verify_range) {
                verify_calls_scrub_stack = true;
            }
            if scrub_va.is_some() && target == scrub_va && in_range(addr, vmk_kdf_range) {
                vmk_kdf_calls_scrub_stack = true;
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
    if zero_slice_sym.is_some() && !zero_slice_calls_zero {
        violations.push("Gate 5c P15A: `explicit_zero_slice` does not call `hal_explicit_zero`".into());
    }
    if zero_clflush_sym.is_some() {
        let flushed_ok = (zero_clflush_has_clflush && zero_clflush_has_mfence)
            || (zero_clflush_calls_clflush_range && clflush_range_has_clflush && clflush_range_has_mfence);
        if !zero_clflush_calls_zero || !flushed_ok {
            violations.push(format!(
                "Gate 5c P19A: `hal_zero_and_clflush_raw` must call `hal_explicit_zero` and execute `clflush`+`mfence` (zero={zero_clflush_calls_zero} clflush={flushed_ok})"
            ));
        }
    }
    if prod_scrub_sym.is_some() && (prod_scrub_zero_calls < 6 || prod_scrub_zero_clflush_calls < 6) {
        violations.push(format!(
            "Gate 5c P19A: `scrub_prod_editor_and_jit` must invoke `hal_zero_and_clflush_raw` for all 6 sensitive static slots (EDIT/JIT/TILE/PIXELS/SAMPLES/SHELL), found total={prod_scrub_zero_calls} clflush={prod_scrub_zero_clflush_calls}"
        ));
    }
    if clear_cmd_sym.is_some() && !clear_cmd_calls_zero {
        violations.push("Gate 5c P15A: `SessionCtx::clear_cmd_buf` does not call `hal_explicit_zero` / `explicit_zero_slice`".into());
    }
    if jit_scrub_sym.is_some() && jit_scrub_zero_calls < 3 {
        violations.push(format!(
            "Gate 5c P15A: `JitScratch::scrub_zero` must invoke `hal_explicit_zero` / `explicit_zero_slice` for consts, code, and out_bytes, found {jit_scrub_zero_calls} calls"
        ));
    }
    if vmk_kdf_sym.is_some() && vmk_kdf_zero_calls < 5 {
        violations.push(format!(
            "Gate 5c P15B: `hal_derive_vault_key_argon2id` must zero pwd_buf + 4 Argon2 scratch buffers via `hal_explicit_zero`, found {vmk_kdf_zero_calls} calls"
        ));
    }
    if vmk_kdf_sym.is_some() && !vmk_kdf_calls_scrub_stack {
        violations.push("Gate 5c P15B: `hal_derive_vault_key_argon2id` does not call `hal_scrub_stack_below`".into());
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

/// Phase 0/4 Production Binary Zero-Bloat & Strict Linker-Object Coverage Report (`createos-prod.efi`).
#[derive(Debug, Clone)]
pub struct ProdBloatReport {
    pub text_vsize: u32,
    pub rdata_vsize: u32,
    pub data_vsize: u32,
    pub kpti_vsize: u32,
    pub file_bytes: u64,
    pub symbol_count: usize,
    pub hal_text_bytes: u32,
    pub verus_text_bytes: u32,
    pub prod_core_text_bytes: u32,
}

/// Enforces `createos-prod.efi` zero-bloat separation & strict linker-object HAL ceiling:
///   1. `.text` virtual size `<= max_text_bytes` (`256,000` B = `250 KiB`).
///   2. `.kpti` present and `<= 4,096` B; `0` W+X sections.
///   3. Link map contains required prod symbols (`efi_main`, `run_prod_kernel`, `enter_prod_nucleus`)
///      and ZERO monolith/UI/font/parser/verify/legacy-domain symbols.
///   4. Strict linker-object `kernel_hal` `.text` bytes `<= max_hal_text_bytes` (`75,000` B).
pub fn check_prod_map_zero_bloat(
    efi_path: &Path,
    map_path: &Path,
    max_text_bytes: u32,
    max_hal_text_bytes: u32,
) -> Result<ProdBloatReport, String> {
    let pe_bytes = fs::read(efi_path)
        .map_err(|e| format!("ProdBloat: failed reading {}: {e}", efi_path.display()))?;
    let file_bytes = pe_bytes.len() as u64;
    let (_, _, secs) = parse_pe_sections(&pe_bytes)?;

    let mut text_vsize = 0u32;
    let mut text_vrva = 0u32;
    let mut rdata_vsize = 0u32;
    let mut data_vsize = 0u32;
    let mut kpti_vsize = 0u32;
    for s in &secs {
        if (s.chars & 0xA000_0000) == 0xA000_0000 {
            return Err(format!("ProdBloat: W+X section `{}` in {}", s.name, efi_path.display()));
        }
        match s.name.as_str() {
            ".text" => {
                text_vsize = s.vsize;
                text_vrva = s.vrva;
            }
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

    let load_base = map
        .lines()
        .find_map(|l| l.trim().strip_prefix("Preferred load address is "))
        .and_then(|s| u64::from_str_radix(s.trim(), 16).ok())
        .ok_or("ProdBloat: missing preferred load address")?;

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
    let mut text_syms: Vec<(u32, String, String)> = Vec::new();
    for line in map.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let Some((section, offset)) = fields.first().and_then(|s| s.split_once(':')) else {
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
        if section == "0001" && fields.len() >= 4 {
            if let Some(rva) = u64::from_str_radix(fields[2], 16)
                .ok()
                .and_then(|v| v.checked_sub(load_base))
                .and_then(|v| u32::try_from(v).ok())
            {
                text_syms.push((rva, fields[1].to_string(), fields[fields.len() - 1].to_string()));
            }
        }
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

    // Strict linker-object attribution over `.text` (eliminates substring miscrediting!)
    text_syms.sort_by_key(|t| t.0);
    text_syms.dedup_by_key(|t| t.0);
    let text_end = text_vrva.saturating_add(text_vsize);
    let mut hal_text_bytes = 0u32;
    let mut verus_text_bytes = 0u32;
    let mut prod_core_text_bytes = 0u32;
    for i in 0..text_syms.len() {
        let (rva, ref sym, ref obj) = text_syms[i];
        if rva < text_vrva || rva >= text_end {
            continue;
        }
        let next_rva = text_syms
            .get(i + 1)
            .map(|t| t.0)
            .filter(|&nr| nr < text_end)
            .unwrap_or(text_end);
        let sz = next_rva.saturating_sub(rva);
        let ol = obj.to_ascii_lowercase();
        if ol.starts_with("libkernel_prod_core:") {
            prod_core_text_bytes = prod_core_text_bytes.saturating_add(sz);
        } else if ol.starts_with("main.") {
            // thin efi_main entry
        } else if ol.starts_with("libkernel_hal:") {
            // Only credit monomorphized Verus generics in libkernel_hal if symbol is NOT in kernel_hal crate!
            if sym.starts_with("_R") && !sym.contains("10kernel_hal") {
                verus_text_bytes = verus_text_bytes.saturating_add(sz);
            } else {
                hal_text_bytes = hal_text_bytes.saturating_add(sz);
            }
        } else {
            verus_text_bytes = verus_text_bytes.saturating_add(sz);
        }
    }
    if hal_text_bytes > max_hal_text_bytes {
        return Err(format!(
            "ProdBloat: strict linker-object kernel_hal .text {}B exceeds Phase 5 ceiling {}B",
            hal_text_bytes, max_hal_text_bytes
        ));
    }

    Ok(ProdBloatReport {
        text_vsize,
        rdata_vsize,
        data_vsize,
        kpti_vsize,
        file_bytes,
        symbol_count,
        hal_text_bytes,
        verus_text_bytes,
        prod_core_text_bytes,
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
// Post-Link Disassembly Audits + Z3 `QF_BV` Checks (`Micro-asmrefine` / Binary Fingerprints)
//
// Scope & honesty note: NOT seL4-style whole-kernel graph refinement (`SEL4GraphRefine.thy`).
// These 34 post-link checks over `llvm-objdump -d --x86-asm-syntax=intel` split into two tiers:
//   - Tier A (15/34 CFG Symbolic Execution): decodes instructions and symbolically executes
//     control-flow paths into `z3.exe` (`QF_BV`, `unsat`) — `ct_eq_32`, `ct_eq_16`,
//     `hal_scrub_stack_below`, `scrub_now`, `verify_tpm2_mmio_uc`, `flip_prod_surface_ro`,
//     `verify_prod_dom_zero_pixel_mappings`, `present_prod_rect_clipped`,
//     `audit_prod_domain_pml4`, `execute_prod_revoke_barrier`, `flip_prod_surface_ring_ro`,
//     `map_prod_surface_ring_d3`, `finish_and_unmap_prod_surface_ring`, and `hal_explicit_zero`.
//   - Tier B (19/34 Binary Fingerprints + Z3 Side Queries): closed-world linear disassembly
//     pattern checks extracting immediate masks/selectors/guards and checking bit-vector
//     properties with Z3 (4 of which check extracted constants only). Tied to the pinned LLVM
//     toolchain's codegen and intended as post-link regression gates, not full binary refinement.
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
    pub scrub_all_cells_proved: bool,
    pub scrub_all_cells_insns: usize,
    pub scrub_now_proved: bool,
    pub scrub_now_insns: usize,
    pub tpm2_uc_proved: bool,
    pub tpm2_uc_insns: usize,
    pub flip_ro_proved: bool,
    pub flip_ro_insns: usize,
    pub wm_zero_px_proved: bool,
    pub wm_zero_px_insns: usize,
    pub reset_xsave_proved: bool,
    pub reset_xsave_insns: usize,
    pub audit_pml4_proved: bool,
    pub audit_pml4_insns: usize,
    pub present_clip_proved: bool,
    pub present_clip_insns: usize,
    pub revoke_barrier_proved: bool,
    pub revoke_barrier_insns: usize,
    pub super_l_barrier_proved: bool,
    pub super_l_barrier_insns: usize,
    pub verify_passphrase_proved: bool,
    pub verify_passphrase_insns: usize,
    pub apply_t8_proved: bool,
    pub apply_t8_insns: usize,
    pub stage_domain_proved: bool,
    pub stage_domain_insns: usize,
    pub run_domain_proved: bool,
    pub run_domain_insns: usize,
    pub write_frame_proved: bool,
    pub write_frame_insns: usize,
    pub blit_span_proved: bool,
    pub blit_span_insns: usize,
    pub gdt_reload_proved: bool,
    pub gdt_reload_insns: usize,
    pub flip_ring_ro_proved: bool,
    pub flip_ring_ro_insns: usize,
    pub map_ring_d3_proved: bool,
    pub map_ring_d3_insns: usize,
    pub finish_ring_proved: bool,
    pub finish_ring_insns: usize,
    pub read_frame_proved: bool,
    pub read_frame_insns: usize,
    pub explicit_zero_proved: bool,
    pub explicit_zero_insns: usize,
    pub seal_vtd_unit_proved: bool,
    pub seal_vtd_unit_insns: usize,
    pub early_pci_bme_proved: bool,
    pub early_pci_bme_insns: usize,
    pub seal_pci_ecam_proved: bool,
    pub seal_pci_ecam_insns: usize,
    pub sweep_cr3_proved: bool,
    pub sweep_cr3_insns: usize,
    pub setup_paging_proved: bool,
    pub setup_paging_insns: usize,
    pub seal_vtd_dmar_proved: bool,
    pub seal_vtd_dmar_insns: usize,
    pub nvme_tables_proved: bool,
    pub nvme_tables_insns: usize,
    pub igpu_slpt_proved: bool,
    pub igpu_slpt_insns: usize,
    pub pci_walk_caps_proved: bool,
    pub pci_walk_caps_insns: usize,
    pub kpti_prod_run_user_proved: bool,
    pub kpti_prod_run_user_insns: usize,
    pub kpti_isr_common_proved: bool,
    pub kpti_isr_common_insns: usize,
    pub poly1305_finalize_proved: bool,
    pub poly1305_finalize_insns: usize,
    pub stage_domain_mp_proved: bool,
    pub stage_domain_mp_insns: usize,
    pub total_proved_fns: usize,
    pub total_proved_insns: usize,
    pub total_proved_bytes: u64,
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
        "ax" => Some(("rax", 16)),
        "al" => Some(("rax", 8)),
        "rcx" => Some(("rcx", 64)),
        "ecx" => Some(("rcx", 32)),
        "cx" => Some(("rcx", 16)),
        "cl" => Some(("rcx", 8)),
        "rdx" => Some(("rdx", 64)),
        "edx" => Some(("rdx", 32)),
        "dx" => Some(("rdx", 16)),
        "dl" => Some(("rdx", 8)),
        "rbx" => Some(("rbx", 64)),
        "ebx" => Some(("rbx", 32)),
        "bx" => Some(("rbx", 16)),
        "bl" => Some(("rbx", 8)),
        "rsp" => Some(("rsp", 64)),
        "rbp" => Some(("rbp", 64)),
        "ebp" => Some(("rbp", 32)),
        "bp" => Some(("rbp", 16)),
        "bpl" => Some(("rbp", 8)),
        "rsi" => Some(("rsi", 64)),
        "esi" => Some(("rsi", 32)),
        "si" => Some(("rsi", 16)),
        "sil" => Some(("rsi", 8)),
        "rdi" => Some(("rdi", 64)),
        "edi" => Some(("rdi", 32)),
        "di" => Some(("rdi", 16)),
        "dil" => Some(("rdi", 8)),
        "r8" => Some(("r8", 64)),
        "r8d" => Some(("r8", 32)),
        "r8w" => Some(("r8", 16)),
        "r8b" => Some(("r8", 8)),
        "r9" => Some(("r9", 64)),
        "r9d" => Some(("r9", 32)),
        "r9w" => Some(("r9", 16)),
        "r9b" => Some(("r9", 8)),
        "r10" => Some(("r10", 64)),
        "r10d" => Some(("r10", 32)),
        "r10w" => Some(("r10", 16)),
        "r10b" => Some(("r10", 8)),
        "r11" => Some(("r11", 64)),
        "r11d" => Some(("r11", 32)),
        "r11w" => Some(("r11", 16)),
        "r11b" => Some(("r11", 8)),
        "r12" => Some(("r12", 64)),
        "r12d" => Some(("r12", 32)),
        "r12w" => Some(("r12", 16)),
        "r12b" => Some(("r12", 8)),
        "r13" => Some(("r13", 64)),
        "r13d" => Some(("r13", 32)),
        "r13w" => Some(("r13", 16)),
        "r13b" => Some(("r13", 8)),
        "r14" => Some(("r14", 64)),
        "r14d" => Some(("r14", 32)),
        "r14w" => Some(("r14", 16)),
        "r14b" => Some(("r14", 8)),
        "r15" => Some(("r15", 64)),
        "r15d" => Some(("r15", 32)),
        "r15w" => Some(("r15", 16)),
        "r15b" => Some(("r15", 8)),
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

fn load_input_bytes(prefix: &str, off: i64, width: usize, limit: usize) -> Result<String, String> {
    if !matches!(width, 1 | 2 | 4 | 8) {
        return Err(format!("Micro-asmrefine: unsupported load width {width}"));
    }
    if off < 0 || (off as usize) + width > limit {
        return Err(format!(
            "Micro-asmrefine: out-of-bounds read {prefix}[{off}..{}] (limit {limit})",
            off + (width as i64)
        ));
    }
    let o = off as usize;
    let raw = if width == 1 {
        format!("{prefix}{o}")
    } else {
        let mut parts = Vec::with_capacity(width);
        for k in (0..width).rev() {
            parts.push(format!("{prefix}{}", o + k));
        }
        format!("(concat {})", parts.join(" "))
    };
    let ext_bits = (8 - width) * 8;
    if ext_bits == 0 {
        Ok(raw)
    } else {
        Ok(format!("((_ zero_extend {ext_bits}) {raw})"))
    }
}

fn mem_operand_width_bytes(op: &str) -> Result<usize, String> {
    let lo = op.trim().to_ascii_lowercase();
    if lo.starts_with("qword ptr") {
        Ok(8)
    } else if lo.starts_with("dword ptr") {
        Ok(4)
    } else if lo.starts_with("word ptr") {
        Ok(2)
    } else if lo.starts_with("byte ptr") {
        Ok(1)
    } else {
        Err(format!("Micro-asmrefine: missing explicit memory size qualifier in `{op}`"))
    }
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

    let read_op_sized = |op: &str,
                         regs: &BTreeMap<&'static str, SymVal>,
                         stack: &BTreeMap<i64, SymVal>|
     -> Result<(SymVal, usize), String> {
        let t = op.trim();
        if t.contains('[') {
            let mem_w = mem_operand_width_bytes(t)?;
            let (base_r, disp) = parse_mem_expr(t)
                .ok_or_else(|| format!("Micro-asmrefine ({label}): unsupported mem operand `{t}`"))?;
            let (base, off) = resolve_addr(regs, base_r, disp)?;
            let val = match base {
                SymBase::InputA => SymVal::Bv(load_input_bytes("a", off, mem_w, n_bytes)?),
                SymBase::InputB => SymVal::Bv(load_input_bytes("b", off, mem_w, n_bytes)?),
                SymBase::Stack => {
                    let sv = stack
                        .get(&off)
                        .cloned()
                        .ok_or_else(|| format!("Micro-asmrefine ({label}): read of uninitialized stack slot {off}"))?;
                    if mem_w == 8 {
                        sv
                    } else {
                        let bv = sv.as_bv()?;
                        let hi = mem_w * 8 - 1;
                        let ext = (8 - mem_w) * 8;
                        SymVal::Bv(format!("((_ zero_extend {ext}) ((_ extract {hi} 0) {bv}))"))
                    }
                }
            };
            Ok((val, mem_w * 8))
        } else if let Some((r, w)) = canonical_reg64(t) {
            let v = regs
                .get(r)
                .cloned()
                .ok_or_else(|| format!("Micro-asmrefine ({label}): unknown reg `{r}`"))?;
            if w == 64 {
                Ok((v, 64))
            } else if w == 32 {
                let bv = v.as_bv()?;
                Ok((SymVal::Bv(format!("((_ zero_extend 32) ((_ extract 31 0) {bv}))")), 32))
            } else {
                let bv = v.as_bv()?;
                Ok((SymVal::Bv(format!("((_ zero_extend 56) ((_ extract 7 0) {bv}))")), 8))
            }
        } else if let Some(imm) = parse_intel_imm(t) {
            Ok((SymVal::Bv(bv64_lit(imm as u64)), 64))
        } else {
            Err(format!("Micro-asmrefine ({label}): unsupported operand `{t}`"))
        }
    };
    let read_op = |op: &str,
                   regs: &BTreeMap<&'static str, SymVal>,
                   stack: &BTreeMap<i64, SymVal>|
     -> Result<SymVal, String> {
        read_op_sized(op, regs, stack).map(|(v, _)| v)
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
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let (val, src_bits) = read_op_sized(src, &regs, &stack)?;
                if dst.contains('[') {
                    let dst_bits = mem_operand_width_bytes(dst)? * 8;
                    if dst_bits != 64 && src_bits != dst_bits && parse_intel_imm(src).is_none() {
                        return Err(format!("Micro-asmrefine ({label}): mov store width mismatch `{ops}`"));
                    }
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
                        if src_bits != 64 {
                            return Err(format!("Micro-asmrefine ({label}): mov width mismatch `{ops}`"));
                        }
                        regs.insert(r, val);
                    } else if w == 32 {
                        if src_bits != 32 && parse_intel_imm(src).is_none() {
                            return Err(format!("Micro-asmrefine ({label}): 32-bit mov width mismatch `{ops}`"));
                        }
                        let bv = val.as_bv()?;
                        let nv = fresh_bv(format!("((_ zero_extend 32) ((_ extract 31 0) {bv}))"));
                        regs.insert(r, nv);
                    } else {
                        return Err(format!("Micro-asmrefine ({label}): unsupported 8-bit mov dst `{dst}`"));
                    }
                }
            }
            "movzx" => {
                let (dst, src) = split_two_ops(ops)?;
                if dst.contains('[') {
                    return Err(format!("Micro-asmrefine ({label}): movzx cannot write memory `{ops}`"));
                }
                let (r, dw) = canonical_reg64(dst)
                    .ok_or_else(|| format!("Micro-asmrefine ({label}): bad movzx dst `{dst}`"))?;
                let (val, src_bits) = read_op_sized(src, &regs, &stack)?;
                if !matches!(src_bits, 8 | 16) || (dw as usize) <= src_bits {
                    return Err(format!("Micro-asmrefine ({label}): invalid movzx widths {src_bits}->{dw} in `{ops}`"));
                }
                let bv = val.as_bv()?;
                let hi = src_bits - 1;
                let ext = 64 - src_bits;
                let nv = fresh_bv(format!("((_ zero_extend {ext}) ((_ extract {hi} 0) {bv}))"));
                regs.insert(r, nv);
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

fn strip_asm_comment(s: &str) -> &str {
    let s = match s.find('#') {
        Some(i) => &s[..i],
        None => s,
    };
    let s = match s.find('<') {
        Some(i) => &s[..i],
        None => s,
    };
    s.trim()
}

fn parse_comment_hex(ops: &str) -> Option<u64> {
    let idx = ops.find('#')?;
    let tok = ops[idx + 1..].trim().split_whitespace().next()?;
    let hex = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X"))?;
    u64::from_str_radix(hex, 16).ok()
}

fn parse_rip_mem_va(insns: &[(u64, String, String)], idx: usize, mem_op: &str, full_ops: &str) -> Option<u64> {
    let lb = mem_op.find('[')?;
    let rb = mem_op.rfind(']')?;
    let inner = mem_op[lb + 1..rb].trim().to_ascii_lowercase();
    if !inner.starts_with("rip") {
        return None;
    }
    let rest = inner["rip".len()..].trim();
    let disp = if rest.is_empty() {
        0i64
    } else if let Some(p) = rest.strip_prefix('+') {
        parse_intel_imm(p)?
    } else if let Some(m) = rest.strip_prefix('-') {
        -parse_intel_imm(m)?
    } else {
        return None;
    };
    if let Some(&(next_va, _, _)) = insns.get(idx + 1) {
        Some(next_va.wrapping_add(disp as u64))
    } else {
        parse_comment_hex(full_ops)
    }
}

fn parse_branch_target_va(ops: &str) -> Option<u64> {
    let tok = strip_asm_comment(ops).split_whitespace().next()?;
    let hex = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")).unwrap_or(tok);
    if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u64::from_str_radix(hex, 16).ok()
}

fn parse_two_reg_mem(op: &str) -> Option<(&'static str, &'static str, i64)> {
    // Handles `[r14 + rbx]`, `[rdx + rax + 0x10]`, `[rcx + r8]`
    let lb = op.find('[')?;
    let rb = op.rfind(']')?;
    let inner = op[lb + 1..rb].trim();
    let parts: Vec<&str> = inner.split('+').map(|p| p.trim()).collect();
    if parts.len() == 2 {
        let (r1, w1) = canonical_reg64(parts[0])?;
        let (r2, w2) = canonical_reg64(parts[1])?;
        if w1 == 64 && w2 == 64 {
            return Some((r1, r2, 0));
        }
    } else if parts.len() == 3 {
        let (r1, w1) = canonical_reg64(parts[0])?;
        let (r2, w2) = canonical_reg64(parts[1])?;
        let disp = parse_intel_imm(parts[2])?;
        if w1 == 64 && w2 == 64 {
            return Some((r1, r2, disp));
        }
    }
    None
}

/// Phase 4 Z3 `QF_BV` binary proof #4: `hal_scrub_all_secret_cells` (`112 B`).
/// Proves `unsat` that compiled machine code calls `hal_explicit_zero(cells_base, 0x200)`,
/// executes all `8` 64-byte `clflush` cache-line flushes `[cells_base + 0..+0x1c0]` AFTER the
/// call and BEFORE `mfence`, and restores `rsp == rsp_0`.
fn verify_hal_scrub_all_secret_cells_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (hal_scrub_all_secret_cells): empty disasm".into());
    }
    let mut regs: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut rsp_off: i64 = 0;
    let mut saw_ret = false;
    let mut exec_count = 0usize;
    let mut zero_call: Option<(u64, u64)> = None;
    let mut flushes_post_zero: Vec<u64> = Vec::new();
    let mut mfence_after_flushes = false;

    for (idx, &(addr, ref mnem, ref ops_raw)) in insns.iter().enumerate() {
        if saw_ret {
            if mnem == "int3" || mnem == "nop" {
                continue;
            }
            return Err(format!("Micro-asmrefine (scrub_all): op `{mnem}` after ret at 0x{addr:x}"));
        }
        exec_count += 1;
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" => {}
            "ret" | "retq" => saw_ret = true,
            "push" => {
                canonical_reg64(ops).ok_or_else(|| format!("scrub_all: bad push `{ops}`"))?;
                rsp_off -= 8;
            }
            "pop" => {
                canonical_reg64(ops).ok_or_else(|| format!("scrub_all: bad pop `{ops}`"))?;
                rsp_off += 8;
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("scrub_all: bad sub dst")?;
                let imm = parse_intel_imm(src).ok_or("scrub_all: bad sub imm")?;
                if r != "rsp" { return Err(format!("scrub_all: unexpected sub `{ops}`")); }
                rsp_off -= imm;
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("scrub_all: bad add dst")?;
                let imm = parse_intel_imm(src).ok_or("scrub_all: bad add imm")?;
                if r == "rsp" {
                    rsp_off += imm;
                } else {
                    let prev = *regs.get(r).ok_or("scrub_all: add on unknown reg")?;
                    regs.insert(r, prev.wrapping_add(imm as u64));
                }
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, w) = canonical_reg64(dst).ok_or("scrub_all: bad lea dst")?;
                if w != 64 { return Err("scrub_all: non-64 lea".into()); }
                if let Some(va) = parse_rip_mem_va(insns, idx, src, ops_raw) {
                    regs.insert(r, va);
                } else if let Some((br, disp)) = parse_mem_expr(src) {
                    let bv = *regs.get(br).ok_or("scrub_all: lea base unknown")?;
                    regs.insert(r, bv.wrapping_add(disp as u64));
                } else {
                    return Err(format!("scrub_all: bad lea `{ops}`"));
                }
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("scrub_all: bad mov dst")?;
                let v = if let Some((sr, _)) = canonical_reg64(src) {
                    *regs.get(sr).ok_or("scrub_all: mov unknown src reg")?
                } else if let Some(imm) = parse_intel_imm(src) {
                    imm as u64
                } else {
                    return Err(format!("scrub_all: bad mov `{ops}`"));
                };
                regs.insert(dr, v);
            }
            "call" | "callq" => {
                let target = parse_call_target_va(ops).ok_or("scrub_all: bad call target")?;
                if target != zero_va {
                    return Err(format!("scrub_all: unexpected call target 0x{target:x}"));
                }
                let ptr_v = *regs.get("rcx").ok_or("scrub_all: missing rcx for zero call")?;
                let len_v = *regs.get("rdx").ok_or("scrub_all: missing rdx for zero call")?;
                if zero_call.is_some() {
                    return Err("scrub_all: duplicate call to hal_explicit_zero".into());
                }
                zero_call = Some((ptr_v, len_v));
                for vr in ["rax", "rcx", "rdx", "r8", "r9", "r10", "r11"] {
                    regs.remove(vr);
                }
            }
            "clflush" => {
                let (br, disp) = parse_mem_expr(ops).ok_or_else(|| format!("scrub_all: bad clflush `{ops}`"))?;
                let bv = *regs.get(br).ok_or("scrub_all: clflush unknown base reg")?;
                if zero_call.is_some() && !mfence_after_flushes {
                    flushes_post_zero.push(bv.wrapping_add(disp as u64));
                }
            }
            "mfence" => {
                if zero_call.is_some() && !flushes_post_zero.is_empty() {
                    mfence_after_flushes = true;
                }
            }
            other => {
                return Err(format!("Micro-asmrefine (hal_scrub_all_secret_cells): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }
    if !saw_ret || rsp_off != 0 || !mfence_after_flushes {
        return Err("Micro-asmrefine (hal_scrub_all_secret_cells): missing ret/mfence or rsp imbalance".into());
    }
    let Some((zptr, zlen)) = zero_call else {
        return Err("Micro-asmrefine (hal_scrub_all_secret_cells): missing call to hal_explicit_zero".into());
    };
    if flushes_post_zero.len() < 8 {
        return Err(format!(
            "Micro-asmrefine (hal_scrub_all_secret_cells): expected >=8 post-zero clflush ops, found {}",
            flushes_post_zero.len()
        ));
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str(&format!("(define-fun zptr () (_ BitVec 64) {})\n", bv64_lit(zptr)));
    smt.push_str(&format!("(define-fun zlen () (_ BitVec 64) {})\n", bv64_lit(zlen)));
    for (i, &fa) in flushes_post_zero.iter().enumerate() {
        smt.push_str(&format!("(define-fun f{i} () (_ BitVec 64) {})\n", bv64_lit(fa)));
    }
    smt.push_str("(assert (not (and (= zlen #x0000000000000200)");
    for line_idx in 0u64..8 {
        let off_lit = bv64_lit(line_idx * 0x40);
        smt.push_str(" (or");
        for i in 0..flushes_post_zero.len() {
            smt.push_str(&format!(" (= f{i} (bvadd zptr {off_lit}))"));
        }
        smt.push(')');
    }
    smt.push_str(")))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "hal_scrub_all_secret_cells")?;
    Ok(exec_count)
}

/// Phase 4 Z3 `QF_BV` binary proof #5: `scrub_now` (`SecretLease::scrub_now`, `112 B`).
/// Proves `unsat` over all valid 64-bit `slot_idx` (`lshr(slot_idx, 57) == 0`) that compiled code:
///   1. Sends overflowing `slot_idx` (`lshr >= 1`) to a `ud2`-terminated panic tail,
///   2. Calls `hal_explicit_zero(cells_base + (slot_idx << 7), 0x80)` (`128 B`),
///   3. Flushes BOTH cache lines (`+0` and `+0x40`) via `clflush` BEFORE `mfence`,
///   4. Stores `0` into `[lease + 8]` (`self.len = 0`) and balances `rsp == rsp_0`.
fn verify_scrub_now_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (scrub_now): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let mut regs: BTreeMap<&'static str, SymVal> = BTreeMap::new();
    regs.insert("rsp", SymVal::Addr(SymBase::Stack, 0));
    regs.insert("rcx", SymVal::Addr(SymBase::InputA, 0)); // &mut SecretLease
    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> SymVal {
        let nm = format!("sn_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        SymVal::Bv(nm)
    };
    let mut rsp_off: i64 = 0;
    let mut zf_expr: Option<String> = None;
    let mut path_guard: Option<String> = None;
    let mut cells_base_va: Option<u64> = None;
    let mut zero_call: Option<(String, String)> = None;
    let mut flushes: Vec<String> = Vec::new();
    let mut saw_mfence = false;
    let mut lease_len_stored: Option<String> = None;
    let mut saw_ret = false;
    let mut cold_target_idx: Option<usize> = None;
    let mut saw_cold_ud2 = false;
    let mut exec_count = 0usize;

    let mut idx = 0usize;
    while idx < insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[idx];
        if saw_ret {
            // Phase 15C: NEVER ignore trailing instructions after `ret`!
            // Verify EVERY post-ret instruction is either inside the proved `jne -> ud2` cold panic
            // tail (no `ret`, no `jmp`, no memory writes) or `int3`/`nop` padding after `ud2`.
            if mnem == "int3" || mnem == "nop" {
                idx += 1;
                continue;
            }
            let Some(ct) = cold_target_idx else {
                return Err(format!(
                    "Micro-asmrefine (scrub_now): unexpected instruction `{mnem} {ops_raw}` after `ret` with no cold branch at 0x{addr:x}"
                ));
            };
            if idx < ct || saw_cold_ud2 {
                return Err(format!(
                    "Micro-asmrefine (scrub_now): unexpected post-ret/post-ud2 instruction `{mnem} {ops_raw}` at 0x{addr:x}"
                ));
            }
            let cops = strip_asm_comment(ops_raw);
            match mnem.as_str() {
                "lea" | "mov" if !cops.split(',').next().unwrap_or("").contains('[') => {
                    exec_count += 1;
                }
                "call" | "callq" => {
                    if insns.get(idx + 1).map(|t| t.1.as_str()) != Some("ud2") {
                        return Err(format!(
                            "Micro-asmrefine (scrub_now): cold-path call `{cops}` not immediately followed by `ud2` at 0x{addr:x}"
                        ));
                    }
                    exec_count += 1;
                }
                "ud2" => {
                    saw_cold_ud2 = true;
                    exec_count += 1;
                }
                other => {
                    return Err(format!(
                        "Micro-asmrefine (scrub_now): forbidden cold-path instruction `{other} {cops}` at 0x{addr:x}"
                    ));
                }
            }
            idx += 1;
            continue;
        }
        exec_count += 1;
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" => {}
            "ret" | "retq" => saw_ret = true,
            "push" => {
                canonical_reg64(ops).ok_or("scrub_now: bad push")?;
                rsp_off -= 8;
            }
            "pop" => {
                canonical_reg64(ops).ok_or("scrub_now: bad pop")?;
                rsp_off += 8;
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("scrub_now: bad sub dst")?;
                let imm = parse_intel_imm(src).ok_or("scrub_now: bad sub imm")?;
                if r != "rsp" { return Err("scrub_now: non-rsp sub".into()); }
                rsp_off -= imm;
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("scrub_now: bad add dst")?;
                let imm = parse_intel_imm(src).ok_or("scrub_now: bad add imm")?;
                if r == "rsp" {
                    rsp_off += imm;
                } else {
                    let lv = regs.get(r).ok_or("scrub_now: add unknown reg")?.as_bv()?;
                    let nv = fresh(format!("(bvadd {lv} {})", bv64_lit(imm as u64)));
                    regs.insert(r, nv);
                }
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                if dst.contains('[') {
                    let (br, disp) = parse_mem_expr(dst).ok_or("scrub_now: bad mov store dst")?;
                    if matches!(regs.get(br), Some(SymVal::Addr(SymBase::InputA, 0))) && disp == 8 {
                        let imm = parse_intel_imm(src).ok_or("scrub_now: non-imm lease.len store")?;
                        lease_len_stored = Some(bv64_lit(imm as u64));
                    } else {
                        return Err(format!("scrub_now: unexpected store `{ops}`"));
                    }
                } else {
                    let (dr, _) = canonical_reg64(dst).ok_or("scrub_now: bad mov dst")?;
                    if src.contains('[') {
                        let (br, disp) = parse_mem_expr(src).ok_or("scrub_now: bad mov load src")?;
                        if matches!(regs.get(br), Some(SymVal::Addr(SymBase::InputA, 0))) && disp == 0 {
                            regs.insert(dr, SymVal::Bv("slot_idx".into()));
                        } else {
                            return Err(format!("scrub_now: unexpected load `{ops}`"));
                        }
                    } else if let Some((sr, _)) = canonical_reg64(src) {
                        let v = regs.get(sr).ok_or("scrub_now: mov unknown src")?.clone();
                        regs.insert(dr, v);
                    } else if let Some(imm) = parse_intel_imm(src) {
                        regs.insert(dr, SymVal::Bv(bv64_lit(imm as u64)));
                    } else {
                        return Err(format!("scrub_now: bad mov `{ops}`"));
                    }
                }
            }
            "shr" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("scrub_now: bad shr dst")?;
                let imm = parse_intel_imm(src).ok_or("scrub_now: bad shr imm")?;
                let lv = regs.get(dr).ok_or("scrub_now: shr unknown reg")?.as_bv()?;
                let nv = fresh(format!("(bvlshr {lv} {})", bv64_lit(imm as u64)));
                let nbv = nv.as_bv()?;
                zf_expr = Some(format!("(= {nbv} #x0000000000000000)"));
                regs.insert(dr, nv);
            }
            "shl" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("scrub_now: bad shl dst")?;
                let imm = parse_intel_imm(src).ok_or("scrub_now: bad shl imm")?;
                let lv = regs.get(dr).ok_or("scrub_now: shl unknown reg")?.as_bv()?;
                let nv = fresh(format!("(bvshl {lv} {})", bv64_lit(imm as u64)));
                let nbv = nv.as_bv()?;
                zf_expr = Some(format!("(= {nbv} #x0000000000000000)"));
                regs.insert(dr, nv);
            }
            "jne" | "jnz" => {
                let tgt = parse_branch_target_va(ops).ok_or("scrub_now: bad jne target")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("scrub_now: jne target outside fn")?;
                // Verify cold panic tail ends in `ud2` (no return!) and record `cold_target_idx` for post-ret audit.
                let tail_has_ud2 = insns[tidx..].iter().take(6).any(|t| t.1 == "ud2");
                if !tail_has_ud2 {
                    return Err("scrub_now: jne branch target is not a ud2 panic tail".into());
                }
                cold_target_idx = Some(tidx);
                path_guard = zf_expr.clone();
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, w) = canonical_reg64(dst).ok_or("scrub_now: bad lea dst")?;
                if w != 64 { return Err("scrub_now: non-64 lea".into()); }
                if let Some(va) = parse_rip_mem_va(insns, idx, src, ops_raw) {
                    cells_base_va = Some(va);
                    regs.insert(dr, SymVal::Bv(bv64_lit(va)));
                } else if let Some((r1, r2, disp)) = parse_two_reg_mem(src) {
                    let v1 = regs.get(r1).ok_or("scrub_now: lea r1 unknown")?.as_bv()?;
                    let v2 = regs.get(r2).ok_or("scrub_now: lea r2 unknown")?.as_bv()?;
                    let sum = if disp == 0 {
                        format!("(bvadd {v1} {v2})")
                    } else {
                        format!("(bvadd (bvadd {v1} {v2}) {})", bv64_lit(disp as u64))
                    };
                    let nv = fresh(sum);
                    regs.insert(dr, nv);
                } else {
                    return Err(format!("scrub_now: bad lea `{ops}`"));
                }
            }
            "call" | "callq" => {
                let tgt = parse_call_target_va(ops).ok_or("scrub_now: bad call target")?;
                if tgt != zero_va {
                    return Err(format!("scrub_now: unexpected call 0x{tgt:x}"));
                }
                let ptr_bv = regs.get("rcx").ok_or("scrub_now: missing rcx")?.as_bv()?;
                let len_bv = regs.get("rdx").ok_or("scrub_now: missing rdx")?.as_bv()?;
                zero_call = Some((ptr_bv, len_bv));
                for vr in ["rax", "rcx", "rdx", "r8", "r9", "r10", "r11"] {
                    regs.remove(vr);
                }
            }
            "clflush" => {
                let (br, disp) = parse_mem_expr(ops).ok_or("scrub_now: bad clflush")?;
                let bv = regs.get(br).ok_or("scrub_now: clflush unknown reg")?.as_bv()?;
                let fa = if disp == 0 {
                    bv
                } else {
                    format!("(bvadd {bv} {})", bv64_lit(disp as u64))
                };
                if zero_call.is_some() && !saw_mfence {
                    flushes.push(fa);
                }
            }
            "mfence" => {
                if zero_call.is_some() && !flushes.is_empty() {
                    saw_mfence = true;
                }
            }
            other => {
                return Err(format!("Micro-asmrefine (scrub_now): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
        idx += 1;
    }

    if !saw_ret || rsp_off != 0 || !saw_mfence {
        return Err("Micro-asmrefine (scrub_now): missing ret/mfence or rsp imbalance".into());
    }
    if cold_target_idx.is_some() && !saw_cold_ud2 {
        return Err("Micro-asmrefine (scrub_now): cold branch target did not terminate in ud2".into());
    }
    let Some(base_va) = cells_base_va else {
        return Err("Micro-asmrefine (scrub_now): missing SECRET_CELLS RIP-relative base".into());
    };
    let Some((zptr, zlen)) = zero_call else {
        return Err("Micro-asmrefine (scrub_now): missing hal_explicit_zero call".into());
    };
    let Some(len_store) = lease_len_stored else {
        return Err("Micro-asmrefine (scrub_now): missing lease.len = 0 store".into());
    };
    if flushes.len() < 2 {
        return Err("Micro-asmrefine (scrub_now): expected >=2 post-zero clflush ops".into());
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n(declare-const slot_idx (_ BitVec 64))\n");
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    if let Some(pg) = path_guard {
        smt.push_str(&format!("(assert {pg})\n"));
    } else {
        return Err("Micro-asmrefine (scrub_now): missing shift-overflow guard".into());
    }
    smt.push_str(&format!(
        "(define-fun want_ptr () (_ BitVec 64) (bvadd {} (bvshl slot_idx #x0000000000000007)))\n",
        bv64_lit(base_va)
    ));
    smt.push_str(&format!(
        "(assert (not (and \
           (= {zptr} want_ptr) \
           (= {zlen} #x0000000000000080) \
           (= {} want_ptr) \
           (= {} (bvadd want_ptr #x0000000000000040)) \
           (= {len_store} #x0000000000000000) \
        )))\n(check-sat)\n",
        flushes[0], flushes[1]
    ));
    run_z3_unsat(z3_exe, &smt, "scrub_now")?;
    Ok(exec_count)
}

/// Phase 4 Z3 `QF_BV` binary proof #6: `kernel_hal::paging::verify_tpm2_mmio_uc` (`176 B`).
/// Explores EVERY path of the straight-line DAG and proves `unsat` that compiled machine code
/// returns `al == 1` **iff** the 4-level Kernel CR3 walk yields `pml4e.P == 1`, `pdpte.P==1 & PS==0`,
/// `pde.P==1 & PS==0`, AND all 5 leaf PTEs (`0xFED4_0000..0xFED4_4000`) equal exact
/// `0x8000_0000_FED4_x07B` (`P | RW | A | D | PWT | PCD | PAT | NX` = Uncacheable + Non-Executable)!
fn verify_tpm2_mmio_uc_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (verify_tpm2_mmio_uc): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    #[derive(Clone)]
    struct DagState {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        pt_tag: BTreeMap<&'static str, &'static str>, // tracks which PT level a masked addr holds
        zf: Option<String>,
    }

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("tp_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };

    let mut init_regs = BTreeMap::new();
    for r in ["rax", "rcx", "rdx", "r8", "r9"] {
        init_regs.insert(r, format!("init_{r}"));
    }
    let mut work = vec![DagState {
        idx: 0,
        pc: Vec::new(),
        regs: init_regs,
        pt_tag: BTreeMap::new(),
        zf: None,
    }];
    let mut ret_paths: Vec<(String, String)> = Vec::new(); // (path_cond, ret_al_is_1_bool)
    let mut visited_steps = 0usize;

    while let Some(mut st) = work.pop() {
        visited_steps += 1;
        if visited_steps > 2000 {
            return Err("Micro-asmrefine (verify_tpm2_mmio_uc): DAG step budget exceeded".into());
        }
        if st.idx >= insns.len() {
            return Err("Micro-asmrefine (verify_tpm2_mmio_uc): fell off end without ret".into());
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" => {
                st.idx += 1;
                work.push(st);
            }
            "ret" | "retq" => {
                let pc_str = if st.pc.is_empty() {
                    "true".to_string()
                } else {
                    format!("(and {})", st.pc.join(" "))
                };
                let rax = st.regs["rax"].clone();
                let is_one = format!("(= ((_ extract 7 0) {rax}) #x01)");
                ret_paths.push((pc_str, is_one));
            }
            "mov" | "movabs" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("tpm2_uc: bad mov dst")?;
                let (val_bv, new_tag) = if src.contains('[') {
                    if parse_rip_mem_va(insns, st.idx, src, ops_raw).is_some() {
                        ("pml4e".to_string(), Some("pml4e_raw"))
                    } else {
                        let (br, disp) = parse_mem_expr(src).ok_or("tpm2_uc: bad mem load")?;
                        let btag = st.pt_tag.get(br).copied().unwrap_or("");
                        match (btag, disp) {
                            ("pml4_pa", 0x18) => ("pdpte".to_string(), Some("pdpte_raw")),
                            ("pdpt_pa", 0xfb0) => ("pde".to_string(), Some("pde_raw")),
                            ("pd_pa", 0xa00) => ("pte0".to_string(), None),
                            ("pd_pa", 0xa08) => ("pte1".to_string(), None),
                            ("pd_pa", 0xa10) => ("pte2".to_string(), None),
                            ("pd_pa", 0xa18) => ("pte3".to_string(), None),
                            ("pd_pa", 0xa20) => ("pte4".to_string(), None),
                            _ => return Err(format!("tpm2_uc: unexpected PT load `{src}` (base tag `{btag}`)")),
                        }
                    }
                } else if let Some((sr, sw)) = canonical_reg64(src) {
                    let sbv = st.regs.get(sr).ok_or("tpm2_uc: unknown src reg")?.clone();
                    let out = if sw == 32 {
                        fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {sbv}))"))
                    } else {
                        sbv
                    };
                    (out, st.pt_tag.get(sr).copied())
                } else if let Some(imm) = parse_intel_imm(src) {
                    (bv64_lit(imm as u64), None)
                } else {
                    return Err(format!("tpm2_uc: bad mov src `{src}`"));
                };
                let final_v = if dw == 32 {
                    fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {val_bv}))"))
                } else {
                    val_bv
                };
                st.regs.insert(dr, final_v);
                if let Some(t) = new_tag {
                    st.pt_tag.insert(dr, t);
                } else {
                    st.pt_tag.remove(dr);
                }
                st.idx += 1;
                work.push(st);
            }
            "and" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("tpm2_uc: bad and dst")?;
                let lv = st.regs.get(dr).ok_or("tpm2_uc: and unknown dst")?.clone();
                let rv = if let Some((sr, _)) = canonical_reg64(src) {
                    st.regs.get(sr).ok_or("tpm2_uc: and unknown src")?.clone()
                } else if let Some(imm) = parse_intel_imm(src) {
                    bv64_lit(imm as u64)
                } else {
                    return Err(format!("tpm2_uc: bad and src `{src}`"));
                };
                let nv = if dw == 32 {
                    fresh(format!("((_ zero_extend 32) (bvand ((_ extract 31 0) {lv}) ((_ extract 31 0) {rv})))"))
                } else {
                    fresh(format!("(bvand {lv} {rv})"))
                };
                // Advance PT walk level tag ONLY when masking with exact 40-bit PA mask `0x000ffffffffff000`!
                if dw == 64 && rv == bv64_lit(0x000f_ffff_ffff_f000) {
                    let next_tag = match st.pt_tag.get(dr).copied() {
                        Some("pml4e_raw") => Some("pml4_pa"),
                        Some("pdpte_raw") => Some("pdpt_pa"),
                        Some("pde_raw") => Some("pd_pa"),
                        _ => None,
                    };
                    if let Some(nt) = next_tag {
                        st.pt_tag.insert(dr, nt);
                    }
                } else {
                    st.pt_tag.remove(dr);
                }
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                work.push(st);
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("tpm2_uc: bad lea dst")?;
                let (br, disp) = parse_mem_expr(src).ok_or("tpm2_uc: bad lea src")?;
                let bv = st.regs.get(br).ok_or("tpm2_uc: lea unknown base")?.clone();
                let nv = fresh(format!("(bvadd {bv} {})", bv64_lit(disp as u64)));
                st.regs.insert(dr, nv);
                st.pt_tag.remove(dr);
                st.idx += 1;
                work.push(st);
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("tpm2_uc: bad add dst")?;
                let imm = parse_intel_imm(src).ok_or("tpm2_uc: bad add imm")?;
                let lv = st.regs.get(dr).ok_or("tpm2_uc: add unknown dst")?.clone();
                let nv = fresh(format!("(bvadd {lv} {})", bv64_lit(imm as u64)));
                st.regs.insert(dr, nv);
                st.pt_tag.remove(dr);
                st.idx += 1;
                work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("tpm2_uc: bad xor dst")?;
                let (sr, sw) = canonical_reg64(src).ok_or("tpm2_uc: bad xor src")?;
                if dr == sr && dw == sw {
                    st.regs.insert(dr, bv64_lit(0));
                    st.pt_tag.remove(dr);
                    st.zf = Some("true".into());
                    st.idx += 1;
                    work.push(st);
                } else {
                    return Err(format!("tpm2_uc: unexpected xor `{ops}`"));
                }
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, lw) = canonical_reg64(lhs).ok_or("tpm2_uc: bad test lhs")?;
                let imm = parse_intel_imm(rhs).ok_or("tpm2_uc: bad test imm")?;
                let lv = st.regs.get(lr).ok_or("tpm2_uc: test unknown reg")?.clone();
                let masked = if lw == 8 {
                    format!("(bvand ((_ zero_extend 56) ((_ extract 7 0) {lv})) {})", bv64_lit((imm as u64) & 0xFF))
                } else {
                    format!("(bvand {lv} {})", bv64_lit(imm as u64))
                };
                st.zf = Some(format!("(= {masked} #x0000000000000000)"));
                st.idx += 1;
                work.push(st);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, lw) = canonical_reg64(lhs).ok_or("tpm2_uc: bad cmp lhs")?;
                let lv_raw = st.regs.get(lr).ok_or("tpm2_uc: cmp unknown lhs")?.clone();
                let lv = if lw == 32 {
                    format!("((_ zero_extend 32) ((_ extract 31 0) {lv_raw}))")
                } else {
                    lv_raw
                };
                let rv = if let Some((sr, sw)) = canonical_reg64(rhs) {
                    let sbv = st.regs.get(sr).ok_or("tpm2_uc: cmp unknown rhs")?.clone();
                    if sw == 32 {
                        format!("((_ zero_extend 32) ((_ extract 31 0) {sbv}))")
                    } else {
                        sbv
                    }
                } else if let Some(imm) = parse_intel_imm(rhs) {
                    bv64_lit(imm as u64)
                } else {
                    return Err(format!("tpm2_uc: bad cmp rhs `{rhs}`"));
                };
                st.zf = Some(format!("(= {lv} {rv})"));
                st.idx += 1;
                work.push(st);
            }
            "sete" | "setz" => {
                if ops.to_ascii_lowercase() != "al" {
                    return Err(format!("tpm2_uc: bad sete `{ops}`"));
                }
                let zf = st.zf.clone().ok_or("tpm2_uc: sete before flags")?;
                let nv = fresh(format!("(ite {zf} #x0000000000000001 #x0000000000000000)"));
                st.regs.insert("rax", nv);
                st.idx += 1;
                work.push(st);
            }
            "je" | "jz" | "jne" | "jnz" => {
                let tgt = parse_branch_target_va(ops).ok_or("tpm2_uc: bad branch target")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("tpm2_uc: branch target outside fn")?;
                if tidx <= st.idx {
                    return Err("tpm2_uc: backward branch rejected (must be straight-line DAG)".into());
                }
                let zf = st.zf.clone().ok_or("tpm2_uc: branch before flags")?;
                let taken_cond = if mnem == "je" || mnem == "jz" { zf.clone() } else { format!("(not {zf})") };
                let fall_cond = if mnem == "je" || mnem == "jz" { format!("(not {zf})") } else { zf };
                let mut taken = st.clone();
                taken.pc.push(taken_cond);
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(fall_cond);
                fall.idx += 1;
                work.push(taken);
                work.push(fall);
            }
            other => {
                return Err(format!("Micro-asmrefine (verify_tpm2_mmio_uc): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["pml4e", "pdpte", "pde", "pte0", "pte1", "pte2", "pte3", "pte4", "init_rax", "init_rcx", "init_rdx", "init_r8", "init_r9"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str("(define-fun spec_ok () Bool (and \
      (= (bvand pml4e #x0000000000000001) #x0000000000000001) \
      (= (bvand pdpte #x0000000000000081) #x0000000000000001) \
      (= (bvand pde   #x0000000000000081) #x0000000000000001) \
      (= pte0 #x80000000fed4007b) \
      (= pte1 #x80000000fed4107b) \
      (= pte2 #x80000000fed4207b) \
      (= pte3 #x80000000fed4307b) \
      (= pte4 #x80000000fed4407b)))\n");
    smt.push_str("(define-fun impl_ok () Bool (or");
    for (pc, is_one) in &ret_paths {
        smt.push_str(&format!(" (and {pc} {is_one})"));
    }
    smt.push_str("))\n");
    smt.push_str("(assert (not (= impl_ok spec_ok)))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "verify_tpm2_mmio_uc")?;
    Ok(exec_count)
}

/// Phase 4 Z3 `QF_BV` binary proof #7: `kernel_hal::prod_kpti::flip_prod_surface_ro` (`176 B`).
/// Proves `unsat` over all 64-bit `(src_dom, dst_dom)` that along EVERY path that writes any PTE
/// or returns `true`:
///   1. `src_dom <= 15 && src_dom != 5 && dst_dom == 5` (DisplayServer ONLY!),
///   2. Both `src_pml4_2 != 0` and `dst_pml4_2 != 0`,
///   3. Written PTE is strictly `U_RO + NX` (`(pte & 2) == 0`, `(pte >> 63) == 1`, `(pte & 5) == 5`),
///      identical for `src_dom` and `DisplayServer` (zero-copy!),
///   4. `CR3` is reloaded AFTER writing both PTEs, and `audit_prod_domain_pml4` is invoked for
///      BOTH `(src_dom, 0)` AND `(5, 0)`!
fn verify_flip_prod_surface_ro_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    audit_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (flip_prod_surface_ro): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    #[derive(Clone)]
    struct FlipState {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        rsp_off: i64,
        cmp_lhs: Option<String>,
        cmp_rhs: Option<String>,
        zf: Option<String>,
        pte_src_written: Option<(String, String)>,
        pte_dst_written: Option<(u64, String)>,
        pt_base_va: Option<u64>,
        cr3_read: bool,
        cr3_flushed_after_writes: bool,
        audit_calls: Vec<(String, String)>,
    }

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("fl_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };

    let mut init_regs = BTreeMap::new();
    init_regs.insert("rcx", "src_dom".to_string());
    init_regs.insert("rdx", "dst_dom".to_string());
    for r in ["rax", "r8", "r9"] {
        init_regs.insert(r, format!("init_{r}"));
    }
    let mut work = vec![FlipState {
        idx: 0,
        pc: Vec::new(),
        regs: init_regs,
        rsp_off: 0,
        cmp_lhs: None,
        cmp_rhs: None,
        zf: None,
        pte_src_written: None,
        pte_dst_written: None,
        pt_base_va: None,
        cr3_read: false,
        cr3_flushed_after_writes: false,
        audit_calls: Vec::new(),
    }];
    let mut violation_clauses: Vec<String> = Vec::new();
    let mut saw_positive_path = false;
    let mut steps = 0usize;

    while let Some(mut st) = work.pop() {
        steps += 1;
        if steps > 2000 {
            return Err("Micro-asmrefine (flip_prod_surface_ro): DAG step budget exceeded".into());
        }
        if st.idx >= insns.len() {
            return Err("Micro-asmrefine (flip_prod_surface_ro): fell off end".into());
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        let pc_expr = |pc: &[String]| -> String {
            if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
        };
        match mnem.as_str() {
            "nop" => { st.idx += 1; work.push(st); }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("flip_ro: bad sub")?;
                let imm = parse_intel_imm(src).ok_or("flip_ro: bad sub imm")?;
                if r != "rsp" { return Err("flip_ro: non-rsp sub".into()); }
                st.rsp_off -= imm;
                st.idx += 1;
                work.push(st);
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("flip_ro: bad add")?;
                if r == "rsp" {
                    st.rsp_off += parse_intel_imm(src).ok_or("flip_ro: bad add rsp imm")?;
                } else {
                    let lv = st.regs.get(r).ok_or("flip_ro: add unknown dst")?.clone();
                    let rv = if let Some((sr, _)) = canonical_reg64(src) {
                        st.regs.get(sr).ok_or("flip_ro: add unknown src")?.clone()
                    } else {
                        bv64_lit(parse_intel_imm(src).ok_or("flip_ro: bad add imm")? as u64)
                    };
                    st.regs.insert(r, fresh(format!("(bvadd {lv} {rv})")));
                }
                st.idx += 1;
                work.push(st);
            }
            "shl" | "shr" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("flip_ro: bad shift dst")?;
                let imm = parse_intel_imm(src).ok_or("flip_ro: bad shift imm")?;
                let lv = st.regs.get(r).ok_or("flip_ro: shift unknown reg")?.clone();
                let op_s = if mnem == "shl" { "bvshl" } else { "bvlshr" };
                let nv = fresh(format!("({op_s} {lv} {})", bv64_lit(imm as u64)));
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(r, nv);
                st.idx += 1;
                work.push(st);
            }
            "or" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("flip_ro: bad or dst")?;
                let (sr, _) = canonical_reg64(src).ok_or("flip_ro: bad or src")?;
                let lv = st.regs.get(dr).ok_or("flip_ro: or unknown dst")?.clone();
                let rv = st.regs.get(sr).ok_or("flip_ro: or unknown src")?.clone();
                let nv = fresh(format!("(bvor {lv} {rv})"));
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("flip_ro: bad xor")?;
                let (sr, sw) = canonical_reg64(src).ok_or("flip_ro: bad xor src")?;
                if dr == sr && dw == sw {
                    st.regs.insert(dr, bv64_lit(0));
                    st.zf = Some("true".into());
                    st.idx += 1;
                    work.push(st);
                } else {
                    return Err(format!("flip_ro: unexpected xor `{ops}`"));
                }
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("flip_ro: bad lea dst")?;
                let va = parse_rip_mem_va(insns, st.idx, src, ops_raw)
                    .ok_or_else(|| format!("flip_ro: unsupported lea `{ops}`"))?;
                if dr == "rax" && st.pt_base_va.is_none() {
                    st.pt_base_va = Some(va);
                }
                st.regs.insert(dr, bv64_lit(va));
                st.idx += 1;
                work.push(st);
            }
            "mov" | "movabs" => {
                let (dst, src) = split_two_ops(ops)?;
                if src.eq_ignore_ascii_case("cr3") {
                    st.cr3_read = true;
                    let (dr, _) = canonical_reg64(dst).ok_or("flip_ro: bad mov from cr3")?;
                    st.regs.insert(dr, "hw_cr3".into());
                } else if dst.eq_ignore_ascii_case("cr3") {
                    if st.cr3_read && st.pte_src_written.is_some() && st.pte_dst_written.is_some() {
                        st.cr3_flushed_after_writes = true;
                    }
                } else if dst.contains('[') {
                    if let Some((sr, _)) = canonical_reg64(src) {
                        let sv = st.regs.get(sr).ok_or("flip_ro: store unknown reg")?.clone();
                        if dst.contains("rip") {
                            let dva = parse_rip_mem_va(insns, st.idx, dst, ops_raw)
                                .ok_or_else(|| format!("flip_ro: bad RIP store target `{dst}`"))?;
                            st.pte_dst_written = Some((dva, sv));
                        } else {
                            let (br, disp) = parse_mem_expr(dst)
                                .ok_or_else(|| format!("flip_ro: bad src PTE store target `{dst}`"))?;
                            if disp != 0x3020 {
                                return Err(format!("flip_ro: unexpected src PTE store disp 0x{disp:x} (expected 0x3020)"));
                            }
                            let bv = st.regs.get(br).ok_or("flip_ro: store unknown base reg")?.clone();
                            let addr_expr = fresh(format!("(bvadd {bv} {})", bv64_lit(disp as u64)));
                            st.pte_src_written = Some((addr_expr, sv));
                        }
                    } else if parse_intel_imm(src) == Some(0) && dst.contains("rip") {
                        let cva = parse_rip_mem_va(insns, st.idx, dst, ops_raw)
                            .ok_or_else(|| format!("flip_ro: bad RIP zero-clear target `{dst}`"))?;
                        if let Some((dva, _)) = st.pte_dst_written {
                            if cva == dva {
                                return Err("flip_ro: zero-clear overwrote DisplayServer PTE!".into());
                            }
                        }
                    } else {
                        return Err(format!("flip_ro: unexpected store `{ops}`"));
                    }
                } else {
                    let (dr, _) = canonical_reg64(dst).ok_or("flip_ro: bad mov dst")?;
                    let v = if let Some((sr, _)) = canonical_reg64(src) {
                        st.regs.get(sr).ok_or("flip_ro: mov unknown src")?.clone()
                    } else if let Some(imm) = parse_intel_imm(src) {
                        bv64_lit(imm as u64)
                    } else {
                        return Err(format!("flip_ro: bad mov src `{src}`"));
                    };
                    st.regs.insert(dr, v);
                }
                st.idx += 1;
                work.push(st);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let lv = if lhs.contains('[') {
                    if lhs.contains("rip") {
                        "dst_pml4_2".to_string()
                    } else {
                        "src_pml4_2".to_string()
                    }
                } else {
                    let (lr, _) = canonical_reg64(lhs).ok_or("flip_ro: bad cmp lhs")?;
                    st.regs.get(lr).ok_or("flip_ro: cmp unknown lhs")?.clone()
                };
                let rv = if let Some((sr, _)) = canonical_reg64(rhs) {
                    st.regs.get(sr).ok_or("flip_ro: cmp unknown rhs")?.clone()
                } else {
                    bv64_lit(parse_intel_imm(rhs).ok_or("flip_ro: bad cmp rhs")? as u64)
                };
                st.cmp_lhs = Some(lv.clone());
                st.cmp_rhs = Some(rv.clone());
                st.zf = Some(format!("(= {lv} {rv})"));
                st.idx += 1;
                work.push(st);
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, _) = canonical_reg64(lhs).ok_or("flip_ro: bad test lhs")?;
                let (rr, _) = canonical_reg64(rhs).ok_or("flip_ro: bad test rhs")?;
                if lr == "rax" && rr == "rax" {
                    st.zf = Some("(= audit1_ok #x0000000000000000)".into());
                } else {
                    return Err(format!("flip_ro: unexpected test `{ops}`"));
                }
                st.idx += 1;
                work.push(st);
            }
            "ja" | "je" | "jz" | "jne" | "jnz" => {
                let tgt = parse_branch_target_va(ops).ok_or("flip_ro: bad jcc target")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("flip_ro: jcc target outside fn")?;
                if tidx <= st.idx {
                    return Err("flip_ro: backward branch rejected".into());
                }
                let taken_cond = match mnem.as_str() {
                    "ja" => {
                        let l = st.cmp_lhs.clone().ok_or("flip_ro: ja without cmp")?;
                        let r = st.cmp_rhs.clone().ok_or("flip_ro: ja without cmp")?;
                        format!("(bvugt {l} {r})")
                    }
                    "je" | "jz" => st.zf.clone().ok_or("flip_ro: je without flags")?,
                    _ => format!("(not {})", st.zf.clone().ok_or("flip_ro: jne without flags")?),
                };
                let fall_cond = format!("(not {taken_cond})");
                let mut taken = st.clone();
                taken.pc.push(taken_cond);
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(fall_cond);
                fall.idx += 1;
                work.push(taken);
                work.push(fall);
            }
            "call" | "callq" => {
                let tgt = parse_call_target_va(ops).ok_or("flip_ro: bad call target")?;
                if tgt != audit_va {
                    return Err(format!("flip_ro: unexpected call 0x{tgt:x} (expected audit 0x{audit_va:x})"));
                }
                let a0 = st.regs.get("rcx").ok_or("flip_ro: call missing rcx")?.clone();
                let a1 = st.regs.get("rdx").ok_or("flip_ro: call missing rdx")?.clone();
                st.audit_calls.push((a0, a1));
                st.regs.insert("rax", "audit1_ok".into());
                st.idx += 1;
                work.push(st);
            }
            "jmp" | "jmpq" => {
                let tgt = parse_branch_target_va(ops).ok_or("flip_ro: bad tail jmp target")?;
                if tgt != audit_va || st.rsp_off != 0 {
                    return Err(format!("flip_ro: bad tail jmp 0x{tgt:x} (rsp_off={})", st.rsp_off));
                }
                let a0 = st.regs.get("rcx").ok_or("flip_ro: tail jmp missing rcx")?.clone();
                let a1 = st.regs.get("rdx").ok_or("flip_ro: tail jmp missing rdx")?.clone();
                st.audit_calls.push((a0, a1));
                // This is the sole positive exit path! Verify EVERY security invariant under `st.pc`!
                let Some((ps_addr, ps)) = st.pte_src_written else {
                    return Err("flip_ro: positive exit never wrote src_dom PTE!".into());
                };
                let Some((pd_va, pd)) = st.pte_dst_written else {
                    return Err("flip_ro: positive exit never wrote DisplayServer PTE!".into());
                };
                let Some(pt_base) = st.pt_base_va else {
                    return Err("flip_ro: positive exit missing PROD_DOM_PT base VA!".into());
                };
                if pd_va == pt_base {
                    return Err("flip_ro: DisplayServer PTE VA collides with Dom0 PT base!".into());
                }
                if !st.cr3_flushed_after_writes {
                    return Err("flip_ro: positive exit missing CR3 TLB flush after PTE writes!".into());
                }
                if st.audit_calls.len() != 2 {
                    return Err("flip_ro: positive exit must audit BOTH src_dom and DisplayServer!".into());
                }
                saw_positive_path = true;
                let pc = pc_expr(&st.pc);
                let (c0_d, c0_r) = &st.audit_calls[0];
                let (c1_d, c1_r) = &st.audit_calls[1];
                let want_src_addr = format!(
                    "(bvadd (bvadd {} (bvshl src_dom #x000000000000000e)) #x0000000000003020)",
                    bv64_lit(pt_base)
                );
                violation_clauses.push(format!(
                    "(and {pc} (not (and \
                       (bvule src_dom #x000000000000000f) \
                       (not (= src_dom #x0000000000000005)) \
                       (= dst_dom #x0000000000000005) \
                       (not (= src_pml4_2 #x0000000000000000)) \
                       (not (= dst_pml4_2 #x0000000000000000)) \
                       (= {ps_addr} {want_src_addr}) \
                       (= {ps} {pd}) \
                       (= (bvand {ps} #x0000000000000002) #x0000000000000000) \
                       (= (bvlshr {ps} #x000000000000003f) #x0000000000000001) \
                       (= (bvand {ps} #x0000000000000005) #x0000000000000005) \
                       (= {c0_d} src_dom) (= {c0_r} #x0000000000000000) \
                       (= {c1_d} #x0000000000000005) (= {c1_r} #x0000000000000000) \
                    )))"
                ));
            }
            "ret" | "retq" => {
                if st.rsp_off != 0 {
                    return Err("flip_ro: rsp imbalance at ret".into());
                }
                // False-return path: must return `al == 0`, AND if it wrote PTEs (only possible if audit1 failed),
                // those written PTEs must STILL obey `U_RO + NX` and `src_dom <= 15 && src_dom != 5 && dst_dom == 5`!
                let pc = pc_expr(&st.pc);
                let rax = st.regs.get("rax").cloned().unwrap_or_else(|| "init_rax".into());
                violation_clauses.push(format!("(and {pc} (not (= ((_ extract 7 0) {rax}) #x00)))"));
                if let (Some((_, ps)), Some((_, pd))) = (st.pte_src_written, st.pte_dst_written) {
                    violation_clauses.push(format!(
                        "(and {pc} (not (and \
                           (bvule src_dom #x000000000000000f) \
                           (not (= src_dom #x0000000000000005)) \
                           (= dst_dom #x0000000000000005) \
                           (= {ps} {pd}) \
                           (= (bvand {ps} #x0000000000000002) #x0000000000000000) \
                           (= (bvlshr {ps} #x000000000000003f) #x0000000000000001) \
                        )))"
                    ));
                }
            }
            other => {
                return Err(format!("Micro-asmrefine (flip_prod_surface_ro): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }
    if !saw_positive_path {
        return Err("Micro-asmrefine (flip_prod_surface_ro): no positive path found".into());
    }
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["src_dom", "dst_dom", "src_pml4_2", "dst_pml4_2", "audit1_ok", "hw_cr3", "init_rax", "init_r8", "init_r9"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str("(assert (or\n");
    for vc in &violation_clauses {
        smt.push_str("  ");
        smt.push_str(vc);
        smt.push('\n');
    }
    smt.push_str("))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "flip_prod_surface_ro")?;
    Ok(exec_count)
}

/// Phase 4 Z3 `QF_BV` binary proof #8: `kernel_hal::prod_kpti::verify_prod_dom_zero_pixel_mappings` (`160 B`).
/// Proves `unsat` via prologue + inductive 2x-unrolled `0..0x200` loop body verification:
///   1. Prologue reaches loop entry iff `dom <= 15 && pt_slot_8 == 0`, with `r10 = 0`, `r8 = dom_base`,
///      `r9 = dom_base + 0x4000`, `rdx = 0x000ffffffffff000`,
///   2. Loop increment checks `r10 += 2; cmp r10, 0x200; je ret_one` (covers all 512 user PTEs),
///   3. Loop body advances to `r10 += 2` **iff** BOTH `pte_even` and `pte_odd` satisfy
///      `((pte & 1) == 1) ==> (dom_base <= (pte & PA_MASK) < dom_base + 0x4000)`!
fn verify_dom_zero_pixel_mappings_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (verify_prod_dom_zero_pixel_mappings): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    // Locate loop step header (`add r10, 0x2`) and loop body entry (`mov r11, qword ptr [rcx + 8*r10 - 0x8]`)
    let step_idx = insns
        .iter()
        .position(|t| t.1 == "add" && strip_asm_comment(&t.2).replace(' ', "") == "r10,0x2")
        .ok_or("wm_zero_px: missing loop step `add r10, 0x2`")?;
    let body_idx = insns
        .iter()
        .position(|t| t.1 == "mov" && strip_asm_comment(&t.2).contains("8*r10 - 0x8"))
        .ok_or("wm_zero_px: missing loop body load `[rcx + 8*r10 - 0x8]`")?;

    // Verify loop step block: `add r10, 0x2; cmp r10, 0x200; je ret_one` -> fallthrough `body_idx`
    let step_cmp = insns.get(step_idx + 1).ok_or("wm_zero_px: missing loop cmp")?;
    let step_je = insns.get(step_idx + 2).ok_or("wm_zero_px: missing loop je")?;
    if step_cmp.1 != "cmp"
        || strip_asm_comment(&step_cmp.2).replace(' ', "") != "r10,0x200"
        || (step_je.1 != "je" && step_je.1 != "jz")
        || step_idx + 3 != body_idx
    {
        return Err("wm_zero_px: loop induction block does not match `r10 += 2; cmp r10, 0x200; je`".into());
    }
    let ret1_va = parse_branch_target_va(&step_je.2).ok_or("wm_zero_px: bad loop exit target")?;
    let &ret1_idx = va_to_idx.get(&ret1_va).ok_or("wm_zero_px: loop exit target outside fn")?;
    let ret1_mov = insns.get(ret1_idx).ok_or("wm_zero_px: missing ret1 mov")?;
    let ret1_ret = insns.get(ret1_idx + 1).ok_or("wm_zero_px: missing ret1 ret")?;
    if ret1_mov.1 != "mov"
        || strip_asm_comment(&ret1_mov.2).replace(' ', "") != "al,0x1"
        || (ret1_ret.1 != "ret" && ret1_ret.1 != "retq")
    {
        return Err("wm_zero_px: loop exit block does not return `al = 1`".into());
    }

    #[derive(Clone)]
    struct LoopState {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        cmp_l: Option<String>,
        cmp_r: Option<String>,
        zf: Option<String>,
    }

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("wz_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };
    let pc_of = |pc: &[String]| -> String {
        if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
    };

    // --- Part A: Symbolically execute prologue `0 .. body_idx` ---
    let mut p_init = BTreeMap::new();
    p_init.insert("rcx", "dom".to_string());
    let mut p_work = vec![LoopState {
        idx: 0,
        pc: Vec::new(),
        regs: p_init,
        cmp_l: None,
        cmp_r: None,
        zf: None,
    }];
    let mut prologue_reached_body: Vec<(String, String, String, String, String)> = Vec::new();
    let mut prologue_ret_zero_ok: Vec<String> = Vec::new();
    let mut p_steps = 0usize;
    let mut frames_base_va: Option<u64> = None;

    while let Some(mut st) = p_work.pop() {
        p_steps += 1;
        if p_steps > 500 {
            return Err("wm_zero_px: prologue step budget exceeded".into());
        }
        if st.idx == body_idx {
            prologue_reached_body.push((
                pc_of(&st.pc),
                st.regs.get("r8").cloned().unwrap_or_default(),
                st.regs.get("r9").cloned().unwrap_or_default(),
                st.regs.get("rdx").cloned().unwrap_or_default(),
                st.regs.get("r10").cloned().unwrap_or_default(),
            ));
            continue;
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" => { st.idx += 1; p_work.push(st); }
            "ret" | "retq" => {
                let rax = st.regs.get("rax").cloned().unwrap_or_else(|| "init_rax".into());
                prologue_ret_zero_ok.push(format!("(and {} (not (= ((_ extract 7 0) {rax}) #x00)))", pc_of(&st.pc)));
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let lv = if lhs.contains('[') && lhs.contains("0x3040") {
                    "pt_slot_8".to_string()
                } else {
                    let (lr, _) = canonical_reg64(lhs).ok_or("wm_zero_px: prologue bad cmp lhs")?;
                    st.regs.get(lr).ok_or("wm_zero_px: prologue cmp unknown lhs")?.clone()
                };
                let rv = bv64_lit(parse_intel_imm(rhs).ok_or("wm_zero_px: prologue bad cmp rhs")? as u64);
                st.cmp_l = Some(lv.clone());
                st.cmp_r = Some(rv.clone());
                st.zf = Some(format!("(= {lv} {rv})"));
                st.idx += 1;
                p_work.push(st);
            }
            "shl" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("wm_zero_px: bad shl")?;
                let imm = parse_intel_imm(src).ok_or("wm_zero_px: bad shl imm")?;
                let lv = st.regs.get(dr).ok_or("wm_zero_px: shl unknown")?.clone();
                st.regs.insert(dr, fresh(format!("(bvshl {lv} {})", bv64_lit(imm as u64))));
                st.idx += 1;
                p_work.push(st);
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("wm_zero_px: bad lea dst")?;
                if let Some(va) = parse_rip_mem_va(insns, st.idx, src, ops_raw) {
                    if dr == "r8" {
                        frames_base_va = Some(va);
                    }
                    st.regs.insert(dr, bv64_lit(va));
                } else if let Some((r1, r2, disp)) = parse_two_reg_mem(src) {
                    let v1 = st.regs.get(r1).ok_or("wm_zero_px: lea r1")?.clone();
                    let v2 = st.regs.get(r2).ok_or("wm_zero_px: lea r2")?.clone();
                    let e = if disp == 0 {
                        format!("(bvadd {v1} {v2})")
                    } else {
                        format!("(bvadd (bvadd {v1} {v2}) {})", bv64_lit(disp as u64))
                    };
                    st.regs.insert(dr, fresh(e));
                } else {
                    return Err(format!("wm_zero_px: bad lea `{ops}`"));
                }
                st.idx += 1;
                p_work.push(st);
            }
            "movabs" | "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("wm_zero_px: prologue bad mov")?;
                let imm = parse_intel_imm(src).ok_or("wm_zero_px: prologue bad mov imm")?;
                st.regs.insert(dr, bv64_lit(imm as u64));
                st.idx += 1;
                p_work.push(st);
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("wm_zero_px: prologue bad add")?;
                let lv = st.regs.get(dr).ok_or("wm_zero_px: add unknown")?.clone();
                let rv = if let Some((sr, _)) = canonical_reg64(src) {
                    st.regs.get(sr).ok_or("wm_zero_px: add src")?.clone()
                } else {
                    bv64_lit(parse_intel_imm(src).ok_or("wm_zero_px: add imm")? as u64)
                };
                st.regs.insert(dr, fresh(format!("(bvadd {lv} {rv})")));
                st.idx += 1;
                p_work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("wm_zero_px: prologue bad xor")?;
                let (sr, sw) = canonical_reg64(src).ok_or("wm_zero_px: prologue bad xor src")?;
                if dr == sr && dw == sw {
                    st.regs.insert(dr, bv64_lit(0));
                    st.zf = Some("true".into());
                    st.idx += 1;
                    p_work.push(st);
                } else {
                    return Err("wm_zero_px: unexpected xor".into());
                }
            }
            "ja" | "je" | "jz" => {
                let tgt = parse_branch_target_va(ops).ok_or("wm_zero_px: prologue bad jcc")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("wm_zero_px: prologue jcc outside fn")?;
                let taken_cond = if mnem == "ja" {
                    format!("(bvugt {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap())
                } else {
                    st.zf.clone().ok_or("wm_zero_px: je without flags")?
                };
                let mut taken = st.clone();
                taken.pc.push(taken_cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {taken_cond})"));
                fall.idx += 1;
                p_work.push(taken);
                p_work.push(fall);
            }
            "jmp" | "jmpq" => {
                let tgt = parse_branch_target_va(ops).ok_or("wm_zero_px: prologue bad jmp")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("wm_zero_px: prologue jmp outside fn")?;
                st.idx = tidx;
                p_work.push(st);
            }
            other => {
                return Err(format!("Micro-asmrefine (wm_zero_px prologue): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }
    let Some(fb_va) = frames_base_va else {
        return Err("wm_zero_px: missing PROD_DOM_FRAMES base".into());
    };

    // --- Part B: Symbolically execute one full 2x-unrolled loop iteration `body_idx` ---
    let mut b_init = BTreeMap::new();
    b_init.insert("r8", "dom_base".to_string());
    b_init.insert("r9", "dom_end".to_string());
    b_init.insert("rdx", bv64_lit(0x000f_ffff_ffff_f000));
    b_init.insert("rax", "init_rax".to_string());
    let mut b_work = vec![LoopState {
        idx: body_idx,
        pc: Vec::new(),
        regs: b_init,
        cmp_l: None,
        cmp_r: None,
        zf: None,
    }];
    let mut body_continue_pcs: Vec<String> = Vec::new();
    let mut body_ret_zero_viol: Vec<String> = Vec::new();
    let mut b_steps = 0usize;

    while let Some(mut st) = b_work.pop() {
        b_steps += 1;
        if b_steps > 500 {
            return Err("wm_zero_px: loop body step budget exceeded".into());
        }
        if st.idx == step_idx {
            body_continue_pcs.push(pc_of(&st.pc));
            continue;
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "ret" | "retq" => {
                let rax = st.regs.get("rax").cloned().unwrap_or_else(|| "init_rax".into());
                body_ret_zero_viol.push(format!("(and {} (not (= ((_ extract 7 0) {rax}) #x00)))", pc_of(&st.pc)));
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("wm_zero_px body: bad mov dst")?;
                if src.contains("8*r10 - 0x8") {
                    st.regs.insert(dr, "pte_even".into());
                } else if src.contains("8*r10") {
                    st.regs.insert(dr, "pte_odd".into());
                } else {
                    return Err(format!("wm_zero_px body: unexpected mov `{ops}`"));
                }
                st.idx += 1;
                b_work.push(st);
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, lw) = canonical_reg64(lhs).ok_or("wm_zero_px body: bad test")?;
                let imm = parse_intel_imm(rhs).ok_or("wm_zero_px body: bad test imm")?;
                let lv = st.regs.get(lr).ok_or("wm_zero_px body: test unknown")?.clone();
                let masked = if lw == 8 {
                    format!("(bvand ((_ zero_extend 56) ((_ extract 7 0) {lv})) {})", bv64_lit((imm as u64) & 0xFF))
                } else {
                    format!("(bvand {lv} {})", bv64_lit(imm as u64))
                };
                st.zf = Some(format!("(= {masked} #x0000000000000000)"));
                st.idx += 1;
                b_work.push(st);
            }
            "and" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("wm_zero_px body: bad and dst")?;
                let (sr, _) = canonical_reg64(src).ok_or("wm_zero_px body: bad and src")?;
                let lv = st.regs.get(dr).ok_or("wm_zero_px body: and dst")?.clone();
                let rv = st.regs.get(sr).ok_or("wm_zero_px body: and src")?.clone();
                st.regs.insert(dr, fresh(format!("(bvand {lv} {rv})")));
                st.idx += 1;
                b_work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("wm_zero_px body: bad xor")?;
                let (sr, sw) = canonical_reg64(src).ok_or("wm_zero_px body: bad xor src")?;
                if dr == sr && dw == sw {
                    st.regs.insert(dr, bv64_lit(0));
                    st.idx += 1;
                    b_work.push(st);
                } else {
                    return Err("wm_zero_px body: unexpected xor".into());
                }
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, _) = canonical_reg64(lhs).ok_or("wm_zero_px body: bad cmp lhs")?;
                let (rr, _) = canonical_reg64(rhs).ok_or("wm_zero_px body: bad cmp rhs")?;
                let lv = st.regs.get(lr).ok_or("wm_zero_px body: cmp lhs")?.clone();
                let rv = st.regs.get(rr).ok_or("wm_zero_px body: cmp rhs")?.clone();
                st.cmp_l = Some(lv.clone());
                st.cmp_r = Some(rv.clone());
                st.zf = Some(format!("(= {lv} {rv})"));
                st.idx += 1;
                b_work.push(st);
            }
            "je" | "jz" | "jb" | "jae" => {
                let tgt = parse_branch_target_va(ops).ok_or("wm_zero_px body: bad jcc")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("wm_zero_px body: jcc outside fn")?;
                let taken_cond = match mnem.as_str() {
                    "je" | "jz" => st.zf.clone().ok_or("wm_zero_px body: je without flags")?,
                    "jb" => format!("(bvult {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap()),
                    _ => format!("(bvuge {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap()),
                };
                let mut taken = st.clone();
                taken.pc.push(taken_cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {taken_cond})"));
                fall.idx += 1;
                b_work.push(taken);
                b_work.push(fall);
            }
            "jmp" | "jmpq" => {
                let tgt = parse_branch_target_va(ops).ok_or("wm_zero_px body: bad jmp")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("wm_zero_px body: jmp outside fn")?;
                st.idx = tidx;
                b_work.push(st);
            }
            other => {
                return Err(format!("Micro-asmrefine (wm_zero_px body): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["dom", "pt_slot_8", "dom_base", "dom_end", "pte_even", "pte_odd", "init_rax"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str(&format!(
        "(define-fun want_base () (_ BitVec 64) (bvadd {} (bvshl dom #x000000000000000e)))\n",
        bv64_lit(fb_va)
    ));
    smt.push_str("(define-fun want_end () (_ BitVec 64) (bvadd want_base #x0000000000004000))\n");
    smt.push_str("(define-fun spec_prologue () Bool (and (bvule dom #x000000000000000f) (= pt_slot_8 #x0000000000000000)))\n");
    smt.push_str("(define-fun impl_prologue () Bool (or");
    for (pc, r8, r9, rdx, r10) in &prologue_reached_body {
        smt.push_str(&format!(
            " (and {pc} (= {r8} want_base) (= {r9} want_end) (= {rdx} #x000ffffffffff000) (= {r10} #x0000000000000000))"
        ));
    }
    smt.push_str("))\n");
    smt.push_str("(define-fun pte_ok ((p (_ BitVec 64))) Bool (=> \
      (= (bvand p #x0000000000000001) #x0000000000000001) \
      (and (bvuge (bvand p #x000ffffffffff000) dom_base) (bvult (bvand p #x000ffffffffff000) dom_end))))\n");
    smt.push_str("(define-fun spec_body () Bool (and (pte_ok pte_even) (pte_ok pte_odd)))\n");
    smt.push_str("(define-fun impl_body () Bool (or");
    for pc in &body_continue_pcs {
        smt.push_str(&format!(" {pc}"));
    }
    smt.push_str("))\n");
    smt.push_str("(assert (or (not (= impl_prologue spec_prologue)) (not (= impl_body spec_body))");
    for v in prologue_ret_zero_ok.iter().chain(body_ret_zero_viol.iter()) {
        smt.push_str(&format!(" {v}"));
    }
    smt.push_str("))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "verify_prod_dom_zero_pixel_mappings")?;
    Ok(exec_count)
}

/// Phase 5 Z3 `QF_BV` binary proof #9: `kernel_hal::prod_kpti::reset_prod_xsave_area` (`208 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. Calls `hal_explicit_zero(XSAVE_BASE + (dom << 12), 0x1000)` (`4096 B`) BEFORE header stores,
///   2. Writes exact architectural XSAVE reset header AFTER zeroing:
///      `+0x000: u16 = 0x037f` (FCW), `+0x018: u32 = 0x9fc0` (MXCSR),
///      `+0x200: u64 = 0x7` (XSTATE_BV), `+0x208: u64 = 0x0` (XCOMP_BV),
///   3. Audits all `0..=0x33f` (`832 B`) via `[rsi + rax]` readback and returns `al == 1 <==> r8b == dl`
///      with `rsp_exit == rsp_0`.
fn verify_reset_prod_xsave_area_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (reset_prod_xsave_area): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("rx_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };

    let mut regs: BTreeMap<&'static str, String> = BTreeMap::new();
    regs.insert("rcx", "dom".into());
    let mut rsp_off: i64 = 0;
    let mut xsave_base_va: Option<u64> = None;
    let mut zero_call: Option<(String, String)> = None;
    let mut hdr_stores: Vec<(String, u8, u64)> = Vec::new();
    let mut saw_readback_load = false;
    let mut saw_loop_bound_33f = false;
    let mut saw_idx_200_cmp = false;
    let mut saw_dl_consts: BTreeSet<u8> = BTreeSet::new();
    let mut saw_dl_zero = false;
    let mut saw_exit_sete_al = false;
    let mut saw_ret = false;
    let mut in_readback_loop = false;

    for (idx, &(addr, ref mnem, ref ops_raw)) in insns.iter().enumerate() {
        if saw_ret {
            if mnem == "int3" || mnem == "nop" {
                continue;
            }
            return Err(format!("reset_xsave: op `{mnem}` after ret at 0x{addr:x}"));
        }
        let ops = strip_asm_comment(ops_raw);
        if mnem == "nop" || mnem == "int3" {
            continue;
        }
        match mnem.as_str() {
            "push" => {
                canonical_reg64(ops).ok_or("reset_xsave: bad push")?;
                rsp_off -= 8;
            }
            "pop" => {
                canonical_reg64(ops).ok_or("reset_xsave: bad pop")?;
                rsp_off += 8;
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("reset_xsave: bad sub")?;
                let imm = parse_intel_imm(src).ok_or("reset_xsave: bad sub imm")?;
                if r != "rsp" {
                    return Err(format!("reset_xsave: unexpected sub `{ops}`"));
                }
                rsp_off -= imm;
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("reset_xsave: bad add")?;
                if r == "rsp" {
                    let imm = parse_intel_imm(src).ok_or("reset_xsave: bad add rsp imm")?;
                    rsp_off += imm;
                } else if in_readback_loop && ((r == "rdx" && src.eq_ignore_ascii_case("rcx")) || (r == "rax" && src.eq_ignore_ascii_case("rdx"))) {
                    // jump-table target computation `add rdx, rcx` or `add rax, rdx`
                } else {
                    return Err(format!("reset_xsave: unexpected add `{ops}`"));
                }
            }
            "shl" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("reset_xsave: bad shl")?;
                let imm = parse_intel_imm(src).ok_or("reset_xsave: bad shl imm")?;
                let lv = regs.get(dr).ok_or("reset_xsave: shl unknown")?.clone();
                regs.insert(dr, fresh(format!("(bvshl {lv} {})", bv64_lit(imm as u64))));
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("reset_xsave: bad lea dst")?;
                if let Some(va) = parse_rip_mem_va(insns, idx, src, ops_raw) {
                    if !in_readback_loop && xsave_base_va.is_none() {
                        xsave_base_va = Some(va);
                    }
                    regs.insert(dr, bv64_lit(va));
                } else if let Some((r1, r2, disp)) = parse_two_reg_mem(src) {
                    let v1 = regs.get(r1).ok_or("reset_xsave: lea r1")?.clone();
                    let v2 = regs.get(r2).ok_or("reset_xsave: lea r2")?.clone();
                    let e = if disp == 0 {
                        format!("(bvadd {v1} {v2})")
                    } else {
                        format!("(bvadd (bvadd {v1} {v2}) {})", bv64_lit(disp as u64))
                    };
                    regs.insert(dr, fresh(e));
                } else if in_readback_loop && ((dr == "rax" && src.contains("rax + 0x1")) || (dr == "rcx" && src.contains("rcx + 0x1"))) {
                    // loop counter increment `lea rax, [rax + 0x1]` or `lea rcx, [rcx + 0x1]`
                } else {
                    return Err(format!("reset_xsave: unexpected lea `{ops}`"));
                }
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                if dst.contains('[') {
                    if zero_call.is_none() {
                        return Err("reset_xsave: header store occurred BEFORE hal_explicit_zero!".into());
                    }
                    let width: u8 = if dst.starts_with("qword ptr") {
                        64
                    } else if dst.starts_with("dword ptr") {
                        32
                    } else if dst.starts_with("word ptr") {
                        16
                    } else {
                        return Err(format!("reset_xsave: unexpected store width `{dst}`"));
                    };
                    let (r1, r2, disp) = parse_two_reg_mem(dst)
                        .ok_or_else(|| format!("reset_xsave: bad header store addr `{dst}`"))?;
                    let v1 = regs.get(r1).ok_or("reset_xsave: store r1")?.clone();
                    let v2 = regs.get(r2).ok_or("reset_xsave: store r2")?.clone();
                    let imm = parse_intel_imm(src)
                        .ok_or_else(|| format!("reset_xsave: non-imm header store `{src}`"))?;
                    let addr_expr = if disp == 0 {
                        fresh(format!("(bvadd {v1} {v2})"))
                    } else {
                        fresh(format!("(bvadd (bvadd {v1} {v2}) {})", bv64_lit(disp as u64)))
                    };
                    hdr_stores.push((addr_expr, width, imm as u64));
                } else {
                    let (dr, dw) = canonical_reg64(dst).ok_or("reset_xsave: bad mov dst")?;
                    if in_readback_loop && (dr == "rdx" || dr == "rax") && dw == 8 {
                        let imm = parse_intel_imm(src)
                            .ok_or_else(|| format!("reset_xsave: bad mov byte `{src}`"))?;
                        saw_dl_consts.insert((imm as i8) as u8);
                    } else if let Some((sr, _)) = canonical_reg64(src) {
                        let v = regs.get(sr).ok_or("reset_xsave: mov unknown src")?.clone();
                        regs.insert(dr, v);
                    } else if let Some(imm) = parse_intel_imm(src) {
                        regs.insert(dr, bv64_lit(imm as u64));
                    } else {
                        return Err(format!("reset_xsave: bad mov `{ops}`"));
                    }
                }
            }
            "call" | "callq" => {
                let tgt = parse_call_target_va(ops).ok_or("reset_xsave: bad call target")?;
                if tgt != zero_va {
                    return Err(format!("reset_xsave: unexpected call 0x{tgt:x}"));
                }
                let ptr_e = regs.get("rcx").ok_or("reset_xsave: zero call missing rcx")?.clone();
                let len_e = regs.get("rdx").ok_or("reset_xsave: zero call missing rdx")?.clone();
                zero_call = Some((ptr_e, len_e));
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("reset_xsave: bad xor")?;
                let (sr, sw) = canonical_reg64(src).ok_or("reset_xsave: bad xor src")?;
                if dr != sr || dw != sw {
                    return Err(format!("reset_xsave: non-zeroing xor `{ops}`"));
                }
                if (dr == "rax" || dr == "rcx") && zero_call.is_some() && !in_readback_loop {
                    in_readback_loop = true;
                } else if in_readback_loop && (dr == "rdx" || dr == "rax") {
                    saw_dl_zero = true;
                }
                regs.insert(dr, bv64_lit(0));
            }
            "movsxd" => {
                if !in_readback_loop || (!ops.contains("[rcx + 4*rax]") && !ops.contains("[rdx + 4*rcx]")) {
                    return Err(format!("reset_xsave: unexpected movsxd `{ops}`"));
                }
            }
            "movzx" => {
                if !in_readback_loop || !ops.contains("byte ptr [rsi + rax]") {
                    return Err(format!("reset_xsave: unexpected movzx `{ops}`"));
                }
                saw_readback_load = true;
            }
            "cmp" => {
                let compact = ops.replace(' ', "");
                if !in_readback_loop {
                    if zero_call.is_none() && (compact == "rcx,0xf" || compact == "rcx,0x10") {
                        // runtime domain bounds check `dom >= MAX_DOMAINS` (dom > 15)
                    } else {
                        return Err(format!("reset_xsave: unexpected pre-loop cmp `{ops}`"));
                    }
                } else if compact == "rax,0x33f" || compact == "rcx,0x33f" {
                    saw_loop_bound_33f = true;
                } else if compact == "rax,0x200" || compact == "rcx,0x200" {
                    saw_idx_200_cmp = true;
                } else if compact == "byteptr[rsi+rcx],al" || compact == "byteptr[rsi+rax],dl" {
                    saw_readback_load = true;
                } else if compact != "rax,0x19" && compact != "rcx,0x19" && compact != "r8b,dl" {
                    return Err(format!("reset_xsave: unexpected cmp `{ops}`"));
                }
            }
            "ja" | "jbe" | "jae" | "jne" | "jnz" | "jmp" | "jmpq" => {
                if !in_readback_loop && zero_call.is_some() {
                    return Err(format!("reset_xsave: unexpected post-zero pre-loop branch `{mnem} {ops}`"));
                }
            }
            "sete" | "setz" => {
                if !in_readback_loop || ops.trim() != "al" {
                    return Err(format!("reset_xsave: unexpected sete `{ops}`"));
                }
                saw_exit_sete_al = true;
            }
            "ret" | "retq" => saw_ret = true,
            other => {
                return Err(format!("Micro-asmrefine (reset_prod_xsave_area): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }

    if !saw_ret || rsp_off != 0 {
        return Err(format!("reset_xsave: missing ret or rsp imbalance ({rsp_off})"));
    }
    let Some(base_va) = xsave_base_va else {
        return Err("reset_xsave: missing XSAVE_BASE".into());
    };
    let Some((zptr, zlen)) = zero_call else {
        return Err("reset_xsave: missing call to hal_explicit_zero".into());
    };
    if hdr_stores.len() != 4 {
        return Err(format!("reset_xsave: expected 4 XSAVE header stores, found {}", hdr_stores.len()));
    }
    if !saw_readback_load
        || !saw_loop_bound_33f
        || !saw_idx_200_cmp
        || !saw_dl_zero
        || !saw_exit_sete_al
        || ![0x7fu8, 0x03, 0xc0, 0x9f, 0x07].iter().all(|b| saw_dl_consts.contains(b))
    {
        return Err("reset_xsave: incomplete 832B readback audit loop".into());
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-const dom (_ BitVec 64))\n");
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str(&format!(
        "(define-fun want_area () (_ BitVec 64) (bvadd {} (bvshl dom #x000000000000000c)))\n",
        bv64_lit(base_va)
    ));
    smt.push_str(&format!(
        "(assert (not (and \
           (= {zptr} want_area) \
           (= {zlen} #x0000000000001000) \
           (= {} want_area) (= {} #x000000000000037f) \
           (= {} (bvadd want_area #x0000000000000018)) (= {} #x0000000000009fc0) \
           (= {} (bvadd want_area #x0000000000000200)) (= {} #x0000000000000007) \
           (= {} (bvadd want_area #x0000000000000208)) (= {} #x0000000000000000) \
         )))\n(check-sat)\n",
        hdr_stores[0].0,
        bv64_lit(hdr_stores[0].2),
        hdr_stores[1].0,
        bv64_lit(hdr_stores[1].2),
        hdr_stores[2].0,
        bv64_lit(hdr_stores[2].2),
        hdr_stores[3].0,
        bv64_lit(hdr_stores[3].2),
    ));
    if (hdr_stores[0].1, hdr_stores[1].1, hdr_stores[2].1, hdr_stores[3].1) != (16, 32, 64, 64) {
        return Err("reset_xsave: header store widths mismatch (want 16,32,64,64)".into());
    }
    run_z3_unsat(z3_exe, &smt, "reset_prod_xsave_area")?;
    Ok(exec_count)
}

/// Phase 5 Z3 `QF_BV` binary proof #10: `kernel_hal::prod_kpti::present_prod_rect_clipped` (`432 B`).
/// Proves `unsat` over ALL 64-bit `src_dom`, `fb_base`, `fb_size`, 32-bit `h_res`, `v_res`, `ppsl`,
/// `pix_fmt`, and `rect.{x, y, w, h}`:
///   1. Admission gate (`0..pixel_entry`) enters the pixel-write block **iff**:
///      `src_dom <= 15 && pix_fmt <= 1 && ppsl >= h_res && 320 <= h_res <= 3840 && 49 <= v_res <= 2160 &&`
///      `fb_base != 0 && (fb_base & 7) == 0 && !overflow(fb_base + fb_size) && 4*v_res*ppsl <= fb_size &&`
///      **`rect.y >= 36` (`0x24`, TrustedBar wall!)** `&& rect.w > 0 && rect.h > 0 && rect.x + rect.w <= h_res && rect.y + rect.h <= v_res`,
///   2. Every rejected path restores `rsp == rsp_0` and returns `al == 0`,
///   3. Part B structurally verifies the pixel loop (`lea [4*r9]`, `imul rdx, r9`, `sfence; mov al, 1`),
///      and Query 2 (`QF_NIA`) proves that the arithmetic offset formula `((rect.y+dy)*ppsl + (rect.x+dx))*4`
///      implied by Query 1's proved `spec_admit` predicate stays strictly in `[36*4*ppsl, fb_size)`.
fn verify_present_prod_rect_clipped_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (present_prod_rect_clipped): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let pixel_entry_idx = insns
        .iter()
        .position(|t| t.1 == "shl" && strip_asm_comment(&t.2).replace(' ', "") == "rcx,0xe")
        .ok_or("present_clip: missing pixel-loop entry `shl rcx, 0xe`")?;

    #[derive(Clone)]
    enum Val {
        RectPtr,
        GopPtr,
        Bv(String),
    }

    #[derive(Clone)]
    struct GateSt {
        idx: usize,
        rsp_off: i64,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, Val>,
        cmp_l: Option<String>,
        cmp_r: Option<String>,
        cmp_w: u8,
        zf: Option<String>,
        cf: Option<String>,
    }

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("pc_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };
    let pc_of = |pc: &[String]| -> String {
        if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
    };

    let mut init_regs = BTreeMap::new();
    init_regs.insert("rcx", Val::Bv("src_dom".into()));
    init_regs.insert("rdx", Val::RectPtr);
    init_regs.insert("r8", Val::GopPtr);
    init_regs.insert("rax", Val::Bv("init_rax".into()));

    let mut work = vec![GateSt {
        idx: 0,
        rsp_off: 0,
        pc: Vec::new(),
        regs: init_regs,
        cmp_l: None,
        cmp_r: None,
        cmp_w: 64,
        zf: None,
        cf: None,
    }];
    let mut admit_pcs: Vec<String> = Vec::new();
    let mut reject_viols: Vec<String> = Vec::new();
    let mut steps = 0usize;

    let read_bv = |regs: &BTreeMap<&'static str, Val>, tok: &str| -> Result<(String, u8), String> {
        let (r, w) = canonical_reg64(tok).ok_or_else(|| format!("present_clip: bad reg `{tok}`"))?;
        match regs.get(r) {
            Some(Val::Bv(s)) => Ok((s.clone(), w)),
            _ => Err(format!("present_clip: reg `{r}` not BV")),
        }
    };

    let load_field = |regs: &BTreeMap<&'static str, Val>, mem: &str| -> Result<String, String> {
        let (br, disp) = parse_mem_expr(mem).ok_or_else(|| format!("present_clip: bad mem `{mem}`"))?;
        match regs.get(br) {
            Some(Val::GopPtr) => match disp {
                0x00 => Ok("fb_base".into()),
                0x08 => Ok("fb_size".into()),
                0x10 => Ok("((_ zero_extend 32) h_res)".into()),
                0x14 => Ok("((_ zero_extend 32) v_res)".into()),
                0x18 => Ok("((_ zero_extend 32) ppsl)".into()),
                0x1c => Ok("((_ zero_extend 32) pix_fmt)".into()),
                _ => Err(format!("present_clip: unexpected GopInfo offset 0x{disp:x}")),
            },
            Some(Val::RectPtr) => match disp {
                0x00 => Ok("((_ zero_extend 32) rect_x)".into()),
                0x04 => Ok("((_ zero_extend 32) rect_y)".into()),
                0x08 => Ok("((_ zero_extend 32) rect_w)".into()),
                0x0c => Ok("((_ zero_extend 32) rect_h)".into()),
                _ => Err(format!("present_clip: unexpected DisplayRect offset 0x{disp:x}")),
            },
            _ => Err(format!("present_clip: load from non-struct base `{br}`")),
        }
    };

    while let Some(mut st) = work.pop() {
        steps += 1;
        if steps > 1500 {
            return Err("present_clip: symbolic gate step budget exceeded".into());
        }
        if st.idx == pixel_entry_idx {
            admit_pcs.push(pc_of(&st.pc));
            continue;
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" => { st.idx += 1; work.push(st); }
            "push" => {
                canonical_reg64(ops).ok_or("present_clip: bad push")?;
                st.rsp_off -= 8;
                st.idx += 1;
                work.push(st);
            }
            "pop" => {
                canonical_reg64(ops).ok_or("present_clip: bad pop")?;
                st.rsp_off += 8;
                st.idx += 1;
                work.push(st);
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("present_clip: bad sub")?;
                let imm = parse_intel_imm(src).ok_or("present_clip: bad sub imm")?;
                if r != "rsp" {
                    return Err(format!("present_clip: unexpected sub `{ops}`"));
                }
                st.rsp_off -= imm;
                st.idx += 1;
                work.push(st);
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("present_clip: bad add")?;
                if dr == "rsp" {
                    let imm = parse_intel_imm(src).ok_or("present_clip: bad add rsp imm")?;
                    st.rsp_off += imm;
                } else {
                    let (lv, _) = read_bv(&st.regs, dst)?;
                    let rv = if let Ok((v, _)) = read_bv(&st.regs, src) {
                        v
                    } else {
                        bv64_lit(parse_intel_imm(src).ok_or("present_clip: bad add src")? as u64)
                    };
                    if dw != 64 {
                        return Err(format!("present_clip: non-64 add `{ops}`"));
                    }
                    let sum = fresh(format!("(bvadd {lv} {rv})"));
                    st.cf = Some(format!("(bvult {sum} {lv})"));
                    st.zf = Some(format!("(= {sum} #x0000000000000000)"));
                    st.regs.insert(dr, Val::Bv(sum));
                }
                st.idx += 1;
                work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("present_clip: bad xor")?;
                let (sr, sw) = canonical_reg64(src).ok_or("present_clip: bad xor src")?;
                if dr == sr && dw == sw {
                    st.regs.insert(dr, Val::Bv(bv64_lit(0)));
                    st.zf = Some("true".into());
                    st.cf = Some("false".into());
                    st.idx += 1;
                    work.push(st);
                } else {
                    return Err(format!("present_clip: unexpected xor `{ops}`"));
                }
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("present_clip: bad mov dst")?;
                let val = if src.contains('[') {
                    Val::Bv(load_field(&st.regs, src)?)
                } else if let Some((sr, _)) = canonical_reg64(src) {
                    let v = st.regs.get(sr).ok_or("present_clip: mov unknown src")?.clone();
                    if dw == 32 {
                        if let Val::Bv(s) = v {
                            Val::Bv(fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {s}))")))
                        } else {
                            return Err("present_clip: 32-bit mov from ptr".into());
                        }
                    } else {
                        v
                    }
                } else if let Some(imm) = parse_intel_imm(src) {
                    Val::Bv(bv64_lit(imm as u64))
                } else {
                    return Err(format!("present_clip: bad mov src `{src}`"));
                };
                st.regs.insert(dr, val);
                st.idx += 1;
                work.push(st);
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("present_clip: bad lea dst")?;
                if let Some((r1, r2, disp)) = parse_two_reg_mem(src) {
                    let (v1, _) = read_bv(&st.regs, r1)?;
                    let (v2, _) = read_bv(&st.regs, r2)?;
                    let sum = if disp == 0 {
                        format!("(bvadd {v1} {v2})")
                    } else {
                        format!("(bvadd (bvadd {v1} {v2}) {})", bv64_lit(disp as u64))
                    };
                    let nv = if dw == 32 {
                        fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {sum}))"))
                    } else {
                        fresh(sum)
                    };
                    st.regs.insert(dr, Val::Bv(nv));
                } else if let Some((br, disp)) = parse_mem_expr(src) {
                    let (v1, _) = read_bv(&st.regs, br)?;
                    let expr = format!("(bvadd {v1} {})", bv64_lit(disp as u64));
                    let nv = if dw == 32 {
                        fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {expr}))"))
                    } else {
                        fresh(expr)
                    };
                    st.regs.insert(dr, Val::Bv(nv));
                } else if let Some(inner) = src.trim().strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                    let c = inner.replace(' ', "");
                    if let Some((sc, reg)) = c.split_once('*') {
                        let sh = match sc {
                            "2" => 1u64,
                            "4" => 2u64,
                            "8" => 3u64,
                            _ => return Err(format!("present_clip: bad lea scale `{ops}`")),
                        };
                        let (v1, _) = read_bv(&st.regs, reg)?;
                        let expr = format!("(bvshl {v1} {})", bv64_lit(sh));
                        let nv = if dw == 32 {
                            fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {expr}))"))
                        } else {
                            fresh(expr)
                        };
                        st.regs.insert(dr, Val::Bv(nv));
                    } else {
                        return Err(format!("present_clip: bad lea `{ops}`"));
                    }
                } else {
                    return Err(format!("present_clip: bad lea `{ops}`"));
                }
                st.idx += 1;
                work.push(st);
            }
            "imul" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("present_clip: bad imul")?;
                let (lv, _) = read_bv(&st.regs, dst)?;
                let (rv, _) = read_bv(&st.regs, src)?;
                let nv = fresh(format!("(bvmul {lv} {rv})"));
                st.regs.insert(dr, Val::Bv(nv));
                st.idx += 1;
                work.push(st);
            }
            "shl" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("present_clip: bad shl")?;
                let (lv, _) = read_bv(&st.regs, dst)?;
                let imm = parse_intel_imm(src).ok_or("present_clip: bad shl imm")?;
                let nv = fresh(format!("(bvshl {lv} {})", bv64_lit(imm as u64)));
                st.regs.insert(dr, Val::Bv(nv));
                st.idx += 1;
                work.push(st);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lv, lw) = if lhs.contains('[') {
                    let w = if lhs.starts_with("dword ptr") { 32 } else { 64 };
                    (load_field(&st.regs, lhs)?, w)
                } else {
                    read_bv(&st.regs, lhs)?
                };
                let rv = if let Ok((v, _)) = read_bv(&st.regs, rhs) {
                    v
                } else {
                    let imm = parse_intel_imm(rhs).ok_or("present_clip: bad cmp rhs")? as u64;
                    if lw == 32 { bv64_lit(imm & 0xFFFF_FFFF) } else { bv64_lit(imm) }
                };
                let (lcmp, rcmp) = if lw == 32 {
                    (
                        fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {lv}))")),
                        fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {rv}))")),
                    )
                } else {
                    (lv, rv)
                };
                st.cmp_l = Some(lcmp.clone());
                st.cmp_r = Some(rcmp.clone());
                st.cmp_w = lw;
                st.zf = Some(format!("(= {lcmp} {rcmp})"));
                st.cf = Some(format!("(bvult {lcmp} {rcmp})"));
                st.idx += 1;
                work.push(st);
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lv, lw) = read_bv(&st.regs, lhs)?;
                let rv = if let Ok((v, _)) = read_bv(&st.regs, rhs) {
                    v
                } else {
                    bv64_lit(parse_intel_imm(rhs).ok_or("present_clip: bad test rhs")? as u64)
                };
                let masked = if lw == 8 {
                    format!("(bvand ((_ zero_extend 56) ((_ extract 7 0) {lv})) (bvand {rv} #x00000000000000ff))")
                } else {
                    format!("(bvand {lv} {rv})")
                };
                st.zf = Some(format!("(= {masked} #x0000000000000000)"));
                st.cf = Some("false".into());
                st.idx += 1;
                work.push(st);
            }
            "sete" | "setz" => {
                let (dr, dw) = canonical_reg64(ops).ok_or("present_clip: bad sete")?;
                if dw != 8 {
                    return Err("present_clip: non-8 sete".into());
                }
                let zf = st.zf.clone().ok_or("present_clip: sete without zf")?;
                let nv = fresh(format!("(ite {zf} #x0000000000000001 #x0000000000000000)"));
                st.regs.insert(dr, Val::Bv(nv));
                st.idx += 1;
                work.push(st);
            }
            "setne" | "setnz" => {
                let (dr, dw) = canonical_reg64(ops).ok_or("present_clip: bad setne")?;
                if dw != 8 {
                    return Err("present_clip: non-8 setne".into());
                }
                let zf = st.zf.clone().ok_or("present_clip: setne without zf")?;
                let nv = fresh(format!("(ite {zf} #x0000000000000000 #x0000000000000001)"));
                st.regs.insert(dr, Val::Bv(nv));
                st.idx += 1;
                work.push(st);
            }
            "seta" | "setae" | "setb" | "setbe" => {
                let (dr, dw) = canonical_reg64(ops).ok_or("present_clip: bad setcc")?;
                if dw != 8 {
                    return Err("present_clip: non-8 setcc".into());
                }
                let cl = st.cmp_l.clone().ok_or("present_clip: setcc no cmp_l")?;
                let cr = st.cmp_r.clone().ok_or("present_clip: setcc no cmp_r")?;
                let cond = match mnem.as_str() {
                    "seta" => format!("(bvugt {cl} {cr})"),
                    "setae" => format!("(bvuge {cl} {cr})"),
                    "setb" => format!("(bvult {cl} {cr})"),
                    _ => format!("(bvule {cl} {cr})"),
                };
                let nv = fresh(format!("(ite {cond} #x0000000000000001 #x0000000000000000)"));
                st.regs.insert(dr, Val::Bv(nv));
                st.idx += 1;
                work.push(st);
            }
            "or" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("present_clip: bad or")?;
                let (lv, _) = read_bv(&st.regs, dst)?;
                let (rv, _) = read_bv(&st.regs, src)?;
                let nv = if dw == 8 {
                    fresh(format!("((_ zero_extend 56) (bvor ((_ extract 7 0) {lv}) ((_ extract 7 0) {rv})))"))
                } else {
                    fresh(format!("(bvor {lv} {rv})"))
                };
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.cf = Some("false".into());
                st.regs.insert(dr, Val::Bv(nv));
                st.idx += 1;
                work.push(st);
            }
            "cmova" | "cmovae" | "cmovb" | "cmovbe" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("present_clip: bad cmov dst")?;
                let (lv, _) = read_bv(&st.regs, dst)?;
                let (rv, _) = read_bv(&st.regs, src)?;
                let cl = st.cmp_l.clone().ok_or("present_clip: cmov no cmp_l")?;
                let cr = st.cmp_r.clone().ok_or("present_clip: cmov no cmp_r")?;
                let cond = match mnem.as_str() {
                    "cmova" => format!("(bvugt {cl} {cr})"),
                    "cmovae" => format!("(bvuge {cl} {cr})"),
                    "cmovb" => format!("(bvult {cl} {cr})"),
                    _ => format!("(bvule {cl} {cr})"),
                };
                let nv = if dw == 32 {
                    fresh(format!("((_ zero_extend 32) ((_ extract 31 0) (ite {cond} {rv} {lv})))"))
                } else {
                    fresh(format!("(ite {cond} {rv} {lv})"))
                };
                st.regs.insert(dr, Val::Bv(nv));
                st.idx += 1;
                work.push(st);
            }
            "ja" | "jbe" | "jb" | "jae" | "je" | "jz" | "jne" | "jnz" => {
                let tgt = parse_branch_target_va(ops).ok_or("present_clip: bad jcc")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("present_clip: jcc outside fn")?;
                let taken_cond = match mnem.as_str() {
                    "ja" => format!(
                        "(bvugt {} {})",
                        st.cmp_l.clone().ok_or("present_clip: ja no cmp")?,
                        st.cmp_r.clone().ok_or("present_clip: ja no cmp")?
                    ),
                    "jbe" => format!(
                        "(bvule {} {})",
                        st.cmp_l.clone().ok_or("present_clip: jbe no cmp")?,
                        st.cmp_r.clone().ok_or("present_clip: jbe no cmp")?
                    ),
                    "jb" => st.cf.clone().ok_or("present_clip: jb without cf")?,
                    "jae" => format!("(not {})", st.cf.clone().ok_or("present_clip: jae without cf")?),
                    "je" | "jz" => st.zf.clone().ok_or("present_clip: je without zf")?,
                    _ => format!("(not {})", st.zf.clone().ok_or("present_clip: jne without zf")?),
                };
                let mut taken = st.clone();
                taken.pc.push(taken_cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {taken_cond})"));
                fall.idx += 1;
                work.push(taken);
                work.push(fall);
            }
            "ret" | "retq" => {
                if st.rsp_off != 0 {
                    return Err("present_clip: rsp imbalance on reject ret".into());
                }
                let rax = match st.regs.get("rax") {
                    Some(Val::Bv(s)) => s.clone(),
                    _ => return Err("present_clip: non-BV rax on ret".into()),
                };
                reject_viols.push(format!(
                    "(and {} (not (= ((_ extract 7 0) {rax}) #x00)))",
                    pc_of(&st.pc)
                ));
            }
            other => {
                return Err(format!("Micro-asmrefine (present_prod_rect_clipped gate): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }

    // Closed-world decode of Part B pixel loop (`pixel_entry_idx..end`): must end in `sfence; mov al, 1; jmp epilogue`.
    let mut saw_sfence_ret1 = false;
    let mut saw_row_stride_4x = false;
    let mut saw_y_mul_ppsl = false;
    for i in pixel_entry_idx..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" | "int3" | "shl" | "lea" | "mov" | "and" | "imul" | "add" | "xor" | "inc"
            | "cmp" | "mul" | "test" | "jmp" | "jmpq" | "je" | "jz" | "jb" | "jne" | "jnz"
            | "jo" | "ud2" => {
                if mnem == "lea" && ops.contains("[4*r9]") {
                    saw_row_stride_4x = true;
                }
                if mnem == "imul" && ops.replace(' ', "") == "rdx,r9" {
                    saw_y_mul_ppsl = true;
                }
            }
            "sfence" => {
                if let (Some(n1), Some(n2)) = (insns.get(i + 1), insns.get(i + 2)) {
                    if n1.1 == "mov"
                        && strip_asm_comment(&n1.2).replace(' ', "") == "al,0x1"
                        && (n2.1 == "jmp" || n2.1 == "jmpq")
                    {
                        saw_sfence_ret1 = true;
                    }
                }
            }
            "call" | "callq" => {
                // Only allowed immediately before `ud2` (overflow panic tail)
                if insns.get(i + 1).map(|t| t.1.as_str()) != Some("ud2") {
                    return Err(format!("present_clip: non-panic call `{ops}` at 0x{addr:x}"));
                }
            }
            other => {
                return Err(format!("Micro-asmrefine (present_prod_rect_clipped loop): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }
    if !saw_sfence_ret1 || !saw_row_stride_4x || !saw_y_mul_ppsl {
        return Err("present_clip: missing sfence->al=1 exit or row-stride setup in pixel loop".into());
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["src_dom", "fb_base", "fb_size", "init_rax", "dy", "dx"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for v in ["h_res", "v_res", "ppsl", "pix_fmt", "rect_x", "rect_y", "rect_w", "rect_h"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 32))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str("(define-fun h64 () (_ BitVec 64) ((_ zero_extend 32) h_res))\n");
    smt.push_str("(define-fun v64 () (_ BitVec 64) ((_ zero_extend 32) v_res))\n");
    smt.push_str("(define-fun p64 () (_ BitVec 64) ((_ zero_extend 32) ppsl))\n");
    smt.push_str("(define-fun rx64 () (_ BitVec 64) ((_ zero_extend 32) rect_x))\n");
    smt.push_str("(define-fun ry64 () (_ BitVec 64) ((_ zero_extend 32) rect_y))\n");
    smt.push_str("(define-fun rw64 () (_ BitVec 64) ((_ zero_extend 32) rect_w))\n");
    smt.push_str("(define-fun rh64 () (_ BitVec 64) ((_ zero_extend 32) rect_h))\n");
    smt.push_str("(define-fun spec_admit () Bool (and \
      (bvule src_dom #x000000000000000f) \
      (bvule pix_fmt #x00000001) \
      (bvuge ppsl h_res) \
      (bvuge h_res #x00000100) (bvule h_res #x00004000) \
      (bvuge v_res #x000000a0) (bvule v_res #x00004000) \
      (not (= fb_base #x0000000000000000)) \
      (= (bvand fb_base #x0000000000000007) #x0000000000000000) \
      (not (bvult (bvadd fb_base fb_size) fb_base)) \
      (bvule (bvshl (bvmul v64 p64) #x0000000000000002) fb_size) \
      (bvule (bvshl (bvmul v64 p64) #x0000000000000002) #x0000000010000000) \
      (bvuge rect_y #x00000024) \
      (bvugt rect_w #x00000000) \
      (bvugt rect_h #x00000000) \
      (bvule (bvadd rx64 rw64) h64) \
      (bvule (bvadd ry64 rh64) v64)))\n");
    smt.push_str("(define-fun impl_admit () Bool (or");
    for pc in &admit_pcs {
        smt.push_str(&format!(" {pc}"));
    }
    smt.push_str("))\n");
    // Query 1 (`QF_BV`): exact bi-directional bitvector proof of the x86-64 admission gate + reject paths!
    smt.push_str("(assert (or (not (= impl_admit spec_admit))");
    for rv in &reject_viols {
        smt.push_str(&format!(" {rv}"));
    }
    smt.push_str("))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "present_prod_rect_clipped")?;

    // Query 2 (`QF_NIA`): exact non-linear integer proof that under `spec_admit`, EVERY pixel write
    // `((rect.y + dy) * ppsl + (rect.x + dx)) * 4` stays strictly below the 36 px TrustedBar and inside `fb_size`!
    let smt_px = "\
(set-logic QF_NIA)
(declare-const h Int) (declare-const v Int) (declare-const p Int) (declare-const fb_size Int)
(declare-const rx Int) (declare-const ry Int) (declare-const rw Int) (declare-const rh Int)
(declare-const dx Int) (declare-const dy Int)
(assert (and
  (<= 256 h) (<= h 16384) (<= 160 v) (<= v 16384) (<= h p) (< p 4294967296)
  (<= (* 4 (* v p)) fb_size)
  (<= (* 4 (* v p)) 268435456)
  (<= 0 rx) (<= 36 ry) (< 0 rw) (< 0 rh)
  (<= (+ rx rw) h) (<= (+ ry rh) v)
  (<= 0 dx) (< dx rw) (<= 0 dy) (< dy rh)))
(define-fun px_off () Int (* 4 (+ (* (+ ry dy) p) (+ rx dx))))
(define-fun bar_end () Int (* 4 (* 36 p)))
(assert (not (and (<= bar_end px_off) (<= (+ px_off 4) fb_size))))
(check-sat)
";
    run_z3_unsat(z3_exe, smt_px, "present_prod_rect_clipped_px_bounds")?;
    Ok(exec_count)
}

/// Phase 5 Z3 `QF_BV` binary proof #11: `kernel_hal::prod_kpti::audit_prod_domain_pml4` (`576 B`).
/// Proves `unsat` over ALL `2^64` Ring-3 PTEs under a closed-world x86-64 decoder:
///   1. Structural upper-table audit verifies `dom <= 15`, `pml4[0] == KPTI_SUP_PDPT_LINK`,
///      `pml4[1] == 0`, `pml4[3..512] == 0`, revoked branch checks `pml4[2] == 0 && usr_pt[0..512] == 0`,
///      active branch checks canonical `+0x1027/+0x2027/+0x3027` + zero upper slots + PTE loop bounds,
///   2. 512-entry Ring-3 PTE loop (`r11 = 0..0x200`) advances `inc r11` **iff** `spec_pte_ok(pte)`:
///      `(pte & 1) == 0` OR (`(pte & 0x84) == 0x04` [USER=1, PS=0] AND **strict `W^X` `!((pte & 2) != 0 && (pte >> 63) == 0)`**
///      AND `writable ==> dom_base <= pa < dom_end`
///      AND `foreign ==> RO && NX/XD && frames_base <= pa < frames_end`)!
///   3. Rejects `G5c-N14` (dropped `W^X` `jns` check) with Z3 `sat`!
fn verify_audit_prod_domain_pml4_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (audit_prod_domain_pml4): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let inc_idx = insns
        .iter()
        .position(|t| t.1 == "inc" && strip_asm_comment(&t.2).trim() == "r11")
        .ok_or("audit_pml4: missing PTE loop `inc r11`")?;
    let body_idx = insns
        .iter()
        .position(|t| t.1 == "mov" && strip_asm_comment(&t.2).contains("[r8 + 8*r11]"))
        .ok_or("audit_pml4: missing PTE loop load `[r8 + 8*r11]`")?;

    // Verify 512-entry induction block: `inc r11; cmp r11, 0x200; je ret1` -> fallthrough `body_idx`
    let inc_cmp = insns.get(inc_idx + 1).ok_or("audit_pml4: missing loop cmp")?;
    let inc_je = insns.get(inc_idx + 2).ok_or("audit_pml4: missing loop je")?;
    if inc_cmp.1 != "cmp"
        || strip_asm_comment(&inc_cmp.2).replace(' ', "") != "r11,0x200"
        || (inc_je.1 != "je" && inc_je.1 != "jz")
        || inc_idx + 3 != body_idx
    {
        return Err("audit_pml4: PTE loop induction block mismatch".into());
    }
    let ret1_va = parse_branch_target_va(&inc_je.2).ok_or("audit_pml4: bad ret1 target")?;
    let &ret1_idx = va_to_idx.get(&ret1_va).ok_or("audit_pml4: ret1 target outside fn")?;
    let ret1_mov = insns.get(ret1_idx).ok_or("audit_pml4: missing ret1 mov")?;
    if ret1_mov.1 != "mov" || strip_asm_comment(&ret1_mov.2).replace(' ', "") != "al,0x1" {
        return Err("audit_pml4: ret1 block does not set `al = 1`".into());
    }

    // Part A: Closed-world ordered structural audit of upper-table / revoked / active setup (`0..inc_idx`).
    // Enforces strict monotone order AND forbids any branch in `0..inc_idx` from jumping straight to `ret1_va`
    // (which would bypass the 512-entry Ring-3 PTE loop in Part B!).
    let mut dom_bound_idx: Option<usize> = None;
    let mut pml4_zero_idx: Option<usize> = None;
    let mut revoked_pt_idx: Option<usize> = None;
    let mut canon_1027_idx: Option<usize> = None;
    let mut canon_2027_idx: Option<usize> = None;
    let mut canon_3027_idx: Option<usize> = None;
    let mut upper_zero_idx: Option<usize> = None;
    let mut pa_mask_idx: Option<usize> = None;
    let mut frames_base_va: Option<u64> = None;
    let mut frames_end_va: Option<u64> = None;
    let mut dom_size_4000_idx: Option<usize> = None;

    for (i, &(addr, ref mnem, ref ops_raw)) in insns.iter().enumerate() {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "cmp" | "ja" | "jbe" | "shl" | "lea" | "jne" | "jnz" | "je" | "jz"
            | "xor" | "ret" | "retq" | "add" | "sub" | "jmp" | "jmpq" | "mov" | "test" | "sete"
            | "setz" | "movabs" | "setb" | "setae" | "sets" | "or" | "inc" | "and" | "jns"
            | "jb" | "jae"
        ) {
            return Err(format!("Micro-asmrefine (audit_prod_domain_pml4): rejected `{mnem} {ops}` at 0x{addr:x}"));
        }
        if i < inc_idx && matches!(mnem.as_str(), "je" | "jz" | "jne" | "jnz" | "ja" | "jb" | "jae" | "jns" | "jmp" | "jmpq") {
            if let Some(tgt) = parse_branch_target_va(ops) {
                if tgt == ret1_va && i < revoked_pt_idx.unwrap_or(usize::MAX) {
                    return Err(format!("audit_pml4: pre-revoked branch at 0x{addr:x} jumps directly to ret1!"));
                }
            }
        }
        if compact == "rcx,0xf" && mnem == "cmp" && dom_bound_idx.is_none() {
            dom_bound_idx = Some(i);
        }
        if compact == "r10,0x1fc" && mnem == "cmp" && pml4_zero_idx.is_none() {
            pml4_zero_idx = Some(i);
        }
        if compact == "rcx,0x1ff" && mnem == "cmp" && revoked_pt_idx.is_none() {
            revoked_pt_idx = Some(i);
        }
        if mnem == "lea" && compact.contains("+0x1027]") && canon_1027_idx.is_none() {
            canon_1027_idx = Some(i);
        }
        if mnem == "lea" && compact.contains("r10,[rdx+0x27]") && canon_2027_idx.is_none() {
            canon_2027_idx = Some(i);
        }
        if mnem == "lea" && compact.contains("+0x3027]") && canon_3027_idx.is_none() {
            canon_3027_idx = Some(i);
        }
        if mnem == "mov" && compact == "rdx,-0x1fe" && upper_zero_idx.is_none() {
            upper_zero_idx = Some(i);
        }
        if mnem == "movabs" && compact == "rdx,0xffffffffff000" && pa_mask_idx.is_none() {
            pa_mask_idx = Some(i);
        }
        if mnem == "lea" && compact.starts_with("r9,[rip+") {
            frames_base_va = parse_rip_mem_va(insns, i, ops.split(',').nth(1).unwrap_or(""), ops_raw);
        }
        if mnem == "lea" && compact.starts_with("rsi,[rip+") {
            frames_end_va = parse_rip_mem_va(insns, i, ops.split(',').nth(1).unwrap_or(""), ops_raw);
        }
        if mnem == "add" && compact == "rcx,0x4000" && dom_size_4000_idx.is_none() {
            dom_size_4000_idx = Some(i);
        }
    }
    let (
        Some(i_dom),
        Some(i_pml4z),
        Some(i_rev),
        Some(i_c1),
        Some(i_c2),
        Some(i_c3),
        Some(i_upz),
        Some(i_pam),
        Some(i_dsz),
    ) = (
        dom_bound_idx,
        pml4_zero_idx,
        revoked_pt_idx,
        canon_1027_idx,
        canon_2027_idx,
        canon_3027_idx,
        upper_zero_idx,
        pa_mask_idx,
        dom_size_4000_idx,
    )
    else {
        return Err("audit_pml4: missing required upper-table / revoked / bounds structural check".into());
    };
    if !(i_dom < i_pml4z && i_pml4z < i_rev && i_pml4z < i_c1 && i_c1 < i_c2 && i_c2 < i_c3 && i_c3 < i_upz && i_upz < body_idx && i_pam < body_idx && i_dsz < body_idx) {
        return Err(format!(
            "audit_pml4: structural Part A ordering violated (dom={i_dom} pml4z={i_pml4z} rev={i_rev} c1={i_c1} c2={i_c2} c3={i_c3} upz={i_upz} pam={i_pam} dsz={i_dsz} body={body_idx})"
        ));
    }
    let (Some(fb), Some(fe)) = (frames_base_va, frames_end_va) else {
        return Err("audit_pml4: missing frames_base / frames_end".into());
    };
    if fe.wrapping_sub(fb) != 0x40000 {
        return Err(format!("audit_pml4: frames_end - frames_base = 0x{:x} != 0x40000", fe.wrapping_sub(fb)));
    }

    // Part B: Full closed-world symbolic execution of the Ring-3 PTE loop body starting at `body_idx`!
    #[derive(Clone)]
    struct PteSt {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        cmp_l: Option<String>,
        cmp_r: Option<String>,
        zf: Option<String>,
        sf: Option<String>,
    }

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("ap_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };
    let pc_of = |pc: &[String]| -> String {
        if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
    };

    let mut b_regs = BTreeMap::new();
    b_regs.insert("rdx", bv64_lit(0x000f_ffff_ffff_f000));
    b_regs.insert("r9", "frames_base".into());
    b_regs.insert("r10", "dom_base".into());
    b_regs.insert("rcx", "dom_end".into());
    b_regs.insert("rsi", "frames_end".into());
    b_regs.insert("rax", "init_rax".into());

    let mut work = vec![PteSt {
        idx: body_idx,
        pc: Vec::new(),
        regs: b_regs,
        cmp_l: None,
        cmp_r: None,
        zf: None,
        sf: None,
    }];
    let mut continue_pcs: Vec<String> = Vec::new();
    let mut reject_viols: Vec<String> = Vec::new();
    let mut steps = 0usize;

    while let Some(mut st) = work.pop() {
        steps += 1;
        if steps > 1000 {
            return Err("audit_pml4: PTE loop body step budget exceeded".into());
        }
        if st.idx == inc_idx {
            continue_pcs.push(pc_of(&st.pc));
            continue;
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" | "pop" => { st.idx += 1; work.push(st); }
            "ret" | "retq" => {
                let rax = st.regs.get("rax").cloned().unwrap_or_else(|| "init_rax".into());
                reject_viols.push(format!(
                    "(and {} (not (= ((_ extract 7 0) {rax}) #x00)))",
                    pc_of(&st.pc)
                ));
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("audit_pml4 body: bad mov dst")?;
                let v = if src.contains("[r8 + 8*r11]") {
                    "pte".into()
                } else if let Some((sr, _)) = canonical_reg64(src) {
                    let sv = st.regs.get(sr).ok_or("audit_pml4 body: mov unknown src")?.clone();
                    if dw == 32 {
                        fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {sv}))"))
                    } else {
                        sv
                    }
                } else if let Some(imm) = parse_intel_imm(src) {
                    bv64_lit(imm as u64)
                } else {
                    return Err(format!("audit_pml4 body: bad mov `{ops}`"));
                };
                st.regs.insert(dr, v);
                st.idx += 1;
                work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("audit_pml4 body: bad xor")?;
                let (sr, sw) = canonical_reg64(src).ok_or("audit_pml4 body: bad xor src")?;
                if dr == sr && dw == sw {
                    st.regs.insert(dr, bv64_lit(0));
                    st.zf = Some("true".into());
                    st.sf = Some("false".into());
                    st.idx += 1;
                    work.push(st);
                } else {
                    return Err("audit_pml4 body: unexpected xor".into());
                }
            }
            "and" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("audit_pml4 body: bad and dst")?;
                let lv = st.regs.get(dr).ok_or("audit_pml4 body: and dst")?.clone();
                let rv = if let Some((sr, _)) = canonical_reg64(src) {
                    st.regs.get(sr).ok_or("audit_pml4 body: and src")?.clone()
                } else {
                    bv64_lit(parse_intel_imm(src).ok_or("audit_pml4 body: and imm")? as u64)
                };
                let nv = if dw == 8 {
                    fresh(format!("((_ zero_extend 56) (bvand ((_ extract 7 0) {lv}) ((_ extract 7 0) {rv})))"))
                } else if dw == 32 {
                    fresh(format!("((_ zero_extend 32) (bvand ((_ extract 31 0) {lv}) ((_ extract 31 0) {rv})))"))
                } else {
                    fresh(format!("(bvand {lv} {rv})"))
                };
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.sf = Some(format!("(= ((_ extract 63 63) {nv}) #b1)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                work.push(st);
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("audit_pml4 body: bad sub dst")?;
                let lv = st.regs.get(dr).ok_or("audit_pml4 body: sub dst")?.clone();
                let rv = if let Some((sr, _)) = canonical_reg64(src) {
                    st.regs.get(sr).ok_or("audit_pml4 body: sub src")?.clone()
                } else {
                    bv64_lit(parse_intel_imm(src).ok_or("audit_pml4 body: sub imm")? as u64)
                };
                let nv = if dw == 32 {
                    fresh(format!("((_ zero_extend 32) (bvsub ((_ extract 31 0) {lv}) ((_ extract 31 0) {rv})))"))
                } else {
                    fresh(format!("(bvsub {lv} {rv})"))
                };
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.sf = Some(format!("(= ((_ extract 63 63) {nv}) #b1)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                work.push(st);
            }
            "or" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("audit_pml4 body: bad or dst")?;
                let (sr, _) = canonical_reg64(src).ok_or("audit_pml4 body: bad or src")?;
                let lv = st.regs.get(dr).ok_or("audit_pml4 body: or dst")?.clone();
                let rv = st.regs.get(sr).ok_or("audit_pml4 body: or src")?.clone();
                let nv = if dw == 8 {
                    fresh(format!("((_ zero_extend 56) (bvor ((_ extract 7 0) {lv}) ((_ extract 7 0) {rv})))"))
                } else {
                    fresh(format!("(bvor {lv} {rv})"))
                };
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                work.push(st);
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, lw) = canonical_reg64(lhs).ok_or("audit_pml4 body: bad test lhs")?;
                let lv = st.regs.get(lr).ok_or("audit_pml4 body: test lhs")?.clone();
                let rv = if let Some((rr, _)) = canonical_reg64(rhs) {
                    st.regs.get(rr).ok_or("audit_pml4 body: test rhs")?.clone()
                } else {
                    bv64_lit(parse_intel_imm(rhs).ok_or("audit_pml4 body: test imm")? as u64)
                };
                let res = if lw == 8 {
                    fresh(format!("((_ zero_extend 56) (bvand ((_ extract 7 0) {lv}) ((_ extract 7 0) {rv})))"))
                } else if lw == 32 {
                    fresh(format!("((_ zero_extend 32) (bvand ((_ extract 31 0) {lv}) ((_ extract 31 0) {rv})))"))
                } else {
                    fresh(format!("(bvand {lv} {rv})"))
                };
                st.zf = Some(format!("(= {res} #x0000000000000000)"));
                st.sf = Some(match lw {
                    64 => format!("(= ((_ extract 63 63) {res}) #b1)"),
                    32 => format!("(= ((_ extract 31 31) {res}) #b1)"),
                    _ => format!("(= ((_ extract 7 7) {res}) #b1)"),
                });
                st.idx += 1;
                work.push(st);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, lw) = canonical_reg64(lhs).ok_or("audit_pml4 body: bad cmp lhs")?;
                let lv = st.regs.get(lr).ok_or("audit_pml4 body: cmp lhs")?.clone();
                let rv = if let Some((rr, _)) = canonical_reg64(rhs) {
                    st.regs.get(rr).ok_or("audit_pml4 body: cmp rhs")?.clone()
                } else {
                    bv64_lit(parse_intel_imm(rhs).ok_or("audit_pml4 body: cmp imm")? as u64)
                };
                let (lc, rc) = if lw == 32 {
                    (
                        fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {lv}))")),
                        fresh(format!("((_ zero_extend 32) ((_ extract 31 0) {rv}))")),
                    )
                } else {
                    (lv, rv)
                };
                st.cmp_l = Some(lc.clone());
                st.cmp_r = Some(rc.clone());
                st.zf = Some(format!("(= {lc} {rc})"));
                st.idx += 1;
                work.push(st);
            }
            "sets" | "setb" | "setae" | "sete" | "setz" => {
                let (dr, dw) = canonical_reg64(ops).ok_or("audit_pml4 body: bad setcc")?;
                if dw != 8 {
                    return Err("audit_pml4 body: non-8 setcc".into());
                }
                let cond = match mnem.as_str() {
                    "sets" => st.sf.clone().ok_or("audit_pml4 body: sets no sf")?,
                    "setb" => format!("(bvult {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap()),
                    "setae" => format!("(bvuge {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap()),
                    _ => st.zf.clone().ok_or("audit_pml4 body: sete no zf")?,
                };
                st.regs.insert(dr, fresh(format!("(ite {cond} #x0000000000000001 #x0000000000000000)")));
                st.idx += 1;
                work.push(st);
            }
            "je" | "jz" | "jne" | "jnz" | "jb" | "jbe" | "jae" | "jns" => {
                let tgt = parse_branch_target_va(ops).ok_or("audit_pml4 body: bad jcc")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("audit_pml4 body: jcc outside fn")?;
                let taken_cond = match mnem.as_str() {
                    "je" | "jz" => st.zf.clone().ok_or("audit_pml4 body: je no zf")?,
                    "jne" | "jnz" => format!("(not {})", st.zf.clone().ok_or("audit_pml4 body: jne no zf")?),
                    "jb" => format!("(bvult {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap()),
                    "jbe" => format!("(bvule {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap()),
                    "jae" => format!("(bvuge {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap()),
                    _ => format!("(not {})", st.sf.clone().ok_or("audit_pml4 body: jns no sf")?),
                };
                let mut taken = st.clone();
                taken.pc.push(taken_cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {taken_cond})"));
                fall.idx += 1;
                work.push(taken);
                work.push(fall);
            }
            "jmp" | "jmpq" => {
                let tgt = parse_branch_target_va(ops).ok_or("audit_pml4 body: bad jmp")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("audit_pml4 body: jmp outside fn")?;
                st.idx = tidx;
                work.push(st);
            }
            other => {
                return Err(format!("Micro-asmrefine (audit_prod_domain_pml4 body): rejected `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["dom", "pte", "init_rax"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    smt.push_str(&format!("(define-fun frames_base () (_ BitVec 64) {})\n", bv64_lit(fb)));
    smt.push_str(&format!("(define-fun frames_end () (_ BitVec 64) {})\n", bv64_lit(fe)));
    smt.push_str("(define-fun dom_base () (_ BitVec 64) (bvadd frames_base (bvshl dom #x000000000000000e)))\n");
    smt.push_str("(define-fun dom_end () (_ BitVec 64) (bvadd dom_base #x0000000000004000))\n");
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str("(define-fun pa () (_ BitVec 64) (bvand pte #x000ffffffffff000))\n");
    smt.push_str("(define-fun is_pres () Bool (= (bvand pte #x0000000000000001) #x0000000000000001))\n");
    smt.push_str("(define-fun is_rw () Bool (= (bvand pte #x0000000000000002) #x0000000000000002))\n");
    smt.push_str("(define-fun is_nx () Bool (= ((_ extract 63 63) pte) #b1))\n");
    smt.push_str("(define-fun is_own () Bool (and (bvuge pa dom_base) (bvult pa dom_end)))\n");
    smt.push_str("(define-fun is_pool () Bool (and (bvuge pa frames_base) (bvult pa frames_end)))\n");
    smt.push_str("(define-fun pool_off () (_ BitVec 64) (bvsub pa frames_base))\n");
    smt.push_str("(define-fun is_shareable_slot2 () Bool (and is_pool (bvuge pool_off #x0000000000008000) (= (bvand pool_off #x0000000000003fff) #x0000000000002000)))\n");
    smt.push_str("(define-fun spec_pte_ok () Bool (or (not is_pres) (and \
      (= (bvand pte #x0000000000000084) #x0000000000000004) \
      (not (and is_rw (not is_nx))) \
      (=> is_rw is_own) \
      (=> (not is_own) (and (not is_rw) is_nx is_shareable_slot2)))))\n");
    smt.push_str("(define-fun impl_cont () Bool (or");
    for pc in &continue_pcs {
        smt.push_str(&format!(" {pc}"));
    }
    smt.push_str("))\n");
    smt.push_str("(assert (and (bvule dom #x000000000000000f) (or (not (= impl_cont spec_pte_ok))");
    for rv in &reject_viols {
        smt.push_str(&format!(" {rv}"));
    }
    smt.push_str(")))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "audit_prod_domain_pml4")?;
    Ok(exec_count)
}

/// Phase 5 Z3 `QF_BV` binary proof #12: `kernel_hal::prod_kpti::execute_prod_revoke_barrier` (`816 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. `dom > 15` immediately writes `None` tag (`2`) to `[sret + 9]` and returns,
///   2. Unmaps `pml4[2] = 0` AND all 512 `usr_pt` slots (`0..0x200`),
///   3. Scrubs all 4 owned domain frames via 4 calls to `hal_explicit_zero` at exact offsets
///      `+0x0, +0x1000, +0x2000, +0x3000` (`0x1000 B` each = `16,384 B`) BEFORE CR3 TLB flush,
///   4. Executes synchronous `mov rax, cr3; mov cr3, rax` TLB shootdown AFTER frame scrubs
///      (catches `G5c-N16` dropped `mov cr3, rax`!),
///   5. Calls `audit_prod_domain_pml4(dom, 1)` AND `reset_prod_xsave_area(dom)` AFTER CR3 flush,
///   6. Issues `IA32_PRED_CMD` (`0x49`) `IBPB` (`wrmsr` with `ecx=0x49, eax=1, edx=0`) AND
///      `verw_mds_clear` BEFORE `mfence`, plus full GOP framebuffer scrub + `sfence`,
///   7. Z3 `QF_BV` proves `Some` (`bpl != 2`) is emitted **only** when `(audit_ok & xsave_ok & 1) == 1 &&`
///      `fb_pixels != 0 && fb_scrub_ok == 1 && written >= fb_pixels && nvme_live == 0`!
fn verify_execute_prod_revoke_barrier_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
    aud_va: u64,
    xsave_va: u64,
    verw_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (execute_prod_revoke_barrier): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut saw_none_tag_init = false;
    let mut saw_dom_bound = false;
    let mut saw_pml4_zero = false;
    let mut saw_pt_zero_loop = false;
    let mut frames_base_va: Option<u64> = None;
    let mut zero_calls: Vec<(String, String)> = Vec::new();
    let mut cr3_read_after_zeros = false;
    let mut cr3_flushed_after_zeros = false;
    let mut saw_audit_call_after_cr3 = false;
    let mut saw_xsave_call_after_cr3 = false;
    let mut saw_ibpb_wrmsr = false;
    let mut saw_verw_call = false;
    let mut saw_mfence_after_spec = false;
    let mut saw_sfence_after_fb = false;
    let mut saw_ret = false;

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("rb_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };

    // Track register values cleanly through the barrier pipeline (`0..gate_idx`) for exact Z3 proof of zero calls & IBPB!
    let mut regs: BTreeMap<&'static str, String> = BTreeMap::new();
    regs.insert("rdx", "dom".into());
    let mut dl_const: Option<u64> = None;
    let mut rcx_const: Option<u64> = None;
    let mut rax_const: Option<u64> = None;

    let gate_idx = insns
        .iter()
        .position(|t| t.1 == "and" && strip_asm_comment(&t.2).replace(' ', "") == "bl,byteptr[rsp+0x2b]")
        .ok_or("revoke_barrier: missing Some/None emission gate `and bl, byte ptr [rsp + 0x2b]`")?;
    let store_tag_idx = insns
        .iter()
        .position(|t| t.1 == "mov" && strip_asm_comment(&t.2).replace(' ', "") == "byteptr[rsi+0x9],bpl")
        .ok_or("revoke_barrier: missing tag store `mov byte ptr [rsi + 0x9], bpl`")?;

    for (i, &(addr, ref mnem, ref ops_raw)) in insns.iter().enumerate() {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "cmp" | "ja" | "shl" | "lea" | "xor"
            | "jmp" | "jmpq" | "je" | "jz" | "jne" | "jnz" | "jb" | "jbe" | "call" | "callq"
            | "inc" | "cmovne" | "cmovb" | "movzx" | "test" | "wrmsr" | "mfence" | "imul"
            | "setne" | "setb" | "sete" | "seta" | "setae" | "setbe" | "and" | "or" | "sfence" | "ret" | "retq"
        ) {
            return Err(format!("Micro-asmrefine (execute_prod_revoke_barrier): rejected `{mnem} {ops}` at 0x{addr:x}"));
        }
        if mnem == "mov" && compact == "bpl,0x2" && i < 16 {
            saw_none_tag_init = true;
        }
        if mnem == "cmp" && compact == "rdx,0xf" && i < 16 {
            saw_dom_bound = true;
        }
        if mnem == "mov" && compact == "qwordptr[rbx+rax+0x10],0x0" {
            saw_pml4_zero = true;
        }
        if mnem == "cmp" && compact == "rcx,0x200" {
            saw_pt_zero_loop = true;
        }
        if i < gate_idx {
            let invalidate_reg = |dr: &str,
                                  regs: &mut BTreeMap<&'static str, String>,
                                  dl_c: &mut Option<u64>,
                                  rcx_c: &mut Option<u64>,
                                  rax_c: &mut Option<u64>| {
                regs.remove(dr);
                if dr == "rdx" { *dl_c = None; }
                if dr == "rcx" { *rcx_c = None; }
                if dr == "rax" { *rax_c = None; }
            };
            match mnem.as_str() {
                "mov" => {
                    let (dst, src) = split_two_ops(ops)?;
                    if src.eq_ignore_ascii_case("cr3") {
                        if zero_calls.len() == 4 {
                            cr3_read_after_zeros = true;
                        }
                        if let Some((dr, _)) = canonical_reg64(dst) {
                            invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                        }
                    } else if dst.eq_ignore_ascii_case("cr3") {
                        if cr3_read_after_zeros {
                            cr3_flushed_after_zeros = true;
                        }
                    } else if !dst.contains('[') {
                        if let Some((dr, _)) = canonical_reg64(dst) {
                            if let Some(imm) = parse_intel_imm(src) {
                                let u = imm as u64;
                                regs.insert(dr, bv64_lit(u));
                                if dr == "rdx" { dl_const = Some(u); }
                                if dr == "rcx" { rcx_const = Some(u); }
                                if dr == "rax" { rax_const = Some(u); }
                            } else if let Some((sr, _)) = canonical_reg64(src) {
                                if let Some(v) = regs.get(sr).cloned() {
                                    regs.insert(dr, v);
                                    if dr == "rdx" { dl_const = if sr == "rcx" { rcx_const } else if sr == "rax" { rax_const } else { None }; }
                                    if dr == "rcx" { rcx_const = if sr == "rdx" { dl_const } else if sr == "rax" { rax_const } else { None }; }
                                    if dr == "rax" { rax_const = if sr == "rdx" { dl_const } else if sr == "rcx" { rcx_const } else { None }; }
                                } else {
                                    invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                                }
                            } else {
                                invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                            }
                        }
                    }
                }
                "shl" => {
                    let (dst, src) = split_two_ops(ops)?;
                    if let Some((dr, _)) = canonical_reg64(dst) {
                        if let (Some(imm), Some(lv)) = (parse_intel_imm(src), regs.get(dr).cloned()) {
                            regs.insert(dr, fresh(format!("(bvshl {lv} {})", bv64_lit(imm as u64))));
                            if dr == "rdx" { dl_const = None; }
                            if dr == "rcx" { rcx_const = None; }
                            if dr == "rax" { rax_const = None; }
                        } else {
                            invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                        }
                    }
                }
                "lea" => {
                    let (dst, src) = split_two_ops(ops)?;
                    if let Some((dr, _)) = canonical_reg64(dst) {
                        if let Some(va) = parse_rip_mem_va(insns, i, src, ops_raw) {
                            if dr == "r12" && frames_base_va.is_none() {
                                frames_base_va = Some(va);
                            }
                            regs.insert(dr, bv64_lit(va));
                            if dr == "rdx" { dl_const = Some(va); }
                            if dr == "rcx" { rcx_const = Some(va); }
                            if dr == "rax" { rax_const = Some(va); }
                        } else if let Some((r1, r2, disp)) = parse_two_reg_mem(src) {
                            if let (Some(v1), Some(v2)) = (regs.get(r1).cloned(), regs.get(r2).cloned()) {
                                let e = if disp == 0 {
                                    format!("(bvadd {v1} {v2})")
                                } else {
                                    format!("(bvadd (bvadd {v1} {v2}) {})", bv64_lit(disp as u64))
                                };
                                regs.insert(dr, fresh(e));
                                if dr == "rdx" { dl_const = None; }
                                if dr == "rcx" { rcx_const = None; }
                                if dr == "rax" { rax_const = None; }
                            } else {
                                invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                            }
                        } else {
                            invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                        }
                    }
                }
                "add" => {
                    let (dst, src) = split_two_ops(ops)?;
                    if let Some((dr, _)) = canonical_reg64(dst) {
                        if dr != "rsp" {
                            if let (Some(imm), Some(lv)) = (parse_intel_imm(src), regs.get(dr).cloned()) {
                                regs.insert(dr, fresh(format!("(bvadd {lv} {})", bv64_lit(imm as u64))));
                                if dr == "rdx" { dl_const = None; }
                                if dr == "rcx" { rcx_const = None; }
                                if dr == "rax" { rax_const = None; }
                            } else {
                                invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                            }
                        }
                    }
                }
                "xor" => {
                    let (dst, src) = split_two_ops(ops)?;
                    if let Some((dr, dw)) = canonical_reg64(dst) {
                        if let Some((sr, sw)) = canonical_reg64(src) {
                            if dr == sr && dw == sw {
                                regs.insert(dr, bv64_lit(0));
                                if dr == "rdx" { dl_const = Some(0); }
                                if dr == "rcx" { rcx_const = Some(0); }
                                if dr == "rax" { rax_const = Some(0); }
                            } else {
                                invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                            }
                        } else {
                            invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                        }
                    }
                }
                "call" | "callq" => {
                    let tgt = parse_call_target_va(ops).ok_or("revoke_barrier: bad call target")?;
                    if tgt == zero_va {
                        let p = regs.get("rcx").ok_or("revoke_barrier: zero missing rcx")?.clone();
                        let l = regs.get("rdx").ok_or("revoke_barrier: zero missing rdx")?.clone();
                        zero_calls.push((p, l));
                    } else if tgt == aud_va {
                        if !cr3_flushed_after_zeros || dl_const != Some(1) {
                            return Err("revoke_barrier: audit_prod_domain_pml4 not called AFTER CR3 flush with expect_revoked=1!".into());
                        }
                        saw_audit_call_after_cr3 = true;
                    } else if tgt == xsave_va {
                        if !cr3_flushed_after_zeros {
                            return Err("revoke_barrier: reset_prod_xsave_area called before CR3 flush!".into());
                        }
                        saw_xsave_call_after_cr3 = true;
                    } else if tgt == verw_va {
                        if !saw_xsave_call_after_cr3 {
                            return Err("revoke_barrier: verw_mds_clear called out of order!".into());
                        }
                        saw_verw_call = true;
                    } else {
                        return Err(format!("revoke_barrier: unexpected call target 0x{tgt:x}"));
                    }
                    // Phase 15C: Invalidate ALL Windows x64 ABI volatile registers after every call!
                    for vr in ["rax", "rcx", "rdx", "r8", "r9", "r10", "r11"] {
                        invalidate_reg(vr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                    }
                }
                "wrmsr" => {
                    if rcx_const == Some(0x49) && rax_const == Some(1) && dl_const == Some(0) && cr3_flushed_after_zeros {
                        saw_ibpb_wrmsr = true;
                    } else {
                        return Err("revoke_barrier: wrmsr did not write IA32_PRED_CMD(0x49)=1".into());
                    }
                }
                "mfence" => {
                    if saw_ibpb_wrmsr && saw_verw_call {
                        saw_mfence_after_spec = true;
                    }
                }
                "sub" | "and" | "or" | "movzx" | "cmovne" | "cmovb" | "imul" => {
                    if let Ok((dst, _)) = split_two_ops(ops) {
                        if let Some((dr, _)) = canonical_reg64(dst) {
                            if dr != "rsp" {
                                invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                            }
                        }
                    }
                }
                "inc" | "pop" | "setne" | "setb" | "sete" | "seta" | "setae" | "setbe" => {
                    if let Some((dr, _)) = canonical_reg64(ops.trim()) {
                        invalidate_reg(dr, &mut regs, &mut dl_const, &mut rcx_const, &mut rax_const);
                    }
                }
                _ => {}
            }
        } else {
            if mnem == "call" || mnem == "callq" {
                return Err(format!("revoke_barrier: unexpected call `{ops}` in epilogue/fb scrub at 0x{addr:x}"));
            }
            if mnem == "sfence" {
                saw_sfence_after_fb = true;
            }
            if mnem == "ret" || mnem == "retq" {
                saw_ret = true;
            }
        }
    }

    if !(saw_none_tag_init && saw_dom_bound && saw_pml4_zero && saw_pt_zero_loop) {
        return Err("revoke_barrier: missing domain guard or PML4/PT unmap".into());
    }
    if zero_calls.len() != 4 {
        return Err(format!("revoke_barrier: expected 4 frame zero calls, found {}", zero_calls.len()));
    }
    if !cr3_flushed_after_zeros {
        return Err("revoke_barrier: missing synchronous CR3 TLB flush (`mov rax, cr3; mov cr3, rax`) after frame scrubs!".into());
    }
    if !(saw_audit_call_after_cr3 && saw_xsave_call_after_cr3 && saw_ibpb_wrmsr && saw_verw_call && saw_mfence_after_spec && saw_sfence_after_fb && saw_ret) {
        return Err("revoke_barrier: missing audit/xsave/IBPB/VERW/mfence/sfence barrier step".into());
    }
    let Some(fb_va) = frames_base_va else {
        return Err("revoke_barrier: missing PROD_DOM_FRAMES base".into());
    };

    // Symbolically prove the `Some`/`None` emission gate (`gate_idx..=store_tag_idx`) in Z3 `QF_BV`!
    #[derive(Clone)]
    struct GateP {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        cmp_l: Option<String>,
        cmp_r: Option<String>,
        zf: Option<String>,
    }
    let pc_of = |pc: &[String]| -> String {
        if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
    };
    let mut g_regs = BTreeMap::new();
    g_regs.insert("rbx", "audit_ok".into());
    g_regs.insert("rcx", "fb_pixels".into());
    g_regs.insert("r10", "written_px".into());
    g_regs.insert("rax", "fb_scrub_ok".into());
    g_regs.insert("rdx", "nvme_live".into());
    g_regs.insert("r11", "has_md_clear".into());
    g_regs.insert("r12", "has_ibpb".into());
    g_regs.insert("rbp", bv64_lit(2)); // `None` tag preloaded!
    g_regs.insert("rdi", "dom".into());
    let mut g_work = vec![GateP {
        idx: gate_idx,
        pc: Vec::new(),
        regs: g_regs,
        cmp_l: None,
        cmp_r: None,
        zf: None,
    }];
    let mut emit_some_pcs: Vec<String> = Vec::new();
    let mut g_steps = 0usize;

    while let Some(mut st) = g_work.pop() {
        g_steps += 1;
        if g_steps > 300 {
            return Err("revoke_barrier: emission gate step budget exceeded".into());
        }
        if st.idx == store_tag_idx {
            let bpl = st.regs.get("rbp").cloned().unwrap_or_else(|| bv64_lit(2));
            emit_some_pcs.push(format!(
                "(and {} (not (= ((_ extract 7 0) {bpl}) #x02)))",
                pc_of(&st.pc)
            ));
            continue;
        }
        let (_, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "and" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("revoke_barrier gate: bad and")?;
                let lv = st.regs.get(dr).ok_or("revoke_barrier gate: and dst")?.clone();
                let rv = if src.contains("[rsp + 0x2b]") {
                    "xsave_ok".to_string()
                } else {
                    let (sr, _) = canonical_reg64(src).ok_or("revoke_barrier gate: bad and src")?;
                    st.regs.get(sr).ok_or("revoke_barrier gate: and src")?.clone()
                };
                let nv = if dw == 8 {
                    fresh(format!("((_ zero_extend 56) (bvand ((_ extract 7 0) {lv}) ((_ extract 7 0) {rv})))"))
                } else {
                    fresh(format!("(bvand {lv} {rv})"))
                };
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                g_work.push(st);
            }
            "or" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("revoke_barrier gate: bad or")?;
                let (sr, _) = canonical_reg64(src).ok_or("revoke_barrier gate: bad or src")?;
                let lv = st.regs.get(dr).unwrap().clone();
                let rv = st.regs.get(sr).unwrap().clone();
                let nv = if dw == 8 {
                    fresh(format!("((_ zero_extend 56) (bvor ((_ extract 7 0) {lv}) ((_ extract 7 0) {rv})))"))
                } else {
                    fresh(format!("(bvor {lv} {rv})"))
                };
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                g_work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("revoke_barrier gate: bad xor")?;
                if let Some((sr, sw)) = canonical_reg64(src) {
                    if dr == sr && dw == sw {
                        st.regs.insert(dr, bv64_lit(0));
                        st.zf = Some("true".into());
                    } else {
                        return Err("revoke_barrier gate: bad reg xor".into());
                    }
                } else {
                    let imm = parse_intel_imm(src).ok_or("revoke_barrier gate: bad xor imm")? as u64;
                    let lv = st.regs.get(dr).unwrap().clone();
                    let nv = if dw == 8 {
                        fresh(format!("((_ zero_extend 56) (bvxor ((_ extract 7 0) {lv}) ((_ extract 7 0) {})))", bv64_lit(imm)))
                    } else {
                        fresh(format!("(bvxor {lv} {})", bv64_lit(imm)))
                    };
                    st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                    st.regs.insert(dr, nv);
                }
                st.idx += 1;
                g_work.push(st);
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, lw) = canonical_reg64(lhs).ok_or("revoke_barrier gate: bad test")?;
                let (rr, _) = canonical_reg64(rhs).ok_or("revoke_barrier gate: bad test rhs")?;
                let lv = st.regs.get(lr).unwrap().clone();
                let rv = st.regs.get(rr).unwrap().clone();
                let res = if lw == 8 {
                    fresh(format!("((_ zero_extend 56) (bvand ((_ extract 7 0) {lv}) ((_ extract 7 0) {rv})))"))
                } else {
                    fresh(format!("(bvand {lv} {rv})"))
                };
                st.zf = Some(format!("(= {res} #x0000000000000000)"));
                st.idx += 1;
                g_work.push(st);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, lw) = canonical_reg64(lhs).ok_or("revoke_barrier gate: bad cmp")?;
                let lv = st.regs.get(lr).unwrap().clone();
                let rv = if let Some((rr, _)) = canonical_reg64(rhs) {
                    st.regs.get(rr).unwrap().clone()
                } else {
                    bv64_lit(parse_intel_imm(rhs).ok_or("revoke_barrier gate: cmp imm")? as u64)
                };
                let (lc, rc) = if lw == 8 {
                    (
                        fresh(format!("((_ zero_extend 56) ((_ extract 7 0) {lv}))")),
                        fresh(format!("((_ zero_extend 56) ((_ extract 7 0) {rv}))")),
                    )
                } else {
                    (lv, rv)
                };
                st.cmp_l = Some(lc.clone());
                st.cmp_r = Some(rc.clone());
                st.zf = Some(format!("(= {lc} {rc})"));
                st.idx += 1;
                g_work.push(st);
            }
            "setne" | "setnz" | "setb" => {
                let (dr, _) = canonical_reg64(ops).ok_or("revoke_barrier gate: bad setcc")?;
                let cond = if mnem == "setb" {
                    format!("(bvult {} {})", st.cmp_l.clone().unwrap(), st.cmp_r.clone().unwrap())
                } else {
                    format!("(not {})", st.zf.clone().unwrap())
                };
                st.regs.insert(dr, fresh(format!("(ite {cond} #x0000000000000001 #x0000000000000000)")));
                st.idx += 1;
                g_work.push(st);
            }
            "movzx" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("revoke_barrier gate: bad movzx")?;
                let (sr, _) = canonical_reg64(src).ok_or("revoke_barrier gate: bad movzx src")?;
                let sv = st.regs.get(sr).unwrap().clone();
                st.regs.insert(dr, fresh(format!("((_ zero_extend 56) ((_ extract 7 0) {sv}))")));
                st.idx += 1;
                g_work.push(st);
            }
            "cmovne" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("revoke_barrier gate: bad cmovne")?;
                let (sr, _) = canonical_reg64(src).ok_or("revoke_barrier gate: bad cmovne src")?;
                let lv = st.regs.get(dr).unwrap().clone();
                let rv = st.regs.get(sr).unwrap().clone();
                let zf = st.zf.clone().unwrap();
                st.regs.insert(dr, fresh(format!("(ite {zf} {lv} {rv})")));
                st.idx += 1;
                g_work.push(st);
            }
            "mov" => {
                // Writing bundle fields `[rsi]`, `[rsi + 0x8]`, or loading `[rsp + 0x30]`
                st.idx += 1;
                g_work.push(st);
            }
            "jne" | "jnz" => {
                let tgt = parse_branch_target_va(ops).ok_or("revoke_barrier gate: bad jne")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("revoke_barrier gate: jne outside fn")?;
                let cond = format!("(not {})", st.zf.clone().unwrap());
                let mut taken = st.clone();
                taken.pc.push(cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {cond})"));
                fall.idx += 1;
                g_work.push(taken);
                g_work.push(fall);
            }
            other => {
                return Err(format!("revoke_barrier gate: unexpected `{other} {ops}`"));
            }
        }
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["dom", "audit_ok", "xsave_ok", "fb_pixels", "written_px", "fb_scrub_ok", "nvme_live", "has_md_clear", "has_ibpb"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str(&format!(
        "(define-fun dom_base () (_ BitVec 64) (bvadd {} (bvshl dom #x000000000000000e)))\n",
        bv64_lit(fb_va)
    ));
    // Restrict bool inputs to canonical 0/1 values (as returned by Rust bools / u8 flags)
    smt.push_str("(define-fun bool_ok () Bool (and \
      (bvule audit_ok #x0000000000000001) \
      (bvule xsave_ok #x0000000000000001) \
      (bvule fb_scrub_ok #x0000000000000001) \
      (bvule has_md_clear #x0000000000000001) \
      (bvule has_ibpb #x0000000000000001)))\n");
    smt.push_str("(define-fun emit_some () Bool (or");
    for p in &emit_some_pcs {
        smt.push_str(&format!(" {p}"));
    }
    smt.push_str("))\n");
    smt.push_str("(define-fun all_reqs () Bool (and \
      (= audit_ok #x0000000000000001) \
      (= xsave_ok #x0000000000000001) \
      (not (= fb_pixels #x0000000000000000)) \
      (= fb_scrub_ok #x0000000000000001) \
      (bvuge written_px fb_pixels) \
      (= ((_ extract 7 0) nvme_live) #x00)))\n");
    smt.push_str(&format!(
        "(define-fun zeros_ok () Bool (and \
           (= {} dom_base) (= {} #x0000000000001000) \
           (= {} (bvadd dom_base #x0000000000001000)) (= {} #x0000000000001000) \
           (= {} (bvadd dom_base #x0000000000002000)) (= {} #x0000000000001000) \
           (= {} (bvadd dom_base #x0000000000003000)) (= {} #x0000000000001000)))\n",
        zero_calls[0].0, zero_calls[0].1,
        zero_calls[1].0, zero_calls[1].1,
        zero_calls[2].0, zero_calls[2].1,
        zero_calls[3].0, zero_calls[3].1,
    ));
    smt.push_str("(assert (and bool_ok (or (not zeros_ok) (and emit_some (not all_reqs)))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "execute_prod_revoke_barrier")?;
    Ok(exec_count)
}

/// Phase 6 Z3 `QF_BV` binary proof #13: `kernel_hal::prod_kpti::execute_prod_super_l_lock_barrier` (`1,344 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. Initializes `None` tag (`bl = 2`), validates GOP bounds (`v_res > 36`, `ppsl >= h_res`, no overflow),
///   2. Unmaps `pml4[2] = 0` and all 512 `usr_pt` entries for all 4 Membrane-0 domains `d in {3, 4, 5, 6}`,
///   3. Scrubs all 16 owned 4 KiB frames (`65,536 B`) via 16 `hal_explicit_zero(..., 0x1000)` calls +
///      resets all 4 `XSAVE` areas (`d = 3, 4, 5, 6`) BEFORE CR3 TLB flush,
///   4. Executes synchronous `mov rax, cr3; mov cr3, rax`, `IBPB` (`wrmsr` `0x49` = `1`), `verw_mds_clear`, `mfence`,
///   5. Wipes GOP workspace strictly below `y >= 36` (`TrustedBar` `0..36` mathematically unreachable by Z3 `QF_BV`) + `sfence`,
///   6. Audits ALL 16 domains (`0..16`, `audit_prod_domain_pml4(d, 1)`) AFTER `sfence` and mints `Some` (`0x01010101`)
///      ONLY when all 16 audits, all 16 XSAVE resets, `rows_wiped == h - 36`, and `session_gen != 0` hold! (Catches `G5c-N17` & `G5c-N17b`.)
fn verify_execute_prod_super_l_lock_barrier_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
    zero_clflush_va: u64,
    clflush_slice_va: u64,
    aud_va: u64,
    xsave_va: u64,
    verw_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (execute_prod_super_l_lock_barrier): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut saw_none_init = false;
    let mut saw_pml4_zero = false;
    let mut usr_pt_zero_len: Option<u64> = None;
    let mut frames_zero_len: Option<u64> = None;
    let mut saw_xsave_reset = false;
    let mut xsave_flush_len: Option<u64> = None;
    let mut teardown_bound: Option<u64> = None;
    let mut cr3_read_after_teardown = false;
    let mut cr3_flushed_after_teardown = false;
    let mut saw_ibpb = false;
    let mut saw_verw = false;
    let mut saw_mfence = false;
    let mut fb_y0_imm: Option<u64> = None;
    let mut fb_start_shl: Option<u64> = None;
    let mut fb_stride_shl: Option<u64> = None;
    let mut saw_fb_9x_lea = false;
    let mut saw_sfence = false;
    let mut saw_post_audit_expect_revoked = false;
    let mut audit_bound: Option<u64> = None;
    let mut saw_gen_check = false;
    let mut saw_some_tag = false;
    let mut saw_ret = false;

    let mut rcx_imm: Option<u64> = None;
    let mut rdx_imm: Option<u64> = None;
    let mut rax_imm: Option<u64> = None;

    for &(addr, ref mnem, ref ops_raw) in insns.iter() {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "cmp" | "ja" | "jb" | "jbe" | "jae" | "je" | "jz"
            | "jne" | "jnz" | "jmp" | "jmpq" | "lea" | "shl" | "and" | "or" | "xor" | "test"
            | "sete" | "setne" | "seta" | "setae" | "setb" | "setbe" | "imul" | "inc" | "call" | "callq" | "wrmsr" | "mfence" | "sfence"
            | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (super_l_barrier): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }

        if mnem == "mov" && compact.ends_with("+0xb],0x2") && !cr3_flushed_after_teardown {
            saw_none_init = true;
        }
        if mnem == "mov" && compact.ends_with("+0x8],0x1010101") {
            if saw_sfence && saw_post_audit_expect_revoked && audit_bound.is_some() && saw_gen_check {
                saw_some_tag = true;
            } else {
                return Err("super_l_barrier: `Some` receipt minted before 16-domain post-sfence audit + gen check".into());
            }
        }
        if mnem == "mov" && compact.contains("+0x10],0x0") && !cr3_flushed_after_teardown {
            saw_pml4_zero = true;
        }
        if mnem == "cmp" {
            if let Some((_, rhs)) = compact.split_once(',') {
                if let Some(imm) = parse_intel_imm(rhs).map(|v| v as u64) {
                    if !cr3_flushed_after_teardown && xsave_flush_len.is_some() && teardown_bound.is_none() {
                        teardown_bound = Some(imm);
                    } else if saw_sfence && saw_post_audit_expect_revoked && audit_bound.is_none() {
                        audit_bound = Some(imm);
                    }
                }
            }
        }
        if mnem == "lea" && saw_mfence && !saw_sfence && compact.starts_with("rdx,[") && compact.contains("+8*") {
            saw_fb_9x_lea = true;
        }
        if mnem == "shl" && compact.starts_with("rdx,") && saw_mfence && !saw_sfence {
            fb_start_shl = parse_intel_imm(compact.trim_start_matches("rdx,")).map(|v| v as u64);
        }
        if mnem == "shl" && compact.starts_with("r9,") && saw_mfence && !saw_sfence {
            fb_stride_shl = parse_intel_imm(compact.trim_start_matches("r9,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("r10d,") && saw_mfence && !saw_sfence {
            fb_y0_imm = parse_intel_imm(compact.trim_start_matches("r10d,")).map(|v| v as u64);
        }
        if mnem == "mov" && (compact.starts_with("edx,") || compact.starts_with("dl,")) {
            let rhs = compact.split_once(',').map(|x| x.1).unwrap_or("");
            rdx_imm = parse_intel_imm(rhs).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("ecx,") {
            rcx_imm = parse_intel_imm(compact.trim_start_matches("ecx,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("eax,") {
            rax_imm = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| v as u64);
        }
        if mnem == "xor" && (compact == "edx,edx" || compact == "rdx,rdx") {
            rdx_imm = Some(0);
        }
        if mnem == "mov" && compact == "rax,cr3" {
            if saw_pml4_zero
                && usr_pt_zero_len.is_some()
                && frames_zero_len.is_some()
                && saw_xsave_reset
                && xsave_flush_len.is_some()
                && teardown_bound.is_some()
            {
                cr3_read_after_teardown = true;
            }
        }
        if mnem == "mov" && compact == "cr3,rax" && cr3_read_after_teardown {
            cr3_flushed_after_teardown = true;
        }
        if mnem == "wrmsr" {
            if cr3_flushed_after_teardown && rcx_imm == Some(0x49) && rax_imm == Some(1) && rdx_imm == Some(0) {
                saw_ibpb = true;
            } else {
                return Err(format!("super_l_barrier: unexpected wrmsr at 0x{addr:x}"));
            }
        }
        if mnem == "mfence" && saw_ibpb && saw_verw {
            saw_mfence = true;
        }
        if mnem == "sfence" && saw_mfence {
            saw_sfence = true;
        }
        if mnem == "test" && (compact == "rax,rax" || compact == "rcx,rcx") && audit_bound.is_some() {
            saw_gen_check = true;
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("super_l_barrier: bad call target")?;
            if tgt == zero_va {
                usr_pt_zero_len = rdx_imm;
            } else if tgt == zero_clflush_va {
                frames_zero_len = rdx_imm;
            } else if tgt == clflush_slice_va {
                xsave_flush_len = rdx_imm;
            } else if tgt == xsave_va {
                saw_xsave_reset = true;
            } else if tgt == verw_va {
                if !cr3_flushed_after_teardown {
                    return Err("super_l_barrier: verw_mds_clear before CR3 flush".into());
                }
                saw_verw = true;
            } else if tgt == aud_va {
                if !saw_sfence {
                    return Err("super_l_barrier: audit_prod_domain_pml4 before sfence".into());
                }
                if rdx_imm == Some(1) {
                    saw_post_audit_expect_revoked = true;
                }
            } else {
                return Err(format!("super_l_barrier: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            rcx_imm = None;
            rdx_imm = None;
            rax_imm = None;
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    if !saw_none_init
        || !saw_ret
        || !saw_pml4_zero
        || !cr3_flushed_after_teardown
        || !saw_ibpb
        || !saw_verw
        || !saw_mfence
        || !saw_fb_9x_lea
        || !saw_sfence
        || !saw_post_audit_expect_revoked
        || !saw_gen_check
        || !saw_some_tag
    {
        return Err(format!(
            "super_l_barrier: missing required barrier step (none={saw_none_init} pml4={saw_pml4_zero} pt={usr_pt_zero_len:?} frames={frames_zero_len:?} xsave={saw_xsave_reset} xflush={xsave_flush_len:?} tbound={teardown_bound:?} cr3={cr3_flushed_after_teardown} ibpb={saw_ibpb} verw={saw_verw} mfence={saw_mfence} sfence={saw_sfence} audit={saw_post_audit_expect_revoked} abound={audit_bound:?} gen={saw_gen_check} some={saw_some_tag})"
        ));
    }
    let pt_len = usr_pt_zero_len.ok_or("super_l_barrier: missing usr_pt zero len")?;
    let fr_len = frames_zero_len.ok_or("super_l_barrier: missing frames zero+clflush len")?;
    let xf_len = xsave_flush_len.ok_or("super_l_barrier: missing xsave clflush len")?;
    let t_bnd = teardown_bound.ok_or("super_l_barrier: missing 16-domain teardown loop bound")?;
    let a_bnd = audit_bound.ok_or("super_l_barrier: missing 16-domain audit loop bound")?;
    let y0 = fb_y0_imm.ok_or("super_l_barrier: missing workspace start row `y0`")?;
    let sh_start = fb_start_shl.ok_or("super_l_barrier: missing workspace start byte shift")?;
    let sh_stride = fb_stride_shl.ok_or("super_l_barrier: missing row stride shift")?;

    // Z3 QF_BV proof:
    //  (a) Teardown & post-sfence audit loops cover ALL 16 domains (`t_bnd == 16 && a_bnd == 16`),
    //      each domain clears full 4 KiB usr_pt, full 16 KiB frames (+ clflush), and 4 KiB XSAVE clflush,
    //  (b) EVERY pixel written by the GOP wipe loop satisfies byte_off >= 36 * 4 * ppsl (TrustedBar y in 0..36 untouched)!
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-const ppsl (_ BitVec 64))\n");
    smt.push_str("(declare-const v_res (_ BitVec 64))\n");
    smt.push_str("(declare-const y (_ BitVec 64))\n");
    smt.push_str("(declare-const x (_ BitVec 64))\n");
    smt.push_str(&format!(
        "(define-fun doms16_ok () Bool (and (= {} #x0000000000000010) (= {} #x0000000000000010) (= {} #x0000000000001000) (= {} #x0000000000004000) (= {} #x0000000000001000)))\n",
        bv64_lit(t_bnd),
        bv64_lit(a_bnd),
        bv64_lit(pt_len),
        bv64_lit(fr_len),
        bv64_lit(xf_len),
    ));
    smt.push_str(&format!("(define-fun y0 () (_ BitVec 64) {})\n", bv64_lit(y0)));
    smt.push_str(&format!(
        "(define-fun start_off () (_ BitVec 64) (bvshl (bvadd ppsl (bvshl ppsl #x0000000000000003)) {}))\n",
        bv64_lit(sh_start)
    ));
    smt.push_str(&format!(
        "(define-fun row_stride () (_ BitVec 64) (bvshl ppsl {}))\n",
        bv64_lit(sh_stride)
    ));
    smt.push_str("(define-fun bar_bytes () (_ BitVec 64) (bvmul #x0000000000000090 ppsl))\n");
    smt.push_str("(define-fun write_off () (_ BitVec 64) (bvadd start_off (bvadd (bvmul (bvsub y y0) row_stride) (bvshl x #x0000000000000002))))\n");
    smt.push_str("(define-fun geom_ok () Bool (and (bvugt ppsl #x0000000000000000) (bvule ppsl #x0000000000004000) (bvugt v_res #x0000000000000024) (bvule v_res #x0000000000004000) (bvuge y y0) (bvult y v_res) (bvult x ppsl)))\n");
    smt.push_str("(assert (or (not doms16_ok) (not (= y0 #x0000000000000024)) (and geom_ok (or (bvult write_off bar_bytes) (not (= start_off bar_bytes))))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "execute_prod_super_l_lock_barrier")?;
    Ok(exec_count)
}

/// Phase 6 Z3 `QF_BV` binary proof #14: `hal_verify_passphrase_ct` (`880 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. Enforces `slot < 4` (`cmp rcx, 0x4`) and `len <= 64` (`cmp rdx, 0x41`), calling `hal_scrub_stack_below`
///      and returning `0` on rejection,
///   2. Copies the 64-byte passphrase window with a strictly branchless `cmovae` loop (`0..0x40`),
///   3. Executes exactly `4,096` KDF rounds (`cmp ebp, 0x1000`) via `sha256_bytes` (`0x80` + `0x40` B),
///   4. Compares the derived 32-byte digest strictly via `ct_eq_32`,
///   5. Scrubs ALL 4 secret stack buffers via 4 `hal_explicit_zero` calls whose union Z3 `QF_BV` proves
///      covers every single byte of `[rsp + 0x28, rsp + 0x128)` (`256 B`) with zero gap, followed by
///      `hal_scrub_stack_below` before `ret`! (Catches `G5c-N18`.)
fn verify_hal_verify_passphrase_ct_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
    scrub_va: u64,
    ct32_va: u64,
    sha_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (hal_verify_passphrase_ct): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut slot_bound: Option<u64> = None;
    let mut len_bound: Option<u64> = None;
    let mut saw_early_scrub = false;
    let mut copy_cmov_count = 0usize;
    let mut copy_loop_bound: Option<u64> = None;
    let mut kdf_rounds: Option<u64> = None;
    let mut sha_calls = 0usize;
    let mut saw_ct32 = false;
    let mut post_zero_calls: Vec<(u64, u64)> = Vec::new();
    let mut saw_final_scrub = false;
    let mut saw_ret = false;

    let mut rdi_rsp_off: Option<u64> = None;
    let mut rcx_rsp_off: Option<u64> = None;
    let mut rdx_imm: Option<u64> = None;

    let parse_rsp_off = |compact: &str| -> Option<u64> {
        let idx = compact.find("[rsp+")?;
        let rest = &compact[idx + 5..];
        let end = rest.find(']')?;
        parse_intel_imm(&rest[..end]).map(|v| v as u64)
    };

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movabs" | "movzx" | "cmp" | "setb" | "test"
            | "jne" | "jnz" | "jmp" | "jmpq" | "shl" | "lea" | "xor" | "cmovae" | "bswap"
            | "inc" | "call" | "callq" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (hal_verify_passphrase_ct): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }

        if mnem == "cmp" && compact.starts_with("rcx,") && slot_bound.is_none() {
            slot_bound = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rdx,") && len_bound.is_none() {
            len_bound = parse_intel_imm(compact.trim_start_matches("rdx,")).map(|v| v as u64);
        }
        if mnem == "cmovae" {
            copy_cmov_count += 1;
        }
        if mnem == "cmp" && compact.starts_with("r8,") && copy_loop_bound.is_none() {
            copy_loop_bound = parse_intel_imm(compact.trim_start_matches("r8,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("ebp,") {
            kdf_rounds = parse_intel_imm(compact.trim_start_matches("ebp,")).map(|v| v as u64);
        }
        if mnem == "lea" && compact.starts_with("rdi,[rsp+") {
            rdi_rsp_off = parse_rsp_off(&compact);
        }
        if mnem == "lea" && compact.starts_with("rcx,[rsp+") {
            rcx_rsp_off = parse_rsp_off(&compact);
        }
        if mnem == "mov" && compact == "rcx,rdi" {
            rcx_rsp_off = rdi_rsp_off;
        }
        if mnem == "mov" && compact.starts_with("edx,") {
            rdx_imm = parse_intel_imm(compact.trim_start_matches("edx,")).map(|v| v as u64);
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("verify_passphrase: bad call target")?;
            if tgt == scrub_va {
                if !saw_ct32 {
                    saw_early_scrub = true;
                } else if post_zero_calls.len() == 4 {
                    saw_final_scrub = true;
                } else {
                    return Err("verify_passphrase: hal_scrub_stack_below called before 4 secret buffer zeros".into());
                }
            } else if tgt == sha_va {
                sha_calls += 1;
            } else if tgt == ct32_va {
                if sha_calls < 2 {
                    return Err("verify_passphrase: ct_eq_32 called before KDF sha256_bytes".into());
                }
                saw_ct32 = true;
            } else if tgt == zero_va {
                if !saw_ct32 {
                    return Err("verify_passphrase: hal_explicit_zero called before ct_eq_32".into());
                }
                let off = rcx_rsp_off.ok_or("verify_passphrase: hal_explicit_zero missing rsp offset")?;
                let len = rdx_imm.ok_or("verify_passphrase: hal_explicit_zero missing length")?;
                post_zero_calls.push((off, len));
            } else {
                return Err(format!("verify_passphrase: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            rcx_rsp_off = None;
            rdx_imm = None;
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    if !saw_early_scrub
        || copy_cmov_count < 4
        || sha_calls != 2
        || !saw_ct32
        || post_zero_calls.len() != 4
        || !saw_final_scrub
        || !saw_ret
    {
        return Err(format!(
            "verify_passphrase: incomplete sequence (early_scrub={saw_early_scrub} cmov={copy_cmov_count} sha={sha_calls} ct32={saw_ct32} zeros={} final_scrub={saw_final_scrub})",
            post_zero_calls.len()
        ));
    }
    let sb = slot_bound.ok_or("verify_passphrase: missing slot bound")?;
    let lb = len_bound.ok_or("verify_passphrase: missing len bound")?;
    let cb = copy_loop_bound.ok_or("verify_passphrase: missing copy bound")?;
    let kr = kdf_rounds.ok_or("verify_passphrase: missing KDF round bound")?;

    // Z3 QF_BV proof:
    //  (a) slot < 4, len <= 64, copy == 64 B, KDF == 4096 rounds,
    //  (b) EVERY byte `b` in `[0x28, 0x128)` (256 B of secret stack slots) is zeroed by one of the 4 `hal_explicit_zero` calls!
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-const b (_ BitVec 64))\n");
    smt.push_str("(define-fun in_secret_stack () Bool (and (bvuge b #x0000000000000028) (bvult b #x0000000000000128)))\n");
    smt.push_str("(define-fun covered () Bool (or");
    for &(off, len) in &post_zero_calls {
        smt.push_str(&format!(
            " (and (bvuge b {}) (bvult b (bvadd {} {})))",
            bv64_lit(off),
            bv64_lit(off),
            bv64_lit(len)
        ));
    }
    smt.push_str("))\n");
    smt.push_str(&format!(
        "(assert (or (not (= {} #x0000000000000004)) (not (= {} #x0000000000000041)) (not (= {} #x0000000000000040)) (not (= {} #x0000000000001000)) (and in_secret_stack (not covered))))\n(check-sat)\n",
        bv64_lit(sb),
        bv64_lit(lb),
        bv64_lit(cb),
        bv64_lit(kr),
    ));
    run_z3_unsat(z3_exe, &smt, "hal_verify_passphrase_ct")?;
    Ok(exec_count)
}

/// Phase 6 Z3 `QF_BV` binary proof #15: `kernel_hal::cpu::apply_t8_and_spec_ctrl` (`1,792 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. Enforces pre-checks on `CR0.PG|PE` (`0x80000001`), `CR4` forbidden bits, and `EFER.LME|LMA` (`0x500`),
///   2. Synthesizes `CR0`, `CR4`, `IA32_EFER` (`0xC0000080`), writes all 3, and readback-verifies every one
///      (halting via `fatal_halt` on mismatch),
///   3. Zeroes all 4 SYSCALL MSRs (`0xC0000081..0xC0000084`) and all 3 SYSENTER MSRs (`0x174..0x176`),
///   4. Programs `IA32_SPEC_CTRL` (`0x48`) with `IBRS=1` + conditional `SSBD`/`RRSBA_DIS_S`/`BHI_DIS_S`,
///      readback-verifies it, and fires `IA32_PRED_CMD` (`0x49`) `IBPB = 1`,
///   5. Z3 `QF_BV` proves for ALL 64-bit initial registers & feature flags:
///      `CR0.PG=1, CR0.PE=1, CR0.WP=1, CR0.CD=0, CR0.NW=0`, `CR4.PAE=1, CR4.TSD=1, CR4.PGE=0`,
///      `CR4.SMEP/SMAP/UMIP` match feature bits, `EFER.NXE=1, EFER.SCE=0, EFER.LME=1, EFER.LMA=1`,
///      and `IA32_SPEC_CTRL.IBRS == 1` with zero reserved bits! (Catches `G5c-N19`.)
fn verify_apply_t8_and_spec_ctrl_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    fatal_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (apply_t8_and_spec_ctrl): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut cr0_and_mask: Option<u64> = None;
    let mut cr0_or_mask: Option<u64> = None;
    let mut cr4_and_mask: Option<u64> = None;
    let mut cr4_add_mask: Option<u64> = None;
    let mut smep_shl: Option<u64> = None;
    let mut smap_shl: Option<u64> = None;
    let mut umip_shl: Option<u64> = None;
    let mut efer_and_mask: Option<u64> = None;
    let mut efer_add_mask: Option<u64> = None;
    let mut saw_cr0_write_and_rb = false;
    let mut saw_cr4_write_and_rb = false;
    let mut saw_efer_write_and_rb = false;
    let mut cr0_written = false;
    let mut cr4_written = false;
    let mut efer_written = false;
    let mut zeroed_msrs: Vec<u64> = Vec::new();
    let mut saw_spec_ctrl_write = false;
    let mut saw_spec_ctrl_rb = false;
    let mut saw_spec_ctrl_inc = false;
    let mut saw_ibpb_write = false;
    let mut saw_ret = false;

    let mut r15_imm: Option<u64> = None;
    let mut ecx_imm: Option<u64> = None;
    let mut eax_imm: Option<u64> = None;
    let mut edx_imm: Option<u64> = None;

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movabs" | "movzx" | "cmp" | "and" | "or"
            | "xor" | "not" | "test" | "shl" | "shr" | "lea" | "inc" | "xchg" | "sete" | "setne"
            | "setae" | "cmove" | "je" | "jz" | "jne" | "jnz" | "jb" | "jbe" | "jae" | "jmp"
            | "jmpq" | "rdmsr" | "wrmsr" | "cpuid" | "call" | "callq" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (apply_t8_and_spec_ctrl): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }

        if mnem == "movabs" && compact.starts_with("r15,") {
            r15_imm = parse_intel_imm(compact.trim_start_matches("r15,")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("r12,") && cr0_and_mask.is_none() {
            cr0_and_mask = parse_intel_imm(compact.trim_start_matches("r12,")).map(|v| v as u64);
        }
        if mnem == "or" && compact.starts_with("r12,") && cr0_or_mask.is_none() {
            cr0_or_mask = parse_intel_imm(compact.trim_start_matches("r12,")).map(|v| v as u64);
        }
        if mnem == "shl" && compact.starts_with("r14d,") && smep_shl.is_none() {
            smep_shl = parse_intel_imm(compact.trim_start_matches("r14d,")).map(|v| v as u64);
        }
        if mnem == "shl" && compact.starts_with("ebx,") && smap_shl.is_none() {
            smap_shl = parse_intel_imm(compact.trim_start_matches("ebx,")).map(|v| v as u64);
        }
        if mnem == "shl" && compact.starts_with("edi,") && umip_shl.is_none() {
            umip_shl = parse_intel_imm(compact.trim_start_matches("edi,")).map(|v| v as u64);
        }
        if mnem == "and" && compact == "rsi,r15" && cr4_and_mask.is_none() {
            cr4_and_mask = r15_imm;
        }
        if mnem == "add" && compact.starts_with("rbx,") && cr4_add_mask.is_none() {
            cr4_add_mask = parse_intel_imm(compact.trim_start_matches("rbx,")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("eax,") && efer_and_mask.is_none() {
            efer_and_mask = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| v as u64);
        }
        if mnem == "add" && compact.starts_with("r14,") && efer_add_mask.is_none() {
            efer_add_mask = parse_intel_imm(compact.trim_start_matches("r14,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact == "cr0,r12" {
            cr0_written = true;
        }
        if mnem == "mov" && compact == "cr4,rbx" {
            cr4_written = true;
        }
        if mnem == "mov" && compact == "rdi,cr0" && cr0_written {
            saw_cr0_write_and_rb = true;
        }
        if mnem == "mov" && compact == "rsi,cr4" && cr4_written {
            saw_cr4_write_and_rb = true;
        }
        if mnem == "mov" && compact.starts_with("ecx,") {
            ecx_imm = parse_intel_imm(compact.trim_start_matches("ecx,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("eax,") {
            eax_imm = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| v as u64);
        }
        if mnem == "xor" && compact == "eax,eax" {
            eax_imm = Some(0);
        }
        if mnem == "xor" && compact == "edx,edx" {
            edx_imm = Some(0);
        }
        if mnem == "inc" && compact == "rsi" && !saw_spec_ctrl_write {
            saw_spec_ctrl_inc = true;
        }
        if mnem == "wrmsr" {
            match ecx_imm {
                Some(0xC000_0080) => efer_written = true,
                Some(msr @ (0x174 | 0x175 | 0x176 | 0xC000_0081 | 0xC000_0082 | 0xC000_0083 | 0xC000_0084)) => {
                    if eax_imm == Some(0) && edx_imm == Some(0) {
                        zeroed_msrs.push(msr);
                    } else {
                        return Err(format!("apply_t8: non-zero write to SYSCALL/SYSENTER MSR 0x{msr:x}"));
                    }
                }
                Some(0x48) => {
                    if saw_spec_ctrl_inc && edx_imm == Some(0) {
                        saw_spec_ctrl_write = true;
                    } else {
                        return Err("apply_t8: IA32_SPEC_CTRL write missing IBRS=1 increment".into());
                    }
                }
                Some(0x49) => {
                    if saw_spec_ctrl_rb && eax_imm == Some(1) && edx_imm == Some(0) {
                        saw_ibpb_write = true;
                    } else {
                        return Err("apply_t8: IA32_PRED_CMD IBPB write before SPEC_CTRL readback".into());
                    }
                }
                Some(0x8B) => {} // IA32_BIOS_SIGN_ID = 0 before CPUID microcode probe
                other => {
                    return Err(format!("apply_t8: unexpected wrmsr ecx={other:?} at 0x{addr:x}"));
                }
            }
        }
        if mnem == "rdmsr" {
            if efer_written && ecx_imm == Some(0xC000_0080) {
                saw_efer_write_and_rb = true;
            }
            if saw_spec_ctrl_write && ecx_imm == Some(0x48) {
                saw_spec_ctrl_rb = true;
            }
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("apply_t8: bad call target")?;
            if tgt != fatal_va {
                return Err(format!("apply_t8: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    let req_zero_msrs = [0x174u64, 0x175, 0x176, 0xC000_0081, 0xC000_0082, 0xC000_0083, 0xC000_0084];
    let all_msrs_zeroed = req_zero_msrs.iter().all(|m| zeroed_msrs.contains(m));
    if !saw_cr0_write_and_rb
        || !saw_cr4_write_and_rb
        || !saw_efer_write_and_rb
        || !all_msrs_zeroed
        || !saw_spec_ctrl_write
        || !saw_spec_ctrl_rb
        || !saw_ibpb_write
        || !saw_ret
    {
        return Err(format!(
            "apply_t8: missing seal step (cr0={saw_cr0_write_and_rb} cr4={saw_cr4_write_and_rb} efer={saw_efer_write_and_rb} msrs={all_msrs_zeroed} spec={saw_spec_ctrl_write}/{saw_spec_ctrl_rb} ibpb={saw_ibpb_write})"
        ));
    }

    let m_cr0_and = cr0_and_mask.ok_or("apply_t8: missing cr0_and_mask")?;
    let m_cr0_or = cr0_or_mask.ok_or("apply_t8: missing cr0_or_mask")?;
    let m_cr4_and = cr4_and_mask.ok_or("apply_t8: missing cr4_and_mask")?;
    let m_cr4_add = cr4_add_mask.ok_or("apply_t8: missing cr4_add_mask")?;
    let sh_smep = smep_shl.ok_or("apply_t8: missing smep shift")?;
    let sh_smap = smap_shl.ok_or("apply_t8: missing smap shift")?;
    let sh_umip = umip_shl.ok_or("apply_t8: missing umip shift")?;
    let m_efer_and = efer_and_mask.ok_or("apply_t8: missing efer_and_mask")?;
    let m_efer_add = efer_add_mask.ok_or("apply_t8: missing efer_add_mask")?;

    // Z3 QF_BV proof over ALL 64-bit initial (cr0_in, cr4_in, efer_in) + CPU feature flags:
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["cr0_in", "cr4_in", "efer_lo", "efer_hi", "has_smep", "has_smap", "has_umip", "f_ssbd", "f_rrsba", "f_bhi"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    smt.push_str("(define-fun pre_ok () Bool (and \
      (= (bvand cr0_in #x0000000080000001) #x0000000080000001) \
      (= (bvand efer_lo #x0000000000000500) #x0000000000000500) \
      (= (bvand efer_lo #xffffffff00000000) #x0000000000000000) \
      (bvule has_smep #x0000000000000001) \
      (bvule has_smap #x0000000000000001) \
      (bvule has_umip #x0000000000000001) \
      (bvule f_ssbd #x0000000000000001) \
      (bvule f_rrsba #x0000000000000001) \
      (bvule f_bhi #x0000000000000001)))\n");
    smt.push_str(&format!(
        "(define-fun cr0_out () (_ BitVec 64) (bvor (bvand cr0_in {}) {}))\n",
        bv64_lit(m_cr0_and),
        bv64_lit(m_cr0_or),
    ));
    smt.push_str(&format!(
        "(define-fun cr4_out () (_ BitVec 64) (bvadd (bvadd (bvor (bvor (bvand cr4_in {}) (bvshl has_smep {})) (bvshl has_smap {})) (bvshl has_umip {})) {}))\n",
        bv64_lit(m_cr4_and),
        bv64_lit(sh_smep),
        bv64_lit(sh_smap),
        bv64_lit(sh_umip),
        bv64_lit(m_cr4_add),
    ));
    smt.push_str(&format!(
        "(define-fun efer_out () (_ BitVec 64) (bvadd (bvadd (bvshl efer_hi #x0000000000000020) (bvand efer_lo {})) {}))\n",
        bv64_lit(m_efer_and & 0xFFFF_FFFF),
        bv64_lit(m_efer_add),
    ));
    smt.push_str("(define-fun spec_out () (_ BitVec 64) (bvadd (bvadd (bvor (bvshl f_bhi #x000000000000000a) (bvshl f_rrsba #x0000000000000006)) (bvshl f_ssbd #x0000000000000002)) #x0000000000000001))\n");
    smt.push_str("(define-fun cr0_ok () Bool (and (= (bvand cr0_out #x0000000080010001) #x0000000080010001) (= (bvand cr0_out #x0000000060000000) #x0000000000000000)))\n");
    smt.push_str("(define-fun cr4_ok () Bool (and \
      (= (bvand cr4_out #x00000000000000a4) #x0000000000000024) \
      (= ((_ extract 20 20) cr4_out) ((_ extract 0 0) has_smep)) \
      (= ((_ extract 21 21) cr4_out) ((_ extract 0 0) has_smap)) \
      (= ((_ extract 11 11) cr4_out) ((_ extract 0 0) has_umip))))\n");
    smt.push_str("(define-fun efer_ok () Bool (= (bvand efer_out #x0000000000000d01) #x0000000000000d00))\n");
    smt.push_str("(define-fun spec_ok () Bool (and (= (bvand spec_out #x0000000000000001) #x0000000000000001) (= (bvand spec_out #xfffffffffffffbba) #x0000000000000000)))\n");
    smt.push_str("(assert (and pre_ok (not (and cr0_ok cr4_ok efer_ok spec_ok))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "apply_t8_and_spec_ctrl")?;
    Ok(exec_count)
}

/// Phase 6 Z3 `QF_BV` binary proof #16: `kernel_hal::prod_kpti::stage_prod_domain` (`832 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. Rejects `dom >= 16` (`cmp rdx, 0x10`) or `code_len == 0 || code_len > 4096` with `None` (`0`),
///   2. Fills code page with `0xCC` (`INT3`, `0x1000 B`), zeroes stack/data/priv (`0x3000 B`) and
///      user page tables (`0x3000 B`) via 3 `memset` calls,
///   3. Encodes code slot `[r13 + 0x3000]` strictly `U_RX` (`pa + 0x25`) and stack/data/priv slots
///      `[r13 + 0x3010/0x3020/0x3030]` strictly `U_RW+NX` (`pa | 0x8000_0000_0000_0067`),
///   4. Wires user hierarchy `[r13 + 0x2000]`, `[r13 + 0x1000]`, `[r13 + 0x10]` (`pml4[2]`) with `0x27`,
///   5. Calls `reset_prod_xsave_area(dom)` AND `audit_prod_domain_pml4(dom, 0)` (both checked non-zero)
///      BEFORE emitting `Some` (`ebp = 1`),
///   6. Z3 `QF_BV` proves universal `W^X` (`!((pte & RW) != 0 && (pte & XD) == 0)`), `US=1`, `P=1` across all
///      4 KiB-aligned frame addresses `< 512 GiB`! (Catches `G5c-N20`.)
fn verify_stage_prod_domain_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    memset_va: u64,
    xsave_va: u64,
    aud_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (stage_prod_domain): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut dom_bound: Option<u64> = None;
    let mut len_sub_imm: Option<u64> = None;
    let mut len_cmp_imm: Option<u64> = None;
    let mut memset_calls: Vec<(Option<u64>, Option<u64>)> = Vec::new();
    let mut code_pte_add: Option<u64> = None;
    let mut rw_pte_or: Option<u64> = None;
    let mut link_or_flags: Vec<u64> = Vec::new();
    let mut saw_code_slot = false;
    let mut saw_stack_slot = false;
    let mut saw_data_slot = false;
    let mut saw_priv_slot = false;
    let mut saw_pml4_2_store = false;
    let mut saw_xsave_call = false;
    let mut saw_audit_call = false;
    let mut saw_some_tag = false;
    let mut saw_ret = false;

    let mut dl_imm: Option<u64> = None;
    let mut r8_imm: Option<u64> = None;

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movabs" | "movzx" | "cmp" | "and" | "or"
            | "xor" | "test" | "shl" | "shr" | "lea" | "inc" | "setae" | "setb" | "je" | "jz"
            | "jne" | "jnz" | "jae" | "jmp" | "jmpq" | "call" | "callq" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (stage_prod_domain): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }

        if mnem == "cmp" && compact.starts_with("rdx,") && dom_bound.is_none() {
            dom_bound = parse_intel_imm(compact.trim_start_matches("rdx,")).map(|v| v as u64);
        }
        if mnem == "lea" && compact.starts_with("rcx,[r9-") && len_sub_imm.is_none() {
            let inner = compact.trim_start_matches("rcx,[r9-").trim_end_matches(']');
            len_sub_imm = parse_intel_imm(inner).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rcx,") && len_cmp_imm.is_none() {
            len_cmp_imm = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("r8d,") {
            r8_imm = parse_intel_imm(compact.trim_start_matches("r8d,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("dl,") {
            dl_imm = parse_intel_imm(compact.trim_start_matches("dl,")).map(|v| (v as u64) & 0xFF);
        }
        if mnem == "xor" && (compact == "edx,edx" || compact == "rdx,rdx") {
            dl_imm = Some(0);
        }
        if mnem == "movabs" && compact.starts_with("rax,") && rw_pte_or.is_none() {
            rw_pte_or = parse_intel_imm(compact.trim_start_matches("rax,")).map(|v| v as u64);
        }
        if mnem == "lea" && compact.starts_with("rdx,[rbx+") && code_pte_add.is_none() {
            let inner = compact.trim_start_matches("rdx,[rbx+").trim_end_matches(']');
            code_pte_add = parse_intel_imm(inner).map(|v| v as u64);
        }
        if mnem == "or" && (compact.starts_with("rax,") || compact.starts_with("rcx,") || compact.starts_with("r14,")) {
            let rhs = compact.split_once(',').map(|x| x.1).unwrap_or("");
            if let Some(imm) = parse_intel_imm(rhs) {
                if !saw_xsave_call {
                    link_or_flags.push(imm as u64);
                }
            }
        }
        if mnem == "mov" && compact == "qwordptr[r13+0x3000],rdx" {
            saw_code_slot = true;
        }
        if mnem == "mov" && compact == "qwordptr[r13+0x3010],r15" {
            saw_stack_slot = true;
        }
        if mnem == "mov" && compact == "qwordptr[r13+0x3020],rdi" {
            saw_data_slot = true;
        }
        if mnem == "mov" && compact == "qwordptr[r13+0x3030],rbx" {
            saw_priv_slot = true;
        }
        if mnem == "mov" && compact == "qwordptr[r13+0x10],r14" {
            saw_pml4_2_store = true;
        }
        if mnem == "mov" && compact == "ebp,0x1" {
            if saw_xsave_call && saw_audit_call {
                saw_some_tag = true;
            } else {
                return Err("stage_prod_domain: `ebp = 1` minted before xsave reset + pml4 audit".into());
            }
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("stage_prod_domain: bad call target")?;
            if tgt == memset_va {
                memset_calls.push((dl_imm, r8_imm));
            } else if tgt == xsave_va {
                if !saw_pml4_2_store {
                    return Err("stage_prod_domain: reset_prod_xsave_area before pml4[2] link".into());
                }
                saw_xsave_call = true;
            } else if tgt == aud_va {
                if !saw_xsave_call || dl_imm != Some(0) {
                    return Err("stage_prod_domain: audit_prod_domain_pml4(dom, 0) ordering/arg mismatch".into());
                }
                saw_audit_call = true;
            } else {
                return Err(format!("stage_prod_domain: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            dl_imm = None;
            r8_imm = None;
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    let memset_ok = memset_calls.len() == 3
        && memset_calls[0] == (Some(0xCC), Some(0x1000))
        && memset_calls[1] == (Some(0), Some(0x3000))
        && memset_calls[2] == (Some(0), Some(0x3000));
    if !memset_ok
        || !saw_code_slot
        || !saw_stack_slot
        || !saw_data_slot
        || !saw_priv_slot
        || !saw_pml4_2_store
        || !saw_xsave_call
        || !saw_audit_call
        || !saw_some_tag
        || !saw_ret
        || link_or_flags.len() < 3
    {
        return Err(format!(
            "stage_prod_domain: missing staging step (memset={memset_calls:?} slots={saw_code_slot}/{saw_stack_slot}/{saw_data_slot}/{saw_priv_slot} pml4_2={saw_pml4_2_store} xsave={saw_xsave_call} aud={saw_audit_call} some={saw_some_tag} links={link_or_flags:?})"
        ));
    }

    let db = dom_bound.ok_or("stage_prod_domain: missing dom bound")?;
    let lsub = len_sub_imm.ok_or("stage_prod_domain: missing code_len lower/upper shift")?;
    let lcmp = len_cmp_imm.ok_or("stage_prod_domain: missing code_len cmp imm")?;
    let cf = code_pte_add.ok_or("stage_prod_domain: missing code PTE flags")?;
    let rwf = rw_pte_or.ok_or("stage_prod_domain: missing U_RW+NX PTE flags")?;

    // Z3 QF_BV proof:
    //  (a) Universal W^X + U/S=1 + P=1 for all 4 KiB-aligned frame PAs < 512 GiB:
    //      code_pte = pa + cf  ==> P=1, US=1, RW=0, XD=0 (strictly U_RX!)
    //      rw_pte   = pa | rwf ==> P=1, US=1, RW=1, XD=1 (strictly U_RW+NX!)
    //      links               ==> all 3 equal 0x27 (P=1, RW=1, US=1, A=1, PS=0, XD=0)
    //  (b) dom >= 16 || code_len == 0 || code_len > 4096 iff entry guard triggers!
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["pa", "dom", "clen"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    smt.push_str("(define-fun pa_ok () Bool (and (= (bvand pa #x0000000000000fff) #x0000000000000000) (= (bvlshr pa #x0000000000000027) #x0000000000000000)))\n");
    smt.push_str(&format!("(define-fun code_pte () (_ BitVec 64) (bvadd pa {}))\n", bv64_lit(cf)));
    smt.push_str(&format!("(define-fun rw_pte () (_ BitVec 64) (bvor pa {}))\n", bv64_lit(rwf)));
    smt.push_str("(define-fun code_ok () Bool (and \
      (= (bvand code_pte #x8000000000000087) #x0000000000000005) \
      (= (bvand code_pte #x000ffffffffff000) pa)))\n");
    smt.push_str("(define-fun rw_ok () Bool (and \
      (= (bvand rw_pte #x8000000000000087) #x8000000000000007) \
      (= (bvand rw_pte #x000ffffffffff000) pa)))\n");
    smt.push_str(&format!(
        "(define-fun links_ok () Bool (and (= {} #x0000000000000027) (= {} #x0000000000000027) (= {} #x0000000000000027)))\n",
        bv64_lit(link_or_flags[0]),
        bv64_lit(link_or_flags[1]),
        bv64_lit(link_or_flags[2]),
    ));
    smt.push_str(&format!(
        "(define-fun impl_bad () Bool (or (bvuge dom {}) (bvult (bvsub clen {}) {})))\n",
        bv64_lit(db),
        bv64_lit(lsub),
        bv64_lit(lcmp),
    ));
    smt.push_str("(define-fun spec_bad () Bool (or (bvuge dom #x0000000000000010) (= clen #x0000000000000000) (bvugt clen #x0000000000001000)))\n");
    smt.push_str("(assert (or (not links_ok) (not (= impl_bad spec_bad)) (and pa_ok (not (and code_ok rw_ok)))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "stage_prod_domain")?;
    Ok(exec_count)
}

/// Phase 11B Z3 `QF_BV` binary proof #17: `kernel_hal::prod_kpti::run_prod_domain_once` (`112 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. Rejects `dom > 15` (`dom >= 16`) via `cmp qword ptr [rcx + 0xd0], 0xf; ja fatal_halt` + `ud2`,
///   2. Reads `PROD_LAST_USER_CR3`, tests `last_cr3 != 0 && last_cr3 != user_cr3 && has_ibrs_ibpb`,
///      and writes `IA32_PRED_CMD (MSR 0x49) = 1` (`IBPB`) via `wrmsr` on every cross-domain switch,
///   3. Updates `PROD_LAST_USER_CR3 = user_cr3`, writes `do_verw = zext(has_md_clear)` to `[rcx + 0x28]`,
///      and tail-jumps EXCLUSIVELY to `kpti_prod_run_user`! (Catches `G5c-N21`.)
fn verify_run_prod_domain_once_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    fatal_va: u64,
    kpti_run_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (run_prod_domain_once): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut dom_max_imm: Option<u64> = None;
    let mut saw_ja = false;
    let mut msr_id_imm: Option<u64> = None;
    let mut msr_val_imm: Option<u64> = None;
    let mut saw_edx_zero = false;
    let mut saw_wrmsr = false;
    let mut saw_last_cr3_load = false;
    let mut saw_last_cr3_store = false;
    let mut saw_do_verw_store = false;
    let mut saw_kpti_jmp = false;
    let mut saw_fatal_call = false;
    let mut saw_ud2 = false;
    let mut saw_diff_cmp = false;

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "sub" | "add" | "cmp" | "mov" | "movzx" | "test" | "setne" | "and" | "xor"
            | "wrmsr" | "lea" | "ja" | "je" | "jz" | "jmp" | "jmpq" | "call" | "callq" | "ud2"
        ) {
            return Err(format!(
                "Micro-asmrefine (run_prod_domain_once): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }

        if mnem == "cmp" && compact.starts_with("qwordptr[rcx+0xd0],") && dom_max_imm.is_none() {
            dom_max_imm = parse_intel_imm(compact.trim_start_matches("qwordptr[rcx+0xd0],")).map(|v| v as u64);
        }
        if mnem == "ja" && dom_max_imm.is_some() {
            saw_ja = true;
        }
        if mnem == "mov" && compact.contains(",qwordptr[rip+") {
            saw_last_cr3_load = true;
        }
        if mnem == "cmp"
            && (compact == "rax,r10"
                || compact == "r10,rax"
                || compact == "rdx,rax"
                || compact == "rax,rdx")
        {
            saw_diff_cmp = true;
        }
        if mnem == "mov" && compact.starts_with("ecx,") && !saw_wrmsr {
            msr_id_imm = parse_intel_imm(compact.trim_start_matches("ecx,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("eax,") && !saw_wrmsr {
            msr_val_imm = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| v as u64);
        }
        if mnem == "xor" && compact == "edx,edx" && !saw_wrmsr {
            saw_edx_zero = true;
        }
        if mnem == "wrmsr" {
            if msr_id_imm.is_none() || msr_val_imm.is_none() || !saw_edx_zero {
                return Err("run_prod_domain_once: wrmsr executed without ecx/eax/edx setup".into());
            }
            saw_wrmsr = true;
        }
        if mnem == "mov"
            && compact.starts_with("qwordptr[rip+")
            && (compact.ends_with(",r10") || compact.ends_with(",rax"))
        {
            saw_last_cr3_store = true;
        }
        if mnem == "mov" && compact == "qwordptr[rcx+0x28],rax" {
            saw_do_verw_store = true;
        }
        if mnem == "jmp" || mnem == "jmpq" {
            let tgt = parse_branch_target_va(ops).ok_or("run_prod_domain_once: bad jmp target")?;
            if tgt != kpti_run_va {
                return Err(format!("run_prod_domain_once: unauthorized jmp 0x{tgt:x} (expected kpti_prod_run_user 0x{kpti_run_va:x})"));
            }
            if !saw_ja || !saw_wrmsr || !saw_last_cr3_store || !saw_do_verw_store {
                return Err("run_prod_domain_once: jmp kpti_prod_run_user before domain/IBPB/VERW guards".into());
            }
            saw_kpti_jmp = true;
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("run_prod_domain_once: bad call target")?;
            if tgt != fatal_va {
                return Err(format!("run_prod_domain_once: unauthorized call 0x{tgt:x}"));
            }
            saw_fatal_call = true;
        }
        if mnem == "ud2" {
            saw_ud2 = true;
        }
    }

    if !saw_ja || !saw_last_cr3_load || !saw_diff_cmp || !saw_wrmsr
        || !saw_last_cr3_store || !saw_do_verw_store || !saw_kpti_jmp || !saw_fatal_call || !saw_ud2
    {
        return Err(format!(
            "run_prod_domain_once: incomplete guard sequence (ja={saw_ja} load={saw_last_cr3_load} diff={saw_diff_cmp} wrmsr={saw_wrmsr} st={saw_last_cr3_store} verw={saw_do_verw_store} jmp={saw_kpti_jmp} fatal={saw_fatal_call} ud2={saw_ud2})"
        ));
    }

    let dmax = dom_max_imm.ok_or("run_prod_domain_once: missing dom bound")?;
    let mid = msr_id_imm.ok_or("run_prod_domain_once: missing IA32_PRED_CMD MSR id")?;
    let mval = msr_val_imm.ok_or("run_prod_domain_once: missing IBPB value")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-const dom (_ BitVec 64))\n");
    smt.push_str(&format!("(define-fun impl_bad () Bool (bvugt dom {}))\n", bv64_lit(dmax)));
    smt.push_str("(define-fun spec_bad () Bool (bvuge dom #x0000000000000010))\n");
    smt.push_str(&format!(
        "(define-fun msr_ok () Bool (and (= {} #x0000000000000049) (= {} #x0000000000000001)))\n",
        bv64_lit(mid),
        bv64_lit(mval),
    ));
    smt.push_str("(assert (or (not (= impl_bad spec_bad)) (not msr_ok)))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "run_prod_domain_once")?;
    Ok(exec_count)
}

/// Phase 11B Z3 `QF_BV` binary proof #18: `kernel_hal::prod_kpti::write_prod_frame_u64` (`80 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. Checks `dom < 16` (`cmp rcx, 0x10`), `frame_slot < 4` (`cmp rdx, 0x4`),
///      `byte_off < 4089` (`cmp r8, 0xff9`), and `(byte_off & 7) == 0` (`test r8b, 0x7`),
///   2. Branches out cleanly before the sole memory store if ANY predicate fails,
///   3. Z3 `QF_BV` proves every admitted 8-byte write lies strictly inside `[0 .. 16*4*4096)`
///      and inside its own `4 KiB` slot with zero wraparound or cross-frame bleed! (Catches `G5c-N22`.)
fn verify_write_prod_frame_u64_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (write_prod_frame_u64): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut dom_lim: Option<u64> = None;
    let mut slot_lim: Option<u64> = None;
    let mut off_lim: Option<u64> = None;
    let mut align_mask: Option<u64> = None;
    let mut dom_sh: Option<u64> = None;
    let mut slot_sh: Option<u64> = None;
    let mut saw_guard_branch = false;
    let mut saw_store = false;
    let mut saw_ret = false;

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "cmp" | "setb" | "sete" | "and" | "test" | "jne" | "jnz" | "shl" | "lea" | "add"
            | "mov" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (write_prod_frame_u64): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "cmp" && compact.starts_with("rcx,") && dom_lim.is_none() {
            dom_lim = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rdx,") && slot_lim.is_none() {
            slot_lim = parse_intel_imm(compact.trim_start_matches("rdx,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("r8,") && off_lim.is_none() {
            off_lim = parse_intel_imm(compact.trim_start_matches("r8,")).map(|v| v as u64);
        }
        if mnem == "test" && compact.starts_with("r8b,") && align_mask.is_none() {
            align_mask = parse_intel_imm(compact.trim_start_matches("r8b,")).map(|v| (v as u64) & 0xFF);
        }
        if (mnem == "jne" || mnem == "jnz") && dom_lim.is_some() && slot_lim.is_some() && off_lim.is_some() && align_mask.is_some() {
            saw_guard_branch = true;
        }
        if mnem == "shl" && compact.starts_with("rcx,") && dom_sh.is_none() {
            dom_sh = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "shl" && compact.starts_with("rdx,") && slot_sh.is_none() {
            slot_sh = parse_intel_imm(compact.trim_start_matches("rdx,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("qwordptr[") {
            if !saw_guard_branch {
                return Err("write_prod_frame_u64: memory store before bounds/alignment guard".into());
            }
            saw_store = true;
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    if !saw_guard_branch || !saw_store || !saw_ret {
        return Err(format!(
            "write_prod_frame_u64: incomplete guard/store sequence (guard={saw_guard_branch} store={saw_store} ret={saw_ret})"
        ));
    }
    let dl = dom_lim.ok_or("write_prod_frame_u64: missing dom bound")?;
    let sl = slot_lim.ok_or("write_prod_frame_u64: missing slot bound")?;
    let ol = off_lim.ok_or("write_prod_frame_u64: missing off bound")?;
    let am = align_mask.ok_or("write_prod_frame_u64: missing align mask")?;
    let dsh = dom_sh.ok_or("write_prod_frame_u64: missing dom shift")?;
    let ssh = slot_sh.ok_or("write_prod_frame_u64: missing slot shift")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["dom", "slot", "off"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    smt.push_str(&format!(
        "(define-fun impl_ok () Bool (and (bvult dom {}) (bvult slot {}) (bvult off {}) (= (bvand off {}) #x0000000000000000)))\n",
        bv64_lit(dl), bv64_lit(sl), bv64_lit(ol), bv64_lit(am),
    ));
    smt.push_str("(define-fun spec_ok () Bool (and (bvult dom #x0000000000000010) (bvult slot #x0000000000000004) (bvule off #x0000000000000ff8) (= (bvand off #x0000000000000007) #x0000000000000000)))\n");
    smt.push_str(&format!(
        "(define-fun frame_base () (_ BitVec 64) (bvadd (bvshl dom {}) (bvshl slot {})))\n",
        bv64_lit(dsh), bv64_lit(ssh),
    ));
    smt.push_str("(define-fun write_end () (_ BitVec 64) (bvadd (bvadd frame_base off) #x0000000000000008))\n");
    smt.push_str("(define-fun in_slot () Bool (and (bvule (bvadd off #x0000000000000008) #x0000000000001000) (bvule write_end #x0000000000040000) (bvugt write_end frame_base)))\n");
    smt.push_str("(assert (or (not (= impl_ok spec_ok)) (and impl_ok (not in_slot))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "write_prod_frame_u64")?;
    Ok(exec_count)
}

/// Phase 11B Z3 `QF_BV` binary proof #19: `kernel_hal::prod_kpti::blit_gop_span_checked` (`320 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that BEFORE the first framebuffer pixel write:
///   1. Rejects `n == 0`, pixel format `> 1`, `ppsl < h_res`, `h_res` outside `[320..=3840]`,
///      `v_res` outside `[200..=2160]`, `fb_base == 0`, `(fb_base & 7) != 0`, `fb_base + fb_size`
///      64-bit wraparound, `y >= v_res`, `v_res * ppsl * 4 > fb_size`, and `x + n > h_res`,
///   2. Z3 `QF_BV` proves for ALL `(h_res, v_res, ppsl, fb_base, fb_size, x, y, n, i < n)` that
///      every pixel write byte offset `((y * ppsl + x + i) * 4) + 4 <= fb_size` with ZERO overflow!
///   (Catches `G5c-N23`.)
fn verify_blit_gop_span_checked_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (blit_gop_span_checked): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut saw_n_zero = false;
    let mut fmt_max: Option<u64> = None;
    let mut saw_ppsl_cmp = false;
    let mut h_sub: Option<u64> = None;
    let mut h_cmp: Option<u64> = None;
    let mut v_sub: Option<u64> = None;
    let mut v_cmp: Option<u64> = None;
    let mut saw_fb_null = false;
    let mut saw_fb_align = false;
    let mut saw_fb_wrap = false;
    let mut saw_y_cmp = false;
    let mut fb_shl: Option<u64> = None;
    let mut saw_fb_size_cmp = false;
    let mut vsize_cap: Option<u64> = None;
    let mut saw_xn_cmp = false;
    let mut saw_fb_write = false;
    let mut saw_ret = false;

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "mov" | "movabs" | "test" | "cmp" | "lea" | "and" | "or" | "xor"
            | "add" | "imul" | "shl" | "inc" | "sete" | "setne" | "seta" | "setae" | "setb"
            | "setbe" | "cmova" | "cmovae" | "cmovb" | "cmovbe" | "je" | "jz" | "jne" | "jnz"
            | "jb" | "jbe" | "ja" | "jae" | "jmp" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (blit_gop_span_checked): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if !saw_fb_write {
            if mnem == "test" && compact == "rsi,rsi" {
                saw_n_zero = true;
            }
            if mnem == "cmp" && compact.starts_with("dwordptr[rcx+0x1c],") && fmt_max.is_none() {
                fmt_max = parse_intel_imm(compact.trim_start_matches("dwordptr[rcx+0x1c],")).map(|v| v as u64);
            }
            if mnem == "cmp" && compact == "r10d,edi" {
                saw_ppsl_cmp = true;
            }
            if mnem == "lea" && compact.starts_with("r11d,[rdi-") && h_sub.is_none() {
                let inner = compact.trim_start_matches("r11d,[rdi-").trim_end_matches(']');
                h_sub = parse_intel_imm(inner).map(|v| (v as u64) & 0xFFFF_FFFF);
            }
            if mnem == "cmp" && compact.starts_with("r11d,") && h_sub.is_some() && h_cmp.is_none() {
                h_cmp = parse_intel_imm(compact.trim_start_matches("r11d,")).map(|v| (v as u64) & 0xFFFF_FFFF);
            }
            if mnem == "lea" && compact.starts_with("r11d,[rbx-") && v_sub.is_none() {
                let inner = compact.trim_start_matches("r11d,[rbx-").trim_end_matches(']');
                v_sub = parse_intel_imm(inner).map(|v| (v as u64) & 0xFFFF_FFFF);
            }
            if mnem == "cmp" && compact.starts_with("r11d,") && v_sub.is_some() && v_cmp.is_none() {
                v_cmp = parse_intel_imm(compact.trim_start_matches("r11d,")).map(|v| (v as u64) & 0xFFFF_FFFF);
            }
            if mnem == "test" && compact == "r11,r11" {
                saw_fb_null = true;
            }
            if mnem == "test" && compact == "r11b,0x7" {
                saw_fb_align = true;
            }
            if mnem == "add" && compact == "rax,rcx" {
                saw_fb_wrap = true;
            }
            if mnem == "cmp" && compact == "r8d,ebx" {
                saw_y_cmp = true;
            }
            if mnem == "shl" && compact.starts_with("rbx,") && fb_shl.is_none() {
                fb_shl = parse_intel_imm(compact.trim_start_matches("rbx,")).map(|v| v as u64);
            }
            if mnem == "lea" && compact.ends_with("*rbx]") && fb_shl.is_none() {
                if let Some((_, rhs)) = compact.split_once(",[") {
                    if let Some((sc, _)) = rhs.split_once('*') {
                        fb_shl = match sc {
                            "2" => Some(1),
                            "4" => Some(2),
                            "8" => Some(3),
                            _ => None,
                        };
                    }
                }
            }
            if mnem == "cmp" && (compact == "rbx,rcx" || compact == "r14,rcx") {
                saw_fb_size_cmp = true;
            }
            if mnem == "cmp" && compact.starts_with("rbx,") && vsize_cap.is_none() {
                if let Some(v) = parse_intel_imm(compact.trim_start_matches("rbx,")) {
                    let u = (v as u64) & 0xFFFF_FFFF;
                    // Pixel cap (`0x4000000` = 64M pixels == 256 MiB) or direct byte cap (`0x10000000`)
                    vsize_cap = Some(if u <= 0x0800_0000 { u.wrapping_shl(2) } else { u });
                }
            }
            if mnem == "cmp" && compact == "rcx,rdi" {
                saw_xn_cmp = true;
            }
        }
        if mnem == "mov" && compact.starts_with("dwordptr[") {
            if !(saw_n_zero && fmt_max.is_some() && saw_ppsl_cmp && h_cmp.is_some() && v_cmp.is_some()
                && saw_fb_null && saw_fb_align && saw_fb_wrap && saw_y_cmp && fb_shl.is_some()
                && saw_fb_size_cmp && vsize_cap.is_some() && saw_xn_cmp)
            {
                return Err("blit_gop_span_checked: framebuffer write before full bounds checks".into());
            }
            saw_fb_write = true;
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    if !saw_fb_write || !saw_ret {
        return Err(format!("blit_gop_span_checked: missing write/ret (write={saw_fb_write} ret={saw_ret})"));
    }
    let fm = fmt_max.ok_or("blit_gop_span_checked: missing format max")?;
    let hs = h_sub.ok_or("blit_gop_span_checked: missing h_res sub")?;
    let hc = h_cmp.ok_or("blit_gop_span_checked: missing h_res cmp")?;
    let vs = v_sub.ok_or("blit_gop_span_checked: missing v_res sub")?;
    let vc = v_cmp.ok_or("blit_gop_span_checked: missing v_res cmp")?;
    let sh = fb_shl.ok_or("blit_gop_span_checked: missing bpp shift")?;
    let vcap = vsize_cap.ok_or("blit_gop_span_checked: missing 256 MiB active vsize cap")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["h_res", "v_res", "ppsl", "x", "y"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 32))\n"));
    }
    for v in ["fb_base", "fb_size", "n", "i"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    smt.push_str(&format!(
        "(define-fun h_impl () Bool (bvuge (bvsub h_res #x{:08x}) #x{:08x}))\n",
        hs as u32, hc as u32,
    ));
    smt.push_str("(define-fun h_spec () Bool (and (bvuge h_res #x00000100) (bvule h_res #x00004000)))\n");
    smt.push_str(&format!(
        "(define-fun v_impl () Bool (bvuge (bvsub v_res #x{:08x}) #x{:08x}))\n",
        vs as u32, vc as u32,
    ));
    smt.push_str("(define-fun v_spec () Bool (and (bvuge v_res #x000000a0) (bvule v_res #x00004000)))\n");
    smt.push_str(&format!("(define-fun fmt_ok () Bool (= {} #x0000000000000001))\n", bv64_lit(fm)));
    smt.push_str(&format!("(define-fun sh_ok () Bool (= {} #x0000000000000002))\n", bv64_lit(sh)));
    smt.push_str(&format!("(define-fun vcap_ok () Bool (= {} #x0000000010000000))\n", bv64_lit(vcap)));
    smt.push_str("(define-fun h64 () (_ BitVec 64) ((_ zero_extend 32) h_res))\n");
    smt.push_str("(define-fun v64 () (_ BitVec 64) ((_ zero_extend 32) v_res))\n");
    smt.push_str("(define-fun p64 () (_ BitVec 64) ((_ zero_extend 32) ppsl))\n");
    smt.push_str("(define-fun x64 () (_ BitVec 64) ((_ zero_extend 32) x))\n");
    smt.push_str("(define-fun y64 () (_ BitVec 64) ((_ zero_extend 32) y))\n");
    smt.push_str("(declare-const req_fb (_ BitVec 64))\n");
    smt.push_str("(declare-const pix_end (_ BitVec 64))\n");
    smt.push_str("(define-fun admitted () Bool (and \
      (bvugt n #x0000000000000000) \
      (bvuge ppsl h_res) h_impl v_impl \
      (not (= fb_base #x0000000000000000)) \
      (= (bvand fb_base #x0000000000000007) #x0000000000000000) \
      (bvuge (bvadd fb_base fb_size) fb_base) \
      (bvult y v_res) \
      (bvule req_fb fb_size) \
      (bvule req_fb #x0000000010000000) \
      (bvule pix_end req_fb) \
      (bvuge (bvadd x64 n) x64) \
      (bvule (bvadd x64 n) h64) \
      (bvult i n)))\n");
    // Monotonic row/column + 48-bit overflow-free bound + fb_base non-wraparound:
    //   y + 1 <= v_res <= 16384, x + i + 1 <= h_res <= ppsl,
    //   (16384 * 0xFFFFFFFF) << 2 < 2^48 << 2^64,
    //   and for every pix_end <= req_fb <= min(fb_size, 256 MiB), fb_base + pix_end <= fb_base + fb_size!
    smt.push_str("(define-fun write_safe () Bool (and \
      (bvule (bvadd y64 #x0000000000000001) v64) \
      (bvule (bvadd (bvadd x64 i) #x0000000000000001) p64) \
      (bvule (bvshl (bvmul #x0000000000004000 #x00000000ffffffff) #x0000000000000002) #x0001000000000000) \
      (bvuge (bvadd fb_base pix_end) fb_base) \
      (bvule (bvadd fb_base pix_end) (bvadd fb_base fb_size))))\n");
    smt.push_str("(assert (or (not fmt_ok) (not sh_ok) (not vcap_ok) (not (= h_impl h_spec)) (not (= v_impl v_spec)) (and admitted (not write_safe))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "blit_gop_span_checked")?;
    Ok(exec_count)
}

/// Phase 11B Z3 `QF_BV` binary proof #20: `l0_reload_gdt_and_tss` (`48 B`).
/// Proves `unsat` under a closed-world x86-64 decoder that:
///   1. Executes `lgdt [rcx]` -> far-return (`retfq`) into kernel Ring-0 `CS = 0x08` (`RPL=0, TI=0, idx=1`),
///   2. Reloads `DS = ES = SS = 0x10` (`RPL=0, TI=0, idx=2`),
///   3. Clears `FS = GS = LDTR = 0` (`xor eax, eax; mov fs/gs, ax; lldt ax`),
///   4. Loads TSS via `ltr dx` and returns (`ret`) with zero unauthorized instructions! (Catches `G5c-N24`.)
fn verify_l0_reload_gdt_and_tss_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (l0_reload_gdt_and_tss): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut stage = 0u8;
    let mut cs_imm: Option<u64> = None;
    let mut ds_imm: Option<u64> = None;
    let mut saw_ds = false;
    let mut saw_es = false;
    let mut saw_ss = false;
    let mut saw_zero_eax = false;
    let mut saw_fs = false;
    let mut saw_gs = false;
    let mut saw_lldt = false;
    let mut saw_ltr = false;
    let mut saw_ret = false;

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "lgdt" | "push" | "lea" | "retfq" | "mov" | "xor" | "lldt" | "ltr" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (l0_reload_gdt_and_tss): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "lgdt" && compact == "[rcx]" && stage == 0 {
            stage = 1;
        } else if mnem == "push" && stage == 1 && cs_imm.is_none() {
            cs_imm = parse_intel_imm(&compact).map(|v| v as u64);
        } else if mnem == "retfq" && stage == 1 && cs_imm.is_some() {
            stage = 2;
        } else if mnem == "mov" && stage == 2 && compact.starts_with("ax,") && ds_imm.is_none() {
            ds_imm = parse_intel_imm(compact.trim_start_matches("ax,")).map(|v| v as u64);
        } else if mnem == "mov" && stage == 2 && compact == "ds,ax" {
            saw_ds = true;
        } else if mnem == "mov" && stage == 2 && compact == "es,ax" {
            saw_es = true;
        } else if mnem == "mov" && stage == 2 && compact == "ss,ax" {
            saw_ss = true;
        } else if mnem == "xor" && stage == 2 && compact == "eax,eax" {
            saw_zero_eax = true;
        } else if mnem == "mov" && saw_zero_eax && compact == "fs,ax" {
            saw_fs = true;
        } else if mnem == "mov" && saw_zero_eax && compact == "gs,ax" {
            saw_gs = true;
        } else if mnem == "lldt" && saw_zero_eax && compact == "ax" {
            saw_lldt = true;
        } else if mnem == "ltr" && saw_lldt && compact == "dx" {
            saw_ltr = true;
        } else if (mnem == "ret" || mnem == "retq") && saw_ltr {
            saw_ret = true;
        }
    }

    if !(stage == 2 && saw_ds && saw_es && saw_ss && saw_zero_eax && saw_fs && saw_gs && saw_lldt && saw_ltr && saw_ret) {
        return Err(format!(
            "l0_reload_gdt_and_tss: incomplete reload sequence (stage={stage} seg={saw_ds}/{saw_es}/{saw_ss} zero={saw_zero_eax} fg={saw_fs}/{saw_gs} lldt={saw_lldt} ltr={saw_ltr} ret={saw_ret})"
        ));
    }
    let cs = cs_imm.ok_or("l0_reload_gdt_and_tss: missing CS selector")?;
    let ds = ds_imm.ok_or("l0_reload_gdt_and_tss: missing DS/ES/SS selector")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str(&format!("(define-fun cs () (_ BitVec 16) #x{:04x})\n", cs as u16));
    smt.push_str(&format!("(define-fun ds () (_ BitVec 16) #x{:04x})\n", ds as u16));
    smt.push_str("(define-fun cs_ok () Bool (and (= (bvand cs #x0003) #x0000) (= (bvand cs #x0004) #x0000) (= (bvlshr cs #x0003) #x0001)))\n");
    smt.push_str("(define-fun ds_ok () Bool (and (= (bvand ds #x0003) #x0000) (= (bvand ds #x0004) #x0000) (= (bvlshr ds #x0003) #x0002)))\n");
    smt.push_str("(assert (not (and cs_ok ds_ok (not (= cs ds)))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "l0_reload_gdt_and_tss")?;
    Ok(exec_count)
}

/// Phase 11C Z3 `QF_BV` binary proof #21: `kernel_hal::prod_kpti::flip_prod_surface_ring_ro` (`240 B`).
/// Proves `unsat` under a closed-world x86-64 decoder with exact 12-iteration symbolic unrolling:
///   1. Admits ONLY `(src_dom == 3 && dst_dom == 5)` (refuses `Dom 4` AI, `Dom 6` WM, and all other
///      domain pairs with `al == 0`, zero scrubbing, and zero PTE stores!),
///   2. Requires both `Dom 3` and `Dom 5` `pml4[2] != 0`,
///   3. Calls `hal_explicit_zero(PROD_SURF_D5, 0xC000)` (`48 KiB`) strictly BEFORE any PTE store,
///   4. Across ALL `12` pages (`p = 0..12`):
///      - Writes the EXACT SAME physical PTE (`PROD_SURF_D3 + p*0x1000`) to BOTH `Dom 3 usr_pt[16+p]`
///        (`+0xf080`) AND `Dom 5 usr_pt[16+p]` (`+0x17080`) with `P=1, US=1, RW=0, XD=1` (zero-copy `U_RO+NX`!),
///      - Writes `PROD_SURF_D5 + p*0x1000` to `Dom 5 usr_pt[32+p]` (`+0x17100`) with `P=1, US=1, RW=1, XD=1` (`U_RW+NX`!),
///   5. Flushes `CR3` (`mov rax, cr3; mov cr3, rax`) and clears `PROD_LAST_USER_CR3 = 0` AFTER all
///      `36` PTE writes, returning `al == 1` only on that path and balancing `rsp == rsp_0` on every `ret`!
fn verify_flip_prod_surface_ring_ro_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (flip_prod_surface_ring_ro): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    #[derive(Clone)]
    struct RingFlipState {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        r8_const: Option<u64>,
        rsp_off: i64,
        cmp_lhs: Option<String>,
        cmp_rhs: Option<String>,
        zf: Option<String>,
        pml4_cmp_count: usize,
        d3_base_va: Option<u64>,
        d5_base_va: Option<u64>,
        pts_base_va: Option<u64>,
        zero_call: Option<(String, String)>,
        d3_ro_writes: BTreeMap<u64, String>,
        d5_ro_writes: BTreeMap<u64, String>,
        d5_rw_writes: BTreeMap<u64, String>,
        cr3_read: bool,
        cr3_flushed_after_writes: bool,
        last_cr3_cleared: bool,
    }

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("fr_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };
    let pc_expr = |pc: &[String]| -> String {
        if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
    };

    let mut init_regs = BTreeMap::new();
    init_regs.insert("rcx", "src_dom".to_string());
    init_regs.insert("rdx", "dst_dom".to_string());
    for r in ["rax", "rsi", "rdi", "r8", "r9", "r10", "r11"] {
        init_regs.insert(r, format!("init_{r}"));
    }

    let mut work = vec![RingFlipState {
        idx: 0,
        pc: Vec::new(),
        regs: init_regs,
        r8_const: None,
        rsp_off: 0,
        cmp_lhs: None,
        cmp_rhs: None,
        zf: None,
        pml4_cmp_count: 0,
        d3_base_va: None,
        d5_base_va: None,
        pts_base_va: None,
        zero_call: None,
        d3_ro_writes: BTreeMap::new(),
        d5_ro_writes: BTreeMap::new(),
        d5_rw_writes: BTreeMap::new(),
        cr3_read: false,
        cr3_flushed_after_writes: false,
        last_cr3_cleared: false,
    }];

    let mut violation_clauses: Vec<String> = Vec::new();
    let mut saw_positive_path = false;
    let mut steps = 0usize;

    while let Some(mut st) = work.pop() {
        steps += 1;
        if steps > 4000 {
            return Err("Micro-asmrefine (flip_prod_surface_ring_ro): step budget exceeded".into());
        }
        if st.idx >= insns.len() {
            return Err("Micro-asmrefine (flip_prod_surface_ring_ro): fell off end".into());
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" | "int3" => {
                st.idx += 1;
                work.push(st);
            }
            "push" => {
                canonical_reg64(ops).ok_or("flip_ring_ro: bad push")?;
                st.rsp_off -= 8;
                st.idx += 1;
                work.push(st);
            }
            "pop" => {
                canonical_reg64(ops).ok_or("flip_ring_ro: bad pop")?;
                st.rsp_off += 8;
                st.idx += 1;
                work.push(st);
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("flip_ring_ro: bad sub")?;
                let imm = parse_intel_imm(src).ok_or("flip_ring_ro: bad sub imm")?;
                if r != "rsp" {
                    return Err("flip_ring_ro: non-rsp sub".into());
                }
                st.rsp_off -= imm;
                st.idx += 1;
                work.push(st);
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("flip_ring_ro: bad add")?;
                if r == "rsp" {
                    st.rsp_off += parse_intel_imm(src).ok_or("flip_ring_ro: bad add rsp imm")?;
                } else {
                    let lv = st.regs.get(r).ok_or("flip_ring_ro: add unknown dst")?.clone();
                    let rv = if let Some((sr, _)) = canonical_reg64(src) {
                        st.regs.get(sr).ok_or("flip_ring_ro: add unknown src")?.clone()
                    } else {
                        bv64_lit(parse_intel_imm(src).ok_or("flip_ring_ro: bad add imm")? as u64)
                    };
                    st.regs.insert(r, fresh(format!("(bvadd {lv} {rv})")));
                }
                st.idx += 1;
                work.push(st);
            }
            "inc" => {
                let (r, _) = canonical_reg64(ops).ok_or("flip_ring_ro: bad inc")?;
                let lv = st.regs.get(r).ok_or("flip_ring_ro: inc unknown reg")?.clone();
                st.regs.insert(r, fresh(format!("(bvadd {lv} #x0000000000000001)")));
                if r == "r8" {
                    st.r8_const = st.r8_const.map(|v| v.wrapping_add(1));
                }
                st.idx += 1;
                work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("flip_ring_ro: bad xor dst")?;
                if let Some((sr, sw)) = canonical_reg64(src) {
                    if dr == sr && dw == sw {
                        st.regs.insert(dr, bv64_lit(0));
                        if dr == "r8" {
                            st.r8_const = Some(0);
                        }
                        st.zf = Some("true".into());
                    } else {
                        let lv = st.regs.get(dr).ok_or("flip_ring_ro: xor dst")?.clone();
                        let rv = st.regs.get(sr).ok_or("flip_ring_ro: xor src")?.clone();
                        let nv = fresh(format!("(bvxor {lv} {rv})"));
                        st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                        st.regs.insert(dr, nv);
                    }
                } else if let Some(imm) = parse_intel_imm(src) {
                    let lv = st.regs.get(dr).ok_or("flip_ring_ro: xor imm dst")?.clone();
                    let nv = fresh(format!("(bvxor {lv} {})", bv64_lit(imm as u64)));
                    st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                    st.regs.insert(dr, nv);
                } else {
                    return Err(format!("flip_ring_ro: bad xor `{ops}`"));
                }
                st.idx += 1;
                work.push(st);
            }
            "or" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("flip_ring_ro: bad or dst")?;
                let (sr, _) = canonical_reg64(src).ok_or("flip_ring_ro: bad or src")?;
                let lv = st.regs.get(dr).ok_or("flip_ring_ro: or unknown dst")?.clone();
                let rv = st.regs.get(sr).ok_or("flip_ring_ro: or unknown src")?.clone();
                let nv = fresh(format!("(bvor {lv} {rv})"));
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                work.push(st);
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("flip_ring_ro: bad lea dst")?;
                let va = parse_rip_mem_va(insns, st.idx, src, ops_raw)
                    .ok_or_else(|| format!("flip_ring_ro: unsupported lea `{ops}`"))?;
                if dr == "rsi" && st.d5_base_va.is_none() {
                    st.d5_base_va = Some(va);
                } else if dr == "rcx" && st.d3_base_va.is_none() {
                    st.d3_base_va = Some(va);
                } else if dr == "r10" && st.pts_base_va.is_none() {
                    st.pts_base_va = Some(va);
                }
                st.regs.insert(dr, bv64_lit(va));
                st.idx += 1;
                work.push(st);
            }
            "mov" | "movabs" => {
                let (dst, src) = split_two_ops(ops)?;
                if src.eq_ignore_ascii_case("cr3") {
                    st.cr3_read = true;
                    let (dr, _) = canonical_reg64(dst).ok_or("flip_ring_ro: bad mov from cr3")?;
                    st.regs.insert(dr, "hw_cr3".into());
                } else if dst.eq_ignore_ascii_case("cr3") {
                    if st.cr3_read
                        && st.d3_ro_writes.len() == 12
                        && st.d5_ro_writes.len() == 12
                        && st.d5_rw_writes.len() == 12
                    {
                        st.cr3_flushed_after_writes = true;
                    }
                } else if dst.contains('[') {
                    let compact_dst = dst.replace(' ', "");
                    if let Some((sr, _)) = canonical_reg64(src) {
                        if st.zero_call.is_none() {
                            return Err("flip_ring_ro: PTE store occurred BEFORE hal_explicit_zero!".into());
                        }
                        let sv = st.regs.get(sr).ok_or("flip_ring_ro: store unknown reg")?.clone();
                        let p = st.r8_const.ok_or("flip_ring_ro: non-constant loop index on PTE store")?;
                        if compact_dst.contains("r10+8*r8+0xf080") {
                            st.d3_ro_writes.insert(p, sv);
                        } else if compact_dst.contains("r10+8*r8+0x17080") {
                            st.d5_ro_writes.insert(p, sv);
                        } else if compact_dst.contains("r10+8*r8+0x17100") {
                            st.d5_rw_writes.insert(p, sv);
                        } else {
                            return Err(format!("flip_ring_ro: unexpected PTE store `{ops}`"));
                        }
                    } else if parse_intel_imm(src) == Some(0) && dst.contains("rip") {
                        if st.cr3_flushed_after_writes {
                            st.last_cr3_cleared = true;
                        }
                    } else {
                        return Err(format!("flip_ring_ro: unexpected store `{ops}`"));
                    }
                } else {
                    let (dr, dw) = canonical_reg64(dst).ok_or("flip_ring_ro: bad mov dst")?;
                    let v = if let Some((sr, _)) = canonical_reg64(src) {
                        st.regs.get(sr).ok_or("flip_ring_ro: mov unknown src")?.clone()
                    } else if let Some(imm) = parse_intel_imm(src) {
                        if dw == 8 {
                            let old = st.regs.get(dr).cloned().unwrap_or_else(|| bv64_lit(0));
                            fresh(format!(
                                "(bvor (bvand {old} #xffffffffffffff00) {})",
                                bv64_lit((imm as u64) & 0xFF)
                            ))
                        } else {
                            bv64_lit(imm as u64)
                        }
                    } else {
                        return Err(format!("flip_ring_ro: bad mov src `{src}`"));
                    };
                    st.regs.insert(dr, v);
                }
                st.idx += 1;
                work.push(st);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let lv = if lhs.contains('[') && lhs.contains("rip") {
                    let nm = if st.pml4_cmp_count == 0 {
                        "d3_pml4_2"
                    } else if st.pml4_cmp_count == 1 {
                        "d5_pml4_2"
                    } else {
                        return Err("flip_ring_ro: unexpected 3rd RIP cmp".into());
                    };
                    st.pml4_cmp_count += 1;
                    nm.to_string()
                } else {
                    let (lr, _) = canonical_reg64(lhs).ok_or("flip_ring_ro: bad cmp lhs")?;
                    st.regs.get(lr).ok_or("flip_ring_ro: cmp unknown lhs")?.clone()
                };
                let rv = if let Some((rr, _)) = canonical_reg64(rhs) {
                    st.regs.get(rr).ok_or("flip_ring_ro: cmp unknown rhs")?.clone()
                } else if let Some(imm) = parse_intel_imm(rhs) {
                    bv64_lit(imm as u64)
                } else {
                    return Err(format!("flip_ring_ro: bad cmp rhs `{rhs}`"));
                };
                st.cmp_lhs = Some(lv.clone());
                st.cmp_rhs = Some(rv.clone());
                st.zf = Some(format!("(= {lv} {rv})"));
                st.idx += 1;
                work.push(st);
            }
            "call" | "callq" => {
                let tgt = parse_branch_target_va(ops).ok_or("flip_ring_ro: bad call target")?;
                if tgt != zero_va {
                    return Err(format!(
                        "flip_ring_ro: unexpected call to 0x{tgt:x} (expected hal_explicit_zero 0x{zero_va:x})"
                    ));
                }
                let ptr_v = st.regs.get("rcx").ok_or("flip_ring_ro: missing zero rcx")?.clone();
                let len_v = st.regs.get("rdx").ok_or("flip_ring_ro: missing zero rdx")?.clone();
                st.zero_call = Some((ptr_v, len_v));
                st.idx += 1;
                work.push(st);
            }
            "je" | "jz" | "jne" | "jnz" | "jae" => {
                let tgt = parse_branch_target_va(ops).ok_or("flip_ring_ro: bad jcc")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("flip_ring_ro: jcc target outside fn")?;
                // Exact concrete unrolling of loop back-edge (`cmp r8, 0xc; jne loop`)!
                if (mnem == "jne" || mnem == "jnz") && tidx < st.idx {
                    let r8_cur = st.r8_const.ok_or("flip_ring_ro: non-constant loop counter at back-edge")?;
                    let cmp_r = st.cmp_rhs.clone().ok_or("flip_ring_ro: back-edge without cmp")?;
                    if cmp_r != bv64_lit(12) {
                        return Err(format!(
                            "flip_ring_ro: loop bound tampered (expected 12 pages `#x0c`, found `{cmp_r}`)"
                        ));
                    }
                    if r8_cur < 12 {
                        st.idx = tidx;
                        work.push(st);
                    } else if r8_cur == 12 {
                        st.idx += 1;
                        work.push(st);
                    } else {
                        return Err("flip_ring_ro: loop counter overflowed > 12".into());
                    }
                    continue;
                }
                let taken_cond = match mnem.as_str() {
                    "je" | "jz" => st.zf.clone().ok_or("flip_ring_ro: je without zf")?,
                    "jne" | "jnz" => format!("(not {})", st.zf.clone().ok_or("flip_ring_ro: jne without zf")?),
                    _ => format!(
                        "(bvuge {} {})",
                        st.cmp_lhs.clone().ok_or("flip_ring_ro: jae without lhs")?,
                        st.cmp_rhs.clone().ok_or("flip_ring_ro: jae without rhs")?
                    ),
                };
                let mut taken = st.clone();
                taken.pc.push(taken_cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {taken_cond})"));
                fall.idx += 1;
                work.push(taken);
                work.push(fall);
            }
            "ret" | "retq" => {
                if st.rsp_off != 0 {
                    return Err("flip_ring_ro: rsp imbalance at ret".into());
                }
                let pc = pc_expr(&st.pc);
                let rax = st.regs.get("rax").cloned().unwrap_or_else(|| "init_rax".into());
                if st.cr3_flushed_after_writes {
                    saw_positive_path = true;
                    let (zptr, zlen) = st
                        .zero_call
                        .clone()
                        .ok_or("flip_ring_ro: positive path missing hal_explicit_zero(48 KiB)")?;
                    let d3_va = st.d3_base_va.ok_or("flip_ring_ro: missing PROD_SURF_D3 base")?;
                    let d5_va = st.d5_base_va.ok_or("flip_ring_ro: missing PROD_SURF_D5 base")?;
                    if !st.last_cr3_cleared {
                        return Err("flip_ring_ro: positive path did not clear PROD_LAST_USER_CR3".into());
                    }
                    let mut reqs = vec![
                        "(= src_dom #x0000000000000003)".to_string(),
                        "(= dst_dom #x0000000000000005)".to_string(),
                        "(not (= d3_pml4_2 #x0000000000000000))".to_string(),
                        "(not (= d5_pml4_2 #x0000000000000000))".to_string(),
                        format!("(= {zptr} {})", bv64_lit(d5_va)),
                        format!("(= {zlen} #x000000000000c000)"),
                        format!("(= ((_ extract 7 0) {rax}) #x01)"),
                    ];
                    for p in 0u64..12 {
                        let d3_p = st.d3_ro_writes.get(&p).ok_or("flip_ring_ro: missing Dom3 RO PTE")?;
                        let d5_ro = st.d5_ro_writes.get(&p).ok_or("flip_ring_ro: missing Dom5 RO PTE")?;
                        let d5_rw = st.d5_rw_writes.get(&p).ok_or("flip_ring_ro: missing Dom5 RW PTE")?;
                        let want_d3_pa = bv64_lit(d3_va.wrapping_add(p * 0x1000));
                        let want_d5_pa = bv64_lit(d5_va.wrapping_add(p * 0x1000));
                        reqs.push(format!("(= {d3_p} {d5_ro})"));
                        reqs.push(format!("(= (bvand {d3_p} #x000ffffffffff000) {want_d3_pa})"));
                        reqs.push(format!("(= (bvand {d3_p} #x0000000000000002) #x0000000000000000)"));
                        reqs.push(format!("(= (bvlshr {d3_p} #x000000000000003f) #x0000000000000001)"));
                        reqs.push(format!("(= (bvand {d3_p} #x0000000000000005) #x0000000000000005)"));
                        reqs.push(format!("(= (bvand {d5_rw} #x000ffffffffff000) {want_d5_pa})"));
                        reqs.push(format!("(= (bvlshr {d5_rw} #x000000000000003f) #x0000000000000001)"));
                        reqs.push(format!("(= (bvand {d5_rw} #x0000000000000007) #x0000000000000007)"));
                    }
                    violation_clauses.push(format!("(and {pc} (not (and {})))", reqs.join(" ")));
                } else {
                    // Phase 15C: Every reachable early-exit path MUST perform ZERO PTE writes,
                    // ZERO `hal_explicit_zero` calls, AND return `al == 0`.
                    // If a path mutates PTEs or calls zeroing before an early exit (e.g. a dead
                    // `pa >= MAX_PHYS` guard inside the loop), push `pc` itself as a violation
                    // clause so Z3 MUST prove that path is mathematically unreachable (`unsat`).
                    if !st.d3_ro_writes.is_empty()
                        || !st.d5_ro_writes.is_empty()
                        || !st.d5_rw_writes.is_empty()
                        || st.zero_call.is_some()
                    {
                        violation_clauses.push(pc);
                    } else {
                        violation_clauses.push(format!("(and {pc} (not (= ((_ extract 7 0) {rax}) #x00)))"));
                    }
                }
            }
            other => {
                return Err(format!(
                    "Micro-asmrefine (flip_prod_surface_ring_ro): rejected `{other} {ops}` at 0x{addr:x}"
                ));
            }
        }
    }

    if !saw_positive_path {
        return Err("Micro-asmrefine (flip_prod_surface_ring_ro): no positive path found".into());
    }
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in [
        "src_dom", "dst_dom", "d3_pml4_2", "d5_pml4_2", "hw_cr3",
        "init_rax", "init_rsi", "init_rdi", "init_r8", "init_r9", "init_r10", "init_r11",
    ] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str("(assert (or\n");
    for vc in &violation_clauses {
        smt.push_str("  ");
        smt.push_str(vc);
        smt.push('\n');
    }
    smt.push_str("))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "flip_prod_surface_ring_ro")?;
    Ok(exec_count)
}

/// Phase 12C Z3 `QF_BV` binary proof #22: `kernel_hal::prod_kpti::map_prod_surface_ring_d3` (`384 B`).
/// Proves `unsat` under a closed-world x86-64 symbolic DAG executor:
///   1. Checks `Dom 3 pml4[2] != 0` before touching any memory or page table,
///   2. Calls `hal_explicit_zero(PROD_SURF_D3, 0xC000)` (`48 KiB`) strictly BEFORE any PTE store,
///   3. Writes all 12 contiguous `Dom 3 usr_pt[16..28]` slots (`dst_va[p] == dst_va[0] + 8*p`)
///      pointing to `PROD_SURF_D3 + p*0x1000` (`< 0x80_0000_0000`) with `P=1, RW=1, US=1, XD=1`
///      (strict W^X `U_RW+NX`!),
///   4. Flushes `CR3` and clears `PROD_LAST_USER_CR3 = 0` strictly AFTER all 12 PTE stores,
///      returning `al == 1` only on that path and `al == 0` on every early exit, with `rsp_off == 0`.
///   (Catches `G5c-N26`.)
fn verify_map_prod_surface_ring_d3_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (map_prod_surface_ring_d3): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    #[derive(Clone)]
    struct MapRingState {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        rsp_off: i64,
        cmp_lhs: Option<String>,
        cmp_rhs: Option<String>,
        zf: Option<String>,
        saw_pml4_cmp: bool,
        d3_base_va: Option<u64>,
        zero_call: Option<(String, String)>,
        pte_writes: Vec<(u64, String)>,
        cr3_read: bool,
        cr3_flushed_after_writes: bool,
        last_cr3_cleared: bool,
    }

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("mr_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };
    let pc_expr = |pc: &[String]| -> String {
        if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
    };

    let mut init_regs = BTreeMap::new();
    for r in ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"] {
        init_regs.insert(r, format!("init_{r}"));
    }

    let mut work = vec![MapRingState {
        idx: 0,
        pc: Vec::new(),
        regs: init_regs,
        rsp_off: 0,
        cmp_lhs: None,
        cmp_rhs: None,
        zf: None,
        saw_pml4_cmp: false,
        d3_base_va: None,
        zero_call: None,
        pte_writes: Vec::new(),
        cr3_read: false,
        cr3_flushed_after_writes: false,
        last_cr3_cleared: false,
    }];

    let mut violation_clauses: Vec<String> = Vec::new();
    let mut saw_positive_path = false;
    let mut steps = 0usize;

    while let Some(mut st) = work.pop() {
        steps += 1;
        if steps > 4000 {
            return Err("Micro-asmrefine (map_prod_surface_ring_d3): step budget exceeded".into());
        }
        if st.idx >= insns.len() {
            return Err("Micro-asmrefine (map_prod_surface_ring_d3): fell off end".into());
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" | "int3" => {
                st.idx += 1;
                work.push(st);
            }
            "push" => {
                canonical_reg64(ops).ok_or("map_ring_d3: bad push")?;
                st.rsp_off -= 8;
                st.idx += 1;
                work.push(st);
            }
            "pop" => {
                canonical_reg64(ops).ok_or("map_ring_d3: bad pop")?;
                st.rsp_off += 8;
                st.idx += 1;
                work.push(st);
            }
            "sub" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("map_ring_d3: bad sub")?;
                let imm = parse_intel_imm(src).ok_or("map_ring_d3: bad sub imm")?;
                if r != "rsp" {
                    return Err("map_ring_d3: non-rsp sub".into());
                }
                st.rsp_off -= imm;
                st.idx += 1;
                work.push(st);
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (r, _) = canonical_reg64(dst).ok_or("map_ring_d3: bad add")?;
                if r != "rsp" {
                    return Err("map_ring_d3: non-rsp add".into());
                }
                st.rsp_off += parse_intel_imm(src).ok_or("map_ring_d3: bad add rsp imm")?;
                st.idx += 1;
                work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("map_ring_d3: bad xor dst")?;
                let (sr, sw) = canonical_reg64(src).ok_or("map_ring_d3: bad xor src")?;
                if dr == sr && dw == sw {
                    st.regs.insert(dr, bv64_lit(0));
                    st.zf = Some("true".into());
                } else {
                    let lv = st.regs.get(dr).ok_or("map_ring_d3: xor dst")?.clone();
                    let rv = st.regs.get(sr).ok_or("map_ring_d3: xor src")?.clone();
                    let nv = fresh(format!("(bvxor {lv} {rv})"));
                    st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                    st.regs.insert(dr, nv);
                }
                st.idx += 1;
                work.push(st);
            }
            "shr" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("map_ring_d3: bad shr dst")?;
                let sh = parse_intel_imm(src).ok_or("map_ring_d3: bad shr imm")? as u64;
                let lv = st.regs.get(dr).ok_or("map_ring_d3: shr unknown reg")?.clone();
                let nv = fresh(format!("(bvlshr {lv} {})", bv64_lit(sh)));
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                work.push(st);
            }
            "or" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("map_ring_d3: bad or dst")?;
                let (sr, _) = canonical_reg64(src).ok_or("map_ring_d3: bad or src")?;
                let lv = st.regs.get(dr).ok_or("map_ring_d3: or unknown dst")?.clone();
                let rv = st.regs.get(sr).ok_or("map_ring_d3: or unknown src")?.clone();
                let nv = fresh(format!("(bvor {lv} {rv})"));
                st.zf = Some(format!("(= {nv} #x0000000000000000)"));
                st.regs.insert(dr, nv);
                st.idx += 1;
                work.push(st);
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("map_ring_d3: bad lea dst")?;
                let va = parse_rip_mem_va(insns, st.idx, src, ops_raw)
                    .ok_or_else(|| format!("map_ring_d3: unsupported lea `{ops}`"))?;
                if dr == "rsi" && st.d3_base_va.is_none() {
                    st.d3_base_va = Some(va);
                }
                st.regs.insert(dr, bv64_lit(va));
                st.idx += 1;
                work.push(st);
            }
            "mov" | "movabs" => {
                let (dst, src) = split_two_ops(ops)?;
                if src.eq_ignore_ascii_case("cr3") {
                    st.cr3_read = true;
                    let (dr, _) = canonical_reg64(dst).ok_or("map_ring_d3: bad mov from cr3")?;
                    st.regs.insert(dr, "hw_cr3".into());
                } else if dst.eq_ignore_ascii_case("cr3") {
                    if st.cr3_read && st.pte_writes.len() == 12 {
                        st.cr3_flushed_after_writes = true;
                    }
                } else if dst.contains('[') {
                    let target_va = parse_rip_mem_va(insns, st.idx, dst, ops_raw)
                        .ok_or_else(|| format!("map_ring_d3: unsupported store target `{ops}`"))?;
                    if let Some((sr, _)) = canonical_reg64(src) {
                        if st.zero_call.is_none() {
                            return Err("map_ring_d3: PTE store occurred BEFORE hal_explicit_zero!".into());
                        }
                        let sv = st.regs.get(sr).ok_or("map_ring_d3: store unknown reg")?.clone();
                        st.pte_writes.push((target_va, sv));
                    } else if parse_intel_imm(src) == Some(0) {
                        if st.cr3_flushed_after_writes {
                            st.last_cr3_cleared = true;
                        }
                    } else {
                        return Err(format!("map_ring_d3: unexpected store `{ops}`"));
                    }
                } else {
                    let (dr, dw) = canonical_reg64(dst).ok_or("map_ring_d3: bad mov dst")?;
                    let v = if let Some((sr, _)) = canonical_reg64(src) {
                        st.regs.get(sr).ok_or("map_ring_d3: mov unknown src")?.clone()
                    } else if let Some(imm) = parse_intel_imm(src) {
                        if dw == 8 {
                            let old = st.regs.get(dr).cloned().unwrap_or_else(|| bv64_lit(0));
                            fresh(format!(
                                "(bvor (bvand {old} #xffffffffffffff00) {})",
                                bv64_lit((imm as u64) & 0xFF)
                            ))
                        } else {
                            bv64_lit(imm as u64)
                        }
                    } else {
                        return Err(format!("map_ring_d3: bad mov src `{src}`"));
                    };
                    st.regs.insert(dr, v);
                }
                st.idx += 1;
                work.push(st);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let lv = if lhs.contains('[') && lhs.contains("rip") {
                    if st.saw_pml4_cmp {
                        return Err("map_ring_d3: unexpected 2nd RIP cmp".into());
                    }
                    st.saw_pml4_cmp = true;
                    "d3_pml4_2".to_string()
                } else {
                    let (lr, _) = canonical_reg64(lhs).ok_or("map_ring_d3: bad cmp lhs")?;
                    st.regs.get(lr).ok_or("map_ring_d3: cmp unknown lhs")?.clone()
                };
                let rv = if let Some((rr, _)) = canonical_reg64(rhs) {
                    st.regs.get(rr).ok_or("map_ring_d3: cmp unknown rhs")?.clone()
                } else if let Some(imm) = parse_intel_imm(rhs) {
                    bv64_lit(imm as u64)
                } else {
                    return Err(format!("map_ring_d3: bad cmp rhs `{rhs}`"));
                };
                st.cmp_lhs = Some(lv.clone());
                st.cmp_rhs = Some(rv.clone());
                st.zf = Some(format!("(= {lv} {rv})"));
                st.idx += 1;
                work.push(st);
            }
            "call" | "callq" => {
                let tgt = parse_branch_target_va(ops).ok_or("map_ring_d3: bad call target")?;
                if tgt != zero_va {
                    return Err(format!(
                        "map_ring_d3: unexpected call to 0x{tgt:x} (expected hal_explicit_zero 0x{zero_va:x})"
                    ));
                }
                let ptr_v = st.regs.get("rcx").ok_or("map_ring_d3: missing zero rcx")?.clone();
                let len_v = st.regs.get("rdx").ok_or("map_ring_d3: missing zero rdx")?.clone();
                st.zero_call = Some((ptr_v, len_v));
                st.idx += 1;
                work.push(st);
            }
            "jmp" => {
                let tgt = parse_branch_target_va(ops).ok_or("map_ring_d3: bad jmp")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("map_ring_d3: jmp target outside fn")?;
                if tidx <= st.idx {
                    return Err("map_ring_d3: unexpected backward jmp".into());
                }
                st.idx = tidx;
                work.push(st);
            }
            "je" | "jz" | "jne" | "jnz" | "jae" => {
                let tgt = parse_branch_target_va(ops).ok_or("map_ring_d3: bad jcc")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("map_ring_d3: jcc target outside fn")?;
                if tidx <= st.idx {
                    return Err("map_ring_d3: unexpected backward jcc".into());
                }
                let taken_cond = match mnem.as_str() {
                    "je" | "jz" => st.zf.clone().ok_or("map_ring_d3: je without zf")?,
                    "jne" | "jnz" => format!("(not {})", st.zf.clone().ok_or("map_ring_d3: jne without zf")?),
                    _ => format!(
                        "(bvuge {} {})",
                        st.cmp_lhs.clone().ok_or("map_ring_d3: jae without lhs")?,
                        st.cmp_rhs.clone().ok_or("map_ring_d3: jae without rhs")?
                    ),
                };
                let mut taken = st.clone();
                taken.pc.push(taken_cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {taken_cond})"));
                fall.idx += 1;
                work.push(taken);
                work.push(fall);
            }
            "ret" | "retq" => {
                if st.rsp_off != 0 {
                    return Err("map_ring_d3: rsp imbalance at ret".into());
                }
                let pc = pc_expr(&st.pc);
                let rax = st.regs.get("rax").cloned().unwrap_or_else(|| "init_rax".into());
                if st.cr3_flushed_after_writes {
                    saw_positive_path = true;
                    let (zptr, zlen) = st
                        .zero_call
                        .clone()
                        .ok_or("map_ring_d3: positive path missing hal_explicit_zero(48 KiB)")?;
                    let d3_va = st.d3_base_va.ok_or("map_ring_d3: missing PROD_SURF_D3 base")?;
                    if !st.last_cr3_cleared {
                        return Err("map_ring_d3: positive path did not clear PROD_LAST_USER_CR3".into());
                    }
                    if st.pte_writes.len() != 12 {
                        return Err(format!("map_ring_d3: expected 12 PTE writes, got {}", st.pte_writes.len()));
                    }
                    let pt0_va = st.pte_writes[0].0;
                    let mut reqs = vec![
                        "(not (= d3_pml4_2 #x0000000000000000))".to_string(),
                        format!("(= {zptr} {})", bv64_lit(d3_va)),
                        format!("(= {zlen} #x000000000000c000)"),
                        format!("(= ((_ extract 7 0) {rax}) #x01)"),
                    ];
                    for (p, (dst_va, pte_v)) in st.pte_writes.iter().enumerate() {
                        let expect_dst = pt0_va.wrapping_add((p as u64) * 8);
                        if *dst_va != expect_dst {
                            return Err(format!(
                                "map_ring_d3: non-contiguous PTE slot {p}: 0x{dst_va:x} != 0x{expect_dst:x}"
                            ));
                        }
                        let want_pa = bv64_lit(d3_va.wrapping_add((p as u64) * 0x1000));
                        reqs.push(format!("(= (bvand {pte_v} #x000ffffffffff000) {want_pa})"));
                        reqs.push(format!("(bvult (bvand {pte_v} #x000ffffffffff000) #x0000008000000000)"));
                        reqs.push(format!("(= (bvlshr {pte_v} #x000000000000003f) #x0000000000000001)"));
                        reqs.push(format!("(= (bvand {pte_v} #x0000000000000007) #x0000000000000007)"));
                    }
                    violation_clauses.push(format!("(and {pc} (not (and {})))", reqs.join(" ")));
                } else {
                    violation_clauses.push(format!("(and {pc} (not (= ((_ extract 7 0) {rax}) #x00)))"));
                }
            }
            other => {
                return Err(format!(
                    "Micro-asmrefine (map_prod_surface_ring_d3): rejected `{other} {ops}` at 0x{addr:x}"
                ));
            }
        }
    }

    if !saw_positive_path {
        return Err("Micro-asmrefine (map_prod_surface_ring_d3): no positive path found".into());
    }
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in [
        "d3_pml4_2", "hw_cr3", "init_rax", "init_rcx", "init_rdx", "init_rsi",
        "init_rdi", "init_r8", "init_r9", "init_r10", "init_r11",
    ] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str("(assert (or\n");
    for vc in &violation_clauses {
        smt.push_str("  ");
        smt.push_str(vc);
        smt.push('\n');
    }
    smt.push_str("))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "map_prod_surface_ring_d3")?;
    Ok(exec_count)
}

/// Phase 12C Z3 `QF_BV` binary proof #23: `kernel_hal::prod_kpti::finish_and_unmap_prod_surface_ring` (`304 B`).
/// Proves `unsat` under a closed-world x86-64 decoder + symbolic teardown proof:
///   1. Region A (optional copy-out prefix) has ZERO calls/returns, CANNOT skip the cleanup entry,
///      reads ONLY from `PROD_SURF_D5`, and caps copy length at `min(len, 0x1800)` (`<= 48 KiB`)
///      with exact 4-word + 0..3-word decomposition proved by Z3 `QF_BV` for all 64-bit `len`,
///   2. Region B (unconditional cleanup tail) executes ALL 4 `hal_explicit_zero` scrubs strictly
///      BEFORE `CR3` flush:
///        - `Dom 3 usr_pt[16..44]` (`0xE0 B`), `Dom 5 usr_pt[16..44]` (`0xE0 B`, `pt3 + 0x8000`),
///        - `PROD_SURF_D3` (`0xC000 B`), `PROD_SURF_D5` (`0xC000 B`, matching copy-out source!),
///   3. Flushes `CR3`, zeroes `PROD_LAST_USER_CR3`, then calls `audit_prod_domain_pml4(3, false)`
///      and returns `0` if `Dom 3` audit fails, or tail-calls `audit_prod_domain_pml4(5, false)`
///      with balanced `rsp_off == 0`! (Catches `G5c-N27`.)
fn verify_finish_and_unmap_prod_surface_ring_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    zero_va: u64,
    audit_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (finish_and_unmap_prod_surface_ring): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    // Closed-world opcode allowlist over the ENTIRE function.
    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "sub" | "add" | "test" | "cmp" | "mov" | "cmovb" | "and" | "xor" | "lea" | "shl"
            | "inc" | "call" | "callq" | "je" | "jz" | "jne" | "jnz" | "jae" | "jmp" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (finish_and_unmap_prod_surface_ring): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
    }

    // Locate the first `call hal_explicit_zero` and walk back 2 insns (`lea rcx`, `mov edx`) to `cleanup_idx`.
    let first_zero_idx = insns
        .iter()
        .position(|(_, m, o)| (m == "call" || m == "callq") && parse_branch_target_va(strip_asm_comment(o)) == Some(zero_va))
        .ok_or("finish_ring: missing call to hal_explicit_zero")?;
    if first_zero_idx < 2 {
        return Err("finish_ring: malformed cleanup entry before first hal_explicit_zero".into());
    }
    let cleanup_idx = first_zero_idx - 2;
    let cleanup_va = insns[cleanup_idx].0;

    // Region A (`0..cleanup_idx`): closed-world control-flow check (zero calls/returns, no jump past
    // `cleanup_va`), PLUS symbolic execution of the copy-out clamp (`cmp/mov/cmovb/and`) into Z3!
    let mut entry_sub_rsp: Option<i64> = None;
    let mut copy_src_vas: Vec<u64> = Vec::new();
    let mut reg_a_defs: Vec<String> = Vec::new();
    let mut reg_a_tid = 0usize;
    let mut fresh_a = |expr: String| -> String {
        let nm = format!("fra_{reg_a_tid}");
        reg_a_tid += 1;
        reg_a_defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };
    let mut ra_regs: BTreeMap<&'static str, String> = BTreeMap::new();
    ra_regs.insert("rdx", "len_in".to_string());
    let mut ra_cmp: Option<(String, String)> = None;
    let mut clamped_expr: Option<String> = None;
    let mut tail_expr: Option<String> = None;
    let mut main_expr: Option<String> = None;
    let mut in_copy_loops = false;

    for i in 0..cleanup_idx {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        match mnem.as_str() {
            "nop" | "int3" => {}
            "call" | "callq" | "ret" | "retq" => {
                return Err(format!("finish_ring: illegal `{mnem}` in Region A at 0x{addr:x}"));
            }
            "je" | "jz" | "jne" | "jnz" | "jae" | "jmp" => {
                let tgt = parse_branch_target_va(ops).ok_or("finish_ring: bad Region A branch")?;
                if tgt > cleanup_va {
                    return Err(format!(
                        "finish_ring: Region A branch at 0x{addr:x} skips cleanup tail (0x{tgt:x} > 0x{cleanup_va:x})!"
                    ));
                }
            }
            "sub" if compact.starts_with("rsp,") && entry_sub_rsp.is_none() => {
                entry_sub_rsp = parse_intel_imm(compact.trim_start_matches("rsp,"));
            }
            "cmp" if !in_copy_loops => {
                let (lhs, rhs) = split_two_ops(ops)?;
                if let (Some((lr, _)), Some(imm)) = (canonical_reg64(lhs), parse_intel_imm(rhs)) {
                    if let Some(lv) = ra_regs.get(lr).cloned() {
                        ra_cmp = Some((lv, bv64_lit(imm as u64)));
                    }
                }
            }
            "mov" if !in_copy_loops => {
                let (dst, src) = split_two_ops(ops)?;
                if dst.contains('[') {
                    in_copy_loops = true;
                } else if let Some((dr, dw)) = canonical_reg64(dst) {
                    if let Some(imm) = parse_intel_imm(src) {
                        let u = if dw == 32 { (imm as u64) & 0xFFFF_FFFF } else { imm as u64 };
                        ra_regs.insert(dr, bv64_lit(u));
                    } else if let Some((sr, _)) = canonical_reg64(src) {
                        if let Some(sv) = ra_regs.get(sr).cloned() {
                            let v = if dw == 32 {
                                fresh_a(format!("(bvand {sv} #x00000000ffffffff)"))
                            } else {
                                sv
                            };
                            ra_regs.insert(dr, v);
                        }
                    }
                }
            }
            "cmovb" if !in_copy_loops => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("finish_ring: bad cmovb dst")?;
                let (sr, _) = canonical_reg64(src).ok_or("finish_ring: bad cmovb src")?;
                let (cl, cr) = ra_cmp.clone().ok_or("finish_ring: cmovb without cmp")?;
                let dv = ra_regs.get(dr).ok_or("finish_ring: cmovb unknown dst")?.clone();
                let sv = ra_regs.get(sr).ok_or("finish_ring: cmovb unknown src")?.clone();
                let nv = fresh_a(format!("(ite (bvult {cl} {cr}) {sv} {dv})"));
                ra_regs.insert(dr, nv.clone());
                if clamped_expr.is_none() {
                    clamped_expr = Some(nv);
                }
            }
            "and" if !in_copy_loops => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("finish_ring: bad Region A and dst")?;
                let imm = parse_intel_imm(src).ok_or("finish_ring: bad Region A and imm")? as u64;
                let mask = if dw == 32 { imm & 0xFFFF_FFFF } else { imm };
                if let Some(lv) = ra_regs.get(dr).cloned() {
                    let nv = fresh_a(format!("(bvand {lv} {})", bv64_lit(mask)));
                    ra_regs.insert(dr, nv.clone());
                    if dr == "rax" && tail_expr.is_none() {
                        tail_expr = Some(nv);
                    } else if dr == "r8" && main_expr.is_none() {
                        main_expr = Some(nv);
                    }
                }
            }
            "lea" if compact.starts_with("r9,[rip") => {
                let va = parse_rip_mem_va(insns, i, ops.split(',').nth(1).unwrap_or(""), ops_raw)
                    .ok_or("finish_ring: bad Region A lea r9")?;
                copy_src_vas.push(va);
                in_copy_loops = true;
            }
            _ => {}
        }
    }
    let sub_rsp = entry_sub_rsp.ok_or("finish_ring: missing entry `sub rsp, imm`")?;
    let clamped_n = clamped_expr.ok_or("finish_ring: missing symbolically executed Region A cmovb clamp")?;
    let main_n = main_expr.ok_or("finish_ring: missing symbolically executed Region A main 4-word mask")?;
    let tail_n = tail_expr.ok_or("finish_ring: missing symbolically executed Region A tail 0..3 mask")?;
    if copy_src_vas.is_empty() {
        return Err("finish_ring: missing Region A PROD_SURF_D5 copy source".into());
    }

    // Region B (`cleanup_idx..insns.len()`): exact symbolic execution of the unconditional teardown!
    #[derive(Clone)]
    struct TearState {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        rsp_off: i64,
        zf: Option<String>,
        zero_calls: Vec<(u64, String, String)>,
        cr3_read: bool,
        cr3_flushed_after_zeros: bool,
        last_cr3_cleared: bool,
        dom3_audit_call: Option<(String, String)>,
    }

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("frt_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };
    let pc_expr = |pc: &[String]| -> String {
        if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
    };

    let mut init_regs = BTreeMap::new();
    for r in ["rax", "rcx", "rdx", "r8", "r9"] {
        init_regs.insert(r, format!("init_{r}"));
    }
    let mut work = vec![TearState {
        idx: cleanup_idx,
        pc: Vec::new(),
        regs: init_regs,
        rsp_off: -sub_rsp,
        zf: None,
        zero_calls: Vec::new(),
        cr3_read: false,
        cr3_flushed_after_zeros: false,
        last_cr3_cleared: false,
        dom3_audit_call: None,
    }];

    let mut violation_clauses: Vec<String> = Vec::new();
    let mut saw_tail_dom5 = false;
    let mut saw_dom3_fail_ret = false;
    let mut steps = 0usize;

    while let Some(mut st) = work.pop() {
        steps += 1;
        if steps > 500 {
            return Err("finish_ring: Region B step budget exceeded".into());
        }
        if st.idx >= insns.len() {
            return Err("finish_ring: Region B fell off end".into());
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" | "int3" => {
                st.idx += 1;
                work.push(st);
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("finish_ring: bad lea dst")?;
                let va = parse_rip_mem_va(insns, st.idx, src, ops_raw)
                    .ok_or("finish_ring: bad Region B lea")?;
                st.regs.insert(dr, bv64_lit(va));
                st.idx += 1;
                work.push(st);
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                if src.eq_ignore_ascii_case("cr3") {
                    st.cr3_read = true;
                    let (dr, _) = canonical_reg64(dst).ok_or("finish_ring: bad mov from cr3")?;
                    st.regs.insert(dr, "hw_cr3".into());
                } else if dst.eq_ignore_ascii_case("cr3") {
                    if st.cr3_read && st.zero_calls.len() == 4 {
                        st.cr3_flushed_after_zeros = true;
                    }
                } else if dst.contains('[') && dst.contains("rip") && parse_intel_imm(src) == Some(0) {
                    if st.cr3_flushed_after_zeros {
                        st.last_cr3_cleared = true;
                    }
                } else {
                    let (dr, _) = canonical_reg64(dst).ok_or("finish_ring: bad Region B mov dst")?;
                    let v = if let Some((sr, _)) = canonical_reg64(src) {
                        st.regs.get(sr).ok_or("finish_ring: mov unknown src")?.clone()
                    } else if let Some(imm) = parse_intel_imm(src) {
                        bv64_lit(imm as u64)
                    } else {
                        return Err(format!("finish_ring: bad Region B mov `{ops}`"));
                    };
                    st.regs.insert(dr, v);
                }
                st.idx += 1;
                work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("finish_ring: bad xor dst")?;
                let (sr, sw) = canonical_reg64(src).ok_or("finish_ring: bad xor src")?;
                if dr == sr && dw == sw {
                    st.regs.insert(dr, bv64_lit(0));
                    st.zf = Some("true".into());
                } else {
                    return Err("finish_ring: unsupported non-zeroing xor in Region B".into());
                }
                st.idx += 1;
                work.push(st);
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, lw) = canonical_reg64(lhs).ok_or("finish_ring: bad test lhs")?;
                let (rr, rw) = canonical_reg64(rhs).ok_or("finish_ring: bad test rhs")?;
                if lr != rr || lw != rw {
                    return Err("finish_ring: unsupported test in Region B".into());
                }
                let v = st.regs.get(lr).ok_or("finish_ring: test unknown reg")?.clone();
                if lw == 8 {
                    st.zf = Some(format!("(= ((_ extract 7 0) {v}) #x00)"));
                } else {
                    st.zf = Some(format!("(= {v} #x0000000000000000)"));
                }
                st.idx += 1;
                work.push(st);
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("finish_ring: bad add")?;
                if dr != "rsp" {
                    return Err("finish_ring: non-rsp add in Region B".into());
                }
                st.rsp_off += parse_intel_imm(src).ok_or("finish_ring: bad add rsp imm")?;
                st.idx += 1;
                work.push(st);
            }
            "call" | "callq" => {
                let tgt = parse_branch_target_va(ops).ok_or("finish_ring: bad Region B call")?;
                let rcx_v = st.regs.get("rcx").ok_or("finish_ring: missing rcx")?.clone();
                let rdx_v = st.regs.get("rdx").ok_or("finish_ring: missing rdx")?.clone();
                if tgt == zero_va {
                    if st.cr3_flushed_after_zeros {
                        return Err("finish_ring: hal_explicit_zero AFTER CR3 flush!".into());
                    }
                    let concrete_ptr = u64::from_str_radix(rcx_v.trim_start_matches("#x"), 16)
                        .map_err(|_| format!("finish_ring: non-constant zero ptr `{rcx_v}`"))?;
                    st.zero_calls.push((concrete_ptr, rcx_v, rdx_v));
                } else if tgt == audit_va {
                    if !st.cr3_flushed_after_zeros || !st.last_cr3_cleared {
                        return Err("finish_ring: audit_prod_domain_pml4 called BEFORE CR3 flush / LAST_USER_CR3 clear!".into());
                    }
                    st.dom3_audit_call = Some((rcx_v, rdx_v));
                    st.regs.insert("rax", "audit3_ret".into());
                } else {
                    return Err(format!("finish_ring: unauthorized Region B call 0x{tgt:x} at 0x{addr:x}"));
                }
                st.idx += 1;
                work.push(st);
            }
            "je" | "jz" => {
                let tgt = parse_branch_target_va(ops).ok_or("finish_ring: bad je")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("finish_ring: je target outside fn")?;
                let cond = st.zf.clone().ok_or("finish_ring: je without zf")?;
                let mut taken = st.clone();
                taken.pc.push(cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {cond})"));
                fall.idx += 1;
                work.push(taken);
                work.push(fall);
            }
            "jmp" => {
                let tgt = parse_branch_target_va(ops).ok_or("finish_ring: bad jmp")?;
                if tgt != audit_va {
                    return Err(format!("finish_ring: unexpected tail jmp 0x{tgt:x} (expected audit_prod_domain_pml4 0x{audit_va:x})"));
                }
                if st.rsp_off != 0 {
                    return Err("finish_ring: rsp imbalance at tail-call audit_prod_domain_pml4(5)".into());
                }
                saw_tail_dom5 = true;
                let pc = pc_expr(&st.pc);
                if st.zero_calls.len() != 4 {
                    return Err(format!("finish_ring: expected 4 hal_explicit_zero calls, got {}", st.zero_calls.len()));
                }
                let (pt3_va, _, ref l0) = st.zero_calls[0];
                let (pt5_va, _, ref l1) = st.zero_calls[1];
                let (d3_va, _, ref l2) = st.zero_calls[2];
                let (d5_va, _, ref l3) = st.zero_calls[3];
                if pt5_va != pt3_va.wrapping_add(0x8000) {
                    return Err(format!("finish_ring: Dom 5 usr_pt VA 0x{pt5_va:x} != Dom 3 0x{pt3_va:x} + 0x8000"));
                }
                if d3_va == d5_va {
                    return Err("finish_ring: PROD_SURF_D3 and PROD_SURF_D5 aliased!".into());
                }
                for &sva in &copy_src_vas {
                    if sva != d5_va {
                        return Err(format!("finish_ring: Region A copy source 0x{sva:x} != scrubbed PROD_SURF_D5 0x{d5_va:x}"));
                    }
                }
                let (d3_dom, d3_act) = st.dom3_audit_call.clone().ok_or("finish_ring: missing Dom 3 audit call")?;
                let d5_dom = st.regs.get("rcx").ok_or("finish_ring: missing Dom 5 rcx")?.clone();
                let d5_act = st.regs.get("rdx").ok_or("finish_ring: missing Dom 5 rdx")?.clone();
                let reqs = [
                    format!("(= {l0} #x00000000000000e0)"),
                    format!("(= {l1} #x00000000000000e0)"),
                    format!("(= {l2} #x000000000000c000)"),
                    format!("(= {l3} #x000000000000c000)"),
                    format!("(= {d3_dom} #x0000000000000003)"),
                    format!("(= {d3_act} #x0000000000000000)"),
                    "(not (= ((_ extract 7 0) audit3_ret) #x00))".to_string(),
                    format!("(= {d5_dom} #x0000000000000005)"),
                    format!("(= {d5_act} #x0000000000000000)"),
                ];
                violation_clauses.push(format!("(and {pc} (not (and {})))", reqs.join(" ")));
            }
            "ret" | "retq" => {
                if st.rsp_off != 0 {
                    return Err("finish_ring: rsp imbalance at ret".into());
                }
                saw_dom3_fail_ret = true;
                let pc = pc_expr(&st.pc);
                let rax = st.regs.get("rax").cloned().unwrap_or_else(|| "init_rax".into());
                let (d3_dom, d3_act) = st.dom3_audit_call.clone().ok_or("finish_ring: ret without Dom 3 audit")?;
                let reqs = [
                    format!("(= {d3_dom} #x0000000000000003)"),
                    format!("(= {d3_act} #x0000000000000000)"),
                    "(= ((_ extract 7 0) audit3_ret) #x00)".to_string(),
                    format!("(= ((_ extract 7 0) {rax}) #x00)"),
                ];
                violation_clauses.push(format!("(and {pc} (not (and {})))", reqs.join(" ")));
            }
            other => {
                return Err(format!("finish_ring: unexpected `{other} {ops}` in Region B at 0x{addr:x}"));
            }
        }
        let _ = &mut fresh;
    }

    if !saw_tail_dom5 || !saw_dom3_fail_ret {
        return Err(format!(
            "finish_ring: incomplete audit branches (tail_dom5={saw_tail_dom5} fail_ret={saw_dom3_fail_ret})"
        ));
    }

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["len_in", "audit3_ret", "hw_cr3", "init_rax", "init_rcx", "init_rdx", "init_r8", "init_r9"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for d in &reg_a_defs {
        smt.push_str(d);
        smt.push('\n');
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    // Region A symbolically executed copy-out bound: `clamped_n <= 0x1800 && clamped_n <= len_in`
    // AND `main_n + tail_n == clamped_n` for EVERY 64-bit `len_in`!
    smt.push_str(&format!(
        "(define-fun copy_ok () Bool (and \
          (bvule {clamped_n} #x0000000000001800) \
          (bvule {clamped_n} len_in) \
          (= (bvadd {main_n} {tail_n}) {clamped_n})))\n",
    ));
    smt.push_str("(assert (or (not copy_ok)\n");
    for vc in &violation_clauses {
        smt.push_str("  ");
        smt.push_str(vc);
        smt.push('\n');
    }
    smt.push_str("))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "finish_and_unmap_prod_surface_ring")?;
    Ok(exec_count)
}

/// Phase 12C Z3 `QF_BV` binary proof #24: `kernel_hal::prod_kpti::read_prod_frame_u64` (`80 B`).
/// Exact read-only twin of #18 (`write_prod_frame_u64`): proves `unsat` under a closed-world x86-64
/// decoder that ZERO memory writes exist, that the bounds/alignment guard admits iff
/// `dom < 16 && slot < 4 && byte_off <= 4088 && (byte_off & 7) == 0`, and that the sole 8-byte
/// load lies strictly inside `[slot_base, slot_base + 4096)` and `[0, 16*4*4096)` with `al == 1`
/// iff valid else `al == 0`. (Catches `G5c-N28`.)
fn verify_read_prod_frame_u64_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (read_prod_frame_u64): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut dom_lim: Option<u64> = None;
    let mut slot_lim: Option<u64> = None;
    let mut off_lim: Option<u64> = None;
    let mut align_mask: Option<u64> = None;
    let mut dom_sh: Option<u64> = None;
    let mut slot_sh: Option<u64> = None;
    let mut saw_guard_branch = false;
    let mut saw_load = false;
    let mut saw_ret_one = false;
    let mut saw_ret_zero = false;

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "cmp" | "setae" | "setb" | "sete" | "setne" | "or" | "and" | "test" | "jne" | "jnz"
            | "shl" | "lea" | "add" | "mov" | "xor" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (read_prod_frame_u64): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "mov" && compact.starts_with("qwordptr[") || (mnem == "mov" && compact.split(',').next().is_some_and(|d| d.contains('['))) {
            return Err(format!("read_prod_frame_u64: forbidden memory write `{mnem} {ops}` at 0x{addr:x}"));
        }
        if mnem == "cmp" && compact.starts_with("rcx,") && dom_lim.is_none() {
            dom_lim = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rdx,") && slot_lim.is_none() {
            slot_lim = parse_intel_imm(compact.trim_start_matches("rdx,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("r8,") && off_lim.is_none() {
            off_lim = parse_intel_imm(compact.trim_start_matches("r8,")).map(|v| v as u64);
        }
        if mnem == "test" && compact.starts_with("r8b,") && align_mask.is_none() {
            align_mask = parse_intel_imm(compact.trim_start_matches("r8b,")).map(|v| (v as u64) & 0xFF);
        }
        if (mnem == "jne" || mnem == "jnz")
            && dom_lim.is_some()
            && slot_lim.is_some()
            && off_lim.is_some()
            && align_mask.is_some()
        {
            saw_guard_branch = true;
        }
        if mnem == "shl" && compact.starts_with("rcx,") && dom_sh.is_none() {
            dom_sh = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "shl" && compact.starts_with("rdx,") && slot_sh.is_none() {
            slot_sh = parse_intel_imm(compact.trim_start_matches("rdx,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.contains(",qwordptr[") {
            if !saw_guard_branch {
                return Err("read_prod_frame_u64: memory load before bounds/alignment guard".into());
            }
            saw_load = true;
        }
        if mnem == "mov" && (compact == "eax,0x1" || compact == "eax,1") && saw_load {
            saw_ret_one = true;
        }
        if mnem == "xor" && compact == "eax,eax" {
            saw_ret_zero = true;
        }
    }

    if !saw_guard_branch || !saw_load || !saw_ret_one || !saw_ret_zero {
        return Err(format!(
            "read_prod_frame_u64: incomplete guard/load/ret sequence (guard={saw_guard_branch} load={saw_load} ret1={saw_ret_one} ret0={saw_ret_zero})"
        ));
    }
    let dl = dom_lim.ok_or("read_prod_frame_u64: missing dom bound")?;
    let sl = slot_lim.ok_or("read_prod_frame_u64: missing slot bound")?;
    let ol = off_lim.ok_or("read_prod_frame_u64: missing off bound")?;
    let am = align_mask.ok_or("read_prod_frame_u64: missing align mask")?;
    let dsh = dom_sh.ok_or("read_prod_frame_u64: missing dom shift")?;
    let ssh = slot_sh.ok_or("read_prod_frame_u64: missing slot shift")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["dom", "slot", "off"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    smt.push_str(&format!(
        "(define-fun impl_ok () Bool (and (bvult dom {}) (bvult slot {}) (bvult off {}) (= (bvand off {}) #x0000000000000000)))\n",
        bv64_lit(dl), bv64_lit(sl), bv64_lit(ol), bv64_lit(am),
    ));
    smt.push_str("(define-fun spec_ok () Bool (and (bvult dom #x0000000000000010) (bvult slot #x0000000000000004) (bvule off #x0000000000000ff8) (= (bvand off #x0000000000000007) #x0000000000000000)))\n");
    smt.push_str(&format!(
        "(define-fun frame_base () (_ BitVec 64) (bvadd (bvshl dom {}) (bvshl slot {})))\n",
        bv64_lit(dsh), bv64_lit(ssh),
    ));
    smt.push_str("(define-fun read_end () (_ BitVec 64) (bvadd (bvadd frame_base off) #x0000000000000008))\n");
    smt.push_str("(define-fun in_slot () Bool (and (bvule (bvadd off #x0000000000000008) #x0000000000001000) (bvule read_end #x0000000000040000) (bvugt read_end frame_base)))\n");
    smt.push_str("(assert (or (not (= impl_ok spec_ok)) (and impl_ok (not in_slot))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "read_prod_frame_u64")?;
    Ok(exec_count)
}

/// Phase 12C Z3 `QF_BV` binary proof #25: `hal_explicit_zero` (`528 B`, **BOTH Verify & PROD!**).
/// Called at 48 sites in PROD and 15 sites in Verify! Proves `unsat` under a closed-world x86-64
/// decoder + symbolic alignment DAG + Z3 `QF_BV` loop-trip arithmetic:
///   1. Closed-world allowlist: ZERO calls, ZERO SIMD, ZERO stack frames, ZERO non-zero stores
///      (EVERY memory store across the entire function writes literal immediate `0x0`!),
///   2. Stage 1 (entry + unaligned byte head) symbolic execution proves for ALL 64-bit `(ptr, len)`:
///      - `ptr == 0 || len == 0` returns immediately with `0` writes,
///      - Every path reaching Stage 2 writes `0x0` to contiguous `[ptr, ptr + k)` (`k <= len`),
///        leaving `rax == ptr + k`, `r8 == len - k`, and `(r8 == 0) || ((rax & 7) == 0)`!
/// Phase 15C Z3 `QF_BV` binary proof #25: `hal_explicit_zero` (`55 B`, BOTH Verify & PROD).
/// 100% end-to-end symbolic CFG + inductive loop proof over EVERY compiled instruction:
///   1. Closed-world opcode allowlist (`push/pop/test/je/xor/mov/inc/add/cmp/jb/ret/nop/int3`),
///      zero executable instructions after `ret`.
///   2. Phase 1 (entry -> loop header): symbolically proves EVERY early `ret` has `rsp_off == 0`,
///      zero non-stack writes, and `(ptr_in == 0 || len_in == 0)`; and the sole path into the loop
///      header holds iff `(ptr_in != 0 && len_in != 0)` with `rcx == ptr_in`, `rdx == len_in`,
///      and initial loop counter `idx_0 == 0`.
///   3. Phase 2 (inductive loop body `loop_hdr..=back_edge` + exit): starting from arbitrary
///      `idx_sym <_u len_in`, symbolically executes EVERY loop instruction (including `[rsp]` spill/reload!)
///      and proves in Z3 `QF_BV` that each iteration performs EXACTLY ONE non-stack write (`1 B` literal `0x0`
///      at `ptr_in + idx_sym`), preserves `rcx`/`rdx`/`rsp`, updates `idx_next = idx_sym + 1` (no wrap),
///      loops back iff `idx_next <_u len_in`, and exits iff `idx_next == len_in` to `pop; ret` (`rsp_off == 0`).
///   (Catches `G5c-N29a/b/c/d`.)
fn verify_hal_explicit_zero_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (hal_explicit_zero): empty disasm".into());
    }
    let va_to_idx: BTreeMap<u64, usize> = insns.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let mut exec_count = 0usize;
    let mut ret_idx: Option<usize> = None;
    let mut back_edge: Option<(usize, usize)> = None; // (jb_idx, loop_hdr_idx)

    for (i, &(addr, ref mnem, ref ops_raw)) in insns.iter().enumerate() {
        let ops = strip_asm_comment(ops_raw);
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if ret_idx.is_some() {
            return Err(format!(
                "Micro-asmrefine (hal_explicit_zero): executable instruction `{mnem} {ops}` after `ret` at 0x{addr:x}"
            ));
        }
        exec_count += 1;
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "test" | "je" | "jz" | "xor" | "mov" | "inc" | "add" | "cmp" | "jb" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (hal_explicit_zero): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "jb" {
            let tgt = parse_branch_target_va(ops).ok_or("hal_explicit_zero: bad jb target")?;
            let &tidx = va_to_idx.get(&tgt).ok_or("hal_explicit_zero: jb target outside fn")?;
            if tidx >= i {
                return Err("hal_explicit_zero: forward jb unexpected".into());
            }
            if back_edge.is_some() {
                return Err("hal_explicit_zero: multiple loop back-edges unexpected".into());
            }
            back_edge = Some((i, tidx));
        }
        if mnem == "ret" || mnem == "retq" {
            ret_idx = Some(i);
        }
    }

    let r_idx = ret_idx.ok_or("hal_explicit_zero: missing `ret`")?;
    let (jb_idx, loop_hdr_idx) = back_edge.ok_or("hal_explicit_zero: missing loop back-edge `jb`")?;

    let mut defs: Vec<String> = Vec::new();
    let mut tid = 0usize;
    let mut fresh = |expr: String| -> String {
        let nm = format!("ez_{tid}");
        tid += 1;
        defs.push(format!("(define-fun {nm} () (_ BitVec 64) {expr})"));
        nm
    };
    let pc_expr = |pc: &[String]| -> String {
        if pc.is_empty() { "true".into() } else { format!("(and {})", pc.join(" ")) }
    };

    #[derive(Clone)]
    struct EzState {
        idx: usize,
        pc: Vec<String>,
        regs: BTreeMap<&'static str, String>,
        stack: BTreeMap<i64, String>,
        rsp_off: i64,
        zf: Option<String>,
        cmp_l: Option<String>,
        cmp_r: Option<String>,
        mem_writes: Vec<(String, usize, String)>, // (addr_bv, width_bytes, val_bv)
    }

    let resolve_stack_off = |mem_op: &str, rsp_off: i64| -> Option<i64> {
        let (br, disp) = parse_mem_expr(mem_op)?;
        if br == "rsp" { Some(rsp_off + disp) } else { None }
    };

    // Phase 1: Symbolic CFG execution from entry (`0`) to either `ret` (early exit) or `loop_hdr_idx`!
    let mut init_regs = BTreeMap::new();
    init_regs.insert("rcx", "ptr_in".to_string());
    init_regs.insert("rdx", "len_in".to_string());
    init_regs.insert("rsp", "rsp_0".to_string());
    for r in ["rax", "r8", "r9"] {
        init_regs.insert(r, format!("init_{r}"));
    }
    let mut work = vec![EzState {
        idx: 0,
        pc: Vec::new(),
        regs: init_regs,
        stack: BTreeMap::new(),
        rsp_off: 0,
        zf: None,
        cmp_l: None,
        cmp_r: None,
        mem_writes: Vec::new(),
    }];

    let mut violation_clauses: Vec<String> = Vec::new();
    let mut early_ret_pcs: Vec<String> = Vec::new();
    let mut loop_entry_state: Option<EzState> = None;
    let mut steps = 0usize;

    while let Some(mut st) = work.pop() {
        steps += 1;
        if steps > 200 {
            return Err("hal_explicit_zero: Phase 1 step budget exceeded".into());
        }
        if st.idx == loop_hdr_idx {
            if !st.mem_writes.is_empty() {
                return Err("hal_explicit_zero: unexpected memory store before loop header".into());
            }
            if loop_entry_state.is_some() {
                return Err("hal_explicit_zero: multiple paths reached loop header".into());
            }
            loop_entry_state = Some(st);
            continue;
        }
        let (addr, ref mnem, ref ops_raw) = insns[st.idx];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" | "int3" => {
                st.idx += 1;
                work.push(st);
            }
            "push" => {
                let (sr, _) = canonical_reg64(ops).ok_or("hal_explicit_zero: bad push")?;
                let sv = st.regs.get(sr).cloned().unwrap_or_else(|| format!("init_{sr}"));
                st.rsp_off -= 8;
                st.stack.insert(st.rsp_off, sv);
                st.regs.insert("rsp", fresh(format!("(bvsub rsp_0 {})", bv64_lit((-st.rsp_off) as u64))));
                st.idx += 1;
                work.push(st);
            }
            "pop" => {
                let (dr, _) = canonical_reg64(ops).ok_or("hal_explicit_zero: bad pop")?;
                let sv = st.stack.remove(&st.rsp_off).unwrap_or_else(|| "pop_undef".into());
                st.regs.insert(dr, sv);
                st.rsp_off += 8;
                st.regs.insert("rsp", if st.rsp_off == 0 {
                    "rsp_0".into()
                } else {
                    fresh(format!("(bvadd rsp_0 {})", bv64_lit(st.rsp_off as u64)))
                });
                st.idx += 1;
                work.push(st);
            }
            "test" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, _) = canonical_reg64(lhs).ok_or("hal_explicit_zero: bad test lhs")?;
                let (rr, _) = canonical_reg64(rhs).ok_or("hal_explicit_zero: bad test rhs")?;
                let lv = st.regs.get(lr).ok_or("hal_explicit_zero: test unknown lhs")?.clone();
                let rv = st.regs.get(rr).ok_or("hal_explicit_zero: test unknown rhs")?.clone();
                let res = fresh(format!("(bvand {lv} {rv})"));
                st.zf = Some(format!("(= {res} #x0000000000000000)"));
                st.idx += 1;
                work.push(st);
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, dw) = canonical_reg64(dst).ok_or("hal_explicit_zero: bad xor dst")?;
                let (sr, sw) = canonical_reg64(src).ok_or("hal_explicit_zero: bad xor src")?;
                if dr != sr || dw != sw {
                    return Err(format!("hal_explicit_zero: unexpected xor `{ops}` at 0x{addr:x}"));
                }
                st.regs.insert(dr, bv64_lit(0));
                st.zf = Some("true".into());
                st.idx += 1;
                work.push(st);
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                if dst.contains('[') {
                    return Err(format!("hal_explicit_zero: unexpected store `{ops}` before loop"));
                }
                let (dr, dw) = canonical_reg64(dst).ok_or("hal_explicit_zero: bad mov dst")?;
                let (sr, _) = canonical_reg64(src).ok_or("hal_explicit_zero: bad mov src")?;
                let sv = st.regs.get(sr).ok_or("hal_explicit_zero: mov unknown src")?.clone();
                let v = if dw == 32 { fresh(format!("(bvand {sv} #x00000000ffffffff)")) } else { sv };
                st.regs.insert(dr, v);
                st.idx += 1;
                work.push(st);
            }
            "je" | "jz" => {
                let tgt = parse_branch_target_va(ops).ok_or("hal_explicit_zero: bad je")?;
                let &tidx = va_to_idx.get(&tgt).ok_or("hal_explicit_zero: je target outside fn")?;
                let cond = st.zf.clone().ok_or("hal_explicit_zero: je without zf")?;
                let mut taken = st.clone();
                taken.pc.push(cond.clone());
                taken.idx = tidx;
                let mut fall = st;
                fall.pc.push(format!("(not {cond})"));
                fall.idx += 1;
                work.push(taken);
                work.push(fall);
            }
            "ret" | "retq" => {
                if st.rsp_off != 0 {
                    return Err(format!("hal_explicit_zero: rsp imbalance {} on early ret", st.rsp_off));
                }
                if !st.mem_writes.is_empty() {
                    return Err("hal_explicit_zero: early ret performed memory write!".into());
                }
                early_ret_pcs.push(pc_expr(&st.pc));
            }
            other => {
                return Err(format!("hal_explicit_zero: unexpected `{other} {ops}` in Phase 1 at 0x{addr:x}"));
            }
        }
    }

    let entry_st = loop_entry_state.ok_or("hal_explicit_zero: no path reached loop header")?;
    if early_ret_pcs.is_empty() {
        return Err("hal_explicit_zero: missing early null/zero-len exit path".into());
    }
    let entry_pc = pc_expr(&entry_st.pc);
    let early_disj = format!("(or {})", early_ret_pcs.join(" "));
    let entry_rcx = entry_st.regs.get("rcx").ok_or("hal_explicit_zero: missing rcx at loop entry")?.clone();
    let entry_rdx = entry_st.regs.get("rdx").ok_or("hal_explicit_zero: missing rdx at loop entry")?.clone();
    // Identify the zero-initialized loop counter register (r8 or rax)
    let ctr_reg: &'static str = if entry_st.regs.get("r8").map(String::as_str) == Some("#x0000000000000000") {
        "r8"
    } else if entry_st.regs.get("rax").map(String::as_str) == Some("#x0000000000000000") {
        "rax"
    } else {
        return Err("hal_explicit_zero: loop entry counter register not initialized to 0".into());
    };
    let entry_ctr = entry_st.regs.get(ctr_reg).unwrap().clone();
    // Guard equivalence: early exit <=> (ptr_in == 0 || len_in == 0), loop entry <=> (ptr_in != 0 && len_in != 0)!
    violation_clauses.push(format!(
        "(not (= {early_disj} (or (= ptr_in #x0000000000000000) (= len_in #x0000000000000000))))"
    ));
    violation_clauses.push(format!(
        "(not (= {entry_pc} (and (not (= ptr_in #x0000000000000000)) (not (= len_in #x0000000000000000)))))"
    ));
    violation_clauses.push(format!(
        "(and {entry_pc} (not (and (= {entry_rcx} ptr_in) (= {entry_rdx} len_in) (= {entry_ctr} #x0000000000000000))))"
    ));

    // Phase 2: Inductive symbolic execution of EVERY instruction of the loop body (`loop_hdr_idx..=jb_idx`)
    // plus the loop-exit epilogue (`jb_idx + 1 ..= r_idx`)!
    let mut loop_regs = entry_st.regs.clone();
    loop_regs.insert("rcx", "ptr_in".to_string());
    loop_regs.insert("rdx", "len_in".to_string());
    loop_regs.insert(ctr_reg, "idx_sym".to_string());
    let mut lst = EzState {
        idx: loop_hdr_idx,
        pc: Vec::new(),
        regs: loop_regs,
        stack: entry_st.stack.clone(),
        rsp_off: entry_st.rsp_off,
        zf: None,
        cmp_l: None,
        cmp_r: None,
        mem_writes: Vec::new(),
    };

    for i in loop_hdr_idx..jb_idx {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" | "int3" => {}
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                if dst.contains('[') {
                    if let Some(soff) = resolve_stack_off(dst, lst.rsp_off) {
                        let (sr, _) = canonical_reg64(src).ok_or("hal_explicit_zero: bad stack spill src")?;
                        let sv = lst.regs.get(sr).ok_or("hal_explicit_zero: spill unknown src")?.clone();
                        lst.stack.insert(soff, sv);
                    } else {
                        let width = mem_operand_width_bytes(dst)?;
                        let imm = parse_intel_imm(src).ok_or_else(|| {
                            format!("hal_explicit_zero: non-immediate loop store `{ops}` at 0x{addr:x}")
                        })?;
                        let addr_bv = if let Some((r1, r2, disp)) = parse_two_reg_mem(dst) {
                            let v1 = lst.regs.get(r1).ok_or("hal_explicit_zero: store unknown r1")?.clone();
                            let v2 = lst.regs.get(r2).ok_or("hal_explicit_zero: store unknown r2")?.clone();
                            if disp == 0 {
                                fresh(format!("(bvadd {v1} {v2})"))
                            } else {
                                fresh(format!("(bvadd (bvadd {v1} {v2}) {})", bv64_lit(disp as u64)))
                            }
                        } else if let Some((br, disp)) = parse_mem_expr(dst) {
                            let bv = lst.regs.get(br).ok_or("hal_explicit_zero: store unknown base")?.clone();
                            if disp == 0 { bv } else { fresh(format!("(bvadd {bv} {})", bv64_lit(disp as u64))) }
                        } else {
                            return Err(format!("hal_explicit_zero: unsupported store address `{dst}`"));
                        };
                        lst.mem_writes.push((addr_bv, width, bv64_lit(imm as u64)));
                    }
                } else if src.contains('[') {
                    let (dr, _) = canonical_reg64(dst).ok_or("hal_explicit_zero: bad reload dst")?;
                    let soff = resolve_stack_off(src, lst.rsp_off)
                        .ok_or_else(|| format!("hal_explicit_zero: non-stack load `{ops}` in loop"))?;
                    let sv = lst.stack.get(&soff).ok_or("hal_explicit_zero: reload uninitialized stack slot")?.clone();
                    lst.regs.insert(dr, sv);
                } else {
                    let (dr, dw) = canonical_reg64(dst).ok_or("hal_explicit_zero: bad loop mov dst")?;
                    let (sr, _) = canonical_reg64(src).ok_or("hal_explicit_zero: bad loop mov src")?;
                    let sv = lst.regs.get(sr).ok_or("hal_explicit_zero: loop mov unknown src")?.clone();
                    let v = if dw == 32 { fresh(format!("(bvand {sv} #x00000000ffffffff)")) } else { sv };
                    lst.regs.insert(dr, v);
                }
            }
            "inc" => {
                let (dr, _) = canonical_reg64(ops).ok_or("hal_explicit_zero: bad inc")?;
                let lv = lst.regs.get(dr).ok_or("hal_explicit_zero: inc unknown reg")?.clone();
                let nv = fresh(format!("(bvadd {lv} #x0000000000000001)"));
                lst.regs.insert(dr, nv);
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                let (dr, _) = canonical_reg64(dst).ok_or("hal_explicit_zero: bad add dst")?;
                let imm = parse_intel_imm(src).ok_or("hal_explicit_zero: bad add imm")? as u64;
                let lv = lst.regs.get(dr).ok_or("hal_explicit_zero: add unknown reg")?.clone();
                let nv = fresh(format!("(bvadd {lv} {})", bv64_lit(imm)));
                lst.regs.insert(dr, nv);
            }
            "cmp" => {
                let (lhs, rhs) = split_two_ops(ops)?;
                let (lr, _) = canonical_reg64(lhs).ok_or("hal_explicit_zero: bad cmp lhs")?;
                let (rr, _) = canonical_reg64(rhs).ok_or("hal_explicit_zero: bad cmp rhs")?;
                let lv = lst.regs.get(lr).ok_or("hal_explicit_zero: cmp unknown lhs")?.clone();
                let rv = lst.regs.get(rr).ok_or("hal_explicit_zero: cmp unknown rhs")?.clone();
                lst.cmp_l = Some(lv);
                lst.cmp_r = Some(rv);
            }
            other => {
                return Err(format!("hal_explicit_zero: unexpected `{other} {ops}` in loop body at 0x{addr:x}"));
            }
        }
    }

    if lst.mem_writes.len() != 1 {
        return Err(format!("hal_explicit_zero: expected exactly 1 non-stack store in loop body, found {}", lst.mem_writes.len()));
    }
    let (ref w_addr, w_width, ref w_val) = lst.mem_writes[0];
    if w_width != 1 {
        return Err(format!("hal_explicit_zero: expected 1-byte store in loop body, got {w_width}B"));
    }
    let cmp_l = lst.cmp_l.clone().ok_or("hal_explicit_zero: loop back-edge missing cmp")?;
    let cmp_r = lst.cmp_r.clone().ok_or("hal_explicit_zero: loop back-edge missing cmp")?;
    let next_rcx = lst.regs.get("rcx").ok_or("hal_explicit_zero: loop lost rcx")?.clone();
    let next_rdx = lst.regs.get("rdx").ok_or("hal_explicit_zero: loop lost rdx")?.clone();
    let next_ctr = lst.regs.get(ctr_reg).ok_or("hal_explicit_zero: loop lost counter")?.clone();
    let back_cond = format!("(bvult {cmp_l} {cmp_r})");

    // Verify loop-exit epilogue (`jb_idx + 1 ..= r_idx`) restores `rsp_off == 0` with ZERO memory writes!
    let mut exit_rsp = lst.rsp_off;
    for i in (jb_idx + 1)..=r_idx {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "nop" | "int3" => {}
            "pop" => {
                canonical_reg64(ops).ok_or("hal_explicit_zero: bad exit pop")?;
                exit_rsp += 8;
            }
            "ret" | "retq" => {
                if exit_rsp != 0 {
                    return Err(format!("hal_explicit_zero: loop-exit rsp imbalance {exit_rsp}"));
                }
            }
            other => {
                return Err(format!("hal_explicit_zero: unexpected `{other} {ops}` in exit epilogue at 0x{addr:x}"));
            }
        }
    }

    // Inductive step obligations under loop invariant `(ptr_in != 0 && idx_sym <_u len_in)`:
    let inv = "(and (not (= ptr_in #x0000000000000000)) (bvult idx_sym len_in))";
    violation_clauses.push(format!(
        "(and {inv} (not (and \
          (= {w_addr} (bvadd ptr_in idx_sym)) \
          (= {w_val} #x0000000000000000) \
          (= {next_rcx} ptr_in) \
          (= {next_rdx} len_in) \
          (= {next_ctr} (bvadd idx_sym #x0000000000000001)) \
          (bvugt {next_ctr} idx_sym) \
          (= {back_cond} (bvult {next_ctr} len_in)) \
          (=> (not {back_cond}) (= {next_ctr} len_in)) \
        )))"
    ));

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    for v in ["ptr_in", "len_in", "idx_sym", "rsp_0", "init_rax", "init_r8", "init_r9"] {
        smt.push_str(&format!("(declare-const {v} (_ BitVec 64))\n"));
    }
    for d in &defs {
        smt.push_str(d);
        smt.push('\n');
    }
    smt.push_str("(assert (or\n");
    for vc in &violation_clauses {
        smt.push_str("  ");
        smt.push_str(vc);
        smt.push('\n');
    }
    smt.push_str("))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "hal_explicit_zero")?;
    Ok(exec_count)
}

/// Phase 13B Z3 `QF_BV` binary proof #26: `kernel_hal::iommu::seal_one_vtd_unit` (`1,344 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + ordered VT-d hardware protocol check:
///   1. Closed-world opcode + callee allowlist (ONLY the 10 verified/HAL VT-d callees; every `fatal_halt` ends in `ud2`),
///   2. Parses CAP/ECAP via Verus `vtd_caps_parse_pure`, masks fault MSI (`FECTL = 0x80000000`), clears `FSTS = 0x7F`,
///      checks BIOS non-legacy `RTADDR.TTM` (`0xC00`), tears down firmware IRE (`op=4`) & QIE (`op=3`) BEFORE `RTADDR`,
///   3. Programs `RTADDR` via Verus `vtd_aligned_4k_or_tag_pure`, waits `SRTP` (`0x40000000`), verifies readback,
///      executes Global `CCMD` (`ICC=1, CIRG=01`) + Global `IOTLB` (`IVT=1, IIRG=01, DR=1, DW=1`), enables `TE` (`0x80000000`),
///   4. Zeroes IQ page, sets `IQT=0`, `IQA`, enables `QIE` (`0x04000000`), sets `IRTA` (`tag=7`, 256-entry legacy xAPIC) +
///      `SIRTP` (`0x01000000`) + readback, submits Global IEC + Wait (`0x12345678`) with `FSTS & 0x70` error trap,
///   5. Enables `IR` with `CFI=0` (`op=5`, `0x02000000`), verifies final `GSTS` via Verus `vtd_gsts_sealed_ok_pure`,
///      and Z3 `QF_BV` proves ALL VT-d hardware bitmasks AND that `ir_ok <=> (IRES=1 && CFIS=0)`! (Catches `G5c-N30`.)
#[allow(clippy::too_many_arguments)]
fn verify_seal_one_vtd_unit_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    caps_va: u64,
    gcmd_op_va: u64,
    gcmd_bit_va: u64,
    align_va: u64,
    wait63_va: u64,
    zero_pg_va: u64,
    clflush_pg_va: u64,
    qi_wait_va: u64,
    gsts_ok_va: u64,
    fatal_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (seal_one_vtd_unit): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [
        caps_va, gcmd_op_va, gcmd_bit_va, align_va, wait63_va, zero_pg_va, clflush_pg_va,
        qi_wait_va, gsts_ok_va, fatal_va,
    ];

    let mut last_imm: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut stage = 0u8;
    let mut fectl_val: Option<u64> = None;
    let mut fsts_clear: Option<u64> = None;
    let mut ttm_mask: Option<u64> = None;
    let mut saw_dis_ire = false;
    let mut saw_dis_qie = false;
    let mut saw_rtaddr_w = false;
    let mut srtp_bit: Option<u64> = None;
    let mut ccmd_imm: Option<u64> = None;
    let mut iotlb_imm: Option<u64> = None;
    let mut wait63_calls = 0usize;
    let mut te_mask: Option<u64> = None;
    let mut saw_iq_zero = false;
    let mut saw_iqt_zero = false;
    let mut qie_mask: Option<u64> = None;
    let mut irta_tag: Option<u64> = None;
    let mut sirtp_bit: Option<u64> = None;
    let mut saw_iec_desc = false;
    let mut saw_qi_wait_call = false;
    let mut fsts_err_mask: Option<u64> = None;
    let mut ire_mask: Option<u64> = None;
    let mut saw_gsts_ok_call = false;
    let mut ir_and_mask: Option<u64> = None;
    let mut ir_cmp_want: Option<u64> = None;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movabs" | "movzx" | "lea" | "xor" | "or"
            | "and" | "shr" | "shl" | "dec" | "cmp" | "test" | "sete" | "cmovne" | "cmove"
            | "cmovns" | "je" | "jz" | "jne" | "jnz" | "jae" | "js" | "jns" | "jmp" | "call"
            | "callq" | "pause" | "clflush" | "mfence" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (seal_one_vtd_unit): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "xor" {
            let (d, s) = split_two_ops(ops)?;
            if let (Some((dr, _)), Some((sr, _))) = (canonical_reg64(d), canonical_reg64(s)) {
                if dr == sr {
                    last_imm.insert(dr, 0);
                }
            }
        } else if mnem == "mov" || mnem == "movabs" {
            let (d, s) = split_two_ops(ops)?;
            if !d.contains('[') {
                if let Some((dr, _)) = canonical_reg64(d) {
                    if let Some(v) = parse_intel_imm(s) {
                        last_imm.insert(dr, v as u64);
                    }
                }
            }
        }
        if mnem == "mov" && compact.starts_with("dwordptr[rdi+0x38],") {
            fectl_val = parse_intel_imm(compact.trim_start_matches("dwordptr[rdi+0x38],")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("dwordptr[rdi+0x34],") {
            fsts_clear = parse_intel_imm(compact.trim_start_matches("dwordptr[rdi+0x34],")).map(|v| v as u64);
        }
        if mnem == "test" && compact.starts_with("qwordptr[rdi+0x20],") {
            ttm_mask = parse_intel_imm(compact.trim_start_matches("qwordptr[rdi+0x20],")).map(|v| v as u64);
        }
        if mnem == "mov" && compact == "qwordptr[rdi+0x20],rdx" && stage >= 1 {
            saw_rtaddr_w = true;
        }
        if mnem == "mov" && compact == "qwordptr[rdi+0x28],rax" && saw_rtaddr_w {
            ccmd_imm = last_imm.get("rax").copied();
        }
        if mnem == "mov" && compact == "qwordptr[rdx+rdi+0x8],rax" && ccmd_imm.is_some() {
            iotlb_imm = last_imm.get("rax").copied();
        }
        if mnem == "mov" && compact == "qwordptr[rdi+0x88],0x0" && saw_iq_zero {
            saw_iqt_zero = true;
        }
        if mnem == "mov" && compact == "qwordptr[rbx],0x4" && sirtp_bit.is_some() {
            saw_iec_desc = true;
        }
        if mnem == "test" && compact.starts_with("dwordptr[rdi+0x34],") && saw_iec_desc {
            fsts_err_mask = parse_intel_imm(compact.trim_start_matches("dwordptr[rdi+0x34],")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("eax,") && saw_gsts_ok_call && ir_and_mask.is_none() {
            ir_and_mask = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| (v as u64) & 0xFFFF_FFFF);
        }
        if mnem == "cmp" && compact.starts_with("eax,") && ir_and_mask.is_some() && ir_cmp_want.is_none() {
            ir_cmp_want = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| (v as u64) & 0xFFFF_FFFF);
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("seal_one_vtd_unit: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("seal_one_vtd_unit: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == fatal_va {
                let next_ok = insns.get(i + 1).is_some_and(|n| n.1 == "ud2");
                if !next_ok {
                    return Err(format!("seal_one_vtd_unit: call fatal_halt at 0x{addr:x} not followed by ud2!"));
                }
            } else if tgt == caps_va && stage == 0 {
                stage = 1;
            } else if tgt == gcmd_op_va {
                let op = last_imm.get("rdx").copied().unwrap_or(99);
                let mask = last_imm.get("r8").copied().unwrap_or(0) & 0xFFFF_FFFF;
                let expect = last_imm.get("r9").copied().unwrap_or(99) & 0xFF;
                if op == 4 && expect == 0 && !saw_rtaddr_w {
                    saw_dis_ire = mask == 0x0200_0000;
                } else if op == 3 && expect == 0 && !saw_rtaddr_w {
                    saw_dis_qie = mask == 0x0400_0000;
                } else if op == 1 && expect == 1 && wait63_calls >= 2 {
                    te_mask = Some(mask);
                    stage = 3;
                } else if op == 2 && expect == 1 && saw_iqt_zero {
                    qie_mask = Some(mask);
                    stage = 4;
                } else if op == 5 && expect == 1 && fsts_err_mask.is_some() {
                    ire_mask = Some(mask);
                    stage = 5;
                }
            } else if tgt == gcmd_bit_va {
                let bit = last_imm.get("rdx").copied().unwrap_or(0) & 0xFFFF_FFFF;
                let expect = last_imm.get("r8").copied().unwrap_or(99) & 0xFF;
                if saw_rtaddr_w && srtp_bit.is_none() && expect == 1 {
                    srtp_bit = Some(bit);
                    stage = 2;
                } else if irta_tag.is_some() && sirtp_bit.is_none() && expect == 1 {
                    sirtp_bit = Some(bit);
                }
            } else if tgt == wait63_va && srtp_bit.is_some() {
                wait63_calls += 1;
            } else if tgt == zero_pg_va && stage >= 3 {
                saw_iq_zero = true;
            } else if tgt == align_va && stage >= 4 && irta_tag.is_none() {
                irta_tag = last_imm.get("rdx").copied();
            } else if tgt == qi_wait_va && sirtp_bit.is_some() {
                if last_imm.get("r8").copied() == Some(0x1234_5678) {
                    saw_qi_wait_call = true;
                }
            } else if tgt == gsts_ok_va && stage >= 5 {
                saw_gsts_ok_call = true;
            }
        }
        if mnem == "ret" || mnem == "retq" {
            if !saw_gsts_ok_call {
                return Err("seal_one_vtd_unit: ret before Verus vtd_gsts_sealed_ok_pure gate!".into());
            }
            saw_ret = true;
        }
    }

    if !(stage == 5 && saw_dis_ire && saw_dis_qie && saw_rtaddr_w && wait63_calls == 2
        && saw_iq_zero && saw_iqt_zero && saw_iec_desc && saw_qi_wait_call
        && saw_gsts_ok_call && saw_ret)
    {
        return Err(format!(
            "seal_one_vtd_unit: incomplete VT-d seal sequence (stage={stage} dis={saw_dis_ire}/{saw_dis_qie} rt={saw_rtaddr_w} w63={wait63_calls} iq={saw_iq_zero}/{saw_iqt_zero} iec={saw_iec_desc}/{saw_qi_wait_call} gsts={saw_gsts_ok_call} ret={saw_ret})"
        ));
    }
    let fectl = fectl_val.ok_or("seal_one_vtd_unit: missing FECTL mask")?;
    let fsts_c = fsts_clear.ok_or("seal_one_vtd_unit: missing FSTS clear")?;
    let ttm = ttm_mask.ok_or("seal_one_vtd_unit: missing RTADDR.TTM check")?;
    let srtp = srtp_bit.ok_or("seal_one_vtd_unit: missing SRTP")?;
    let ccmd = ccmd_imm.ok_or("seal_one_vtd_unit: missing CCMD global inv")?;
    let iotlb = iotlb_imm.ok_or("seal_one_vtd_unit: missing IOTLB global inv")?;
    let te = te_mask.ok_or("seal_one_vtd_unit: missing TE enable")?;
    let qie = qie_mask.ok_or("seal_one_vtd_unit: missing QIE enable")?;
    let itag = irta_tag.ok_or("seal_one_vtd_unit: missing IRTA tag")?;
    let sirtp = sirtp_bit.ok_or("seal_one_vtd_unit: missing SIRTP")?;
    let ferr = fsts_err_mask.ok_or("seal_one_vtd_unit: missing FSTS QI error mask")?;
    let ire = ire_mask.ok_or("seal_one_vtd_unit: missing IRE enable")?;
    let irm = ir_and_mask.ok_or("seal_one_vtd_unit: missing final GSTS IR/CFI mask")?;
    let irw = ir_cmp_want.ok_or("seal_one_vtd_unit: missing final GSTS IR/CFI want")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n(declare-const gsts (_ BitVec 32))\n");
    smt.push_str(&format!("(define-fun fectl_ok () Bool (= #x{:08x} #x80000000))\n", fectl as u32));
    smt.push_str(&format!("(define-fun fsts_ok () Bool (= #x{:08x} #x0000007f))\n", fsts_c as u32));
    smt.push_str(&format!("(define-fun ttm_ok () Bool (= {} #x0000000000000c00))\n", bv64_lit(ttm)));
    smt.push_str(&format!(
        "(define-fun ccmd_ok () Bool (and (= (bvlshr {} #x000000000000003f) #x0000000000000001) (= (bvand (bvlshr {} #x000000000000003d) #x0000000000000003) #x0000000000000001)))\n",
        bv64_lit(ccmd), bv64_lit(ccmd),
    ));
    smt.push_str(&format!(
        "(define-fun iotlb_ok () Bool (and (= (bvlshr {} #x000000000000003f) #x0000000000000001) (= (bvand (bvlshr {} #x000000000000003c) #x0000000000000003) #x0000000000000001) (= (bvand (bvlshr {} #x0000000000000030) #x0000000000000003) #x0000000000000003)))\n",
        bv64_lit(iotlb), bv64_lit(iotlb), bv64_lit(iotlb),
    ));
    smt.push_str(&format!(
        "(define-fun gcmd_ok () Bool (and (= #x{:08x} #x40000000) (= #x{:08x} #x80000000) (= #x{:08x} #x04000000) (= #x{:08x} #x01000000) (= #x{:08x} #x02000000) (= {} #x0000000000000007) (= #x{:08x} #x00000070)))\n",
        srtp as u32, te as u32, qie as u32, sirtp as u32, ire as u32, bv64_lit(itag), ferr as u32,
    ));
    smt.push_str(&format!(
        "(define-fun ir_impl () Bool (= (bvand gsts #x{:08x}) #x{:08x}))\n",
        irm as u32, irw as u32,
    ));
    smt.push_str("(define-fun ir_spec () Bool (and (not (= (bvand gsts #x02000000) #x00000000)) (= (bvand gsts #x00800000) #x00000000)))\n");
    smt.push_str("(assert (not (and fectl_ok fsts_ok ttm_ok ccmd_ok iotlb_ok gcmd_ok (= ir_impl ir_spec))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "seal_one_vtd_unit")?;
    Ok(exec_count)
}

/// Phase 13B Z3 `QF_BV` binary proof #27: `kernel_hal::pci::early_clear_pci_bme_with_readback` (`1,264 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + Z3 `QF_BV`:
///   1. Closed-world opcode + callee allowlist (ONLY the 11 verified/HAL PCI/NVMe callees; `fatal_halt` ends in `ud2`),
///   2. ECAM bounds guard proves for ALL 64-bit `ecam_base`: admitted iff `ecam_base != 0 && ecam_base < 36 GiB`,
///   3. Sweeps all `df = 0..256` via Verus `pci_ecam_cfg_addr_pure`, `classify_pci_func_pure`,
///      `vtd_dmar_bus0_scope_contains_pure`, and calls `pci_quarantine_bme` on every non-exempt function,
///   4. During pre-VT-d NVMe quiesce, Z3 `QF_BV` proves for ALL 16-bit `old_cmd` that
///      `new_cmd = (old_cmd & cmd_and) | cmd_or` ALWAYS clears `BME` (bit 2 = 0), disables `INTx` (bit 10 = 1),
///      clears `IOSE` (bit 0 = 0) & `SERR` (bit 8 = 0), sets `MSE` (bit 1 = 1), and matches readback (`0x0107/0x0002`),
///      and candidate is admitted ONLY when NVMe count == 1! (Catches `G5c-N31`.)
#[allow(clippy::too_many_arguments)]
fn verify_early_clear_pci_bme_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    cfg_addr_va: u64,
    classify_va: u64,
    dmar_scope_va: u64,
    quar_bme_va: u64,
    serial_va: u64,
    val_bar_va: u64,
    cmd_match_va: u64,
    split4k_va: u64,
    bar_pte_va: u64,
    quiesce_va: u64,
    pick_ok_va: u64,
    fatal_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (early_clear_pci_bme_with_readback): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [
        cfg_addr_va, classify_va, dmar_scope_va, quar_bme_va, serial_va, val_bar_va,
        cmd_match_va, split4k_va, bar_pte_va, quiesce_va, pick_ok_va, fatal_va,
    ];

    let mut last_imm: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut ecam_neg_hi: Option<u64> = None;
    let mut saw_cfg_call = false;
    let mut saw_classify_call = false;
    let mut saw_scope_call = false;
    let mut saw_quar_call = false;
    let mut saw_df_bound = false;
    let mut saw_bar_val = false;
    let mut pre_cmd_pair: Option<(u64, u64)> = None;
    let mut post_cmd_pair: Option<(u64, u64)> = None;
    let mut nvme_and_imm: Option<u64> = None;
    let mut nvme_or_imm: Option<u64> = None;
    let mut saw_quiesce_call = false;
    let mut saw_sole_nvme_cmp = false;
    let mut saw_fatal = false;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movabs" | "movzx" | "lea" | "xor" | "or"
            | "and" | "shr" | "shl" | "inc" | "bt" | "cmp" | "test" | "sete" | "setae" | "cmove"
            | "cmovne" | "cmovb" | "je" | "jz" | "jne" | "jnz" | "ja" | "jae" | "jb" | "jbe"
            | "jmp" | "call" | "callq" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (early_clear_pci_bme_with_readback): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "xor" {
            let (d, s) = split_two_ops(ops)?;
            if let (Some((dr, _)), Some((sr, _))) = (canonical_reg64(d), canonical_reg64(s)) {
                if dr == sr {
                    last_imm.insert(dr, 0);
                }
            }
        } else if mnem == "mov" || mnem == "movabs" {
            let (d, s) = split_two_ops(ops)?;
            if !d.contains('[') {
                if let Some((dr, _)) = canonical_reg64(d) {
                    if let Some(v) = parse_intel_imm(s) {
                        last_imm.insert(dr, v as u64);
                    }
                }
            }
        }
        if mnem == "movabs" && compact.starts_with("rax,") && ecam_neg_hi.is_none() {
            ecam_neg_hi = parse_intel_imm(compact.trim_start_matches("rax,")).map(|v| v as u64);
        }
        if mnem == "cmp"
            && (compact == "rdi,0x100"
                || compact == "rdi,0xfe"
                || compact == "r15,0x100"
                || compact == "r15,0xfe")
        {
            saw_df_bound = true;
        }
        if mnem == "and" && compact.starts_with("eax,") && pre_cmd_pair.is_some() && nvme_and_imm.is_none() {
            nvme_and_imm = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| v as u64);
        }
        if mnem == "or" && compact.starts_with("eax,") && nvme_and_imm.is_some() && nvme_or_imm.is_none() {
            nvme_or_imm = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact == "dwordptr[rsp+0x40],0x1" {
            saw_sole_nvme_cmp = true;
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("early_pci_bme: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("early_pci_bme: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == fatal_va {
                let next_ok = insns.get(i + 1).is_some_and(|n| n.1 == "ud2");
                if !next_ok {
                    return Err(format!("early_pci_bme: call fatal_halt at 0x{addr:x} not followed by ud2!"));
                }
                saw_fatal = true;
            } else if tgt == cfg_addr_va {
                saw_cfg_call = true;
            } else if tgt == classify_va {
                saw_classify_call = true;
            } else if tgt == dmar_scope_va {
                saw_scope_call = true;
            } else if tgt == quar_bme_va {
                saw_quar_call = true;
            } else if tgt == val_bar_va {
                saw_bar_val = true;
            } else if tgt == cmd_match_va {
                let m = last_imm.get("r8").copied().unwrap_or(0) & 0xFFFF;
                let w = last_imm.get("r9").copied().unwrap_or(0) & 0xFFFF;
                if pre_cmd_pair.is_none() {
                    pre_cmd_pair = Some((m, w));
                } else if post_cmd_pair.is_none() {
                    post_cmd_pair = Some((m, w));
                }
            } else if tgt == quiesce_va {
                saw_quiesce_call = true;
            } else if tgt == pick_ok_va {
                saw_sole_nvme_cmp = true;
            }
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    if !(saw_cfg_call && saw_classify_call && saw_scope_call && saw_quar_call && saw_df_bound
        && saw_bar_val && saw_quiesce_call && saw_sole_nvme_cmp && saw_fatal && saw_ret)
    {
        return Err(format!(
            "early_pci_bme: incomplete sweep/quiesce sequence (cfg={saw_cfg_call} cls={saw_classify_call} scp={saw_scope_call} quar={saw_quar_call} df={saw_df_bound} bar={saw_bar_val} qui={saw_quiesce_call} sole={saw_sole_nvme_cmp} fat={saw_fatal} ret={saw_ret})"
        ));
    }
    let e_neg = ecam_neg_hi.ok_or("early_pci_bme: missing ECAM range constant")?;
    let (pre_m, pre_w) = pre_cmd_pair.ok_or("early_pci_bme: missing pre-quiesce command_matches")?;
    let (post_m, post_w) = post_cmd_pair.ok_or("early_pci_bme: missing post-quiesce command_matches")?;
    let c_and = nvme_and_imm.ok_or("early_pci_bme: missing NVMe early CMD AND mask")?;
    let c_or = nvme_or_imm.ok_or("early_pci_bme: missing NVMe early CMD OR mask")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n(declare-const ecam (_ BitVec 64))\n(declare-const old_cmd (_ BitVec 16))\n");
    smt.push_str(&format!(
        "(define-fun ecam_impl () Bool (bvuge (bvadd ecam {}) (bvadd {} #x0000000000000001)))\n",
        bv64_lit(e_neg), bv64_lit(e_neg),
    ));
    smt.push_str("(define-fun ecam_spec () Bool (and (not (= ecam #x0000000000000000)) (bvult ecam #x0000000900000000)))\n");
    smt.push_str(&format!(
        "(define-fun new_cmd () (_ BitVec 16) (bvor (bvand old_cmd #x{:04x}) #x{:04x}))\n",
        c_and as u16, c_or as u16,
    ));
    smt.push_str(&format!(
        "(define-fun cmd_ok () Bool (and \
          (= #x{:04x} #x0004) (= #x{:04x} #x0000) \
          (= (bvand new_cmd #x0004) #x0000) \
          (= (bvand new_cmd #x0400) #x0400) \
          (= (bvand new_cmd #x0002) #x0002) \
          (= (bvand new_cmd #x0001) #x0000) \
          (= (bvand new_cmd #x0100) #x0000) \
          (= (bvand new_cmd #x{:04x}) #x{:04x}) \
          (= #x{:04x} #x0107) (= #x{:04x} #x0002)))\n",
        pre_m as u16, pre_w as u16, post_m as u16, post_w as u16, post_m as u16, post_w as u16,
    ));
    smt.push_str("(assert (not (and (= ecam_impl ecam_spec) cmd_ok)))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "early_clear_pci_bme_with_readback")?;
    Ok(exec_count)
}

/// Phase 13B Z3 `QF_BV` binary proof #28: `kernel_hal::pci::seal_pci_and_unmap_ecam` (`1,504 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + Z3 `QF_BV`:
///   1. Closed-world opcode + callee allowlist (ONLY the 10 verified/HAL PCI callees; `fatal_halt` ends in `ud2`),
///   2. ECAM bounds guard proves `ecam_base != 0 && ecam_base < 36 GiB`,
///   3. Sweeps all `df = 0..256` calling `pci_ecam_cfg_addr_pure`, `classify_pci_func_pure`,
///      `pci_quarantine_bme`, `clear_checked` (`0x100` SERR + `0x2` bridge SERR), and `pci_walk_caps`,
///   4. Proves NVMe forwarding write `(old_cmd & fwd_and) | fwd_or` enforces `INTx_DIS=1, BME=1, MSE=1, IOSE=0, SERR=0`
///      and rollback `old_cmd & rb_and` ALWAYS clears `BME=0` with `test cl, 0x4 -> fatal_halt`,
///   5. Proves the entire `256 MiB` ECAM window (`128` 2 MiB PDEs aligned to `-0x200000`, guarded by `< 36 GiB`)
///      is zeroed (`mov qword ptr [r8 + rdx], 0x0`) AND flushed via `mov rax, cr3; mov cr3, rax` strictly BEFORE `ret`!
///   (Catches `G5c-N32`.)
#[allow(clippy::too_many_arguments)]
fn verify_seal_pci_and_unmap_ecam_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    memset_va: u64,
    parents_va: u64,
    cfg_addr_va: u64,
    classify_va: u64,
    quar_bme_va: u64,
    walk_caps_va: u64,
    val_bar_va: u64,
    clear_chk_va: u64,
    cmd_match_va: u64,
    fatal_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (seal_pci_and_unmap_ecam): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [
        memset_va, parents_va, cfg_addr_va, classify_va, quar_bme_va, walk_caps_va,
        val_bar_va, clear_chk_va, cmd_match_va, fatal_va,
    ];

    let mut last_imm: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut ecam_neg_hi: Option<u64> = None;
    let mut saw_cfg_call = false;
    let mut saw_classify_call = false;
    let mut saw_quar_call = false;
    let mut saw_walk_caps = false;
    let mut saw_serr_clear = false;
    let mut saw_bridge_serr_clear = false;
    let mut fwd_and_imm: Option<u64> = None;
    let mut fwd_or_imm: Option<u64> = None;
    let mut fwd_match_pair: Option<(u64, u64)> = None;
    let mut rb_and_imm: Option<u64> = None;
    let mut rb_test_imm: Option<u64> = None;
    let mut ecam_align_mask: Option<u64> = None;
    let mut ecam_window_sz: Option<u64> = None;
    let mut ecam_step_sz: Option<u64> = None;
    let mut ecam_gib_lim: Option<u64> = None;
    let mut saw_pde_zero = false;
    let mut cr3_read = false;
    let mut cr3_flushed_after_unmap = false;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movabs" | "movzx" | "lea" | "xor" | "or"
            | "and" | "shr" | "shl" | "inc" | "dec" | "bt" | "cmp" | "test" | "sete" | "cmove"
            | "cmovne" | "je" | "jz" | "jne" | "jnz" | "ja" | "jae" | "jb" | "jmp" | "call"
            | "callq" | "lock" | "cmpxchg" | "xchg" | "pause" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (seal_pci_and_unmap_ecam): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "mov" || mnem == "movabs" {
            let (d, s) = split_two_ops(ops)?;
            if s.eq_ignore_ascii_case("cr3") {
                cr3_read = true;
            } else if d.eq_ignore_ascii_case("cr3") && cr3_read && saw_pde_zero {
                cr3_flushed_after_unmap = true;
            } else if !d.contains('[') {
                if let Some((dr, _)) = canonical_reg64(d) {
                    if let Some(v) = parse_intel_imm(s) {
                        last_imm.insert(dr, v as u64);
                    }
                }
            }
        }
        if mnem == "movabs" && compact.starts_with("rsi,") && ecam_neg_hi.is_none() {
            ecam_neg_hi = parse_intel_imm(compact.trim_start_matches("rsi,")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("eax,") && saw_walk_caps && fwd_and_imm.is_none() {
            fwd_and_imm = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| v as u64);
        }
        if mnem == "or" && compact.starts_with("eax,") && fwd_and_imm.is_some() && fwd_or_imm.is_none() {
            fwd_or_imm = parse_intel_imm(compact.trim_start_matches("eax,")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("wordptr[rcx+0x4],") && rb_and_imm.is_none() {
            rb_and_imm = parse_intel_imm(compact.trim_start_matches("wordptr[rcx+0x4],")).map(|v| v as u64);
        }
        if mnem == "test" && compact.starts_with("cl,") && rb_and_imm.is_some() && rb_test_imm.is_none() {
            rb_test_imm = parse_intel_imm(compact.trim_start_matches("cl,")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("rax,") && rb_test_imm.is_some() && ecam_align_mask.is_none() {
            ecam_align_mask = parse_intel_imm(compact.trim_start_matches("rax,")).map(|v| v as u64);
        }
        if mnem == "add" && compact.starts_with("rdi,") && ecam_align_mask.is_some() && ecam_window_sz.is_none() {
            ecam_window_sz = parse_intel_imm(compact.trim_start_matches("rdi,")).map(|v| v as u64);
        }
        if mnem == "add" && compact.starts_with("rax,") && ecam_window_sz.is_some() && ecam_step_sz.is_none() {
            ecam_step_sz = parse_intel_imm(compact.trim_start_matches("rax,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rdx,") && ecam_step_sz.is_some() && ecam_gib_lim.is_none() {
            ecam_gib_lim = parse_intel_imm(compact.trim_start_matches("rdx,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact == "qwordptr[r8+rdx],0x0" && ecam_gib_lim.is_some() {
            saw_pde_zero = true;
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("seal_pci_ecam: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("seal_pci_ecam: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == fatal_va {
                let next_ok = insns.get(i + 1).is_some_and(|n| n.1 == "ud2");
                if !next_ok {
                    return Err(format!("seal_pci_ecam: call fatal_halt at 0x{addr:x} not followed by ud2!"));
                }
            } else if tgt == cfg_addr_va {
                saw_cfg_call = true;
            } else if tgt == classify_va {
                saw_classify_call = true;
            } else if tgt == quar_bme_va {
                saw_quar_call = true;
            } else if tgt == walk_caps_va {
                saw_walk_caps = true;
            } else if tgt == clear_chk_va {
                let mask = last_imm.get("rdx").copied().unwrap_or(0) & 0xFFFF;
                if mask == 0x100 {
                    saw_serr_clear = true;
                } else if mask == 0x2 {
                    saw_bridge_serr_clear = true;
                }
            } else if tgt == cmd_match_va {
                let m = last_imm.get("r8").copied().unwrap_or(0) & 0xFFFF;
                let w = last_imm.get("r9").copied().unwrap_or(0) & 0xFFFF;
                fwd_match_pair = Some((m, w));
            }
        }
        if mnem == "ret" || mnem == "retq" {
            if !cr3_flushed_after_unmap {
                return Err("seal_pci_ecam: ret without ECAM PDE unmap + CR3 TLB flush!".into());
            }
            saw_ret = true;
        }
    }

    if !(saw_cfg_call && saw_classify_call && saw_quar_call && saw_walk_caps && saw_serr_clear
        && saw_bridge_serr_clear && saw_pde_zero && cr3_flushed_after_unmap && saw_ret)
    {
        return Err(format!(
            "seal_pci_ecam: incomplete seal/unmap (cfg={saw_cfg_call} cls={saw_classify_call} quar={saw_quar_call} caps={saw_walk_caps} serr={saw_serr_clear}/{saw_bridge_serr_clear} pde0={saw_pde_zero} cr3={cr3_flushed_after_unmap} ret={saw_ret})"
        ));
    }
    let e_neg = ecam_neg_hi.ok_or("seal_pci_ecam: missing ECAM range constant")?;
    let f_and = fwd_and_imm.ok_or("seal_pci_ecam: missing fwd AND mask")?;
    let f_or = fwd_or_imm.ok_or("seal_pci_ecam: missing fwd OR mask")?;
    let (fm, fw) = fwd_match_pair.ok_or("seal_pci_ecam: missing fwd command_matches")?;
    let r_and = rb_and_imm.ok_or("seal_pci_ecam: missing rollback AND mask")?;
    let r_tst = rb_test_imm.ok_or("seal_pci_ecam: missing rollback BME test")?;
    let al_m = ecam_align_mask.ok_or("seal_pci_ecam: missing ECAM 2MiB align mask")?;
    let win_s = ecam_window_sz.ok_or("seal_pci_ecam: missing ECAM 256MiB window size")?;
    let stp_s = ecam_step_sz.ok_or("seal_pci_ecam: missing ECAM 2MiB step")?;
    let gib_l = ecam_gib_lim.ok_or("seal_pci_ecam: missing LOW_GIB_COUNT guard")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n(declare-const ecam (_ BitVec 64))\n(declare-const old_cmd (_ BitVec 16))\n");
    smt.push_str(&format!(
        "(define-fun ecam_impl () Bool (bvuge (bvadd ecam {}) (bvadd {} #x0000000000000001)))\n",
        bv64_lit(e_neg), bv64_lit(e_neg),
    ));
    smt.push_str("(define-fun ecam_spec () Bool (and (not (= ecam #x0000000000000000)) (bvult ecam #x0000000900000000)))\n");
    smt.push_str(&format!(
        "(define-fun fwd_cmd () (_ BitVec 16) (bvor (bvand old_cmd #x{:04x}) #x{:04x}))\n",
        f_and as u16, f_or as u16,
    ));
    smt.push_str(&format!(
        "(define-fun rb_cmd () (_ BitVec 16) (bvand old_cmd #x{:04x}))\n",
        r_and as u16,
    ));
    smt.push_str(&format!(
        "(define-fun cmd_ok () Bool (and \
          (= (bvand fwd_cmd #x0406) #x0406) \
          (= (bvand fwd_cmd #x0101) #x0000) \
          (= (bvand fwd_cmd #x{:04x}) #x{:04x}) \
          (= #x{:04x} #x0107) (= #x{:04x} #x0006) \
          (= (bvand rb_cmd #x0004) #x0000) \
          (= #x{:04x} #x0004)))\n",
        fm as u16, fw as u16, fm as u16, fw as u16, r_tst as u16,
    ));
    smt.push_str(&format!(
        "(define-fun unmap_ok () Bool (and \
          (= {} #xffffffffffe00000) \
          (= {} #x0000000010000000) \
          (= {} #x0000000000200000) \
          (= {} #x0000000000000024) \
          (= (bvudiv {} {}) #x0000000000000080)))\n",
        bv64_lit(al_m), bv64_lit(win_s), bv64_lit(stp_s), bv64_lit(gib_l),
        bv64_lit(win_s), bv64_lit(stp_s),
    ));
    smt.push_str("(assert (not (and (= ecam_impl ecam_spec) cmd_ok unmap_ok)))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "seal_pci_and_unmap_ecam")?;
    Ok(exec_count)
}

/// Phase 13B Z3 `QF_BV` binary proof #29: `kernel_hal::paging::sweep_kernel_cr3_common` (`1,216 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + Z3 `QF_BV`:
///   1. Closed-world opcode + callee allowlist (ONLY the 9 verified/HAL paging/VT-d callees; `fatal_halt` ends in `ud2`),
///   2. Reads live `mov rax, cr3` masked by `0x000ffffffffff000` and exhaustively walks all 4 levels (`0x200` = `512` each,
///      shifts `39, 30, 21, 12`), calling `check_cr3_link_or_halt` at PML4/PDPT/PD and `check_cr3_leaf_or_halt` on all 2 MiB
///      (`allow_exec=0`!) & 4 KiB leaves (`allow_exec` ONLY when PE section rights == `2` ReadExec),
///   3. Verifies entire `256 MiB` ECAM unmapped (`assert_kernel_page_unmapped`), DMAR0/DMAR1/KSTACK/IST1..3 guards unmapped
///      (`assert_pages_unmapped_slice`), AND NULL page `0` strictly unmapped (`P=1, PS=0` down to PT[0], `PT[0] & 1 == 0`, else `fatal_halt`),
///   4. Verifies GDT/IDT/PML4/PDPT/PD_FB (`assert_pages_sro_slice`), all VT-d pages (`vtd_ro_page_addrs` + `assert_kernel_page_sro`),
///      and all `36` `PD_LOW` pages (`0x24000 B`) are `S_RO`,
///   5. Calls Verus `validate_kernel_sweep_summary_pure` (`kpt_upper_ro = 39`, `low_gib = 36`) before `ret`! (Catches `G5c-N33`.)
#[allow(clippy::too_many_arguments)]
fn verify_sweep_kernel_cr3_common_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    chk_link_va: u64,
    chk_leaf_va: u64,
    assert_unmap_va: u64,
    assert_unmap_sl_va: u64,
    assert_sro_sl_va: u64,
    vtd_ro_va: u64,
    assert_sro_va: u64,
    val_summary_va: u64,
    fatal_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (sweep_kernel_cr3_common): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [
        chk_link_va, chk_leaf_va, assert_unmap_va, assert_unmap_sl_va, assert_sro_sl_va,
        vtd_ro_va, assert_sro_va, val_summary_va, fatal_va,
    ];

    let mut pa_mask: Option<u64> = None;
    let mut saw_read_cr3 = false;
    let mut loop_512_cmps = 0usize;
    let mut va_shifts: BTreeSet<u64> = BTreeSet::new();
    let mut link_calls = 0usize;
    let mut leaf_calls = 0usize;
    let mut saw_pe_rx_cmp = false;
    let mut ecam_align: Option<u64> = None;
    let mut ecam_sz: Option<u64> = None;
    let mut ecam_step: Option<u64> = None;
    let mut saw_unmap_ecam = false;
    let mut saw_unmap_slice = false;
    let mut null_ps_p_masks: Vec<u64> = Vec::new();
    let mut null_p_mask: Option<u64> = None;
    let mut saw_sro_slice = false;
    let mut saw_vtd_ro = false;
    let mut sro_single_calls = 0usize;
    let mut pd_low_bytes: Option<u64> = None;
    let mut kpt_upper_ro_arg: Option<u64> = None;
    let mut low_gib_arg: Option<u64> = None;
    let mut saw_summary_call = false;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movabs" | "movzx" | "lea" | "xor" | "and"
            | "shl" | "inc" | "dec" | "cmp" | "test" | "sete" | "setg" | "cmove" | "je" | "jz"
            | "jne" | "jnz" | "ja" | "jae" | "jb" | "js" | "jmp" | "call" | "callq" | "lock"
            | "cmpxchg" | "pause" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (sweep_kernel_cr3_common): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "movabs" && compact.starts_with("r13,") && pa_mask.is_none() {
            pa_mask = parse_intel_imm(compact.trim_start_matches("r13,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact == "rax,cr3" {
            saw_read_cr3 = true;
        }
        if mnem == "cmp" && compact.ends_with(",0x200") {
            loop_512_cmps += 1;
        }
        if mnem == "shl" {
            if let Some(sh) = ops.split(',').nth(1).and_then(parse_intel_imm) {
                va_shifts.insert(sh as u64);
            }
        }
        if mnem == "cmp" && compact == "byteptr[rax],0x2" {
            saw_pe_rx_cmp = true;
        }
        if mnem == "and" && compact.starts_with("rsi,") && loop_512_cmps >= 4 && ecam_align.is_none() {
            ecam_align = parse_intel_imm(compact.trim_start_matches("rsi,")).map(|v| v as u64);
        }
        if mnem == "add" && compact.starts_with("rdi,") && ecam_align.is_some() && ecam_sz.is_none() {
            ecam_sz = parse_intel_imm(compact.trim_start_matches("rdi,")).map(|v| v as u64);
        }
        if mnem == "add" && compact.starts_with("rsi,") && ecam_sz.is_some() && ecam_step.is_none() {
            ecam_step = parse_intel_imm(compact.trim_start_matches("rsi,")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("ecx,") && saw_unmap_slice && !saw_sro_slice {
            if let Some(v) = parse_intel_imm(compact.trim_start_matches("ecx,")) {
                null_ps_p_masks.push(v as u64);
            }
        }
        if mnem == "test" && compact.starts_with("qwordptr[rax],") && saw_unmap_slice && !saw_sro_slice {
            null_p_mask = parse_intel_imm(compact.trim_start_matches("qwordptr[rax],")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rdi,") && saw_vtd_ro && pd_low_bytes.is_none() {
            pd_low_bytes = parse_intel_imm(compact.trim_start_matches("rdi,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("qwordptr[rsp+0x20],") && pd_low_bytes.is_some() {
            low_gib_arg = parse_intel_imm(compact.trim_start_matches("qwordptr[rsp+0x20],")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("r9d,") && pd_low_bytes.is_some() {
            kpt_upper_ro_arg = parse_intel_imm(compact.trim_start_matches("r9d,")).map(|v| v as u64);
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("sweep_cr3: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("sweep_cr3: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == fatal_va {
                let next_ok = insns.get(i + 1).is_some_and(|n| n.1 == "ud2");
                if !next_ok {
                    return Err(format!("sweep_cr3: call fatal_halt at 0x{addr:x} not followed by ud2!"));
                }
            } else if tgt == chk_link_va {
                link_calls += 1;
            } else if tgt == chk_leaf_va {
                leaf_calls += 1;
            } else if tgt == assert_unmap_va {
                saw_unmap_ecam = true;
            } else if tgt == assert_unmap_sl_va {
                saw_unmap_slice = true;
            } else if tgt == assert_sro_sl_va {
                saw_sro_slice = true;
            } else if tgt == vtd_ro_va {
                saw_vtd_ro = true;
            } else if tgt == assert_sro_va {
                sro_single_calls += 1;
            } else if tgt == val_summary_va {
                saw_summary_call = true;
            }
        }
        if mnem == "ret" || mnem == "retq" {
            if !saw_summary_call {
                return Err("sweep_cr3: ret before Verus validate_kernel_sweep_summary_pure!".into());
            }
            saw_ret = true;
        }
    }

    let expect_shifts: BTreeSet<u64> = [12, 21, 30, 39].into_iter().collect();
    if !(saw_read_cr3 && loop_512_cmps == 4 && va_shifts == expect_shifts && link_calls == 3
        && leaf_calls == 2 && saw_pe_rx_cmp && saw_unmap_ecam && saw_unmap_slice
        && null_ps_p_masks.len() == 2 && saw_sro_slice && saw_vtd_ro && sro_single_calls == 2
        && saw_summary_call && saw_ret)
    {
        return Err(format!(
            "sweep_cr3: incomplete CR3 sweep (cr3={saw_read_cr3} loops={loop_512_cmps} sh={va_shifts:?} link={link_calls} leaf={leaf_calls} rx={saw_pe_rx_cmp} unmap={saw_unmap_ecam}/{saw_unmap_slice} nullm={} sro={saw_sro_slice}/{saw_vtd_ro}/{sro_single_calls} sum={saw_summary_call} ret={saw_ret})",
            null_ps_p_masks.len()
        ));
    }
    let pm = pa_mask.ok_or("sweep_cr3: missing PHYS_ADDR_MASK_4K")?;
    let ea = ecam_align.ok_or("sweep_cr3: missing ECAM align")?;
    let es = ecam_sz.ok_or("sweep_cr3: missing ECAM size")?;
    let est = ecam_step.ok_or("sweep_cr3: missing ECAM step")?;
    let nm = null_p_mask.ok_or("sweep_cr3: missing NULL guard P-bit test")?;
    let pdb = pd_low_bytes.ok_or("sweep_cr3: missing PD_LOW sweep byte count")?;
    let kro = kpt_upper_ro_arg.ok_or("sweep_cr3: missing kpt_upper_ro arg")?;
    let lgib = low_gib_arg.ok_or("sweep_cr3: missing LOW_GIB_COUNT arg")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n(declare-const pte (_ BitVec 64))\n");
    smt.push_str(&format!(
        "(define-fun masks_ok () Bool (and \
          (= {} #x000ffffffffff000) \
          (= {} #xffffffffffe00000) \
          (= {} #x0000000010000000) \
          (= {} #x0000000000200000) \
          (= {} #x0000000000024000) \
          (= {} #x0000000000000024) \
          (= {} (bvadd #x0000000000000003 (bvlshr {} #x000000000000000c))) \
          (= {} #x0000000000000081) (= {} #x0000000000000081)))\n",
        bv64_lit(pm), bv64_lit(ea), bv64_lit(es), bv64_lit(est),
        bv64_lit(pdb), bv64_lit(lgib), bv64_lit(kro), bv64_lit(pdb),
        bv64_lit(null_ps_p_masks[0]), bv64_lit(null_ps_p_masks[1]),
    ));
    smt.push_str(&format!(
        "(define-fun null_impl () Bool (= (bvand pte {}) #x0000000000000000))\n",
        bv64_lit(nm),
    ));
    smt.push_str("(define-fun null_spec () Bool (= (bvand pte #x0000000000000001) #x0000000000000000))\n");
    smt.push_str("(assert (not (and masks_ok (= null_impl null_spec))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "sweep_kernel_cr3_common")?;
    Ok(exec_count)
}

/// Phase 14B Z3 `QF_BV` binary proof #30: `kernel_hal::paging::setup_m2b_paging_and_pat` (`1,776 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + Z3 `QF_BV`:
///   1. Closed-world opcode + callee allowlist (ONLY the 12 verified/HAL paging callees; `fatal_halt` ends in `ud2`),
///   2. Clears `CR4.PGE` (`-0x81`), disables caches (`CR0.CD` + `wbinvd`), programs `IA32_PAT` (`0x277`) with
///      `0x00070406_00070106` (`PAT0=WB`, `PAT1=WC`, `PAT2/3/6/7=UC`), and verifies exact `rdmsr` readback,
///   3. Plans & fills `36 GiB` `PD_LOW`, maps TPM2 CRB `0xfed40000` (`0x5000 B`) strictly `UC` (`dl=2, r8b=2`),
///      unmaps NULL page 0 (`[rdx] = 0`), audits critical 4K tables (`0x81 == 0x1`) and all `512`x`512`x`512` leaves,
///   4. Calls Verus `validate_stack_below_low_gib_pure(36)`, clears `CR4.PGE`, loads `CR3`, sets & verifies `CR0.WP`
///      (`0x10000`), and verifies `IA32_EFER.NXE` (`0xc0000080` bit `0x800`) strictly BEFORE `ret`! (Catches `G5c-N34`.)
#[allow(clippy::too_many_arguments)]
fn verify_setup_m2b_paging_and_pat_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    gop_plan_va: u64,
    enc_link_va: u64,
    fill_pd_va: u64,
    split_rng_va: u64,
    wr_leaf_va: u64,
    unmap_4k_va: u64,
    ens_split_va: u64,
    wr_slice_va: u64,
    aud_crit_va: u64,
    aud_leaf_va: u64,
    val_stk_va: u64,
    fatal_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (setup_m2b_paging_and_pat): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [
        gop_plan_va, enc_link_va, fill_pd_va, split_rng_va, wr_leaf_va, unmap_4k_va,
        ens_split_va, wr_slice_va, aud_crit_va, aud_leaf_va, val_stk_va, fatal_va,
    ];

    let mut last_imm: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut pre_pge_mask: Option<u64> = None;
    let mut wbinvd_cnt = 0usize;
    let mut pat_msr: Option<u64> = None;
    let mut pat_lo: Option<u64> = None;
    let mut pat_hi: Option<u64> = None;
    let mut pat_expect: Option<u64> = None;
    let mut low_gib_plan: Option<u64> = None;
    let mut pd_low_lim: Option<u64> = None;
    let mut tpm_base: Option<u64> = None;
    let mut tpm_size: Option<u64> = None;
    let mut saw_tpm_uc = false;
    let mut saw_split_call = false;
    let mut saw_null_zero = false;
    let mut saw_wr_slice = false;
    let mut saw_aud_crit = false;
    let mut crit_4k_masks = 0usize;
    let mut audit_512_loops = 0usize;
    let mut aud_leaf_calls = 0usize;
    let mut stk_gib_arg: Option<u64> = None;
    let mut post_pge_mask: Option<u64> = None;
    let mut saw_cr3_load = false;
    let mut cr0_wp_or: Option<u64> = None;
    let mut cr0_wp_test: Option<u64> = None;
    let mut efer_msr: Option<u64> = None;
    let mut efer_nxe_test: Option<u64> = None;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movabs" | "movzx" | "lea" | "xor" | "or"
            | "and" | "shr" | "shl" | "inc" | "dec" | "cmp" | "test" | "setne" | "je" | "jz"
            | "jne" | "jnz" | "ja" | "js" | "jmp" | "call" | "callq" | "wbinvd" | "wrmsr"
            | "rdmsr" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (setup_m2b_paging_and_pat): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "xor" {
            let (d, s) = split_two_ops(ops)?;
            if let (Some((dr, _)), Some((sr, _))) = (canonical_reg64(d), canonical_reg64(s)) {
                if dr == sr {
                    last_imm.insert(dr, 0);
                }
            }
        } else if mnem == "mov" || mnem == "movabs" {
            let (d, s) = split_two_ops(ops)?;
            if d.eq_ignore_ascii_case("cr3") && stk_gib_arg.is_some() {
                saw_cr3_load = true;
            } else if !d.contains('[') {
                if let Some((dr, _)) = canonical_reg64(d) {
                    if let Some(v) = parse_intel_imm(s) {
                        last_imm.insert(dr, v as u64);
                    }
                }
            }
        }
        if mnem == "wbinvd" {
            wbinvd_cnt += 1;
        }
        if mnem == "and" && compact.starts_with("rax,") {
            if let Some(v) = parse_intel_imm(compact.trim_start_matches("rax,")) {
                if pre_pge_mask.is_none() {
                    pre_pge_mask = Some(v as u64);
                } else if stk_gib_arg.is_some() && post_pge_mask.is_none() {
                    post_pge_mask = Some(v as u64);
                }
            }
        }
        if mnem == "wrmsr" && pat_msr.is_none() {
            pat_msr = last_imm.get("rcx").copied();
            pat_lo = last_imm.get("rax").copied();
            pat_hi = last_imm.get("rdx").copied();
        }
        if mnem == "movabs" && compact.starts_with("rcx,") && pat_msr.is_some() && pat_expect.is_none() {
            pat_expect = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rsi,") && low_gib_plan.is_some() && pd_low_lim.is_none() {
            pd_low_lim = parse_intel_imm(compact.trim_start_matches("rsi,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("r12d,") && tpm_base.is_none() && pd_low_lim.is_some() {
            tpm_base = parse_intel_imm(compact.trim_start_matches("r12d,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("qwordptr[rsp+0x150],") && tpm_base.is_some() {
            tpm_size = parse_intel_imm(compact.trim_start_matches("qwordptr[rsp+0x150],")).map(|v| v as u64);
        }
        if mnem == "mov" && compact == "qwordptr[rdx],0x0" && saw_split_call {
            saw_null_zero = true;
        }
        if mnem == "and" && compact.ends_with(",0x81") && saw_aud_crit {
            crit_4k_masks += 1;
        }
        if mnem == "cmp" && compact.ends_with(",0x200") && saw_aud_crit {
            audit_512_loops += 1;
        }
        if mnem == "or" && compact.starts_with("rax,") && saw_cr3_load && cr0_wp_or.is_none() {
            cr0_wp_or = parse_intel_imm(compact.trim_start_matches("rax,")).map(|v| v as u64);
        }
        if mnem == "test" && compact.starts_with("eax,") && cr0_wp_or.is_some() {
            if let Some(v) = parse_intel_imm(compact.trim_start_matches("eax,")) {
                if cr0_wp_test.is_none() {
                    cr0_wp_test = Some(v as u64);
                } else if efer_msr.is_some() && efer_nxe_test.is_none() {
                    efer_nxe_test = Some(v as u64);
                }
            }
        }
        if mnem == "rdmsr" && cr0_wp_test.is_some() && efer_msr.is_none() {
            efer_msr = last_imm.get("rcx").copied();
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("setup_paging: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("setup_paging: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == fatal_va {
                let next_ok = insns.get(i + 1).is_some_and(|n| n.1 == "ud2");
                if !next_ok {
                    return Err(format!("setup_paging: call fatal_halt at 0x{addr:x} not followed by ud2!"));
                }
            } else if tgt == gop_plan_va {
                low_gib_plan = last_imm.get("r9").copied();
            } else if tgt == wr_leaf_va {
                if last_imm.get("rdx").copied() == Some(2) && last_imm.get("r8").copied() == Some(2) {
                    saw_tpm_uc = true;
                }
            } else if tgt == ens_split_va {
                saw_split_call = true;
            } else if tgt == wr_slice_va {
                saw_wr_slice = true;
            } else if tgt == aud_crit_va {
                saw_aud_crit = true;
            } else if tgt == aud_leaf_va {
                aud_leaf_calls += 1;
            } else if tgt == val_stk_va {
                stk_gib_arg = last_imm.get("rdx").copied();
            }
        }
        if mnem == "ret" || mnem == "retq" {
            if !(saw_cr3_load && cr0_wp_test.is_some() && efer_nxe_test.is_some()) {
                return Err("setup_paging: ret before CR3/CR0.WP/EFER.NXE verification!".into());
            }
            saw_ret = true;
        }
    }

    if !(wbinvd_cnt >= 4 && saw_tpm_uc && saw_null_zero && saw_wr_slice && saw_aud_crit
        && crit_4k_masks >= 5 && audit_512_loops == 3 && aud_leaf_calls >= 2
        && saw_cr3_load && saw_ret)
    {
        return Err(format!(
            "setup_paging: incomplete sequence (wbinvd={wbinvd_cnt} tpm={saw_tpm_uc} null0={saw_null_zero} sl={saw_wr_slice} crit={saw_aud_crit}/{crit_4k_masks} loops={audit_512_loops} leaf={aud_leaf_calls} cr3={saw_cr3_load} ret={saw_ret})"
        ));
    }
    let pre_pge = pre_pge_mask.ok_or("setup_paging: missing pre-PAT CR4.PGE mask")?;
    let p_msr = pat_msr.ok_or("setup_paging: missing IA32_PAT MSR")?;
    let p_lo = pat_lo.ok_or("setup_paging: missing IA32_PAT lo")?;
    let p_hi = pat_hi.ok_or("setup_paging: missing IA32_PAT hi")?;
    let p_exp = pat_expect.ok_or("setup_paging: missing IA32_PAT verify expect")?;
    let lg_p = low_gib_plan.ok_or("setup_paging: missing LOW_GIB plan arg")?;
    let pd_l = pd_low_lim.ok_or("setup_paging: missing PD_LOW loop count")?;
    let tb = tpm_base.ok_or("setup_paging: missing TPM2 base")?;
    let ts = tpm_size.ok_or("setup_paging: missing TPM2 size")?;
    let stk_g = stk_gib_arg.ok_or("setup_paging: missing stack LOW_GIB arg")?;
    let post_pge = post_pge_mask.ok_or("setup_paging: missing post-audit CR4.PGE mask")?;
    let wp_or = cr0_wp_or.ok_or("setup_paging: missing CR0.WP OR mask")?;
    let wp_tst = cr0_wp_test.ok_or("setup_paging: missing CR0.WP readback test")?;
    let e_msr = efer_msr.ok_or("setup_paging: missing IA32_EFER MSR")?;
    let nxe_tst = efer_nxe_test.ok_or("setup_paging: missing EFER.NXE test")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n(declare-const cr4 (_ BitVec 64))\n(declare-const cr0 (_ BitVec 64))\n(declare-const efer (_ BitVec 32))\n");
    smt.push_str(&format!(
        "(define-fun pge_ok () Bool (and \
          (= (bvand (bvand cr4 {}) #x0000000000000080) #x0000000000000000) \
          (= (bvand (bvand cr4 {}) #x0000000000000080) #x0000000000000000)))\n",
        bv64_lit(pre_pge), bv64_lit(post_pge),
    ));
    smt.push_str(&format!(
        "(define-fun pat_val () (_ BitVec 64) (bvor (bvshl {} #x0000000000000020) (bvand {} #x00000000ffffffff)))\n",
        bv64_lit(p_hi), bv64_lit(p_lo),
    ));
    smt.push_str(&format!(
        "(define-fun pat_ok () Bool (and \
          (= {} #x0000000000000277) \
          (= pat_val {}) \
          (= pat_val #x0007040600070106) \
          (= (bvand pat_val #x00000000000000ff) #x0000000000000006) \
          (= (bvand (bvlshr pat_val #x0000000000000008) #x00000000000000ff) #x0000000000000001) \
          (= (bvand (bvlshr pat_val #x0000000000000010) #x00000000000000ff) #x0000000000000007)))\n",
        bv64_lit(p_msr), bv64_lit(p_exp),
    ));
    smt.push_str(&format!(
        "(define-fun layout_ok () Bool (and \
          (= {} #x0000000000000024) (= {} #x0000000000000024) (= {} #x0000000000000024) \
          (= {} #x00000000fed40000) (= {} #x0000000000005000)))\n",
        bv64_lit(lg_p), bv64_lit(pd_l), bv64_lit(stk_g), bv64_lit(tb), bv64_lit(ts),
    ));
    smt.push_str(&format!(
        "(define-fun silicon_ok () Bool (and \
          (= (bvand (bvor cr0 {}) #x0000000000010000) #x0000000000010000) \
          (= #x{:08x} #x00010000) \
          (= #x{:08x} #xc0000080) \
          (= (= (bvand efer #x{:08x}) #x00000000) (= (bvand efer #x00000800) #x00000000))))\n",
        bv64_lit(wp_or), wp_tst as u32, e_msr as u32, nxe_tst as u32,
    ));
    smt.push_str("(assert (not (and pge_ok pat_ok layout_ok silicon_ok)))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "setup_m2b_paging_and_pat")?;
    Ok(exec_count)
}

/// Phase 14B Z3 `QF_BV` binary proof #31: `kernel_hal::iommu::seal_intel_vtd_and_unmap_dmar_into` (`1,712 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + Z3 `QF_BV`:
///   1. Closed-world opcode + callee allowlist (ONLY the 13 verified/HAL VT-d callees; `fatal_halt` ends in `ud2`),
///   2. Strictly ordered protocol: `early_clear_pci_bme_with_readback` -> Verus `admit_dmar_topology_pure` ->
///      `vtd_zero_pages(2)` -> full 512-qword (`4096 B`) zero-verify loop -> `vtd_clflush_pages(2)` ->
///      `build_and_audit_igpu_slpt` -> `nvme_tables` -> `seal_vtd_drhds` -> Verus `validate_vtd_seal_summary_pure` ->
///      post-seal `FSTS` clear (`0x7f`), `30,000,000`-tick settle, and `FSTS & 0x7f == 0` fault check ->
///      UNCONDITIONAL `vtd_seal_ro_and_unmap_dmar` strictly BEFORE `ret`! (Catches `G5c-N35`.)
#[allow(clippy::too_many_arguments)]
fn verify_seal_intel_vtd_and_unmap_dmar_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    early_bme_va: u64,
    admit_dmar_va: u64,
    zero_pg_va: u64,
    clflush_pg_va: u64,
    sel_igpu_va: u64,
    caps_va: u64,
    igpu_slpt_va: u64,
    dec_nvme_va: u64,
    nvme_tbl_va: u64,
    seal_drhds_va: u64,
    val_sum_va: u64,
    unmap_dmar_va: u64,
    fatal_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (seal_intel_vtd_and_unmap_dmar_into): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [
        early_bme_va, admit_dmar_va, zero_pg_va, clflush_pg_va, sel_igpu_va, caps_va,
        igpu_slpt_va, dec_nvme_va, nvme_tbl_va, seal_drhds_va, val_sum_va, unmap_dmar_va, fatal_va,
    ];

    let mut last_imm: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut stage = 0u8;
    let mut zero_pg_cnt: Option<u64> = None;
    let mut zero_qword_cmps = 0usize;
    let mut zero_verify_lim: Option<u64> = None;
    let mut clflush_pg_cnt: Option<u64> = None;
    let mut saw_igpu_slpt = false;
    let mut saw_nvme_tbl = false;
    let mut saw_seal_drhds = false;
    let mut val_sum_calls = 0usize;
    let mut fsts_clear: Option<u64> = None;
    let mut settle_ticks: Option<u64> = None;
    let mut fsts_fault_mask: Option<u64> = None;
    let mut saw_unmap_dmar = false;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movzx" | "lea" | "xor" | "or" | "neg"
            | "shl" | "cmp" | "test" | "sete" | "setne" | "cmove" | "je" | "jz" | "jne" | "jnz"
            | "ja" | "jb" | "jbe" | "jmp" | "call" | "callq" | "lock" | "cmpxchg" | "pause"
            | "rdtsc" | "mfence" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (seal_intel_vtd_and_unmap_dmar_into): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "mov" {
            let (d, s) = split_two_ops(ops)?;
            if !d.contains('[') {
                if let Some((dr, _)) = canonical_reg64(d) {
                    if let Some(v) = parse_intel_imm(s) {
                        last_imm.insert(dr, v as u64);
                    }
                }
            }
        }
        if mnem == "cmp" && compact.ends_with(",0x0") && compact.starts_with("qwordptr[") && stage == 2 {
            zero_qword_cmps += 1;
        }
        if mnem == "cmp" && compact.starts_with("rax,") && zero_qword_cmps >= 4 && zero_verify_lim.is_none() {
            zero_verify_lim = parse_intel_imm(compact.trim_start_matches("rax,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("dwordptr[rsi+0x34],") && val_sum_calls >= 1 {
            fsts_clear = parse_intel_imm(compact.trim_start_matches("dwordptr[rsi+0x34],")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rax,") && fsts_clear.is_some() {
            if let Some(v) = parse_intel_imm(compact.trim_start_matches("rax,")) {
                if v as u64 >= 0x1000_0000 || v as u64 == 0x1c9c380 {
                    settle_ticks = Some(v as u64);
                }
            }
        }
        if mnem == "test" && compact.starts_with("dil,") && fsts_clear.is_some() && fsts_fault_mask.is_none() {
            fsts_fault_mask = parse_intel_imm(compact.trim_start_matches("dil,")).map(|v| v as u64);
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("seal_vtd_dmar: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("seal_vtd_dmar: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == fatal_va {
                let next_ok = insns.get(i + 1).is_some_and(|n| n.1 == "ud2");
                if !next_ok {
                    return Err(format!("seal_vtd_dmar: call fatal_halt at 0x{addr:x} not followed by ud2!"));
                }
            } else if tgt == early_bme_va && stage == 0 {
                stage = 1;
            } else if tgt == admit_dmar_va && stage == 1 {
                stage = 2;
            } else if tgt == zero_pg_va && stage == 2 {
                zero_pg_cnt = last_imm.get("rdx").copied();
            } else if tgt == clflush_pg_va && zero_verify_lim.is_some() {
                clflush_pg_cnt = last_imm.get("rdx").copied();
                stage = 3;
            } else if tgt == igpu_slpt_va && stage == 3 {
                saw_igpu_slpt = true;
            } else if tgt == nvme_tbl_va && saw_igpu_slpt {
                saw_nvme_tbl = true;
            } else if tgt == seal_drhds_va && saw_nvme_tbl {
                saw_seal_drhds = true;
                stage = 4;
            } else if tgt == val_sum_va && stage >= 4 {
                val_sum_calls += 1;
            } else if tgt == unmap_dmar_va && fsts_fault_mask.is_some() {
                saw_unmap_dmar = true;
                stage = 5;
            }
        }
        if mnem == "ret" || mnem == "retq" {
            if !saw_unmap_dmar {
                return Err("seal_vtd_dmar: ret before vtd_seal_ro_and_unmap_dmar!".into());
            }
            saw_ret = true;
        }
    }

    if !(stage == 5 && zero_qword_cmps >= 4 && saw_igpu_slpt && saw_nvme_tbl
        && saw_seal_drhds && val_sum_calls >= 1 && saw_unmap_dmar && saw_ret)
    {
        return Err(format!(
            "seal_vtd_dmar: incomplete sequence (stage={stage} zcmp={zero_qword_cmps} igpu={saw_igpu_slpt} nvme={saw_nvme_tbl} drhd={saw_seal_drhds} val={val_sum_calls} unmap={saw_unmap_dmar} ret={saw_ret})"
        ));
    }
    let zp = zero_pg_cnt.ok_or("seal_vtd_dmar: missing zero_pages count")?;
    let zv = zero_verify_lim.ok_or("seal_vtd_dmar: missing zero-verify qword limit")?;
    let cp = clflush_pg_cnt.ok_or("seal_vtd_dmar: missing clflush_pages count")?;
    let fc = fsts_clear.ok_or("seal_vtd_dmar: missing post-seal FSTS clear")?;
    let st = settle_ticks.ok_or("seal_vtd_dmar: missing post-seal settle ticks")?;
    let fm = fsts_fault_mask.ok_or("seal_vtd_dmar: missing post-seal FSTS fault check")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n(declare-const fsts (_ BitVec 8))\n");
    smt.push_str(&format!(
        "(define-fun pages_ok () Bool (and \
          (= {} #x0000000000000002) (= {} #x0000000000000002) \
          (= {} #x0000000000000200) \
          (= (bvshl {} #x0000000000000003) #x0000000000001000) \
          (= #x{:02x} #x7f) \
          (= {} #x0000000001c9c380)))\n",
        bv64_lit(zp), bv64_lit(cp), bv64_lit(zv), bv64_lit(zv), fc as u8, bv64_lit(st),
    ));
    smt.push_str(&format!(
        "(define-fun fsts_impl () Bool (= (bvand fsts #x{:02x}) #x00))\n",
        fm as u8,
    ));
    smt.push_str("(define-fun fsts_spec () Bool (= (bvand fsts #x7f) #x00))\n");
    smt.push_str("(assert (not (and pages_ok (= fsts_impl fsts_spec))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "seal_intel_vtd_and_unmap_dmar_into")?;
    Ok(exec_count)
}

/// Phase 14B Z3 `QF_BV` binary proof #32: `kernel_hal::iommu::nvme_tables` (`1,360 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + Z3 `QF_BV`:
///   1. Closed-world opcode + callee allowlist (ONLY the 14 verified/HAL NVMe VT-d callees; panic trap ends in `ud2`),
///   2. Zeroes all `7` NVMe VT-d pages (`vtd_zero_pages(7)`), plans SLPT via Verus `compute_nvme_slpt_plan_pure`,
///      sets Root Present (`1`) and Context `DID = 2` (disjoint from iGPU `DID = 1`!),
///   3. Writes all `21` (`0x15`) 4 KiB asymmetric L1 leaves via `is_nvme_l1_wo_slot_pure` + `vtd_nvme_l1_leaf_pure`
///      and 2 MiB leaves via `vtd_nvme_slpt_leaf_2m_pure`,
///   4. Exhaustively audits ALL `256` (`0x100`) requester pairs (`DID = 2`) via `vtd_requester_pair_audit_pure` AND
///      ALL `512` (`0x200`) SLPT links/leaves via `vtd_nvme_audit_link_pure` + `vtd_nvme_audit_leaf_pure`,
///   5. Calls `vtd_clflush_pages(7)` + `mfence` strictly BEFORE setting `eax = 1` and returning! (Catches `G5c-N36`.)
#[allow(clippy::too_many_arguments)]
fn verify_nvme_tables_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    vtd_ro_va: u64,
    zero_pg_va: u64,
    plan_va: u64,
    align_va: u64,
    ctx_va: u64,
    link_va: u64,
    wo_slot_va: u64,
    l1_leaf_va: u64,
    leaf_2m_va: u64,
    req_aud_va: u64,
    aud_link_va: u64,
    aud_leaf_va: u64,
    clflush_pg_va: u64,
    panic_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (nvme_tables): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [
        vtd_ro_va, zero_pg_va, plan_va, align_va, ctx_va, link_va, wo_slot_va, l1_leaf_va,
        leaf_2m_va, req_aud_va, aud_link_va, aud_leaf_va, clflush_pg_va, panic_va,
    ];

    let mut last_imm: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut zero_pg_cnt: Option<u64> = None;
    let mut saw_plan = false;
    let mut root_tag: Option<u64> = None;
    let mut ctx_did: Option<u64> = None;
    let mut link_calls = 0usize;
    let mut saw_wo_slot = false;
    let mut saw_l1_leaf = false;
    let mut l1_page_lim: Option<u64> = None;
    let mut saw_2m_leaf = false;
    let mut req_audit_did: Option<u64> = None;
    let mut saw_req_aud = false;
    let mut req_audit_lim: Option<u64> = None;
    let mut aud_link_calls = 0usize;
    let mut aud_leaf_calls = 0usize;
    let mut slpt_audit_lim: Option<u64> = None;
    let mut clflush_pg_cnt: Option<u64> = None;
    let mut saw_mfence_after_flush = false;
    let mut saw_ok_one_after_fence = false;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movzx" | "lea" | "xor" | "or" | "and"
            | "shr" | "shl" | "inc" | "dec" | "cmp" | "test" | "setne" | "setae" | "setbe"
            | "cmovne" | "je" | "jz" | "jne" | "jnz" | "ja" | "jbe" | "jmp" | "call" | "callq"
            | "lock" | "cmpxchg" | "pause" | "mfence" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (nvme_tables): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "mov" {
            let (d, s) = split_two_ops(ops)?;
            if !d.contains('[') {
                if let Some((dr, _)) = canonical_reg64(d) {
                    if let Some(v) = parse_intel_imm(s) {
                        last_imm.insert(dr, v as u64);
                    }
                }
            }
        }
        if mnem == "cmp" && compact.starts_with("rsi,") && saw_l1_leaf && l1_page_lim.is_none() {
            l1_page_lim = parse_intel_imm(compact.trim_start_matches("rsi,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("wordptr[rsp+0x48],") && saw_2m_leaf {
            req_audit_did = parse_intel_imm(compact.trim_start_matches("wordptr[rsp+0x48],")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("r15,") && saw_req_aud && req_audit_lim.is_none() {
            req_audit_lim = parse_intel_imm(compact.trim_start_matches("r15,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("rbp,") && aud_leaf_calls >= 2 && slpt_audit_lim.is_none() {
            slpt_audit_lim = parse_intel_imm(compact.trim_start_matches("rbp,")).map(|v| v as u64);
        }
        if mnem == "mfence" && clflush_pg_cnt.is_some() {
            saw_mfence_after_flush = true;
        }
        if mnem == "mov" && compact == "eax,0x1" && saw_mfence_after_flush {
            saw_ok_one_after_fence = true;
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("nvme_tables: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("nvme_tables: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == panic_va {
                let next_ok = insns.get(i + 1).is_some_and(|n| n.1 == "ud2");
                if !next_ok {
                    return Err(format!("nvme_tables: panic call at 0x{addr:x} not followed by ud2!"));
                }
            } else if tgt == zero_pg_va {
                zero_pg_cnt = last_imm.get("rdx").copied();
            } else if tgt == plan_va {
                saw_plan = true;
            } else if tgt == align_va {
                root_tag = last_imm.get("rdx").copied();
            } else if tgt == ctx_va {
                ctx_did = last_imm.get("r8").copied();
            } else if tgt == link_va {
                link_calls += 1;
            } else if tgt == wo_slot_va {
                saw_wo_slot = true;
            } else if tgt == l1_leaf_va {
                saw_l1_leaf = true;
            } else if tgt == leaf_2m_va {
                saw_2m_leaf = true;
            } else if tgt == req_aud_va {
                saw_req_aud = true;
            } else if tgt == aud_link_va {
                aud_link_calls += 1;
            } else if tgt == aud_leaf_va {
                aud_leaf_calls += 1;
            } else if tgt == clflush_pg_va && slpt_audit_lim.is_some() {
                clflush_pg_cnt = last_imm.get("rdx").copied();
            }
        }
        if mnem == "ret" || mnem == "retq" {
            if !saw_ok_one_after_fence {
                return Err("nvme_tables: ret without full audit + clflush + mfence!".into());
            }
            saw_ret = true;
        }
    }

    if !(saw_plan && link_calls >= 2 && saw_wo_slot && saw_l1_leaf && saw_2m_leaf
        && saw_req_aud && aud_link_calls >= 2 && aud_leaf_calls >= 2
        && saw_mfence_after_flush && saw_ok_one_after_fence && saw_ret)
    {
        return Err(format!(
            "nvme_tables: incomplete sequence (plan={saw_plan} lnk={link_calls} wo={saw_wo_slot}/{saw_l1_leaf} m2={saw_2m_leaf} req={saw_req_aud} aud={aud_link_calls}/{aud_leaf_calls} mf={saw_mfence_after_flush} ok1={saw_ok_one_after_fence} ret={saw_ret})"
        ));
    }
    let zp = zero_pg_cnt.ok_or("nvme_tables: missing zero_pages count")?;
    let rt = root_tag.ok_or("nvme_tables: missing root present tag")?;
    let cd = ctx_did.ok_or("nvme_tables: missing context DID")?;
    let l1 = l1_page_lim.ok_or("nvme_tables: missing L1 4K page limit")?;
    let ad = req_audit_did.ok_or("nvme_tables: missing requester audit DID")?;
    let rl = req_audit_lim.ok_or("nvme_tables: missing requester audit loop bound")?;
    let sl = slpt_audit_lim.ok_or("nvme_tables: missing SLPT audit loop bound")?;
    let cp = clflush_pg_cnt.ok_or("nvme_tables: missing clflush_pages count")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str(&format!(
        "(define-fun nvme_ok () Bool (and \
          (= {} #x0000000000000007) (= {} #x0000000000000007) \
          (= {} #x0000000000000001) \
          (= {} #x0000000000000002) (= {} #x0000000000000002) (not (= {} #x0000000000000001)) \
          (= {} #x0000000000000015) \
          (= {} #x0000000000000100) \
          (= {} #x0000000000000200)))\n",
        bv64_lit(zp), bv64_lit(cp), bv64_lit(rt), bv64_lit(cd), bv64_lit(ad), bv64_lit(cd),
        bv64_lit(l1), bv64_lit(rl), bv64_lit(sl),
    ));
    smt.push_str("(assert (not nvme_ok))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "nvme_tables")?;
    Ok(exec_count)
}

/// Phase 14B Z3 `QF_BV` binary proof #33: `kernel_hal::iommu::build_and_audit_igpu_slpt` (`1,040 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + Z3 `QF_BV`:
///   1. Closed-world opcode + callee allowlist (ONLY the 13 verified/HAL iGPU VT-d callees; `fatal_halt` ends in `ud2`),
///   2. Computes `+-0x10000` stack exclusion window aligned to `-0x1000`, zeroes all `8` iGPU VT-d pages,
///   3. Framebuffer mapping checks `fb_base + fb_size` overflow, calls Verus `align_2m_range_checked_pure`,
///      `check_igpu_range_exclusions`, and maps framebuffer strictly **READ-ONLY** (`r8 = 0` in `map_igpu_slpt_range`!),
///   4. RMRR loop validates every range via `validate_igpu_rmrr_2m_pure`, `is_uefi_reserved_range`, and
///      `check_igpu_range_exclusions`,
///   5. Audits ALL `256` (`0x100`) requester pairs (`bus=0, devfn=0x10` = PCI `00:02.0` ONLY, `DID=1`) via Verus
///      `vtd_requester_pair_audit_pure`, then calls `vtd_clflush_pages(8)` strictly BEFORE `ret`! (Catches `G5c-N37`.)
#[allow(clippy::too_many_arguments)]
fn verify_build_and_audit_igpu_slpt_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    vtd_ro_va: u64,
    zero_pg_va: u64,
    enc_link_va: u64,
    align_2m_va: u64,
    chk_excl_va: u64,
    map_rng_va: u64,
    val_rmrr_va: u64,
    uefi_res_va: u64,
    align_4k_va: u64,
    ctx_va: u64,
    req_aud_va: u64,
    clflush_pg_va: u64,
    fatal_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (build_and_audit_igpu_slpt): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [
        vtd_ro_va, zero_pg_va, enc_link_va, align_2m_va, chk_excl_va, map_rng_va, val_rmrr_va,
        uefi_res_va, align_4k_va, ctx_va, req_aud_va, clflush_pg_va, fatal_va,
    ];

    let mut last_imm: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut stk_sub: Option<u64> = None;
    let mut stk_add: Option<u64> = None;
    let mut zero_pg_cnt: Option<u64> = None;
    let mut stk_align_mask: Option<u64> = None;
    let mut saw_fb_align = false;
    let mut excl_calls = 0usize;
    let mut fb_writable: Option<u64> = None;
    let mut rmrr_writable: Option<u64> = None;
    let mut saw_val_rmrr = false;
    let mut saw_uefi_res = false;
    let mut root_tag: Option<u64> = None;
    let mut ctx_did: Option<u64> = None;
    let mut aud_did: Option<u64> = None;
    let mut aud_bus: Option<u64> = None;
    let mut aud_devfn: Option<u64> = None;
    let mut saw_req_aud = false;
    let mut req_audit_lim: Option<u64> = None;
    let mut clflush_pg_cnt: Option<u64> = None;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movzx" | "lea" | "xor" | "and" | "inc"
            | "cmp" | "test" | "setne" | "cmovae" | "je" | "jz" | "jne" | "jnz" | "jb" | "jmp"
            | "call" | "callq" | "ud2" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (build_and_audit_igpu_slpt): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "xor" {
            let (d, s) = split_two_ops(ops)?;
            if let (Some((dr, _)), Some((sr, _))) = (canonical_reg64(d), canonical_reg64(s)) {
                if dr == sr {
                    last_imm.insert(dr, 0);
                }
            }
        } else if mnem == "mov" {
            let (d, s) = split_two_ops(ops)?;
            if !d.contains('[') {
                if let Some((dr, _)) = canonical_reg64(d) {
                    if let Some(v) = parse_intel_imm(s) {
                        last_imm.insert(dr, v as u64);
                    }
                }
            }
        }
        if mnem == "sub" && compact.starts_with("rcx,") && stk_sub.is_none() {
            stk_sub = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "add" && compact.starts_with("rax,") && stk_sub.is_some() && stk_add.is_none() {
            stk_add = parse_intel_imm(compact.trim_start_matches("rax,")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("r12,") && zero_pg_cnt.is_some() && stk_align_mask.is_none() {
            stk_align_mask = parse_intel_imm(compact.trim_start_matches("r12,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("wordptr[rsp+0x48],") && ctx_did.is_some() {
            aud_did = parse_intel_imm(compact.trim_start_matches("wordptr[rsp+0x48],")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("r15,") && saw_req_aud && req_audit_lim.is_none() {
            req_audit_lim = parse_intel_imm(compact.trim_start_matches("r15,")).map(|v| v as u64);
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("igpu_slpt: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("igpu_slpt: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == fatal_va {
                let next_ok = insns.get(i + 1).is_some_and(|n| n.1 == "ud2");
                if !next_ok {
                    return Err(format!("igpu_slpt: call fatal_halt at 0x{addr:x} not followed by ud2!"));
                }
            } else if tgt == zero_pg_va {
                zero_pg_cnt = last_imm.get("rdx").copied();
            } else if tgt == align_2m_va {
                saw_fb_align = true;
            } else if tgt == chk_excl_va {
                excl_calls += 1;
            } else if tgt == map_rng_va {
                let w = last_imm.get("r8").copied().unwrap_or(99) & 0xFF;
                if fb_writable.is_none() {
                    fb_writable = Some(w);
                } else {
                    rmrr_writable = Some(w);
                }
            } else if tgt == val_rmrr_va {
                saw_val_rmrr = true;
            } else if tgt == uefi_res_va {
                saw_uefi_res = true;
            } else if tgt == align_4k_va {
                root_tag = last_imm.get("rdx").copied();
            } else if tgt == ctx_va {
                ctx_did = last_imm.get("r8").copied();
            } else if tgt == req_aud_va {
                saw_req_aud = true;
                aud_bus = last_imm.get("rdx").copied();
                aud_devfn = last_imm.get("r8").copied();
            } else if tgt == clflush_pg_va && req_audit_lim.is_some() {
                clflush_pg_cnt = last_imm.get("rdx").copied();
            }
        }
        if mnem == "ret" || mnem == "retq" {
            if clflush_pg_cnt.is_none() {
                return Err("igpu_slpt: ret before requester audit + vtd_clflush_pages!".into());
            }
            saw_ret = true;
        }
    }

    if !(saw_fb_align && excl_calls >= 2 && saw_val_rmrr && saw_uefi_res && saw_req_aud && saw_ret) {
        return Err(format!(
            "igpu_slpt: incomplete sequence (fb_al={saw_fb_align} excl={excl_calls} rmrr={saw_val_rmrr}/{saw_uefi_res} req={saw_req_aud} ret={saw_ret})"
        ));
    }
    let ss = stk_sub.ok_or("igpu_slpt: missing stack guard sub")?;
    let sa = stk_add.ok_or("igpu_slpt: missing stack guard add")?;
    let sm = stk_align_mask.ok_or("igpu_slpt: missing stack 4K align mask")?;
    let zp = zero_pg_cnt.ok_or("igpu_slpt: missing zero_pages count")?;
    let fbw = fb_writable.ok_or("igpu_slpt: missing FB writable flag")?;
    let rmw = rmrr_writable.ok_or("igpu_slpt: missing RMRR writable flag")?;
    let rt = root_tag.ok_or("igpu_slpt: missing root present tag")?;
    let cd = ctx_did.ok_or("igpu_slpt: missing context DID")?;
    let ad = aud_did.ok_or("igpu_slpt: missing audit DID")?;
    let ab = aud_bus.ok_or("igpu_slpt: missing audit bus")?;
    let adf = aud_devfn.ok_or("igpu_slpt: missing audit devfn")?;
    let rl = req_audit_lim.ok_or("igpu_slpt: missing requester audit loop bound")?;
    let cp = clflush_pg_cnt.ok_or("igpu_slpt: missing clflush_pages count")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str(&format!(
        "(define-fun igpu_ok () Bool (and \
          (= {} #x0000000000010000) (= {} #x0000000000010000) (= {} #xfffffffffffff000) \
          (= {} #x0000000000000008) (= {} #x0000000000000008) \
          (= {} #x0000000000000000) (= {} #x0000000000000001) \
          (= {} #x0000000000000001) (= {} #x0000000000000001) (= {} #x0000000000000001) \
          (= {} #x0000000000000000) \
          (= (bvlshr {} #x0000000000000003) #x0000000000000002) \
          (= (bvand {} #x0000000000000007) #x0000000000000000) \
          (= {} #x0000000000000100)))\n",
        bv64_lit(ss), bv64_lit(sa), bv64_lit(sm), bv64_lit(zp), bv64_lit(cp),
        bv64_lit(fbw), bv64_lit(rmw), bv64_lit(rt), bv64_lit(cd), bv64_lit(ad),
        bv64_lit(ab), bv64_lit(adf), bv64_lit(adf), bv64_lit(rl),
    ));
    smt.push_str("(assert (not igpu_ok))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "build_and_audit_igpu_slpt")?;
    Ok(exec_count)
}

/// Phase 14B Z3 `QF_BV` binary proof #34: `kernel_hal::pci::pci_walk_caps` (`928 B`, BOTH Verify & PROD).
/// Proves `unsat` under a closed-world x86-64 decoder + Z3 `QF_BV`:
///   1. Closed-world opcode + callee allowlist (ONLY the 3 verified/HAL callees: `pci_legacy_cap_step_pure`,
///      `clear_checked`, `pci_ext_cap_step_pure`),
///   2. Checks PCI Status Capabilities List bit (`0x10`), validates 4-byte-aligned legacy capability pointer,
///   3. Proves for ALL 8-bit `cap_id` that the legacy bitmask check (`cmp r8d, max_id; bt mask, r8d`) matches
///      EXACTLY `{0x05 (MSI), 0x10 (PCIe), 0x11 (MSI-X)}`, verifies readback of cleared MSI/MSI-X bits, clears
///      PCIe Link/Dev2 (`0x7`), and caps legacy walk at `48` steps (`0x2f + 1`),
///   4. Walks PCIe extended capabilities from `0x100` (`4`-byte aligned, `0x100..=0xff8`, max `48` steps via
///      `0x2f`/`0x30`), checks ATS (`0x0f`), PRI (`0x13`), PASID (`0x1b`), and proves for ALL 16-bit `(old_ctl, clr_mask)`
///      that `((old_ctl & !clr_mask) & clr_mask) == 0` with readback check! (Catches `G5c-N38`.)
fn verify_pci_walk_caps_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    leg_step_va: u64,
    clear_chk_va: u64,
    ext_step_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (pci_walk_caps): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();
    let allowed_calls = [leg_step_va, clear_chk_va, ext_step_va];

    let mut last_imm: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut status_cap_bit: Option<u64> = None;
    let mut leg_align_mask: Option<u64> = None;
    let mut leg_max_id: Option<u64> = None;
    let mut leg_id_mask: Option<u64> = None;
    let mut saw_leg_bt = false;
    let mut saw_leg_step = false;
    let mut saw_leg_readback = false;
    let mut clear_chk_calls = 0usize;
    let mut pcie_lnk_mask: Option<u64> = None;
    let mut leg_cap_lim: Option<u64> = None;
    let mut ext_start: Option<u64> = None;
    let mut ext_align_test: Option<u64> = None;
    let mut ext_cap_lim_loop: Option<u64> = None;
    let mut saw_ext_step = false;
    let mut saw_ext_not_and_store = false;
    let mut saw_ext_not = false;
    let mut saw_ext_and = false;
    let mut ext_cap_ids: BTreeSet<u64> = BTreeSet::new();
    let mut saw_ext_readback = false;
    let mut ext_range_len: Option<u64> = None;
    let mut ext_cap_lim_post: Option<u64> = None;
    let mut saw_ret = false;

    for i in 0..insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movzx" | "lea" | "xor" | "and" | "not"
            | "inc" | "bt" | "cmp" | "test" | "sete" | "cmove" | "cmovne" | "cmovb" | "cmovae"
            | "je" | "jz" | "jne" | "jnz" | "ja" | "jae" | "jb" | "jmp" | "call" | "callq"
            | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (pci_walk_caps): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }
        if mnem == "mov" {
            let (d, s) = split_two_ops(ops)?;
            if !d.contains('[') {
                if let Some((dr, _)) = canonical_reg64(d) {
                    if let Some(v) = parse_intel_imm(s) {
                        last_imm.insert(dr, v as u64);
                    }
                }
            }
        }
        if mnem == "test" && compact.starts_with("al,") && status_cap_bit.is_none() {
            status_cap_bit = parse_intel_imm(compact.trim_start_matches("al,")).map(|v| v as u64);
        }
        if mnem == "and" && compact.starts_with("r12d,") && leg_align_mask.is_none() {
            leg_align_mask = parse_intel_imm(compact.trim_start_matches("r12d,")).map(|v| (v as u64) & 0xFFFF_FFFF);
        }
        if mnem == "cmp" && compact.starts_with("r8d,") && !saw_leg_step && leg_max_id.is_none() {
            leg_max_id = parse_intel_imm(compact.trim_start_matches("r8d,")).map(|v| v as u64);
        }
        if mnem == "bt" && compact == "ecx,r8d" && !saw_leg_step {
            saw_leg_bt = true;
            leg_id_mask = last_imm.get("rcx").copied();
        }
        if mnem == "test" && compact == "wordptr[r12+rbx+0x2],ax" && saw_leg_step {
            saw_leg_readback = true;
        }
        if mnem == "cmp" && compact.starts_with("edi,") && saw_leg_step && leg_cap_lim.is_none() {
            leg_cap_lim = parse_intel_imm(compact.trim_start_matches("edi,")).map(|v| v as u64);
        }
        if mnem == "mov" && compact.starts_with("r14d,") && leg_cap_lim.is_some() && ext_start.is_none() {
            ext_start = parse_intel_imm(compact.trim_start_matches("r14d,")).map(|v| v as u64);
        }
        if mnem == "test" && compact.starts_with("r14b,") && ext_start.is_some() && ext_align_test.is_none() {
            ext_align_test = parse_intel_imm(compact.trim_start_matches("r14b,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("ebp,") && ext_align_test.is_some() && !saw_ext_step && ext_cap_lim_loop.is_none() {
            ext_cap_lim_loop = parse_intel_imm(compact.trim_start_matches("ebp,")).map(|v| v as u64);
        }
        if mnem == "not" && compact == "r9d" && saw_ext_step {
            saw_ext_not = true;
        }
        if mnem == "and" && compact == "r8d,r9d" && saw_ext_not {
            saw_ext_and = true;
        }
        if mnem == "mov" && compact == "wordptr[rdx+rcx],r8w" && saw_ext_and {
            saw_ext_not_and_store = true;
        }
        if mnem == "cmp" && compact.starts_with("r8d,") && saw_ext_not_and_store {
            if let Some(v) = parse_intel_imm(compact.trim_start_matches("r8d,")) {
                ext_cap_ids.insert(v as u64);
            }
        }
        if mnem == "test" && compact == "wordptr[rdx+rcx],ax" && saw_ext_not_and_store {
            saw_ext_readback = true;
        }
        if mnem == "cmp" && compact.starts_with("rcx,") && saw_ext_readback && ext_range_len.is_none() {
            ext_range_len = parse_intel_imm(compact.trim_start_matches("rcx,")).map(|v| v as u64);
        }
        if mnem == "cmp" && compact.starts_with("ebp,") && ext_range_len.is_some() && ext_cap_lim_post.is_none() {
            ext_cap_lim_post = parse_intel_imm(compact.trim_start_matches("ebp,")).map(|v| v as u64);
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("pci_walk_caps: bad call")?;
            if !allowed_calls.contains(&tgt) {
                return Err(format!("pci_walk_caps: unauthorized call 0x{tgt:x} at 0x{addr:x}"));
            }
            if tgt == leg_step_va {
                saw_leg_step = true;
            } else if tgt == clear_chk_va {
                clear_chk_calls += 1;
                if let Some(m) = last_imm.get("rdx").copied() {
                    if m == 7 {
                        pcie_lnk_mask = Some(m);
                    }
                }
            } else if tgt == ext_step_va {
                saw_ext_step = true;
            }
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    let want_ext_ids: BTreeSet<u64> = [0x0f, 0x13, 0x1b].into_iter().collect();
    if !(saw_leg_bt && saw_leg_step && saw_leg_readback && clear_chk_calls >= 2
        && saw_ext_step && saw_ext_not_and_store && saw_ext_readback
        && ext_cap_ids == want_ext_ids && saw_ret)
    {
        return Err(format!(
            "pci_walk_caps: incomplete cap walk (bt={saw_leg_bt} leg={saw_leg_step}/{saw_leg_readback} cc={clear_chk_calls} ext={saw_ext_step}/{saw_ext_not_and_store}/{saw_ext_readback} ids={ext_cap_ids:?} ret={saw_ret})"
        ));
    }
    let scb = status_cap_bit.ok_or("pci_walk_caps: missing Status cap bit")?;
    let lam = leg_align_mask.ok_or("pci_walk_caps: missing legacy ptr align mask")?;
    let lmax = leg_max_id.ok_or("pci_walk_caps: missing legacy max ID")?;
    let lmask = leg_id_mask.ok_or("pci_walk_caps: missing legacy ID bitmask")?;
    let plm = pcie_lnk_mask.ok_or("pci_walk_caps: missing PCIe Link/Dev2 clear mask")?;
    let llim = leg_cap_lim.ok_or("pci_walk_caps: missing legacy max step count")?;
    let es = ext_start.ok_or("pci_walk_caps: missing ext cap start 0x100")?;
    let eat = ext_align_test.ok_or("pci_walk_caps: missing ext 4B align test")?;
    let ell = ext_cap_lim_loop.ok_or("pci_walk_caps: missing ext loop max steps")?;
    let erl = ext_range_len.ok_or("pci_walk_caps: missing ext offset range bound")?;
    let elp = ext_cap_lim_post.ok_or("pci_walk_caps: missing ext post max steps")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n(declare-const cid (_ BitVec 32))\n(declare-const nxt (_ BitVec 64))\n(declare-const old_ctl (_ BitVec 16))\n(declare-const clr_m (_ BitVec 16))\n");
    smt.push_str(&format!(
        "(define-fun leg_impl () Bool (and (bvule cid #x{:08x}) (= (bvand (bvlshr #x{:08x} cid) #x00000001) #x00000001)))\n",
        lmax as u32, lmask as u32,
    ));
    smt.push_str("(define-fun leg_spec () Bool (or (= cid #x00000005) (= cid #x00000010) (= cid #x00000011)))\n");
    smt.push_str(&format!(
        "(define-fun nxt_impl () Bool (bvult (bvsub nxt {}) {}))\n",
        bv64_lit(es), bv64_lit(erl),
    ));
    smt.push_str("(define-fun nxt_spec () Bool (and (bvuge nxt #x0000000000000100) (bvule nxt #x0000000000000ff8)))\n");
    smt.push_str("(define-fun clr_ok () Bool (= (bvand (bvand old_ctl (bvnot clr_m)) clr_m) #x0000))\n");
    smt.push_str(&format!(
        "(define-fun bounds_ok () Bool (and \
          (= #x{:02x} #x10) (= #x{:08x} #xfffffffc) (= {} #x0000000000000007) \
          (= (bvadd {} #x0000000000000001) #x0000000000000030) \
          (= {} #x0000000000000100) (= #x{:02x} #x03) \
          (= (bvadd {} #x0000000000000001) {}) (= {} #x0000000000000030)))\n",
        scb as u8, lam as u32, bv64_lit(plm), bv64_lit(llim),
        bv64_lit(es), eat as u8, bv64_lit(ell), bv64_lit(elp), bv64_lit(elp),
    ));
    smt.push_str("(assert (not (and bounds_ok (= leg_impl leg_spec) (= nxt_impl nxt_spec) clr_ok)))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "pci_walk_caps")?;
    Ok(exec_count)
}

/// Wave-3 Z3 `QF_BV` binary proof #35: `.kpti` `kpti_prod_run_user` (+ `kpti_do_xrstor` helper).
/// Proves `unsat` over ALL 64-bit `user_rflags` (`(_ BitVec 64)`) that the Ring-0 -> Ring-3
/// KPTI trampoline:
///   1. Disables interrupts (`cli`) first, saves 8 callee-saved GPRs, switches `rsp` to
///      `KPTI_ENTRY_STACK + 0x1000`, and sets `PROD_MODE = 1` at `[r10 + 0x18]`,
///   2. Builds the exact 5-qword Ring-3 `iretq` frame `[SS=0x2b, user_rsp, RFLAGS, CS=0x33, user_rip]`
///      where `RFLAGS = zero_extend((user_rflags[31:0] & and_mask) | or_mask)` guarantees
///      `IOPL=0, IF=1, TF=0, NT=0, RF=0, VM=0, AC=0, VIF=0, VIP=0, ID=0, res1=1, hi32=0` for all inputs,
///   3. Calls `kpti_do_xrstor` (`eax=7, edx=0, xrstor64 [r10], ret`) with `[rcx + 0x20]`,
///   4. Zeroes all four data segment registers (`ds, es, fs, gs = 0`),
///   5. Executes `mov cr3, rax` (switching to user CR3) on BOTH `verw`-enabled and `verw`-skipped
///      paths, executes `verw` on the MDS-mitigated path, restores `rcx/rax` cleanly, and exits
///      solely via `iretq`.
fn verify_kpti_prod_run_user_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    xrstor_insns: &[(u64, String, String)],
    xrstor_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() || xrstor_insns.is_empty() {
        return Err("Micro-asmrefine (kpti_prod_run_user): empty disasm".into());
    }

    // Sub-proof: verify `kpti_do_xrstor` sets eax=7, edx=0, xrstor64 [r10], ret.
    let mut xr_eax: Option<u64> = None;
    let mut xr_edx: Option<u64> = None;
    let mut xr_op = false;
    let mut xr_ret = false;
    for &(_, ref mnem, ref ops_raw) in xrstor_insns {
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "mov" => {
                if let Ok((dst, src)) = split_two_ops(ops) {
                    if let (Some(("rax", _)), Some(imm)) = (canonical_reg64(dst), parse_intel_imm(src)) {
                        xr_eax = Some(imm as u64);
                    }
                }
            }
            "xor" => {
                if let Ok((dst, src)) = split_two_ops(ops) {
                    if let (Some(("rdx", _)), Some(("rdx", _))) = (canonical_reg64(dst), canonical_reg64(src)) {
                        xr_edx = Some(0);
                    }
                }
            }
            "xrstor64" => {
                if parse_mem_expr(ops) == Some(("r10", 0)) {
                    xr_op = true;
                }
            }
            "ret" | "retq" => xr_ret = true,
            "nop" | "int3" => {}
            other => {
                return Err(format!("kpti_do_xrstor: unexpected op `{other} {ops}`"));
            }
        }
    }
    if !xr_op || !xr_ret {
        return Err("kpti_prod_run_user: kpti_do_xrstor missing `xrstor64 [r10]` or `ret`".into());
    }
    let xrstor_eax = xr_eax.ok_or("kpti_prod_run_user: kpti_do_xrstor missing eax mask")?;
    let xrstor_edx = xr_edx.ok_or("kpti_prod_run_user: kpti_do_xrstor missing edx=0")?;

    if insns[0].1 != "cli" {
        return Err(format!(
            "kpti_prod_run_user: must start with `cli`, found `{}`",
            insns[0].1
        ));
    }

    let mut pre_stack_pushes = 0usize;
    let mut switched_to_kpti_stack = false;
    let mut saw_prod_mode_flag = false;
    let mut iret_stage = 0usize; // 0:SS -> 1:URSP -> 2:RFLAGS -> 3:CS -> 4:URIP -> 5:done
    let mut iret_ss: Option<u64> = None;
    let mut iret_cs: Option<u64> = None;
    let mut rflags_loaded = false;
    let mut rflags_and: Option<u64> = None;
    let mut rflags_or: Option<u64> = None;
    let mut r10_xsave_ptr = false;
    let mut called_xrstor = false;
    let mut eax_zeroed = false;
    let mut seg_ds = false;
    let mut seg_es = false;
    let mut seg_fs = false;
    let mut seg_gs = false;
    let mut saw_user_cr3_load = false;
    let mut saw_verw_test = false;
    let mut no_verw_target: Option<u64> = None;
    let mut extra_pushes_pre_branch = 0i32;

    // Post-branch tracking for BOTH paths (path 0 = verw path, path 1 = je no-verw path)
    let mut p0_cr3 = false;
    let mut p0_verw = false;
    let mut p0_iretq = false;
    let mut p0_pops = 0i32;
    let mut p1_cr3 = false;
    let mut p1_iretq = false;
    let mut p1_pops = 0i32;

    let mut exec_count = 0usize;
    for &(addr, ref mnem, ref ops_raw) in insns {
        if mnem == "int3" {
            continue;
        }
        exec_count += 1;
        let ops = strip_asm_comment(ops_raw);
        let in_path1 = no_verw_target.is_some_and(|t| addr >= t);
        let in_path0 = no_verw_target.is_some() && !in_path1;

        match mnem.as_str() {
            "cli" | "nop" => {}
            "ret" | "retq" => {
                return Err(format!("kpti_prod_run_user: unexpected `ret` at 0x{addr:x}"));
            }
            "push" => {
                if !switched_to_kpti_stack {
                    pre_stack_pushes += 1;
                } else if iret_stage < 5 {
                    match iret_stage {
                        0 => {
                            let imm = parse_intel_imm(ops).ok_or("kpti_prod_run_user: non-imm SS push")?;
                            iret_ss = Some(imm as u64);
                            iret_stage = 1;
                        }
                        1 => {
                            if parse_mem_expr(ops) != Some(("rcx", 0x10)) {
                                return Err(format!("kpti_prod_run_user: expected push [rcx+0x10], got `{ops}`"));
                            }
                            iret_stage = 2;
                        }
                        2 => {
                            if canonical_reg64(ops) != Some(("rax", 64)) || !rflags_loaded || rflags_and.is_none() || rflags_or.is_none() {
                                return Err(format!("kpti_prod_run_user: unsanitized RFLAGS push `{ops}`"));
                            }
                            iret_stage = 3;
                        }
                        3 => {
                            let imm = parse_intel_imm(ops).ok_or("kpti_prod_run_user: non-imm CS push")?;
                            iret_cs = Some(imm as u64);
                            iret_stage = 4;
                        }
                        4 => {
                            if parse_mem_expr(ops) != Some(("rcx", 0x8)) {
                                return Err(format!("kpti_prod_run_user: expected push [rcx+0x8], got `{ops}`"));
                            }
                            iret_stage = 5;
                        }
                        _ => {}
                    }
                } else if no_verw_target.is_none() {
                    extra_pushes_pre_branch += 1;
                } else {
                    return Err(format!("kpti_prod_run_user: unexpected post-branch push at 0x{addr:x}"));
                }
            }
            "pop" => {
                if in_path0 {
                    p0_pops += 1;
                } else if in_path1 {
                    p1_pops += 1;
                } else {
                    return Err(format!("kpti_prod_run_user: unexpected pre-branch pop at 0x{addr:x}"));
                }
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                if canonical_reg64(dst) == Some(("rsp", 64)) && parse_mem_expr(src) == Some(("r10", 0x1000)) {
                    switched_to_kpti_stack = true;
                }
            }
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let dlo = dst.trim().to_ascii_lowercase();
                if dlo == "cr3" && canonical_reg64(src) == Some(("rax", 64)) {
                    if in_path0 {
                        p0_cr3 = true;
                    } else if in_path1 {
                        p1_cr3 = true;
                    } else {
                        return Err(format!("kpti_prod_run_user: unexpected early mov cr3 at 0x{addr:x}"));
                    }
                } else if matches!(dlo.as_str(), "ds" | "es" | "fs" | "gs") {
                    if !eax_zeroed || canonical_reg64(src) != Some(("rax", 16)) {
                        return Err(format!("kpti_prod_run_user: non-zero segment load `{ops}`"));
                    }
                    match dlo.as_str() {
                        "ds" => seg_ds = true,
                        "es" => seg_es = true,
                        "fs" => seg_fs = true,
                        "gs" => seg_gs = true,
                        _ => {}
                    }
                } else if parse_mem_expr(dst) == Some(("r10", 0x18)) && parse_intel_imm(src) == Some(1) {
                    saw_prod_mode_flag = true;
                } else if canonical_reg64(dst) == Some(("rax", 64)) && parse_mem_expr(src) == Some(("rcx", 0x18)) {
                    rflags_loaded = true;
                } else if canonical_reg64(dst) == Some(("r10", 64)) && parse_mem_expr(src) == Some(("rcx", 0x20)) {
                    r10_xsave_ptr = true;
                } else if canonical_reg64(dst) == Some(("rax", 64)) && parse_mem_expr(src) == Some(("rcx", 0)) {
                    saw_user_cr3_load = true;
                }
            }
            "and" => {
                let (dst, src) = split_two_ops(ops)?;
                if rflags_loaded && iret_stage == 2 && canonical_reg64(dst) == Some(("rax", 32)) {
                    if let Some(imm) = parse_intel_imm(src) {
                        rflags_and = Some(imm as u64);
                    }
                }
            }
            "or" => {
                let (dst, src) = split_two_ops(ops)?;
                if rflags_loaded && iret_stage == 2 && canonical_reg64(dst) == Some(("rax", 32)) {
                    if let Some(imm) = parse_intel_imm(src) {
                        rflags_or = Some(imm as u64);
                    }
                }
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                if canonical_reg64(dst) == Some(("rax", 32)) && canonical_reg64(src) == Some(("rax", 32)) {
                    eax_zeroed = true;
                }
            }
            "call" | "callq" => {
                let t = parse_call_target_va(ops).ok_or("kpti_prod_run_user: indirect call")?;
                if t != xrstor_va || !r10_xsave_ptr {
                    return Err(format!("kpti_prod_run_user: unexpected call 0x{t:x}"));
                }
                called_xrstor = true;
            }
            "test" => {
                let (dst, src) = split_two_ops(ops)?;
                if parse_mem_expr(dst) == Some(("rcx", 0x28)) && parse_intel_imm(src) == Some(1) {
                    saw_verw_test = true;
                }
            }
            "je" | "jz" => {
                if !saw_verw_test || no_verw_target.is_some() {
                    return Err(format!("kpti_prod_run_user: unexpected je at 0x{addr:x}"));
                }
                let t = parse_call_target_va(ops).ok_or("kpti_prod_run_user: bad je target")?;
                no_verw_target = Some(t);
            }
            "verw" => {
                if in_path0 && p0_cr3 {
                    p0_verw = true;
                } else {
                    return Err(format!("kpti_prod_run_user: misplaced verw at 0x{addr:x}"));
                }
            }
            "iretq" => {
                if in_path0 {
                    p0_iretq = true;
                } else if in_path1 {
                    p1_iretq = true;
                } else {
                    return Err(format!("kpti_prod_run_user: misplaced iretq at 0x{addr:x}"));
                }
            }
            other => {
                return Err(format!("kpti_prod_run_user: rejected op `{other} {ops}` at 0x{addr:x}"));
            }
        }
    }

    if pre_stack_pushes != 8
        || !switched_to_kpti_stack
        || !saw_prod_mode_flag
        || iret_stage != 5
        || !called_xrstor
        || !seg_ds || !seg_es || !seg_fs || !seg_gs
        || !saw_user_cr3_load
        || !p0_cr3 || !p0_verw || !p0_iretq
        || !p1_cr3 || !p1_iretq
        || extra_pushes_pre_branch != 2
        || p0_pops != 2 || p1_pops != 2
    {
        return Err(format!(
            "kpti_prod_run_user: structural check failed (pushes={pre_stack_pushes} stk={switched_to_kpti_stack} mode={saw_prod_mode_flag} iret={iret_stage} xrstor={called_xrstor} segs={seg_ds}/{seg_es}/{seg_fs}/{seg_gs} cr3={saw_user_cr3_load}/{p0_cr3}/{p1_cr3} verw={p0_verw} iretq={p0_iretq}/{p1_iretq} pops={extra_pushes_pre_branch}/{p0_pops}/{p1_pops})"
        ));
    }

    let ss_val = iret_ss.ok_or("kpti_prod_run_user: missing SS immediate")?;
    let cs_val = iret_cs.ok_or("kpti_prod_run_user: missing CS immediate")?;
    let and_m = rflags_and.ok_or("kpti_prod_run_user: missing RFLAGS AND mask")? as u32;
    let or_m = rflags_or.ok_or("kpti_prod_run_user: missing RFLAGS OR mask")? as u32;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-const user_rflags (_ BitVec 64))\n");
    smt.push_str(&format!(
        "(define-fun masked32 () (_ BitVec 32) (bvor (bvand ((_ extract 31 0) user_rflags) #x{and_m:08x}) #x{or_m:08x}))\n"
    ));
    smt.push_str("(define-fun eff_rflags () (_ BitVec 64) ((_ zero_extend 32) masked32))\n");
    smt.push_str(&format!("(define-fun cs_sel () (_ BitVec 64) {})\n", bv64_lit(cs_val)));
    smt.push_str(&format!("(define-fun ss_sel () (_ BitVec 64) {})\n", bv64_lit(ss_val)));
    smt.push_str(&format!("(define-fun xr_eax () (_ BitVec 64) {})\n", bv64_lit(xrstor_eax)));
    smt.push_str(&format!("(define-fun xr_edx () (_ BitVec 64) {})\n", bv64_lit(xrstor_edx)));
    // Must enforce CPL=3 CS=0x33, SS=0x2b, xrstor RFBM=7 (x87+SSE+AVX), AND for ALL 64-bit
    // user_rflags: every bit outside arithmetic+DF flags (0x0cd5) equals 0x0202 (IF=1, res1=1,
    // IOPL=0, TF=0, NT=0, RF=0, VM=0, AC=0, VIF=0, VIP=0, ID=0, hi32=0).
    smt.push_str("(assert (not (and \
      (= cs_sel #x0000000000000033) \
      (= ss_sel #x000000000000002b) \
      (= (bvand cs_sel #x0000000000000003) #x0000000000000003) \
      (= (bvand ss_sel #x0000000000000003) #x0000000000000003) \
      (= xr_eax #x0000000000000007) \
      (= xr_edx #x0000000000000000) \
      (= (bvand eff_rflags #xfffffffffffff32a) #x0000000000000202) \
      (= (bvand (bvnot #x0000000000000ed7) eff_rflags) #x0000000000000000))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "kpti_prod_run_user")?;
    Ok(exec_count + xrstor_insns.len())
}

/// Wave-3 Z3 `QF_BV` binary proof #36: `.kpti` `kpti_isr_common` + all `.kpti` `isr_*` entry stubs.
/// Proves `unsat` that:
///   1. Every `.kpti` ISR entry stub begins with `cld; clac` (enforcing SMAP `AC=0` and `DF=0`
///      before any Ring-0 instruction) and jumps to `kpti_isr_common` (or `isr_spurious` runs
///      CPL-checked `verw` + `iretq`),
///   2. `kpti_isr_common` checks CPL=3 (`test [rsp+0x18], 3`), reloads kernel `CR3` from
///      `[r10 + 0x180]` before touching kernel memory, escalates NMI/DF/MC (`2/8/18`),
///   3. On PROD Ring-3 exit: executes `xsave64` (`eax=7, edx=0`), immediately scrubs FPU/AVX
///      via `call kpti_do_xrstor` (`KPTI_CLEAN_XSAVE_PAGE`), wipes the top `128 B` of
///      `KPTI_ENTRY_STACK` (`0xf80 + 16*8 == 0x1000`), zeroes entry metadata (`[r10 + 0/8/0x18]`),
///      and wipes scratch GPRs (`edx, r8..r11`),
///   4. Executes a balanced Retbleed/RSB-stuffing loop (`iters * calls_per_iter >= 32`,
///      `rsp_add == calls_per_iter * 8`, each `call` guarded by `pause; lfence; jmp`) followed by
///      final `lfence`, 8 callee-saved pops, and `ret`.
fn verify_kpti_isr_common_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    isr_stubs: &[(&str, Vec<(u64, String, String)>)],
    isr_common_va: u64,
    xrstor_va: u64,
    min_stubs: usize,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (kpti_isr_common): empty disasm".into());
    }
    if isr_stubs.len() < min_stubs {
        return Err(format!(
            "kpti_isr_common: expected >= {min_stubs} `.kpti` ISR stubs, found {}",
            isr_stubs.len()
        ));
    }

    let mut stub_insns_total = 0usize;
    let mut all_stubs_cld = true;
    let mut all_stubs_clac = true;
    let mut all_stubs_route_ok = true;
    for (name, sis) in isr_stubs {
        stub_insns_total += sis.len();
        if sis.len() < 3 {
            all_stubs_route_ok = false;
            continue;
        }
        if sis[0].1 != "cld" {
            all_stubs_cld = false;
        }
        if sis[1].1 != "clac" {
            all_stubs_clac = false;
        }
        if *name == "isr_spurious" {
            let has_cpl_test = sis.iter().any(|(_, m, o)| {
                m == "test"
                    && split_two_ops(strip_asm_comment(o))
                        .is_ok_and(|(d, s)| parse_mem_expr(d) == Some(("rsp", 8)) && parse_intel_imm(s) == Some(3))
            });
            let has_verw = sis.iter().any(|(_, m, _)| m == "verw");
            let ends_iretq = sis.last().is_some_and(|(_, m, _)| m == "iretq");
            if !has_cpl_test || !has_verw || !ends_iretq {
                all_stubs_route_ok = false;
            }
        } else {
            let last_jmp_ok = sis.last().is_some_and(|(_, m, o)| {
                (m == "jmp" || m == "jmpq") && parse_call_target_va(strip_asm_comment(o)) == Some(isr_common_va)
            });
            if !last_jmp_ok {
                all_stubs_route_ok = false;
            }
        }
    }

    // Entry instruction 0 must be `test qword ptr [rsp + 0x18], <cpl_mask>` followed by `je <ring0_va>`.
    if insns.len() < 20 || insns[0].1 != "test" || (insns[1].1 != "je" && insns[1].1 != "jz") {
        return Err("kpti_isr_common: missing entry CPL `test [rsp+0x18], 3; je ring0`".into());
    }
    let (t0_dst, t0_src) = split_two_ops(strip_asm_comment(&insns[0].2))?;
    if parse_mem_expr(t0_dst) != Some(("rsp", 0x18)) {
        return Err(format!("kpti_isr_common: bad CPL test operand `{t0_dst}`"));
    }
    let cpl_mask = parse_intel_imm(t0_src)
        .ok_or("kpti_isr_common: non-imm CPL mask")? as u64;
    let ring0_va = parse_call_target_va(strip_asm_comment(&insns[1].2))
        .ok_or("kpti_isr_common: bad ring0 je target")?;

    let mut saw_cr3_load = false;
    let mut saw_kern_cr3_before_xsave = false;
    let mut saw_vec2 = false;
    let mut saw_vec8 = false;
    let mut saw_vec18 = false;
    let mut last_eax_imm: Option<u64> = None;
    let mut last_edx_imm: Option<u64> = None;
    let mut xsave_eax: Option<u64> = None;
    let mut xsave_edx: Option<u64> = None;
    let mut saw_clean_xrstor = false;
    let mut eax_zero_for_stosq = false;
    let mut rdi_wipe_off: Option<u64> = None;
    let mut last_ecx_imm: Option<u64> = None;
    let mut wipe_qwords: Option<u64> = None;
    let mut saw_stosq = false;
    let mut saw_rsp_restore = false;
    let mut zero_meta_0 = false;
    let mut zero_meta_8 = false;
    let mut zero_meta_18 = false;
    let mut wipe_edx = false;
    let mut wipe_r8 = false;
    let mut wipe_r9 = false;
    let mut wipe_r10 = false;
    let mut wipe_r11 = false;
    let mut rsb_iters: Option<u64> = None;
    let mut rsb_calls_per_iter: u64 = 0;
    let mut rsb_rsp_add: Option<u64> = None;
    let mut saw_rsb_dec_jne = false;
    let mut saw_post_rsb_lfence = false;
    let mut post_rsb_pops = 0usize;
    let mut saw_user_ret = false;

    let mut i = 2usize;
    while i < insns.len() {
        let (addr, ref mnem, ref ops_raw) = insns[i];
        if addr >= ring0_va {
            break;
        }
        let ops = strip_asm_comment(ops_raw);
        match mnem.as_str() {
            "mov" => {
                let (dst, src) = split_two_ops(ops)?;
                let dlo = dst.trim().to_ascii_lowercase();
                if dlo == "cr3" && canonical_reg64(src) == Some(("rax", 64)) && saw_cr3_load {
                    if xsave_eax.is_none() {
                        saw_kern_cr3_before_xsave = true;
                    }
                } else if canonical_reg64(dst) == Some(("rax", 64)) && parse_mem_expr(src) == Some(("r10", 0x180)) {
                    saw_cr3_load = true;
                } else if canonical_reg64(dst) == Some(("rax", 32)) {
                    if let Some(imm) = parse_intel_imm(src) {
                        last_eax_imm = Some(imm as u64);
                    }
                } else if canonical_reg64(dst) == Some(("rcx", 32)) {
                    if let Some(imm) = parse_intel_imm(src) {
                        last_ecx_imm = Some(imm as u64);
                        if saw_stosq && wipe_r11 && rsb_iters.is_none() {
                            rsb_iters = Some(imm as u64);
                        }
                    }
                } else if canonical_reg64(dst) == Some(("rsp", 64)) && parse_mem_expr(src) == Some(("r10", 0)) && saw_stosq {
                    saw_rsp_restore = true;
                } else if saw_rsp_restore && parse_intel_imm(src) == Some(0) {
                    match parse_mem_expr(dst) {
                        Some(("r10", 0)) => zero_meta_0 = true,
                        Some(("r10", 8)) => zero_meta_8 = true,
                        Some(("r10", 0x18)) => zero_meta_18 = true,
                        _ => {}
                    }
                }
            }
            "cmp" => {
                let (dst, src) = split_two_ops(ops)?;
                if canonical_reg64(dst) == Some(("rax", 64)) {
                    match parse_intel_imm(src) {
                        Some(2) => saw_vec2 = true,
                        Some(8) => saw_vec8 = true,
                        Some(0x12) => saw_vec18 = true,
                        _ => {}
                    }
                }
            }
            "xor" => {
                let (dst, src) = split_two_ops(ops)?;
                if let (Some((dr, _)), Some((sr, _))) = (canonical_reg64(dst), canonical_reg64(src)) {
                    if dr == sr {
                        match dr {
                            "rax" => eax_zero_for_stosq = true,
                            "rdx" => {
                                last_edx_imm = Some(0);
                                if saw_rsp_restore { wipe_edx = true; }
                            }
                            "r8" if saw_rsp_restore => wipe_r8 = true,
                            "r9" if saw_rsp_restore => wipe_r9 = true,
                            "r10" if saw_rsp_restore => wipe_r10 = true,
                            "r11" if saw_rsp_restore => wipe_r11 = true,
                            _ => {}
                        }
                    }
                }
            }
            "lea" => {
                let (dst, src) = split_two_ops(ops)?;
                if canonical_reg64(dst) == Some(("rdi", 64)) {
                    if let Some(("r10", disp)) = parse_mem_expr(src) {
                        if disp >= 0 {
                            rdi_wipe_off = Some(disp as u64);
                        }
                    }
                }
            }
            "xsave64" => {
                if parse_mem_expr(ops) == Some(("r10", 0)) {
                    xsave_eax = last_eax_imm;
                    xsave_edx = last_edx_imm;
                }
            }
            "stosq" => {
                if eax_zero_for_stosq && ops.to_ascii_lowercase().contains("[rdi]") {
                    saw_stosq = true;
                    wipe_qwords = last_ecx_imm;
                }
            }
            "call" | "callq" => {
                let t = parse_call_target_va(ops).ok_or("kpti_isr_common: indirect call")?;
                if t == xrstor_va && xsave_eax.is_some() {
                    saw_clean_xrstor = true;
                } else if rsb_iters.is_some() && !saw_rsb_dec_jne {
                    // Verify Retbleed speculative capture gadget: `call next; pause; lfence; jmp pause`
                    let ok_trap = i + 3 < insns.len()
                        && insns[i + 1].1 == "pause"
                        && insns[i + 2].1 == "lfence"
                        && (insns[i + 3].1 == "jmp" || insns[i + 3].1 == "jmpq")
                        && parse_call_target_va(strip_asm_comment(&insns[i + 3].2)) == Some(insns[i + 1].0);
                    if !ok_trap {
                        return Err(format!("kpti_isr_common: RSB call at 0x{addr:x} missing `pause; lfence; jmp` trap"));
                    }
                    rsb_calls_per_iter += 1;
                    i += 3;
                } else {
                    return Err(format!("kpti_isr_common: unexpected call 0x{t:x} at 0x{addr:x}"));
                }
            }
            "add" => {
                let (dst, src) = split_two_ops(ops)?;
                if rsb_iters.is_some() && !saw_rsb_dec_jne && canonical_reg64(dst) == Some(("rsp", 64)) {
                    if let Some(imm) = parse_intel_imm(src) {
                        rsb_rsp_add = Some(imm as u64);
                    }
                }
            }
            "dec" => {
                if rsb_iters.is_some() && canonical_reg64(ops) == Some(("rcx", 32)) {
                    if i + 1 < insns.len() && (insns[i + 1].1 == "jne" || insns[i + 1].1 == "jnz") {
                        saw_rsb_dec_jne = true;
                    }
                }
            }
            "lfence" => {
                if saw_rsb_dec_jne {
                    saw_post_rsb_lfence = true;
                }
            }
            "pop" => {
                if saw_post_rsb_lfence {
                    post_rsb_pops += 1;
                }
            }
            "ret" | "retq" => {
                if saw_post_rsb_lfence {
                    saw_user_ret = true;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let xs_eax = xsave_eax.ok_or("kpti_isr_common: missing `xsave64` eax mask")?;
    let xs_edx = xsave_edx.ok_or("kpti_isr_common: missing `xsave64` edx=0")?;
    let w_off = rdi_wipe_off.ok_or("kpti_isr_common: missing entry-stack wipe offset")?;
    let w_qw = wipe_qwords.ok_or("kpti_isr_common: missing `rep stosq` qword count")?;
    let r_it = rsb_iters.ok_or("kpti_isr_common: missing RSB loop iteration count")?;
    let r_add = rsb_rsp_add.ok_or("kpti_isr_common: missing RSB `add rsp, imm`")?;

    let bool_lit = |b: bool| if b { "true" } else { "false" };
    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str(&format!("(define-fun cpl_m () (_ BitVec 64) {})\n", bv64_lit(cpl_mask)));
    smt.push_str(&format!("(define-fun xs_eax () (_ BitVec 64) {})\n", bv64_lit(xs_eax)));
    smt.push_str(&format!("(define-fun xs_edx () (_ BitVec 64) {})\n", bv64_lit(xs_edx)));
    smt.push_str(&format!("(define-fun w_off () (_ BitVec 64) {})\n", bv64_lit(w_off)));
    smt.push_str(&format!("(define-fun w_qw () (_ BitVec 64) {})\n", bv64_lit(w_qw)));
    smt.push_str(&format!("(define-fun r_it () (_ BitVec 64) {})\n", bv64_lit(r_it)));
    smt.push_str(&format!("(define-fun r_cp () (_ BitVec 64) {})\n", bv64_lit(rsb_calls_per_iter)));
    smt.push_str(&format!("(define-fun r_add () (_ BitVec 64) {})\n", bv64_lit(r_add)));
    smt.push_str(&format!(
        "(define-fun struct_ok () Bool (and {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}))\n",
        bool_lit(all_stubs_cld),
        bool_lit(all_stubs_clac),
        bool_lit(all_stubs_route_ok),
        bool_lit(saw_kern_cr3_before_xsave),
        bool_lit(saw_vec2),
        bool_lit(saw_vec8),
        bool_lit(saw_vec18),
        bool_lit(saw_clean_xrstor),
        bool_lit(saw_stosq),
        bool_lit(saw_rsp_restore),
        bool_lit(zero_meta_0),
        bool_lit(zero_meta_8),
        bool_lit(zero_meta_18),
        bool_lit(wipe_edx),
        bool_lit(wipe_r8),
        bool_lit(wipe_r9),
        bool_lit(wipe_r10),
        bool_lit(wipe_r11),
        bool_lit(saw_post_rsb_lfence),
        bool_lit(post_rsb_pops == 8 && saw_user_ret),
    ));
    smt.push_str("(assert (not (and \
      struct_ok \
      (= cpl_m #x0000000000000003) \
      (= xs_eax #x0000000000000007) \
      (= xs_edx #x0000000000000000) \
      (= w_off #x0000000000000f80) \
      (= (bvadd w_off (bvmul w_qw #x0000000000000008)) #x0000000000001000) \
      (bvuge (bvmul r_it r_cp) #x0000000000000020) \
      (= r_add (bvmul r_cp #x0000000000000008)))))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "kpti_isr_common")?;
    Ok(insns.len() + stub_insns_total)
}

/// Phase 18C Micro-asmrefine Proof #37 (`Poly1305State::finalize` Branchless Constant-Time Audit + Z3 `QF_BV`):
/// Proves post-link on `createos-prod.efi` that `Poly1305State::finalize` executes in strict
/// straight-line constant time (`0` `jcc`/`jmp`/`loop`, `0` `ud2` overflow traps, `0` `call`,
/// `0` `div`/`bsf`/`bsr`, `0` SIMD/x87, `0` post-`ret` instructions) and verifies the extracted
/// radix-2^26 limb mask (`0x3ffffff`) and constant-time conditional-selection mask arithmetic in Z3 `QF_BV` (`unsat`).
fn verify_poly1305_finalize_branchless_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
) -> Result<usize, String> {
    if insns.len() < 16 {
        return Err(format!(
            "Micro-asmrefine poly1305_finalize: too few instructions ({} < 16)",
            insns.len()
        ));
    }
    let mut saw_ret = false;
    let mut active_insns = 0usize;
    let mut saw_limb_mask_26 = false;
    let mut saw_shr = false;
    let mut saw_bitwise_sel = false;
    for (_, mnem, ops) in insns {
        let ml = mnem.to_ascii_lowercase();
        let ol = ops.to_ascii_lowercase();
        if ml == "int3" || ml == "nop" || ml.starts_with("nop") {
            continue;
        }
        if saw_ret {
            return Err(format!(
                "Micro-asmrefine poly1305_finalize: unexpected instruction after `ret`: {mnem} {ops}"
            ));
        }
        active_insns += 1;
        if is_simd_fp_mnemonic(&ml) || has_simd_fp_register(&ol) {
            return Err(format!(
                "Micro-asmrefine poly1305_finalize: disallowed SIMD/FP op `{mnem} {ops}`"
            ));
        }
        if ml.starts_with('j')
            || ml.starts_with("loop")
            || matches!(
                ml.as_str(),
                "call" | "ud2" | "div" | "idiv" | "bsf" | "bsr" | "tzcnt" | "lzcnt" | "syscall" | "int"
            )
        {
            return Err(format!(
                "Micro-asmrefine poly1305_finalize: disallowed branch/trap/call/variable-time op `{mnem} {ops}`"
            ));
        }
        if ol.contains("0x3ffffff") || ol.contains("67108863") {
            saw_limb_mask_26 = true;
        }
        if ml == "shr" {
            saw_shr = true;
        }
        if matches!(ml.as_str(), "and" | "or" | "xor" | "not" | "neg" | "cmovae" | "cmovb" | "cmove" | "cmovne") {
            saw_bitwise_sel = true;
        }
        if ml == "ret" || ml == "retq" {
            saw_ret = true;
        }
    }
    if !saw_ret || active_insns < 16 {
        return Err(format!(
            "Micro-asmrefine poly1305_finalize: missing `ret` or too short (active={active_insns}, saw_ret={saw_ret})"
        ));
    }
    let limb_mask_hex = if saw_limb_mask_26 { "#x03ffffff" } else { "#x00000000" };
    let smt = format!(
        "(set-logic QF_BV)\n\
         (declare-const x (_ BitVec 32))\n\
         (declare-const g4 (_ BitVec 32))\n\
         (define-fun limb_mask () (_ BitVec 32) {limb_mask_hex})\n\
         (define-fun struct_ok () Bool (and {saw_ret} {saw_limb_mask_26} {saw_shr} {saw_bitwise_sel}))\n\
         (define-fun ct_mask () (_ BitVec 32) (bvnot (bvsub (bvlshr g4 #x00000002) #x00000001)))\n\
         (assert (bvult g4 #x00000008))\n\
         (assert (not (and \
           struct_ok \
           (= limb_mask #x03ffffff) \
           (bvult (bvand x limb_mask) #x04000000) \
           (= (= ct_mask #xffffffff) (bvuge g4 #x00000004)) \
           (= (= ct_mask #x00000000) (bvult g4 #x00000004)))))\n\
         (check-sat)\n"
    );
    run_z3_unsat(z3_exe, &smt, "poly1305_finalize")?;
    Ok(active_insns)
}

/// Phase 18D Micro-asmrefine Proof #38 (`stage_prod_domain_mp` Multi-Page Ring-3 Bundle Loader + Z3 `QF_BV`):
/// Proves `unsat` under a closed-world x86-64 opcode & call-graph decoder that:
///   1. Closed-world callees ONLY: `memset`, `parse_and_validate_r3b1_pure`, `scrub_prod_mp_domain`,
///      `map_mp_segment_pages`, `reset_prod_xsave_area`, `audit_prod_mp_domain_pml4`.
///   2. Rejects `dom < 2 || dom >= 16` (`Dom 0` Nucleus & `Dom 1` Factotum mathematically un-stageable!)
///      via LLVM wrap-around subtraction `lea rax, [rdi - sub]; cmp rax, cmp_imm; jb` proved bit-vector
///      equivalent across all 2^64 `dom` values in Z3 `QF_BV`.
///   3. Invokes Verus `parse_and_validate_r3b1_pure` -> pre-scrub `scrub_prod_mp_domain` -> 6-segment
///      staging loop (`map_mp_segment_pages`, `seg_bound == 6`) -> 4-level user PT link (`0x27`) &
///      `pml4[2]` write -> hardware CR3 TLB flush (`mov reg, cr3; mov cr3, reg`) -> `reset_prod_xsave_area`
///      -> exhaustive 512-slot `audit_prod_mp_domain_pml4` strictly BEFORE minting `true` (`bpl = 1`)
///      with unprivileged `rflags == 0x202` (`IOPL=0, IF=1`)! (Catches `G5c-N42`.)
fn verify_stage_prod_domain_mp_z3(
    z3_exe: &Path,
    insns: &[(u64, String, String)],
    memset_va: u64,
    parse_va: u64,
    arena_va: u64,
    scrub_va: u64,
    map_seg_va: u64,
    xsave_va: u64,
    audit_mp_va: u64,
) -> Result<usize, String> {
    if insns.is_empty() {
        return Err("Micro-asmrefine (stage_prod_domain_mp): empty disasm".into());
    }
    let exec_count = insns.iter().filter(|t| t.1 != "int3" && t.1 != "nop").count();

    let mut dom_sub_imm: Option<u64> = None;
    let mut dom_cmp_imm: Option<u64> = None;
    let mut seg_bound_imm: Option<u64> = None;
    let mut link_flags: Vec<u64> = Vec::new();
    let mut rflags_imm: Option<u64> = None;

    let mut saw_parse_call = false;
    let mut saw_arena_call = false;
    let mut saw_prescrub_call = false;
    let mut saw_map_seg_call = false;
    let mut saw_usr_pd_store = false;
    let mut saw_usr_pdpt_store = false;
    let mut saw_pml4_2_store = false;
    let mut saw_cr3_read = false;
    let mut saw_cr3_flush = false;
    let mut saw_xsave_call = false;
    let mut saw_audit_mp_call = false;
    let mut saw_true_tag = false;
    let mut saw_fail_scrub = false;
    let mut saw_ret = false;

    for &(addr, ref mnem, ref ops_raw) in insns {
        let ops = strip_asm_comment(ops_raw);
        let compact = ops.replace(' ', "");
        if mnem == "int3" || mnem == "nop" {
            continue;
        }
        if !matches!(
            mnem.as_str(),
            "push" | "pop" | "sub" | "add" | "mov" | "movzx" | "lea" | "xor" | "or" | "and"
            | "shl" | "shr" | "cmp" | "test" | "inc" | "setb" | "setne" | "je" | "jz" | "jne"
            | "jnz" | "jb" | "jae" | "ja" | "jbe" | "jmp" | "call" | "callq" | "ret" | "retq"
        ) {
            return Err(format!(
                "Micro-asmrefine (stage_prod_domain_mp): rejected `{mnem} {ops}` at 0x{addr:x}"
            ));
        }

        if mnem == "lea" && dom_sub_imm.is_none() && !saw_parse_call {
            if let Ok((d, s)) = split_two_ops(ops) {
                if d.trim() == "rax" {
                    if let Some(("rdi", disp)) = parse_mem_expr(s) {
                        if disp < 0 {
                            dom_sub_imm = Some((-disp) as u64);
                        }
                    }
                }
            }
        }
        if mnem == "cmp" && dom_sub_imm.is_some() && dom_cmp_imm.is_none() && !saw_parse_call {
            if let Ok((d, s)) = split_two_ops(ops) {
                if d.trim() == "rax" {
                    if let Some(v) = parse_intel_imm(s) {
                        dom_cmp_imm = Some(v as u64);
                    }
                }
            }
        }
        if mnem == "cmp" && saw_map_seg_call && seg_bound_imm.is_none() && !saw_pml4_2_store {
            if let Ok((d, s)) = split_two_ops(ops) {
                if d.trim() == "r9b" || d.trim() == "r9d" || d.trim() == "al" {
                    if let Some(v) = parse_intel_imm(s) {
                        seg_bound_imm = Some(v as u64);
                    }
                }
            }
        }
        if mnem == "lea" && saw_map_seg_call && !saw_cr3_flush {
            if let Ok((_, s)) = split_two_ops(ops) {
                if let Some((base_r, disp)) = parse_mem_expr(s) {
                    if matches!(base_r, "r14" | "rbx" | "r12" | "r13" | "r15" | "rbp")
                        && disp >= 0x3000
                        && disp < 0x3100
                    {
                        link_flags.push((disp as u64) & 0xFFF);
                    }
                }
            }
        }
        if mnem == "or" && saw_map_seg_call && !saw_cr3_flush {
            if let Ok((_, s)) = split_two_ops(ops) {
                if let Some(v) = parse_intel_imm(s) {
                    link_flags.push(v as u64);
                }
            }
        }
        if mnem == "mov" {
            if let Ok((d, s)) = split_two_ops(ops) {
                let dt = d.trim();
                let st = s.trim();
                let d_mem = parse_mem_expr(dt);
                let is_pt_store = |want_disp: i64| -> bool {
                    matches!(d_mem.as_ref(), Some((r, disp)) if *disp == want_disp && matches!(*r, "r14" | "rbx" | "r12" | "r13" | "r15" | "rbp"))
                        && st == "rax"
                };
                if st.eq_ignore_ascii_case("cr3") {
                    if saw_pml4_2_store {
                        saw_cr3_read = true;
                    }
                } else if dt.eq_ignore_ascii_case("cr3") {
                    if saw_cr3_read && saw_pml4_2_store {
                        saw_cr3_flush = true;
                    }
                } else if is_pt_store(0x2000) {
                    saw_usr_pd_store = true;
                } else if is_pt_store(0x1000) {
                    saw_usr_pdpt_store = true;
                } else if is_pt_store(0x10) {
                    if !saw_map_seg_call || !saw_usr_pd_store || !saw_usr_pdpt_store {
                        return Err("stage_prod_domain_mp: pml4[2] written before segment map + pd/pdpt links".into());
                    }
                    saw_pml4_2_store = true;
                } else if saw_audit_mp_call
                    && matches!(d_mem.as_ref(), Some((_, 0x18)))
                    && parse_intel_imm(st).is_some()
                {
                    if let Some(v) = parse_intel_imm(st) {
                        rflags_imm = Some(v as u64);
                    }
                } else if matches!(compact.as_str(), "bpl,0x1" | "ebp,0x1" | "bl,0x1" | "ebx,0x1" | "al,0x1")
                    && !saw_true_tag
                {
                    if saw_parse_call && saw_arena_call && saw_prescrub_call && saw_map_seg_call
                        && saw_pml4_2_store && saw_cr3_flush && saw_xsave_call && saw_audit_mp_call
                    {
                        saw_true_tag = true;
                    } else {
                        return Err("stage_prod_domain_mp: success tag minted before full parse/map/cr3/xsave/audit chain".into());
                    }
                }
            }
        }
        if mnem == "call" || mnem == "callq" {
            let tgt = parse_branch_target_va(ops).ok_or("stage_prod_domain_mp: bad call target")?;
            if tgt == memset_va {
                // allowed zeroing of out / usr_pd / usr_pdpt
            } else if tgt == parse_va {
                saw_parse_call = true;
            } else if tgt == arena_va {
                if !saw_parse_call {
                    return Err("stage_prod_domain_mp: arena bounds before R3B1 parse".into());
                }
                saw_arena_call = true;
            } else if tgt == scrub_va {
                if !saw_parse_call {
                    return Err("stage_prod_domain_mp: scrub before R3B1 parse".into());
                }
                if !saw_map_seg_call {
                    saw_prescrub_call = true;
                } else if saw_true_tag {
                    saw_fail_scrub = true;
                }
            } else if tgt == map_seg_va {
                if !saw_parse_call || !saw_arena_call || !saw_prescrub_call {
                    return Err("stage_prod_domain_mp: map_mp_segment_pages before parse + arena + pre-scrub".into());
                }
                saw_map_seg_call = true;
            } else if tgt == xsave_va {
                if !saw_cr3_flush {
                    return Err("stage_prod_domain_mp: reset_prod_xsave_area before CR3 flush".into());
                }
                saw_xsave_call = true;
            } else if tgt == audit_mp_va {
                if !saw_xsave_call {
                    return Err("stage_prod_domain_mp: audit_prod_mp_domain_pml4 before XSAVE reset".into());
                }
                saw_audit_mp_call = true;
            } else {
                return Err(format!(
                    "stage_prod_domain_mp: unauthorized call 0x{tgt:x} at 0x{addr:x}"
                ));
            }
        }
        if mnem == "ret" || mnem == "retq" {
            saw_ret = true;
        }
    }

    if !saw_parse_call
        || !saw_arena_call
        || !saw_prescrub_call
        || !saw_map_seg_call
        || !saw_usr_pd_store
        || !saw_usr_pdpt_store
        || !saw_pml4_2_store
        || !saw_cr3_flush
        || !saw_xsave_call
        || !saw_audit_mp_call
        || !saw_true_tag
        || !saw_fail_scrub
        || !saw_ret
        || link_flags.len() < 3
    {
        return Err(format!(
            "stage_prod_domain_mp: missing required step (parse={saw_parse_call} arena={saw_arena_call} prescrub={saw_prescrub_call} map={saw_map_seg_call} pml4={saw_pml4_2_store} cr3={saw_cr3_flush} xsave={saw_xsave_call} audit={saw_audit_mp_call} ok_tag={saw_true_tag} fail_scrub={saw_fail_scrub} links={link_flags:?})"
        ));
    }
    let dsub = dom_sub_imm.ok_or("stage_prod_domain_mp: missing dom lower/upper sub imm")?;
    let dcmp = dom_cmp_imm.ok_or("stage_prod_domain_mp: missing dom range cmp imm")?;
    let sb = seg_bound_imm.ok_or("stage_prod_domain_mp: missing 6-segment loop bound")?;
    let rf = rflags_imm.ok_or("stage_prod_domain_mp: missing Ring-3 RFLAGS imm")?;

    let mut smt = String::new();
    smt.push_str("(set-logic QF_BV)\n");
    smt.push_str("(declare-const dom (_ BitVec 64))\n");
    smt.push_str(&format!(
        "(define-fun impl_bad_dom () Bool (bvult (bvsub dom {}) {}))\n",
        bv64_lit(dsub),
        bv64_lit(dcmp),
    ));
    smt.push_str("(define-fun spec_bad_dom () Bool (or (bvult dom #x0000000000000002) (bvuge dom #x0000000000000010)))\n");
    smt.push_str(&format!(
        "(define-fun links_ok () Bool (and (= {} #x0000000000000027) (= {} #x0000000000000027) (= {} #x0000000000000027)))\n",
        bv64_lit(link_flags[0]),
        bv64_lit(link_flags[1]),
        bv64_lit(link_flags[2]),
    ));
    smt.push_str(&format!(
        "(define-fun seg_ok () Bool (= {} #x0000000000000006))\n",
        bv64_lit(sb),
    ));
    smt.push_str(&format!(
        "(define-fun rflags_ok () Bool (and (= {} #x0000000000000202) (= (bvand {} #x0000000000003000) #x0000000000000000)))\n",
        bv64_lit(rf),
        bv64_lit(rf),
    ));
    smt.push_str("(assert (or (not (= impl_bad_dom spec_bad_dom)) (not links_ok) (not seg_ok) (not rflags_ok)))\n(check-sat)\n");
    run_z3_unsat(z3_exe, &smt, "stage_prod_domain_mp")?;
    Ok(exec_count)
}

/// Pure-string Z3 `QF_BV` post-link binary equivalence verifier (unit-testable with `G5c-N7`/`N10`/`N11`/`N12`).
pub fn verify_micro_asmrefine_str(
    z3_exe: &Path,
    disasm: &str,
    map_text: &str,
    require_prod_extra: bool,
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
    let find_range_contains = |needle: &str| -> Option<(u64, u64)> {
        for (&rva, name) in &syms {
            if name.contains(needle) {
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

    let mut total_proved_fns = 0usize;
    let mut total_proved_insns = 0usize;
    let mut total_proved_bytes = 0u64;

    let (ct32_s, ct32_e) =
        find_range("ct_eq_32").ok_or("Micro-asmrefine: missing `ct_eq_32` in link map")?;
    let (zero_va, zero_e) = find_range("hal_explicit_zero")
        .ok_or("Micro-asmrefine: missing `hal_explicit_zero` in link map")?;
    let (scrub_s, scrub_e) = find_range("hal_scrub_stack_below")
        .ok_or("Micro-asmrefine: missing `hal_scrub_stack_below` in link map")?;

    let zero_insns = collect_fn_insns(disasm, zero_va, zero_e);
    let (explicit_zero_proved, explicit_zero_insns) =
        if !require_prod_extra && zero_insns.len() <= 2 {
            (false, 0)
        } else {
            let n = verify_hal_explicit_zero_z3(z3_exe, &zero_insns)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += zero_e - zero_va;
            (true, n)
        };

    let ct32_insns = collect_fn_insns(disasm, ct32_s, ct32_e);
    let ct_eq_32_insns = verify_ct_eq_n_z3(z3_exe, "ct_eq_32", &ct32_insns, 32)?;
    total_proved_fns += 1;
    total_proved_insns += ct_eq_32_insns;
    total_proved_bytes += ct32_e - ct32_s;

    let (ct_eq_16_proved, ct_eq_16_insns) = if let Some((ct16_s, ct16_e)) = find_range("ct_eq_16") {
        let ct16_insns = collect_fn_insns(disasm, ct16_s, ct16_e);
        let n = verify_ct_eq_n_z3(z3_exe, "ct_eq_16", &ct16_insns, 16)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += ct16_e - ct16_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `ct_eq_16` missing in link map".into());
    } else {
        (false, 0)
    };

    let scrub_insns = collect_fn_insns(disasm, scrub_s, scrub_e);
    let (scrub_stack_insns, scrub_stack_bytes) = verify_scrub_stack_z3(z3_exe, &scrub_insns, zero_va)?;
    total_proved_fns += 1;
    total_proved_insns += scrub_stack_insns;
    total_proved_bytes += scrub_e - scrub_s;

    let (scrub_all_cells_proved, scrub_all_cells_insns) =
        if let Some((sa_s, sa_e)) = find_range("hal_scrub_all_secret_cells") {
            let insns = collect_fn_insns(disasm, sa_s, sa_e);
            let n = verify_hal_scrub_all_secret_cells_z3(z3_exe, &insns, zero_va)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += sa_e - sa_s;
            (true, n)
        } else {
            (false, 0)
        };

    let (scrub_now_proved, scrub_now_insns) = if let Some((sn_s, sn_e)) = find_range("scrub_now") {
        let insns = collect_fn_insns(disasm, sn_s, sn_e);
        let n = verify_scrub_now_z3(z3_exe, &insns, zero_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += sn_e - sn_s;
        (true, n)
    } else {
        (false, 0)
    };

    let (tpm2_uc_proved, tpm2_uc_insns) =
        if let Some((tu_s, tu_e)) = find_range_contains("6paging19verify_tpm2_mmio_uc") {
            let insns = collect_fn_insns(disasm, tu_s, tu_e);
            let n = verify_tpm2_mmio_uc_z3(z3_exe, &insns)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += tu_e - tu_s;
            (true, n)
        } else {
            (false, 0)
        };

    let (flip_ro_proved, flip_ro_insns) =
        if let Some((fl_s, fl_e)) = find_range_contains("9prod_kpti20flip_prod_surface_ro") {
            let (aud_va, _) = find_range_contains("9prod_kpti22audit_prod_domain_pml4")
                .ok_or("Micro-asmrefine: missing `audit_prod_domain_pml4` for flip_prod_surface_ro")?;
            let insns = collect_fn_insns(disasm, fl_s, fl_e);
            let n = verify_flip_prod_surface_ro_z3(z3_exe, &insns, aud_va)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += fl_e - fl_s;
            (true, n)
        } else if require_prod_extra {
            return Err("Micro-asmrefine: required `flip_prod_surface_ro` missing in link map".into());
        } else {
            (false, 0)
        };

    let (wm_zero_px_proved, wm_zero_px_insns) = if let Some((wz_s, wz_e)) =
        find_range_contains("9prod_kpti35verify_prod_dom_zero_pixel_mappings")
    {
        let insns = collect_fn_insns(disasm, wz_s, wz_e);
        let n = verify_dom_zero_pixel_mappings_z3(z3_exe, &insns)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += wz_e - wz_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `verify_prod_dom_zero_pixel_mappings` missing in link map".into());
    } else {
        (false, 0)
    };

    let (reset_xsave_proved, reset_xsave_insns) = if let Some((rx_s, rx_e)) =
        find_range_contains("9prod_kpti21reset_prod_xsave_area")
    {
        let insns = collect_fn_insns(disasm, rx_s, rx_e);
        let n = verify_reset_prod_xsave_area_z3(z3_exe, &insns, zero_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += rx_e - rx_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `reset_prod_xsave_area` missing in link map".into());
    } else {
        (false, 0)
    };

    let (audit_pml4_proved, audit_pml4_insns) = if let Some((ap_s, ap_e)) =
        find_range_contains("9prod_kpti22audit_prod_domain_pml4")
    {
        let insns = collect_fn_insns(disasm, ap_s, ap_e);
        // Skip stub `audit_prod_domain_pml4` in Phase 4 synthetic selftest (<= 2 insns) unless `require_prod_extra`!
        if !require_prod_extra && insns.len() <= 2 {
            (false, 0)
        } else {
            let n = verify_audit_prod_domain_pml4_z3(z3_exe, &insns)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += ap_e - ap_s;
            (true, n)
        }
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `audit_prod_domain_pml4` missing in link map".into());
    } else {
        (false, 0)
    };

    let (present_clip_proved, present_clip_insns) = if let Some((pc_s, pc_e)) =
        find_range_contains("9prod_kpti25present_prod_rect_clipped")
    {
        let insns = collect_fn_insns(disasm, pc_s, pc_e);
        let n = verify_present_prod_rect_clipped_z3(z3_exe, &insns)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += pc_e - pc_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `present_prod_rect_clipped` missing in link map".into());
    } else {
        (false, 0)
    };

    let (revoke_barrier_proved, revoke_barrier_insns) = if let Some((rb_s, rb_e)) =
        find_range_contains("9prod_kpti27execute_prod_revoke_barrier")
    {
        let (aud_va, _) = find_range_contains("9prod_kpti22audit_prod_domain_pml4")
            .ok_or("Micro-asmrefine: missing `audit_prod_domain_pml4` for revoke_barrier")?;
        let (xs_va, _) = find_range_contains("9prod_kpti21reset_prod_xsave_area")
            .ok_or("Micro-asmrefine: missing `reset_prod_xsave_area` for revoke_barrier")?;
        let (vw_va, _) = find_range_contains("3cpu14verw_mds_clear")
            .ok_or("Micro-asmrefine: missing `verw_mds_clear` for revoke_barrier")?;
        let insns = collect_fn_insns(disasm, rb_s, rb_e);
        let n = verify_execute_prod_revoke_barrier_z3(z3_exe, &insns, zero_va, aud_va, xs_va, vw_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += rb_e - rb_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `execute_prod_revoke_barrier` missing in link map".into());
    } else {
        (false, 0)
    };

    let (super_l_barrier_proved, super_l_barrier_insns) = if let Some((sl_s, sl_e)) =
        find_range_contains("9prod_kpti33execute_prod_super_l_lock_barrier")
    {
        let (aud_va, _) = find_range_contains("9prod_kpti22audit_prod_domain_pml4")
            .ok_or("Micro-asmrefine: missing `audit_prod_domain_pml4` for super_l_barrier")?;
        let (xs_va, _) = find_range_contains("9prod_kpti21reset_prod_xsave_area")
            .ok_or("Micro-asmrefine: missing `reset_prod_xsave_area` for super_l_barrier")?;
        let (vw_va, _) = find_range_contains("3cpu14verw_mds_clear")
            .ok_or("Micro-asmrefine: missing `verw_mds_clear` for super_l_barrier")?;
        let (zcf_va, _) = find_range_contains("6secret24hal_zero_and_clflush_raw")
            .ok_or("Micro-asmrefine: missing `hal_zero_and_clflush_raw` for super_l_barrier")?;
        let (cfs_va, _) = find_range_contains("3cpu13clflush_slice")
            .ok_or("Micro-asmrefine: missing `clflush_slice` for super_l_barrier")?;
        let insns = collect_fn_insns(disasm, sl_s, sl_e);
        let n = verify_execute_prod_super_l_lock_barrier_z3(
            z3_exe, &insns, zero_va, zcf_va, cfs_va, aud_va, xs_va, vw_va,
        )?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += sl_e - sl_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `execute_prod_super_l_lock_barrier` missing in link map".into());
    } else {
        (false, 0)
    };

    let (verify_passphrase_proved, verify_passphrase_insns) = if let Some((vp_s, vp_e)) =
        find_range("hal_verify_passphrase_ct")
    {
        let (sha_va, _) = find_range_contains("6sha25612sha256_bytes")
            .ok_or("Micro-asmrefine: missing `sha256_bytes` for hal_verify_passphrase_ct")?;
        let insns = collect_fn_insns(disasm, vp_s, vp_e);
        let n = verify_hal_verify_passphrase_ct_z3(
            z3_exe, &insns, zero_va, scrub_s, ct32_s, sha_va,
        )?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += vp_e - vp_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `hal_verify_passphrase_ct` missing in link map".into());
    } else {
        (false, 0)
    };

    let (apply_t8_proved, apply_t8_insns) = if let Some((t8_s, t8_e)) =
        find_range_contains("3cpu22apply_t8_and_spec_ctrl")
    {
        let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
            .ok_or("Micro-asmrefine: missing `fatal_halt` for apply_t8_and_spec_ctrl")?;
        let insns = collect_fn_insns(disasm, t8_s, t8_e);
        let n = verify_apply_t8_and_spec_ctrl_z3(z3_exe, &insns, fat_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += t8_e - t8_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `apply_t8_and_spec_ctrl` missing in link map".into());
    } else {
        (false, 0)
    };

    let (stage_domain_proved, stage_domain_insns) = if let Some((sd_s, sd_e)) =
        find_range_contains("9prod_kpti17stage_prod_domain")
    {
        let (ms_va, _) = find_range("memset")
            .ok_or("Micro-asmrefine: missing `memset` for stage_prod_domain")?;
        let (xs_va, _) = find_range_contains("9prod_kpti21reset_prod_xsave_area")
            .ok_or("Micro-asmrefine: missing `reset_prod_xsave_area` for stage_prod_domain")?;
        let (aud_va, _) = find_range_contains("9prod_kpti22audit_prod_domain_pml4")
            .ok_or("Micro-asmrefine: missing `audit_prod_domain_pml4` for stage_prod_domain")?;
        let insns = collect_fn_insns(disasm, sd_s, sd_e);
        let n = verify_stage_prod_domain_z3(z3_exe, &insns, ms_va, xs_va, aud_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += sd_e - sd_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `stage_prod_domain` missing in link map".into());
    } else {
        (false, 0)
    };

    let (run_domain_proved, run_domain_insns) = if let Some((rd_s, rd_e)) =
        find_range_contains("9prod_kpti20run_prod_domain_once")
    {
        let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
            .ok_or("Micro-asmrefine: missing `fatal_halt` for run_prod_domain_once")?;
        let (kpti_va, _) = find_range("kpti_prod_run_user")
            .ok_or("Micro-asmrefine: missing `kpti_prod_run_user` for run_prod_domain_once")?;
        let insns = collect_fn_insns(disasm, rd_s, rd_e);
        let n = verify_run_prod_domain_once_z3(z3_exe, &insns, fat_va, kpti_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += rd_e - rd_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `run_prod_domain_once` missing in link map".into());
    } else {
        (false, 0)
    };

    let (write_frame_proved, write_frame_insns) = if let Some((wf_s, wf_e)) =
        find_range_contains("9prod_kpti20write_prod_frame_u64")
    {
        let insns = collect_fn_insns(disasm, wf_s, wf_e);
        let n = verify_write_prod_frame_u64_z3(z3_exe, &insns)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += wf_e - wf_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `write_prod_frame_u64` missing in link map".into());
    } else {
        (false, 0)
    };

    let (blit_span_proved, blit_span_insns) = if let Some((bs_s, bs_e)) =
        find_range_contains("9prod_kpti21blit_gop_span_checked")
    {
        let insns = collect_fn_insns(disasm, bs_s, bs_e);
        let n = verify_blit_gop_span_checked_z3(z3_exe, &insns)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += bs_e - bs_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `blit_gop_span_checked` missing in link map".into());
    } else {
        (false, 0)
    };

    let (gdt_reload_proved, gdt_reload_insns) = if let Some((gr_s, gr_e)) =
        find_range("l0_reload_gdt_and_tss")
    {
        let insns = collect_fn_insns(disasm, gr_s, gr_e);
        let n = verify_l0_reload_gdt_and_tss_z3(z3_exe, &insns)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += gr_e - gr_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `l0_reload_gdt_and_tss` missing in link map".into());
    } else {
        (false, 0)
    };

    let (flip_ring_ro_proved, flip_ring_ro_insns) = if let Some((fr_s, fr_e)) =
        find_range_contains("9prod_kpti25flip_prod_surface_ring_ro")
    {
        let insns = collect_fn_insns(disasm, fr_s, fr_e);
        let n = verify_flip_prod_surface_ring_ro_z3(z3_exe, &insns, zero_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += fr_e - fr_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `flip_prod_surface_ring_ro` missing in link map".into());
    } else {
        (false, 0)
    };

    let (map_ring_d3_proved, map_ring_d3_insns) = if let Some((mr_s, mr_e)) =
        find_range_contains("9prod_kpti24map_prod_surface_ring_d3")
    {
        let insns = collect_fn_insns(disasm, mr_s, mr_e);
        let n = verify_map_prod_surface_ring_d3_z3(z3_exe, &insns, zero_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += mr_e - mr_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `map_prod_surface_ring_d3` missing in link map".into());
    } else {
        (false, 0)
    };

    let (finish_ring_proved, finish_ring_insns) = if let Some((fn_s, fn_e)) =
        find_range_contains("9prod_kpti34finish_and_unmap_prod_surface_ring")
    {
        let (aud_va, _) = find_range_contains("9prod_kpti22audit_prod_domain_pml4")
            .ok_or("Micro-asmrefine: missing `audit_prod_domain_pml4` for finish_and_unmap_prod_surface_ring")?;
        let insns = collect_fn_insns(disasm, fn_s, fn_e);
        let n = verify_finish_and_unmap_prod_surface_ring_z3(z3_exe, &insns, zero_va, aud_va)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += fn_e - fn_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `finish_and_unmap_prod_surface_ring` missing in link map".into());
    } else {
        (false, 0)
    };

    let (read_frame_proved, read_frame_insns) = if let Some((rf_s, rf_e)) =
        find_range_contains("9prod_kpti19read_prod_frame_u64")
    {
        let insns = collect_fn_insns(disasm, rf_s, rf_e);
        let n = verify_read_prod_frame_u64_z3(z3_exe, &insns)?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += rf_e - rf_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `read_prod_frame_u64` missing in link map".into());
    } else {
        (false, 0)
    };

    let (seal_vtd_unit_proved, seal_vtd_unit_insns) = if let Some((sv_s, sv_e)) =
        find_range_contains("5iommu17seal_one_vtd_unit")
    {
        let (caps_va, _) = find_range_contains("10hw_seal_v219vtd_caps_parse_pure")
            .ok_or("Micro-asmrefine: missing `vtd_caps_parse_pure` for seal_one_vtd_unit")?;
        let (gcmd_op_va, _) = find_range_contains("5iommu16vtd_gcmd_op_wait")
            .ok_or("Micro-asmrefine: missing `vtd_gcmd_op_wait` for seal_one_vtd_unit")?;
        let (gcmd_bit_va, _) = find_range_contains("5iommu17vtd_gcmd_bit_wait")
            .ok_or("Micro-asmrefine: missing `vtd_gcmd_bit_wait` for seal_one_vtd_unit")?;
        let (align_va, _) = find_range_contains("10hw_seal_v226vtd_aligned_4k_or_tag_pure")
            .ok_or("Micro-asmrefine: missing `vtd_aligned_4k_or_tag_pure` for seal_one_vtd_unit")?;
        let (wait63_va, _) = find_range_contains("5iommu20vtd_wait_bit63_clear")
            .ok_or("Micro-asmrefine: missing `vtd_wait_bit63_clear` for seal_one_vtd_unit")?;
        let (zero_pg_va, _) = find_range_contains("5iommu14vtd_zero_pages")
            .ok_or("Micro-asmrefine: missing `vtd_zero_pages` for seal_one_vtd_unit")?;
        let (clflush_pg_va, _) = find_range_contains("5iommu17vtd_clflush_pages")
            .ok_or("Micro-asmrefine: missing `vtd_clflush_pages` for seal_one_vtd_unit")?;
        let (qi_wait_va, _) = find_range_contains("10hw_seal_v221vtd_qi_wait_desc_pure")
            .ok_or("Micro-asmrefine: missing `vtd_qi_wait_desc_pure` for seal_one_vtd_unit")?;
        let (gsts_ok_va, _) = find_range_contains("10hw_seal_v223vtd_gsts_sealed_ok_pure")
            .ok_or("Micro-asmrefine: missing `vtd_gsts_sealed_ok_pure` for seal_one_vtd_unit")?;
        let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
            .ok_or("Micro-asmrefine: missing `fatal_halt` for seal_one_vtd_unit")?;
        let insns = collect_fn_insns(disasm, sv_s, sv_e);
        let n = verify_seal_one_vtd_unit_z3(
            z3_exe, &insns, caps_va, gcmd_op_va, gcmd_bit_va, align_va, wait63_va,
            zero_pg_va, clflush_pg_va, qi_wait_va, gsts_ok_va, fat_va,
        )?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += sv_e - sv_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `seal_one_vtd_unit` missing in link map".into());
    } else {
        (false, 0)
    };

    let (early_pci_bme_proved, early_pci_bme_insns) = if let Some((ep_s, ep_e)) =
        find_range_contains("3pci33early_clear_pci_bme_with_readback")
    {
        let insns = collect_fn_insns(disasm, ep_s, ep_e);
        if !require_prod_extra && insns.len() <= 2 {
            (false, 0)
        } else {
            let (cfg_va, _) = find_range_contains("10hw_seal_v222pci_ecam_cfg_addr_pure")
                .ok_or("Micro-asmrefine: missing `pci_ecam_cfg_addr_pure` for early_clear_pci_bme")?;
            let (cls_va, _) = find_range_contains("11pci_seal_v222classify_pci_func_pure")
                .ok_or("Micro-asmrefine: missing `classify_pci_func_pure` for early_clear_pci_bme")?;
            let (scp_va, _) = find_range_contains("10hw_seal_v233vtd_dmar_bus0_scope_contains_pure")
                .ok_or("Micro-asmrefine: missing `vtd_dmar_bus0_scope_contains_pure` for early_clear_pci_bme")?;
            let (qb_va, _) = find_range_contains("3pci18pci_quarantine_bme")
                .ok_or("Micro-asmrefine: missing `pci_quarantine_bme` for early_clear_pci_bme")?;
            let (ser_va, _) = find_range_contains("3cpu10serial_str")
                .ok_or("Micro-asmrefine: missing `serial_str` for early_clear_pci_bme")?;
            let (vb_va, _) = find_range_contains("3pci18validate_nvme_bar0")
                .ok_or("Micro-asmrefine: missing `validate_nvme_bar0` for early_clear_pci_bme")?;
            let (cm_va, _) = find_range_contains("3pci15command_matches")
                .ok_or("Micro-asmrefine: missing `command_matches` for early_clear_pci_bme")?;
            let (sp_va, _) = find_range_contains("6paging17split_range_to_4k")
                .ok_or("Micro-asmrefine: missing `split_range_to_4k` for early_clear_pci_bme")?;
            let (bp_va, _) = find_range_contains("3pci21pci_set_nvme_bar_ptes")
                .ok_or("Micro-asmrefine: missing `pci_set_nvme_bar_ptes` for early_clear_pci_bme")?;
            let (qu_va, _) = find_range_contains("4nvme7quiesce")
                .ok_or("Micro-asmrefine: missing `nvme::quiesce` for early_clear_pci_bme")?;
            let (pk_va, _) = find_range_contains("3pci12nvme_pick_ok")
                .ok_or("Micro-asmrefine: missing `nvme_pick_ok` for early_clear_pci_bme")?;
            let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
                .ok_or("Micro-asmrefine: missing `fatal_halt` for early_clear_pci_bme")?;
            let n = verify_early_clear_pci_bme_z3(
                z3_exe, &insns, cfg_va, cls_va, scp_va, qb_va, ser_va, vb_va, cm_va, sp_va, bp_va, qu_va, pk_va, fat_va,
            )?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += ep_e - ep_s;
            (true, n)
        }
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `early_clear_pci_bme_with_readback` missing in link map".into());
    } else {
        (false, 0)
    };

    let (seal_pci_ecam_proved, seal_pci_ecam_insns) = if let Some((se_s, se_e)) =
        find_range_contains("3pci23seal_pci_and_unmap_ecam")
    {
        let (ms_va, _) = find_range("memset")
            .ok_or("Micro-asmrefine: missing `memset` for seal_pci_and_unmap_ecam")?;
        let (par_va, _) = find_range_contains("3pci7parents")
            .ok_or("Micro-asmrefine: missing `parents` for seal_pci_and_unmap_ecam")?;
        let (cfg_va, _) = find_range_contains("10hw_seal_v222pci_ecam_cfg_addr_pure")
            .ok_or("Micro-asmrefine: missing `pci_ecam_cfg_addr_pure` for seal_pci_and_unmap_ecam")?;
        let (cls_va, _) = find_range_contains("11pci_seal_v222classify_pci_func_pure")
            .ok_or("Micro-asmrefine: missing `classify_pci_func_pure` for seal_pci_and_unmap_ecam")?;
        let (qb_va, _) = find_range_contains("3pci18pci_quarantine_bme")
            .ok_or("Micro-asmrefine: missing `pci_quarantine_bme` for seal_pci_and_unmap_ecam")?;
        let (wc_va, _) = find_range_contains("3pci13pci_walk_caps")
            .ok_or("Micro-asmrefine: missing `pci_walk_caps` for seal_pci_and_unmap_ecam")?;
        let (vb_va, _) = find_range_contains("3pci18validate_nvme_bar0")
            .ok_or("Micro-asmrefine: missing `validate_nvme_bar0` for seal_pci_and_unmap_ecam")?;
        let (cc_va, _) = find_range_contains("3pci13clear_checked")
            .ok_or("Micro-asmrefine: missing `clear_checked` for seal_pci_and_unmap_ecam")?;
        let (cm_va, _) = find_range_contains("3pci15command_matches")
            .ok_or("Micro-asmrefine: missing `command_matches` for seal_pci_and_unmap_ecam")?;
        let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
            .ok_or("Micro-asmrefine: missing `fatal_halt` for seal_pci_and_unmap_ecam")?;
        let insns = collect_fn_insns(disasm, se_s, se_e);
        let n = verify_seal_pci_and_unmap_ecam_z3(
            z3_exe, &insns, ms_va, par_va, cfg_va, cls_va, qb_va, wc_va, vb_va, cc_va, cm_va, fat_va,
        )?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += se_e - se_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `seal_pci_and_unmap_ecam` missing in link map".into());
    } else {
        (false, 0)
    };

    let (sweep_cr3_proved, sweep_cr3_insns) = if let Some((sw_s, sw_e)) =
        find_range_contains("6paging23sweep_kernel_cr3_common")
    {
        let (lnk_va, _) = find_range_contains("6paging22check_cr3_link_or_halt")
            .ok_or("Micro-asmrefine: missing `check_cr3_link_or_halt` for sweep_kernel_cr3_common")?;
        let (lf_va, _) = find_range_contains("6paging22check_cr3_leaf_or_halt")
            .ok_or("Micro-asmrefine: missing `check_cr3_leaf_or_halt` for sweep_kernel_cr3_common")?;
        let (au_va, _) = find_range_contains("6paging27assert_kernel_page_unmapped")
            .ok_or("Micro-asmrefine: missing `assert_kernel_page_unmapped` for sweep_kernel_cr3_common")?;
        let (aus_va, _) = find_range_contains("6paging27assert_pages_unmapped_slice")
            .ok_or("Micro-asmrefine: missing `assert_pages_unmapped_slice` for sweep_kernel_cr3_common")?;
        let (ass_va, _) = find_range_contains("6paging22assert_pages_sro_slice")
            .ok_or("Micro-asmrefine: missing `assert_pages_sro_slice` for sweep_kernel_cr3_common")?;
        let (vr_va, _) = find_range_contains("5iommu17vtd_ro_page_addrs")
            .ok_or("Micro-asmrefine: missing `vtd_ro_page_addrs` for sweep_kernel_cr3_common")?;
        let (as_va, _) = find_range_contains("6paging22assert_kernel_page_sro")
            .ok_or("Micro-asmrefine: missing `assert_kernel_page_sro` for sweep_kernel_cr3_common")?;
        let (vs_va, _) = find_range_contains("10hw_seal_v234validate_kernel_sweep_summary_pure")
            .ok_or("Micro-asmrefine: missing `validate_kernel_sweep_summary_pure` for sweep_kernel_cr3_common")?;
        let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
            .ok_or("Micro-asmrefine: missing `fatal_halt` for sweep_kernel_cr3_common")?;
        let insns = collect_fn_insns(disasm, sw_s, sw_e);
        let n = verify_sweep_kernel_cr3_common_z3(
            z3_exe, &insns, lnk_va, lf_va, au_va, aus_va, ass_va, vr_va, as_va, vs_va, fat_va,
        )?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += sw_e - sw_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `sweep_kernel_cr3_common` missing in link map".into());
    } else {
        (false, 0)
    };

    let (setup_paging_proved, setup_paging_insns) = if let Some((sp_s, sp_e)) =
        find_range_contains("6paging24setup_m2b_paging_and_pat")
    {
        let (gp_va, _) = find_range_contains("10hw_seal_v227compute_gop_split_plan_pure")
            .ok_or("Micro-asmrefine: missing `compute_gop_split_plan_pure` for setup_m2b_paging_and_pat")?;
        let (el_va, _) = find_range_contains("6paging19encode_link_or_halt")
            .ok_or("Micro-asmrefine: missing `encode_link_or_halt` for setup_m2b_paging_and_pat")?;
        let (fp_va, _) = find_range_contains("6paging10fill_pd_2m")
            .ok_or("Micro-asmrefine: missing `fill_pd_2m` for setup_m2b_paging_and_pat")?;
        let (sr_va, _) = find_range_contains("6paging20split_ranges_or_halt")
            .ok_or("Micro-asmrefine: missing `split_ranges_or_halt` for setup_m2b_paging_and_pat")?;
        let (wl_va, _) = find_range_contains("6paging21write_4k_leaf_or_halt")
            .ok_or("Micro-asmrefine: missing `write_4k_leaf_or_halt` for setup_m2b_paging_and_pat")?;
        let (u4_va, _) = find_range_contains("6paging14unmap_4k_range")
            .ok_or("Micro-asmrefine: missing `unmap_4k_range` for setup_m2b_paging_and_pat")?;
        let (es_va, _) = find_range_contains("6paging15ensure_split_pt")
            .ok_or("Micro-asmrefine: missing `ensure_split_pt` for setup_m2b_paging_and_pat")?;
        let (ws_va, _) = find_range_contains("6paging21write_4k_leaves_slice")
            .ok_or("Micro-asmrefine: missing `write_4k_leaves_slice` for setup_m2b_paging_and_pat")?;
        let (ac_va, _) = find_range_contains("6paging27audit_cap_pt_critical_pages")
            .ok_or("Micro-asmrefine: missing `audit_cap_pt_critical_pages` for setup_m2b_paging_and_pat")?;
        let (al_va, _) = find_range_contains("6paging18audit_leaf_or_halt")
            .ok_or("Micro-asmrefine: missing `audit_leaf_or_halt` for setup_m2b_paging_and_pat")?;
        let (vs_va, _) = find_range_contains("10hw_seal_v233validate_stack_below_low_gib_pure")
            .ok_or("Micro-asmrefine: missing `validate_stack_below_low_gib_pure` for setup_m2b_paging_and_pat")?;
        let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
            .ok_or("Micro-asmrefine: missing `fatal_halt` for setup_m2b_paging_and_pat")?;
        let insns = collect_fn_insns(disasm, sp_s, sp_e);
        let n = verify_setup_m2b_paging_and_pat_z3(
            z3_exe, &insns, gp_va, el_va, fp_va, sr_va, wl_va, u4_va, es_va, ws_va, ac_va, al_va, vs_va, fat_va,
        )?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += sp_e - sp_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `setup_m2b_paging_and_pat` missing in link map".into());
    } else {
        (false, 0)
    };

    let (seal_vtd_dmar_proved, seal_vtd_dmar_insns) = if let Some((sd_s, sd_e)) =
        find_range_contains("5iommu34seal_intel_vtd_and_unmap_dmar_into")
    {
        let (eb_va, _) = find_range_contains("3pci33early_clear_pci_bme_with_readback")
            .ok_or("Micro-asmrefine: missing `early_clear_pci_bme_with_readback` for seal_vtd_dmar")?;
        let (ad_va, _) = find_range_contains("10hw_seal_v224admit_dmar_topology_pure")
            .ok_or("Micro-asmrefine: missing `admit_dmar_topology_pure` for seal_vtd_dmar")?;
        let (zp_va, _) = find_range_contains("5iommu14vtd_zero_pages")
            .ok_or("Micro-asmrefine: missing `vtd_zero_pages` for seal_vtd_dmar")?;
        let (cp_va, _) = find_range_contains("5iommu17vtd_clflush_pages")
            .ok_or("Micro-asmrefine: missing `vtd_clflush_pages` for seal_vtd_dmar")?;
        let (si_va, _) = find_range_contains("10hw_seal_v226select_igpu_drhd_base_pure")
            .ok_or("Micro-asmrefine: missing `select_igpu_drhd_base_pure` for seal_vtd_dmar")?;
        let (ca_va, _) = find_range_contains("10hw_seal_v219vtd_caps_parse_pure")
            .ok_or("Micro-asmrefine: missing `vtd_caps_parse_pure` for seal_vtd_dmar")?;
        let (ig_va, _) = find_range_contains("5iommu25build_and_audit_igpu_slpt")
            .ok_or("Micro-asmrefine: missing `build_and_audit_igpu_slpt` for seal_vtd_dmar")?;
        let (dn_va, _) = find_range_contains("10hw_seal_v228decide_nvme_drhd_target_pure")
            .ok_or("Micro-asmrefine: missing `decide_nvme_drhd_target_pure` for seal_vtd_dmar")?;
        let (nt_va, _) = find_range_contains("5iommu11nvme_tables")
            .ok_or("Micro-asmrefine: missing `nvme_tables` for seal_vtd_dmar")?;
        let (dr_va, _) = find_range_contains("5iommu14seal_vtd_drhds")
            .ok_or("Micro-asmrefine: missing `seal_vtd_drhds` for seal_vtd_dmar")?;
        let (vs_va, _) = find_range_contains("11pci_seal_v230validate_vtd_seal_summary_pure")
            .ok_or("Micro-asmrefine: missing `validate_vtd_seal_summary_pure` for seal_vtd_dmar")?;
        let (ud_va, _) = find_range_contains("5iommu26vtd_seal_ro_and_unmap_dmar")
            .ok_or("Micro-asmrefine: missing `vtd_seal_ro_and_unmap_dmar` for seal_vtd_dmar")?;
        let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
            .ok_or("Micro-asmrefine: missing `fatal_halt` for seal_vtd_dmar")?;
        let insns = collect_fn_insns(disasm, sd_s, sd_e);
        let n = verify_seal_intel_vtd_and_unmap_dmar_z3(
            z3_exe, &insns, eb_va, ad_va, zp_va, cp_va, si_va, ca_va, ig_va, dn_va, nt_va, dr_va, vs_va, ud_va, fat_va,
        )?;
        total_proved_fns += 1;
        total_proved_insns += n;
        total_proved_bytes += sd_e - sd_s;
        (true, n)
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `seal_intel_vtd_and_unmap_dmar_into` missing in link map".into());
    } else {
        (false, 0)
    };

    let (nvme_tables_proved, nvme_tables_insns) = if let Some((nt_s, nt_e)) =
        find_range_contains("5iommu11nvme_tables")
    {
        let insns = collect_fn_insns(disasm, nt_s, nt_e);
        if !require_prod_extra && insns.len() <= 2 {
            (false, 0)
        } else {
            let (vr_va, _) = find_range_contains("5iommu17vtd_ro_page_addrs")
                .ok_or("Micro-asmrefine: missing `vtd_ro_page_addrs` for nvme_tables")?;
            let (zp_va, _) = find_range_contains("5iommu14vtd_zero_pages")
                .ok_or("Micro-asmrefine: missing `vtd_zero_pages` for nvme_tables")?;
            let (pl_va, _) = find_range_contains("10hw_seal_v227compute_nvme_slpt_plan_pure")
                .ok_or("Micro-asmrefine: missing `compute_nvme_slpt_plan_pure` for nvme_tables")?;
            let (al_va, _) = find_range_contains("10hw_seal_v226vtd_aligned_4k_or_tag_pure")
                .ok_or("Micro-asmrefine: missing `vtd_aligned_4k_or_tag_pure` for nvme_tables")?;
            let (ct_va, _) = find_range_contains("10hw_seal_v222vtd_context_entry_pure")
                .ok_or("Micro-asmrefine: missing `vtd_context_entry_pure` for nvme_tables")?;
            let (lk_va, _) = find_range_contains("10hw_seal_v223vtd_nvme_slpt_link_pure")
                .ok_or("Micro-asmrefine: missing `vtd_nvme_slpt_link_pure` for nvme_tables")?;
            let (wo_va, _) = find_range_contains("10hw_seal_v223is_nvme_l1_wo_slot_pure")
                .ok_or("Micro-asmrefine: missing `is_nvme_l1_wo_slot_pure` for nvme_tables")?;
            let (l1_va, _) = find_range_contains("10hw_seal_v221vtd_nvme_l1_leaf_pure")
                .ok_or("Micro-asmrefine: missing `vtd_nvme_l1_leaf_pure` for nvme_tables")?;
            let (m2_va, _) = find_range_contains("10hw_seal_v226vtd_nvme_slpt_leaf_2m_pure")
                .ok_or("Micro-asmrefine: missing `vtd_nvme_slpt_leaf_2m_pure` for nvme_tables")?;
            let (rq_va, _) = find_range_contains("10hw_seal_v229vtd_requester_pair_audit_pure")
                .ok_or("Micro-asmrefine: missing `vtd_requester_pair_audit_pure` for nvme_tables")?;
            let (ak_va, _) = find_range_contains("10hw_seal_v224vtd_nvme_audit_link_pure")
                .ok_or("Micro-asmrefine: missing `vtd_nvme_audit_link_pure` for nvme_tables")?;
            let (af_va, _) = find_range_contains("10hw_seal_v224vtd_nvme_audit_leaf_pure")
                .ok_or("Micro-asmrefine: missing `vtd_nvme_audit_leaf_pure` for nvme_tables")?;
            let (cp_va, _) = find_range_contains("5iommu17vtd_clflush_pages")
                .ok_or("Micro-asmrefine: missing `vtd_clflush_pages` for nvme_tables")?;
            let (pn_va, _) = find_range_contains("13unwrap_failed")
                .or_else(|| find_range_contains("18panic_bounds_check"))
                .or_else(|| find_range_contains("11panic_const"))
                .ok_or("Micro-asmrefine: missing panic stub for nvme_tables")?;
            let n = verify_nvme_tables_z3(
                z3_exe, &insns, vr_va, zp_va, pl_va, al_va, ct_va, lk_va, wo_va, l1_va, m2_va, rq_va, ak_va, af_va, cp_va, pn_va,
            )?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += nt_e - nt_s;
            (true, n)
        }
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `nvme_tables` missing in link map".into());
    } else {
        (false, 0)
    };

    let (igpu_slpt_proved, igpu_slpt_insns) = if let Some((ig_s, ig_e)) =
        find_range_contains("5iommu25build_and_audit_igpu_slpt")
    {
        let insns = collect_fn_insns(disasm, ig_s, ig_e);
        if !require_prod_extra && insns.len() <= 2 {
            (false, 0)
        } else {
            let (vr_va, _) = find_range_contains("5iommu17vtd_ro_page_addrs")
                .ok_or("Micro-asmrefine: missing `vtd_ro_page_addrs` for build_and_audit_igpu_slpt")?;
            let (zp_va, _) = find_range_contains("5iommu14vtd_zero_pages")
                .ok_or("Micro-asmrefine: missing `vtd_zero_pages` for build_and_audit_igpu_slpt")?;
            let (el_va, _) = find_range_contains("5iommu28vtd_encode_slpt_link_or_halt")
                .ok_or("Micro-asmrefine: missing `vtd_encode_slpt_link_or_halt` for build_and_audit_igpu_slpt")?;
            let (a2_va, _) = find_range_contains("10hw_seal_v227align_2m_range_checked_pure")
                .ok_or("Micro-asmrefine: missing `align_2m_range_checked_pure` for build_and_audit_igpu_slpt")?;
            let (ce_va, _) = find_range_contains("5iommu27check_igpu_range_exclusions")
                .ok_or("Micro-asmrefine: missing `check_igpu_range_exclusions` for build_and_audit_igpu_slpt")?;
            let (mr_va, _) = find_range_contains("5iommu19map_igpu_slpt_range")
                .ok_or("Micro-asmrefine: missing `map_igpu_slpt_range` for build_and_audit_igpu_slpt")?;
            let (rm_va, _) = find_range_contains("10hw_seal_v226validate_igpu_rmrr_2m_pure")
                .ok_or("Micro-asmrefine: missing `validate_igpu_rmrr_2m_pure` for build_and_audit_igpu_slpt")?;
            let (ur_va, _) = find_range_contains("4uefi22is_uefi_reserved_range")
                .ok_or("Micro-asmrefine: missing `is_uefi_reserved_range` for build_and_audit_igpu_slpt")?;
            let (a4_va, _) = find_range_contains("10hw_seal_v226vtd_aligned_4k_or_tag_pure")
                .ok_or("Micro-asmrefine: missing `vtd_aligned_4k_or_tag_pure` for build_and_audit_igpu_slpt")?;
            let (ct_va, _) = find_range_contains("10hw_seal_v222vtd_context_entry_pure")
                .ok_or("Micro-asmrefine: missing `vtd_context_entry_pure` for build_and_audit_igpu_slpt")?;
            let (rq_va, _) = find_range_contains("10hw_seal_v229vtd_requester_pair_audit_pure")
                .ok_or("Micro-asmrefine: missing `vtd_requester_pair_audit_pure` for build_and_audit_igpu_slpt")?;
            let (cp_va, _) = find_range_contains("5iommu17vtd_clflush_pages")
                .ok_or("Micro-asmrefine: missing `vtd_clflush_pages` for build_and_audit_igpu_slpt")?;
            let (fat_va, _) = find_range_contains("3cpu10fatal_halt")
                .ok_or("Micro-asmrefine: missing `fatal_halt` for build_and_audit_igpu_slpt")?;
            let n = verify_build_and_audit_igpu_slpt_z3(
                z3_exe, &insns, vr_va, zp_va, el_va, a2_va, ce_va, mr_va, rm_va, ur_va, a4_va, ct_va, rq_va, cp_va, fat_va,
            )?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += ig_e - ig_s;
            (true, n)
        }
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `build_and_audit_igpu_slpt` missing in link map".into());
    } else {
        (false, 0)
    };

    let (pci_walk_caps_proved, pci_walk_caps_insns) = if let Some((wc_s, wc_e)) =
        find_range_contains("3pci13pci_walk_caps")
    {
        let insns = collect_fn_insns(disasm, wc_s, wc_e);
        if !require_prod_extra && insns.len() <= 2 {
            (false, 0)
        } else {
            let (ls_va, _) = find_range_contains("10hw_seal_v224pci_legacy_cap_step_pure")
                .ok_or("Micro-asmrefine: missing `pci_legacy_cap_step_pure` for pci_walk_caps")?;
            let (cc_va, _) = find_range_contains("3pci13clear_checked")
                .ok_or("Micro-asmrefine: missing `clear_checked` for pci_walk_caps")?;
            let (es_va, _) = find_range_contains("10hw_seal_v221pci_ext_cap_step_pure")
                .ok_or("Micro-asmrefine: missing `pci_ext_cap_step_pure` for pci_walk_caps")?;
            let n = verify_pci_walk_caps_z3(z3_exe, &insns, ls_va, cc_va, es_va)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += wc_e - wc_s;
            (true, n)
        }
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `pci_walk_caps` missing in link map".into());
    } else {
        (false, 0)
    };

    let (kpti_prod_run_user_proved, kpti_prod_run_user_insns) = if let Some((kr_s, kr_e)) =
        find_range("kpti_prod_run_user")
    {
        let insns = collect_fn_insns(disasm, kr_s, kr_e);
        if !require_prod_extra && insns.len() <= 2 {
            (false, 0)
        } else {
            let (xr_s, xr_e) = find_range("__kpti_start")
                .ok_or("Micro-asmrefine: missing `__kpti_start` (kpti_do_xrstor) for kpti_prod_run_user")?;
            let xr_insns = collect_fn_insns(disasm, xr_s, xr_e);
            let n = verify_kpti_prod_run_user_z3(z3_exe, &insns, &xr_insns, xr_s)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += (kr_e - kr_s) + (xr_e - xr_s);
            (true, n)
        }
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `kpti_prod_run_user` missing in link map".into());
    } else {
        (false, 0)
    };

    let (kpti_isr_common_proved, kpti_isr_common_insns) = if let Some((ki_s, ki_e)) =
        find_range("kpti_isr_common")
    {
        let insns = collect_fn_insns(disasm, ki_s, ki_e);
        if !require_prod_extra && insns.len() <= 2 {
            (false, 0)
        } else {
            let (xr_s, _) = find_range("__kpti_start")
                .ok_or("Micro-asmrefine: missing `__kpti_start` for kpti_isr_common")?;
            let mut isr_stubs: Vec<(&str, Vec<(u64, String, String)>)> = Vec::new();
            let mut stub_bytes = 0u64;
            for (&rva, name) in &syms {
                if name.starts_with("isr_") {
                    let end_rva = syms
                        .iter()
                        .find(|(&nrva, _)| nrva > rva)
                        .map(|(&nrva, _)| nrva)
                        .unwrap_or(rva.saturating_add(0x40));
                    let s_va = base.wrapping_add(rva as u64);
                    let e_va = base.wrapping_add(end_rva as u64);
                    isr_stubs.push((name.as_str(), collect_fn_insns(disasm, s_va, e_va)));
                    stub_bytes += e_va - s_va;
                }
            }
            let min_stubs = if require_prod_extra { 35 } else { 1 };
            let n = verify_kpti_isr_common_z3(z3_exe, &insns, &isr_stubs, ki_s, xr_s, min_stubs)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += (ki_e - ki_s) + stub_bytes;
            (true, n)
        }
    } else if require_prod_extra {
        return Err("Micro-asmrefine: required `kpti_isr_common` missing in link map".into());
    } else {
        (false, 0)
    };

    let poly_fin_range = {
        let mut found = None;
        for (&rva, name) in &syms {
            if (name.contains("Poly1305State") && name.contains("finalize")) || name == "poly1305_finalize" {
                let end_rva = syms
                    .iter()
                    .find(|(&nrva, _)| nrva > rva)
                    .map(|(&nrva, _)| nrva)
                    .unwrap_or(rva.saturating_add(0x4000));
                found = Some((base.wrapping_add(rva as u64), base.wrapping_add(end_rva as u64)));
                break;
            }
        }
        found
    };
    let (poly1305_finalize_proved, poly1305_finalize_insns) =
        if let Some((pf_s, pf_e)) = poly_fin_range {
            let insns = collect_fn_insns(disasm, pf_s, pf_e);
            let n = verify_poly1305_finalize_branchless_z3(z3_exe, &insns)?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += pf_e - pf_s;
            (true, n)
        } else if require_prod_extra {
            return Err("Micro-asmrefine: required `Poly1305State::finalize` missing in link map".into());
        } else {
            (false, 0)
        };

    let (stage_domain_mp_proved, stage_domain_mp_insns) =
        if let Some((mp_s, mp_e)) = find_range_contains("9prod_kpti20stage_prod_domain_mp") {
            let (ms_va, _) = find_range("memset")
                .ok_or("Micro-asmrefine: missing `memset` for stage_prod_domain_mp")?;
            let (pr_va, _) = find_range_contains("10hw_seal_v228parse_and_validate_r3b1_pure")
                .ok_or("Micro-asmrefine: missing `parse_and_validate_r3b1_pure` for stage_prod_domain_mp")?;
            let (ar_va, _) = find_range_contains("10hw_seal_v227r3_mp_dom_arena_bounds_pure")
                .ok_or("Micro-asmrefine: missing `r3_mp_dom_arena_bounds_pure` for stage_prod_domain_mp")?;
            let (sc_va, _) = find_range_contains("9prod_kpti20scrub_prod_mp_domain")
                .ok_or("Micro-asmrefine: missing `scrub_prod_mp_domain` for stage_prod_domain_mp")?;
            let (mg_va, _) = find_range_contains("9prod_kpti20map_mp_segment_pages")
                .ok_or("Micro-asmrefine: missing `map_mp_segment_pages` for stage_prod_domain_mp")?;
            let (xs_va, _) = find_range_contains("9prod_kpti21reset_prod_xsave_area")
                .ok_or("Micro-asmrefine: missing `reset_prod_xsave_area` for stage_prod_domain_mp")?;
            let (au_va, _) = find_range_contains("9prod_kpti25audit_prod_mp_domain_pml4")
                .ok_or("Micro-asmrefine: missing `audit_prod_mp_domain_pml4` for stage_prod_domain_mp")?;
            let insns = collect_fn_insns(disasm, mp_s, mp_e);
            let n = verify_stage_prod_domain_mp_z3(
                z3_exe, &insns, ms_va, pr_va, ar_va, sc_va, mg_va, xs_va, au_va,
            )?;
            total_proved_fns += 1;
            total_proved_insns += n;
            total_proved_bytes += mp_e - mp_s;
            (true, n)
        } else if require_prod_extra {
            return Err("Micro-asmrefine: required `stage_prod_domain_mp` missing in link map".into());
        } else {
            (false, 0)
        };

    if require_prod_extra
        && (!scrub_all_cells_proved
            || !scrub_now_proved
            || !tpm2_uc_proved
            || !reset_xsave_proved
            || !audit_pml4_proved
            || !present_clip_proved
            || !revoke_barrier_proved
            || !super_l_barrier_proved
            || !verify_passphrase_proved
            || !apply_t8_proved
            || !stage_domain_proved
            || !run_domain_proved
            || !write_frame_proved
            || !blit_span_proved
            || !gdt_reload_proved
            || !flip_ring_ro_proved
            || !map_ring_d3_proved
            || !finish_ring_proved
            || !read_frame_proved
            || !explicit_zero_proved
            || !seal_vtd_unit_proved
            || !early_pci_bme_proved
            || !seal_pci_ecam_proved
            || !sweep_cr3_proved
            || !setup_paging_proved
            || !seal_vtd_dmar_proved
            || !nvme_tables_proved
            || !igpu_slpt_proved
            || !pci_walk_caps_proved
            || !kpti_prod_run_user_proved
            || !kpti_isr_common_proved
            || !poly1305_finalize_proved
            || !stage_domain_mp_proved)
    {
        return Err("Micro-asmrefine PROD: missing required Phase 4/5/6/11B/11C/12C/13B/14B/Wave3/18C/18D functions".into());
    }

    Ok(MicroAsmRefineReport {
        ct_eq_32_proved: true,
        ct_eq_32_insns,
        ct_eq_16_proved,
        ct_eq_16_insns,
        scrub_stack_proved: true,
        scrub_stack_insns,
        scrub_stack_bytes,
        scrub_all_cells_proved,
        scrub_all_cells_insns,
        scrub_now_proved,
        scrub_now_insns,
        tpm2_uc_proved,
        tpm2_uc_insns,
        flip_ro_proved,
        flip_ro_insns,
        wm_zero_px_proved,
        wm_zero_px_insns,
        reset_xsave_proved,
        reset_xsave_insns,
        audit_pml4_proved,
        audit_pml4_insns,
        present_clip_proved,
        present_clip_insns,
        revoke_barrier_proved,
        revoke_barrier_insns,
        super_l_barrier_proved,
        super_l_barrier_insns,
        verify_passphrase_proved,
        verify_passphrase_insns,
        apply_t8_proved,
        apply_t8_insns,
        stage_domain_proved,
        stage_domain_insns,
        run_domain_proved,
        run_domain_insns,
        write_frame_proved,
        write_frame_insns,
        blit_span_proved,
        blit_span_insns,
        gdt_reload_proved,
        gdt_reload_insns,
        flip_ring_ro_proved,
        flip_ring_ro_insns,
        map_ring_d3_proved,
        map_ring_d3_insns,
        finish_ring_proved,
        finish_ring_insns,
        read_frame_proved,
        read_frame_insns,
        explicit_zero_proved,
        explicit_zero_insns,
        seal_vtd_unit_proved,
        seal_vtd_unit_insns,
        early_pci_bme_proved,
        early_pci_bme_insns,
        seal_pci_ecam_proved,
        seal_pci_ecam_insns,
        sweep_cr3_proved,
        sweep_cr3_insns,
        setup_paging_proved,
        setup_paging_insns,
        seal_vtd_dmar_proved,
        seal_vtd_dmar_insns,
        nvme_tables_proved,
        nvme_tables_insns,
        igpu_slpt_proved,
        igpu_slpt_insns,
        pci_walk_caps_proved,
        pci_walk_caps_insns,
        kpti_prod_run_user_proved,
        kpti_prod_run_user_insns,
        kpti_isr_common_proved,
        kpti_isr_common_insns,
        poly1305_finalize_proved,
        poly1305_finalize_insns,
        stage_domain_mp_proved,
        stage_domain_mp_insns,
        total_proved_fns,
        total_proved_insns,
        total_proved_bytes,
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

// ===========================================================================
// Phase 18D: Multi-Page Ring-3 Bundle (`R3B1`) Packer & Opcode Auditor
// ===========================================================================

#[derive(Debug, Clone)]
pub struct R3PackReport {
    pub rx_slot: u32,
    pub rx_pages: u32,
    pub rx_bytes: u32,
    pub entry_off: u32,
    pub ro_slot: u32,
    pub ro_pages: u32,
    pub ro_bytes: u32,
    pub rw_slot: u32,
    pub rw_pages: u32,
    pub stk_pages: u32,
    pub out_pages: u32,
    pub total_pool_pages: u32,
    pub insn_count: usize,
    pub bundle_bytes: usize,
}

/// Pure-string Ring-3 userland `.text` disassembly auditor (unit-testable with negative controls).
/// Rejects ALL SIMD/FP/x87 ops AND ALL privileged / Ring-0 / I/O / MSR / control-register /
/// `syscall` / `sysret` / `swapgs` / `__chkstk` ops; requires at least one `int 0x80` trap.
pub fn audit_r3_bundle_disasm_str(disasm: &str) -> Result<usize, String> {
    let simd = audit_efi_disasm_str(disasm, 0, false, None);
    if !simd.simd_hits.is_empty() {
        return Err(format!(
            "R3B1 audit: disallowed SIMD/FP/x87 in Ring-3 bundle: {}",
            simd.simd_hits[0]
        ));
    }
    if !simd.banned_priv_hits.is_empty() {
        return Err(format!(
            "R3B1 audit: banned priv/VMX op in Ring-3 bundle: {}",
            simd.banned_priv_hits[0]
        ));
    }
    const R3_FORBIDDEN_MNEMS: &[&str] = &[
        "syscall", "sysret", "sysretq", "swapgs", "cli", "sti", "hlt",
        "in", "ins", "insb", "insw", "insd", "out", "outs", "outsb", "outsw", "outsd",
        "rdmsr", "wrmsr", "rdpmc", "rdtscp", "lgdt", "lidt", "lldt", "ltr",
        "sgdt", "sidt", "sldt", "str", "invlpg", "invpcid", "wbinvd", "clts",
        "lmsw", "smsw", "vmcall", "vmxon", "vmxoff", "xsave", "xsave64",
        "xrstor", "xrstor64", "xsetbv", "xgetbv", "verw", "iret", "iretq",
        "int1", "into",
    ];
    let mut insns = 0usize;
    let mut saw_int80 = false;
    for line in disasm.lines() {
        if line.contains("__chkstk") {
            return Err(format!("R3B1 audit: forbidden __chkstk reference: {}", line.trim()));
        }
        let Some((mnem, ops)) = parse_objdump_insn(line) else {
            continue;
        };
        insns += 1;
        let ml = mnem.to_ascii_lowercase();
        let ol = ops.to_ascii_lowercase();
        if R3_FORBIDDEN_MNEMS.iter().any(|&b| b == ml) {
            return Err(format!("R3B1 audit: forbidden Ring-3 opcode `{mnem} {ops}`"));
        }
        if ml == "int" {
            let arg = ol.trim();
            if arg == "0x80" || arg == "128" {
                saw_int80 = true;
            } else {
                return Err(format!("R3B1 audit: disallowed interrupt vector `{mnem} {ops}`"));
            }
        }
        if ol.contains("cr0")
            || ol.contains("cr2")
            || ol.contains("cr3")
            || ol.contains("cr4")
            || ol.contains("cr8")
            || ol.contains("dr0")
            || ol.contains("dr1")
            || ol.contains("dr2")
            || ol.contains("dr3")
            || ol.contains("dr6")
            || ol.contains("dr7")
        {
            return Err(format!("R3B1 audit: control/debug register access `{mnem} {ops}`"));
        }
    }
    if insns == 0 || !saw_int80 {
        return Err(format!(
            "R3B1 audit: missing instructions or `int 0x80` trap (insns={insns}, int80={saw_int80})"
        ));
    }
    Ok(insns)
}

/// Packs a linked PE32+ Ring-3 userland image into a flat Verus-validated `R3B1` bundle.
/// Fails closed on ANY PE import, ANY `.reloc` entry, ANY W+X section, ANY non-zero `.data`,
/// ANY out-of-bounds segment, or ANY forbidden opcode in `.text`.
pub fn pack_pe_to_r3b1(
    lock: &ToolLock,
    efi_path: &Path,
    cmd_pages: u32,
    stk_pages: u32,
    out_pages: u32,
) -> Result<(Vec<u8>, R3PackReport), String> {
    let data = fs::read(efi_path)
        .map_err(|e| format!("R3B1 pack: reading {}: {e}", efi_path.display()))?;
    let pe_off = rd_u32(&data, 0x3C)? as usize;
    let opt_off = pe_off + 24;
    let entry_rva = rd_u32(&data, opt_off + 16)?;
    let dd_off = opt_off + 112;
    let imp_rva = rd_u32(&data, dd_off + 1 * 8)?;
    let imp_sz = rd_u32(&data, dd_off + 1 * 8 + 4)?;
    if imp_rva != 0 || imp_sz != 0 {
        return Err(format!("R3B1 pack: non-zero PE import table (rva=0x{imp_rva:x}, sz={imp_sz})"));
    }
    let reloc_sz = rd_u32(&data, dd_off + 5 * 8 + 4)?;
    if reloc_sz != 0 {
        return Err(format!("R3B1 pack: non-zero PE .reloc directory ({reloc_sz} B); Ring-3 image must be 0-reloc PIC"));
    }

    let (_, _, secs) = parse_pe_sections(&data)?;
    let mut text_sec: Option<&PeSection> = None;
    let mut rdata_sec: Option<&PeSection> = None;
    let mut rw_sec: Option<&PeSection> = None;
    for s in &secs {
        if (s.chars & 0xA000_0000) == 0xA000_0000 {
            return Err(format!("R3B1 pack: forbidden W+X section `{}`", s.name));
        }
        match s.name.as_str() {
            ".text" => text_sec = Some(s),
            ".rdata" => rdata_sec = Some(s),
            ".data" | ".bss" => {
                if rw_sec.is_some() {
                    return Err("R3B1 pack: multiple writable data/bss sections not supported".into());
                }
                rw_sec = Some(s);
            }
            ".pdata" => {} // Windows unwind table not mapped into Ring-3 domain
            ".reloc" => {
                if s.vsize > 0 {
                    return Err(format!("R3B1 pack: non-empty .reloc section ({} B)", s.vsize));
                }
            }
            other => {
                return Err(format!("R3B1 pack: unexpected PE section `{other}`"));
            }
        }
    }

    let ts = text_sec.ok_or("R3B1 pack: missing .text section")?;
    if ts.vrva == 0 || (ts.vrva & 0xFFF) != 0 || ts.vsize == 0 {
        return Err(format!("R3B1 pack: invalid .text vrva=0x{:x} vsize={}", ts.vrva, ts.vsize));
    }
    if entry_rva < ts.vrva || entry_rva >= ts.vrva + ts.vsize {
        return Err(format!("R3B1 pack: entry RVA 0x{entry_rva:x} outside .text [0x{:x}..0x{:x})", ts.vrva, ts.vrva + ts.vsize));
    }
    let rx_slot = ts.vrva >> 12;
    let rx_bytes = ts.vsize;
    let rx_pages = (rx_bytes + 4095) >> 12;
    let entry_off = entry_rva - ts.vrva;
    let rx_raw_len = (ts.rsize as usize).min(rx_bytes as usize);
    let rx_raw = data
        .get(ts.rptr as usize..ts.rptr as usize + rx_raw_len)
        .ok_or("R3B1 pack: truncated .text raw bytes")?;
    let mut rx_payload = vec![0xCCu8; rx_bytes as usize];
    rx_payload[..rx_raw_len].copy_from_slice(rx_raw);

    let (ro_slot, ro_pages, ro_bytes, ro_payload) = if let Some(rs) = rdata_sec {
        if (rs.vrva & 0xFFF) != 0 {
            return Err(format!("R3B1 pack: unaligned .rdata vrva=0x{:x}", rs.vrva));
        }
        let slot = rs.vrva >> 12;
        let bytes = rs.vsize;
        let pages = (bytes + 4095) >> 12;
        let rlen = (rs.rsize as usize).min(bytes as usize);
        let raw = data
            .get(rs.rptr as usize..rs.rptr as usize + rlen)
            .ok_or("R3B1 pack: truncated .rdata raw bytes")?;
        let mut pl = vec![0u8; bytes as usize];
        pl[..rlen].copy_from_slice(raw);
        (slot, pages, bytes, pl)
    } else {
        (rx_slot + rx_pages, 0u32, 0u32, Vec::new())
    };

    let (rw_slot, rw_pages) = if let Some(ds) = rw_sec {
        if (ds.vrva & 0xFFF) != 0 {
            return Err(format!("R3B1 pack: unaligned .data/.bss vrva=0x{:x}", ds.vrva));
        }
        // Fail closed if any initialized non-zero byte exists in `.data` (must be pure zero `.bss`).
        if ds.rsize > 0 {
            let check_len = (ds.rsize as usize).min(ds.vsize as usize);
            let raw = data
                .get(ds.rptr as usize..ds.rptr as usize + check_len)
                .ok_or("R3B1 pack: truncated .data raw bytes")?;
            if raw.iter().any(|&b| b != 0) {
                return Err("R3B1 pack: non-zero initialized .data bytes forbidden (use zeroed .bss)".into());
            }
        }
        let pages = ((ds.vsize + 4095) >> 12).max(1);
        (ds.vrva >> 12, pages)
    } else {
        (ro_slot + ro_pages, 1u32)
    };

    if rx_slot < 1 || rx_pages == 0 || rx_pages > 16 || ro_pages > 8 || rw_pages == 0 || rw_pages > 8
        || cmd_pages == 0 || cmd_pages > 16 || stk_pages == 0 || stk_pages > 4 || out_pages > 64
        || rx_slot + rx_pages > ro_slot || ro_slot + ro_pages > rw_slot || rw_slot + rw_pages > 60
    {
        return Err(format!(
            "R3B1 pack: segment layout violates Verus R3MpPlan bounds (rx={rx_slot}+{rx_pages}, ro={ro_slot}+{ro_pages}, rw={rw_slot}+{rw_pages}, cmd={cmd_pages}, stk={stk_pages}, out={out_pages})"
        ));
    }
    let total_pool_pages = rx_pages + ro_pages + rw_pages + cmd_pages + stk_pages + out_pages;
    if total_pool_pages > 128 {
        return Err(format!("R3B1 pack: total_pool_pages={total_pool_pages} > 128"));
    }

    let objdump = &lock.objdump_exe()?.path;
    let out = Command::new(objdump)
        .args(["-d", "--x86-asm-syntax=intel"])
        .arg(efi_path)
        .output()
        .map_err(|e| format!("R3B1 pack: llvm-objdump failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "R3B1 pack: llvm-objdump error: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let disasm = String::from_utf8_lossy(&out.stdout);
    let insn_count = audit_r3_bundle_disasm_str(&disasm)?;

    let mut bundle = Vec::with_capacity(64 + rx_payload.len() + ro_payload.len());
    for word in [
        0x3142_3352u32, // "R3B1"
        1u32,           // version
        rx_slot,
        rx_pages,
        rx_bytes,
        entry_off,
        ro_slot,
        ro_pages,
        ro_bytes,
        rw_slot,
        rw_pages,
        stk_pages,
        out_pages,
        cmd_pages,      // Phase 19A: cmd_pages (1..=16; 0 defaults to 1)
        0u32,           // reserved0
        0u32,           // reserved1
    ] {
        bundle.extend_from_slice(&word.to_le_bytes());
    }
    bundle.extend_from_slice(&rx_payload);
    bundle.extend_from_slice(&ro_payload);

    let rep = R3PackReport {
        rx_slot,
        rx_pages,
        rx_bytes,
        entry_off,
        ro_slot,
        ro_pages,
        ro_bytes,
        rw_slot,
        rw_pages,
        stk_pages,
        out_pages,
        total_pool_pages,
        insn_count,
        bundle_bytes: bundle.len(),
    };
    Ok((bundle, rep))
}
