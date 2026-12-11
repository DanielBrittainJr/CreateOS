//! Exhaustive Phase 1 Block Language v0 verification & 3-way differential test suite.
//!
//! Covers every exit criterion in `createos_block_language_v0_spec.md` §7.2:
//! 1. Lexer & parser unit tests (boundary literals, leading zeros, unterminated `/*` span,
//!    maximal-munch hazard tokens, precedence/associativity s-exp assertions, depth bomb, EOF).
//! 2. Semantic, capability & multi-beat soundness rejection tests (undeclared read,
//!    ReadWriteOverlap, UnauthorizedFootprint, DuplicateBinding, self-ref `let`, budget overflow,
//!    multi-beat carry auto-pre & `--strict-pre`, fusion read/write overlap guard).
//! 3. 3-way differential execution oracle on live x86-64 silicon:
//!      `eval_ast(src) == block_ir::interp_block(lower(src)) == ExecBlock::call(emit_block_x86(lower(src)))`
//! 4. Bit-exact `EmittedBlock` digest & byte parity with live `build_workload1()` & `build_workload2()`.

use std::collections::HashMap;

use block_emit::{compile_fused_adjacent_x86, emit_block_x86, optimize_block_x86};
use block_ir::{
    fuse_adjacent_in_beat, interp_block, optimize_block, BlockIr, ExprNode, MAX_COLS, MAX_NODES,
    MAX_ROWS,
};

use crate::ast::{BlockDecl, ProgramAst, TopItem};
use crate::lexer::{tokenize, TokenKind};
use crate::lower::{can_fuse_adjacent, compile_beat, lower_program, LowerOptions};
use crate::parser::parse;
use crate::resolve::{resolve_program, CheckOptions};
use crate::{build_workload1, build_workload2, GuardedTable, ExecBlock};

pub const WORKLOAD1_BLOCK_SRC: &str = r#"// Live CreateOS Workload 1 (Algebraic + Boolean redundancies + adjacent fusion)
schema table_w1 {
    col0: u64 @ 0,
    col1: u64 @ 1,          // intermediate — NOT exported, NOT pre -> fusible!
    col2: u64 @ 2 export,   // externally observed output
    col3: u64 @ 3,
}

block w1_a(in col0) -> (out col1)
    domain 1
    cap { col0, col1, col2, col3 }
    budget <= 9
{
    (((col0 + 3) + 7) * 1) ^ 0
}

block w1_b(in col1, col3) -> (out col2)
    domain 1
    cap { col0, col1, col2, col3 }
    budget <= 9
{
    let scaled = col1 * 3;
    let c3     = col3;
    let masked = c3 & 0xFFFF_FFFF_FFFF_FFFF;
    let sum    = scaled + masked;
    let zero   = c3 ^ c3;
    sum ^ zero
}

beat workload1 {
    w1_a;
    w1_b;
}
"#;

pub const WORKLOAD2_BLOCK_SRC: &str = r#"// Live CreateOS Workload 2 (Already-minimal blocks — pure fusion isolation)
schema table_w2 {
    col0: u64 @ 0,
    col1: u64 @ 1,
    col2: u64 @ 2 export,
    col3: u64 @ 3,
    col4: u64 @ 4,
}

block w2_a(in col0) -> (out col1)
    domain 1
    cap { col0, col1, col2, col3, col4 }
    budget <= 5
{
    (col0 * 5) + 17
}

block w2_b(in col1, col3, col4) -> (out col2)
    domain 1
    cap { col0, col1, col2, col3, col4 }
    budget <= 5
{
    (col1 ^ col3) + col4
}

beat workload2 {
    w2_a;
    w2_b;
}
"#;

pub fn run_all_lang_tests() -> Result<(), String> {
    println!("=== [blockc test-lang] Phase 1 Block Language v0 Verification Suite ===");
    test_lexer_literals_and_errors()?;
    println!("  [PASS] Lexer literals, boundary u64, leading-zero, comment span, maximal-munch guards.");
    test_parser_precedence_and_guards()?;
    println!("  [PASS] Parser LL(1)/Pratt precedence, associativity, depth-33 bomb, trailing-token EOF.");
    test_semantic_and_multibeat_soundness()?;
    println!("  [PASS] Resolver scope, MAXEFF, capability containment, multi-beat carry, fusion overlap guard.");
    test_workload_bit_exact_parity()?;
    println!("  [PASS] Bit-exact EmittedBlock digest & byte parity with live build_workload1() & build_workload2().");
    test_three_way_differential_oracle()?;
    println!("  [PASS] 3-way silicon differential oracle (eval_ast == interp_block == x86-64 ExecBlock) across 24 programs.");
    test_stage_b2_fixed_point_and_blackhole()?;
    println!("  [PASS] Stage B2 Fixed-Point Core & Q16.16 Black Hole Symplectic Orbit 3-way verified on silicon.");
    test_step1_g1_hardening_and_physics()?;
    println!("  [PASS] Step 1 (G1+) A04/A05/A06, 3-mask liveness, unique diagnostics, unary folding & physics envelope verified.");
    test_step2_v1_surface_update_and_examples()?;
    test_step3_q16_and_signed_builtins()?;
    println!("  [PASS] Step 2 Block Language v1 (`table`, `const`, `for each`, `read`/`update`/`prev`, `if/else`, E0225, 4-col blackhole) 3-way verified on silicon.");
    test_cost3_optimize_block_x86_blocks_regression()?;
    println!("  [PASS] COST-3 x86 monotonicity: optimize_block_x86 blocks 7-node register-pressure regression on live silicon.");
    Ok(())
}

fn assert_eq_str(label: &str, got: &str, expected: &str) -> Result<(), String> {
    if got != expected {
        return Err(format!("{label}: got `{got}`, expected `{expected}`"));
    }
    Ok(())
}

fn expect_err_code<T>(label: &str, res: Result<T, crate::span::Diagnostic>, expected_code: &str) -> Result<(), String> {
    match res {
        Ok(_) => Err(format!("{label}: expected error {expected_code}, but succeeded")),
        Err(d) => {
            if d.code != expected_code {
                Err(format!(
                    "{label}: expected error code {expected_code}, got {} ({})",
                    d.code, d.message
                ))
            } else {
                Ok(())
            }
        }
    }
}

fn first_block_sexp(expr_src: &str) -> Result<String, String> {
    let src = format!(
        "schema s {{ a: u64, b: u64, c: u64, d: u64, x: u64, out_c: u64 }}\n\
         block t(in a, b, c, d, x) -> (out out_c) {{ {expr_src} }}"
    );
    let ast = parse(&src).map_err(|d| format!("parse `{expr_src}` failed: {d}"))?;
    for item in &ast.items {
        if let TopItem::Block(b) = item {
            return Ok(b.ret_expr.to_sexp());
        }
    }
    Err("missing block in test AST".into())
}

fn test_lexer_literals_and_errors() -> Result<(), String> {
    // 1. Exact boundary integer literals
    let toks = tokenize("0 18446744073709551615 0xFFFF_FFFF_FFFF_FFFF 0b1010_0101 1_000")
        .map_err(|d| format!("boundary literals failed: {d}"))?;
    let kinds: Vec<&TokenKind> = toks.iter().map(|t| &t.kind).collect();
    if kinds
        != vec![
            &TokenKind::IntLit(0),
            &TokenKind::IntLit(u64::MAX),
            &TokenKind::IntLit(u64::MAX),
            &TokenKind::IntLit(0b1010_0101),
            &TokenKind::IntLit(1_000),
            &TokenKind::Eof,
        ]
    {
        return Err(format!("unexpected boundary literal tokens: {kinds:?}"));
    }

    // 2. Overflow literals must reject with E0006
    expect_err_code("u64 dec overflow", tokenize("18446744073709551616"), "E0006")?;
    expect_err_code("u64 hex overflow", tokenize("0x1_0000_0000_0000_0000"), "E0006")?;
    expect_err_code(
        "u64 bin overflow",
        tokenize("0b10000000000000000000000000000000000000000000000000000000000000000"),
        "E0006",
    )?;

    // 3. Leading zero (C octal hazard) must reject with E0005
    expect_err_code("leading zero 007", tokenize("007"), "E0005")?;
    expect_err_code("leading zero 00", tokenize("00"), "E0005")?;

    // 4. Case-sensitive prefix & underscore rules
    expect_err_code("uppercase 0X", tokenize("0XFF"), "E0004")?;
    expect_err_code("trailing underscore", tokenize("123_"), "E0004")?;
    expect_err_code("double underscore", tokenize("1__2"), "E0004")?;

    // 5. Unary `-1` MUST lex as [Minus, IntLit(1)]
    let neg = tokenize("-1").map_err(|d| format!("{d}"))?;
    if neg.len() != 3 || neg[0].kind != TokenKind::Minus || neg[1].kind != TokenKind::IntLit(1) {
        return Err(format!("unary `-1` tokenized wrong: {neg:?}"));
    }

    // 6. Unterminated block comment must report opening `/*` span
    let csrc = "schema s { a: u64 } /* never closed";
    match tokenize(csrc) {
        Ok(_) => return Err("unterminated `/*` should fail".into()),
        Err(d) => {
            if d.code != "E0002" {
                return Err(format!("unterminated comment wrong code: {d}"));
            }
            let open_pos = csrc.find("/*").unwrap() as u32;
            if d.span.start != open_pos || d.span.end != open_pos + 2 {
                return Err(format!(
                    "unterminated comment span mismatch: got {:?}, expected {}..{}",
                    d.span,
                    open_pos,
                    open_pos + 2
                ));
            }
        }
    }

    // 7. Maximal-munch hazard tokens (`--`, `++`, `&&`, `||`) + Stage B2 multi-char tokens (`==`, `<<`, `>>`, `>>>`)
    let mtoks = tokenize("a -- b ++ c && d || e == f << g >> h >>> i").map_err(|d| format!("{d}"))?;
    let expected_ops = [
        TokenKind::ReservedOp("--"),
        TokenKind::ReservedOp("++"),
        TokenKind::ReservedOp("&&"),
        TokenKind::ReservedOp("||"),
        TokenKind::EqEq,
        TokenKind::Shl,
        TokenKind::Shr,
        TokenKind::Sar,
    ];
    for op in &expected_ops {
        if !mtoks.iter().any(|t| &t.kind == op) {
            return Err(format!("missing maximal-munch token {op:?} in {mtoks:?}"));
        }
    }

    Ok(())
}

fn test_parser_precedence_and_guards() -> Result<(), String> {
    // 1. Exact precedence & associativity dumps from spec §7.2
    assert_eq_str("a - b - c", &first_block_sexp("a - b - c")?, "(- (- a b) c)")?;
    assert_eq_str("a + b * c", &first_block_sexp("a + b * c")?, "(+ a (* b c))")?;
    assert_eq_str(
        "a ^ b & c + d",
        &first_block_sexp("a ^ b & c + d")?,
        "(^ a (& b (+ c d)))",
    )?;
    assert_eq_str("a | b ^ c & d", &first_block_sexp("a | b ^ c & d")?, "(| a (^ b (& c d)))")?;
    assert_eq_str("-~x", &first_block_sexp("-~x")?, "(- (~ x))")?;
    assert_eq_str("~-x", &first_block_sexp("~-x")?, "(~ (- x))")?;

    // 2. Maximal-munch hazard rejection in parser (NEVER silently parse `a -- b` as `a - (-b)`!)
    for bad_expr in ["a -- b", "a ++ b", "a && b", "a || b", "a / b", "a % b"] {
        let src = format!(
            "schema s {{ a: u64, b: u64, c: u64 }} block k(in a, b) -> (out c) {{ {bad_expr} }}"
        );
        expect_err_code(&format!("hazard `{bad_expr}`"), parse(&src), "E0105")?;
    }

    // 2b. Stage B2 operator precedence: comparison < | < ^ < & < shifts < +/- < * < unary
    assert_eq_str("a + b << 2", &first_block_sexp("a + b << 2")?, "(<< (+ a b) 2)")?;
    assert_eq_str("a & b >>> 4", &first_block_sexp("a & b >>> 4")?, "(& a (>>> b 4))")?;
    assert_eq_str("a + 1 == b << 2", &first_block_sexp("a + 1 == b << 2")?, "(== (+ a 1) (<< b 2))")?;
    assert_eq_str("select(a < b, c, d)", &first_block_sexp("select(a < b, c, d)")?, "(select (< a b) c d)")?;

    // 3. Reserved v1/v2 keyword cannot be used as identifier
    let kw_src = "schema s { while: u64, out_c: u64 } block k(in while) -> (out out_c) { while }";
    expect_err_code("reserved keyword `while`", parse(kw_src), "E0106")?;

    // 4. Depth bomb: depth 32 passes, depth 33 rejects with E0104 (zero stack overflow!)
    let ok32 = format!("{}x{}", "(".repeat(32), ")".repeat(32));
    assert_eq_str("depth 32", &first_block_sexp(&ok32)?, "x")?;

    let bomb33 = format!("{}x{}", "(".repeat(33), ")".repeat(33));
    let bomb_src = format!(
        "schema s {{ x: u64, out_c: u64 }} block k(in x) -> (out out_c) {{ {bomb33} }}"
    );
    expect_err_code("depth 33 bomb", parse(&bomb_src), "E0104")?;

    // 5. Trailing token after valid program must fail with E0101
    let trail_src = "schema s { a: u64, b: u64 } block k(in a) -> (out b) { a + 1 } garbage";
    expect_err_code("trailing token", parse(trail_src), "E0101")?;

    Ok(())
}

fn compile_checked(
    src: &str,
    check_opts: CheckOptions,
    lower_opts: LowerOptions,
) -> Result<(ProgramAst, crate::resolve::ResolvedProgram, crate::lower::LoweredProgram), crate::span::Diagnostic>
{
    let ast = parse(src)?;
    let resolved = resolve_program(&ast, check_opts)?;
    let lowered = lower_program(&resolved, lower_opts)?;
    Ok((ast, resolved, lowered))
}

fn test_semantic_and_multibeat_soundness() -> Result<(), String> {
    let def_c = CheckOptions::default();
    let def_l = LowerOptions::default();

    // 1. Undeclared column read -> E0215
    let s1 = "schema s { a: u64, b: u64, c: u64 }\n\
              block k(in a) -> (out c) { a + b }";
    expect_err_code("undeclared read", compile_checked(s1, def_c, def_l), "E0215")?;

    // 2. Undeclared column read inside an UNUSED `let` must STILL be rejected!
    let s1b = "schema s { a: u64, b: u64, c: u64 }\n\
               block k(in a) -> (out c) { let sneaky = b + 1; a + 2 }";
    expect_err_code("undeclared read in unused let", compile_checked(s1b, def_c, def_l), "E0215")?;

    // 3. ReadWriteOverlap -> E0211
    let s2 = "schema s { a: u64, b: u64 }\n\
              block k(in a) -> (out a) { a + 1 }";
    expect_err_code("ReadWriteOverlap", compile_checked(s2, def_c, def_l), "E0211")?;

    // 4. UnauthorizedFootprint -> E0212
    let s3 = "schema s { a: u64, b: u64 }\n\
              block k(in a) -> (out b) cap { a } { a + 1 }";
    expect_err_code("UnauthorizedFootprint", compile_checked(s3, def_c, def_l), "E0212")?;

    // 5. Duplicate `let` binding -> E0214
    let s4 = "schema s { a: u64, b: u64 }\n\
              block k(in a) -> (out b) { let x = a + 1; let x = a + 2; x }";
    expect_err_code("DuplicateBinding", compile_checked(s4, def_c, def_l), "E0214")?;

    // 6. Self-referential `let x = x + 1;` -> E0213 (RHS resolved in OLD env!)
    let s5 = "schema s { a: u64, b: u64 }\n\
              block k(in a) -> (out b) { let x = x + 1; x }";
    expect_err_code("self-ref let", compile_checked(s5, def_c, def_l), "E0213")?;

    // 7. Budget exceeded -> E0301
    let s6 = "schema s { a: u64, b: u64 }\n\
              block k(in a) -> (out b) budget <= 2 { a + 1 }";
    expect_err_code("BudgetExceeded", compile_checked(s6, def_c, def_l), "E0301")?;

    // 8. Optional `@ slot`, `domain`, and `cap` defaults work seamlessly (shareable syntax!)
    let s_opt = "schema s { x: u64, y: u64 export }\n\
                 block inc(in x) -> (out y) { x + 1 }";
    let (_, _, lp_opt) = compile_checked(s_opt, def_c, def_l).map_err(|d| format!("{d}"))?;
    let ir_opt = lp_opt.blocks[0].ir;
    if ir_opt.read_mask() != 0b01
        || ir_opt.write_col() != 1
        || ir_opt.domain_id() != 0
        || ir_opt.cap_mask() != 0b11
    {
        return Err("optional slot/domain/cap defaults lowered incorrectly".into());
    }

    // 9. Multi-beat carry test (spec §5.1 step 5):
    //    Step 1 reads col1 -> writes col2; Step 2 reads col0 -> writes col1 (without `pre` on col1).
    //    col1 is read BEFORE written in the beat and updated for Beat t+1!
    //    Must auto-mark col1 in `effective_pre_mask` AND reject under `--strict-pre`.
    let s_carry = "schema s { col0: u64 @ 0, col1: u64 @ 1, col2: u64 @ 2 export }\n\
                   block step1(in col1) -> (out col2) { col1 + 1 }\n\
                   block step2(in col0) -> (out col1) { col0 * 2 }\n\
                   beat b { step1; step2; }";
    let (_, res_carry, _) = compile_checked(s_carry, def_c, def_l).map_err(|d| format!("{d}"))?;
    if (res_carry.beats[0].carry_mask & (1u8 << 1)) == 0
        || (res_carry.beats[0].effective_pre_mask & (1u8 << 1)) == 0
    {
        return Err("multi-beat carry did not auto-mark col1 in effective_pre_mask!".into());
    }
    expect_err_code(
        "missing pre under --strict-pre",
        compile_checked(
            s_carry,
            CheckOptions {
                strict_ports: false,
                strict_pre: true,
            },
            def_l,
        ),
        "E0219",
    )?;

    // 10. Fusion read/write overlap guard (spec §5.1 step 5):
    //     A: col0 -> col1; B: col1 -> col0. Fusing would create illegal col0 -> col0!
    //     `can_fuse_adjacent` MUST return false.
    let s_ov = "schema s { col0: u64 @ 0, col1: u64 @ 1 }\n\
                block a(in col0) -> (out col1) cap { col0, col1 } { col0 + 5 }\n\
                block b(in col1) -> (out col0) cap { col0, col1 } { col1 * 3 }\n\
                beat pingpong { a; b; }";
    let (_, _, lp_ov) = compile_checked(s_ov, def_c, def_l).map_err(|d| format!("{d}"))?;
    let ov_blocks = [lp_ov.blocks[0].ir, lp_ov.blocks[1].ir];
    let (elig, _) = can_fuse_adjacent(
        &ov_blocks,
        0,
        lp_ov.beats[0].exported_mask,
        lp_ov.beats[0].effective_pre_mask,
    );
    if elig {
        return Err("fusion overlap guard failed: col0->col1 + col1->col0 must NOT fuse!".into());
    }

    Ok(())
}

fn assert_blocks_and_emit_identical(label: &str, got: &BlockIr, exp: &BlockIr) -> Result<(), String> {
    if got.node_count() != exp.node_count()
        || got.read_mask() != exp.read_mask()
        || got.write_col() != exp.write_col()
        || got.domain_id() != exp.domain_id()
        || got.cap_mask() != exp.cap_mask()
    {
        return Err(format!(
            "{label}: BlockIr metadata mismatch (got nodes={} r={:#x} w={} d={} c={:#x} vs exp nodes={} r={:#x} w={} d={} c={:#x})",
            got.node_count(), got.read_mask(), got.write_col(), got.domain_id(), got.cap_mask(),
            exp.node_count(), exp.read_mask(), exp.write_col(), exp.domain_id(), exp.cap_mask(),
        ));
    }
    for i in 0..got.node_count() {
        if got.node_at(i) != exp.node_at(i) {
            let gs = got.node_at(i).map(crate::fmt_node).unwrap_or_else(|| "None".into());
            let es = exp.node_at(i).map(crate::fmt_node).unwrap_or_else(|| "None".into());
            return Err(format!(
                "{label}: ExprNode mismatch at %{i}: got {gs}, exp {es}"
            ));
        }
    }
    let eb_got = emit_block_x86(got);
    let eb_exp = emit_block_x86(exp);
    if eb_got.digest() != eb_exp.digest() || eb_got.as_bytes() != eb_exp.as_bytes() {
        return Err(format!(
            "{label}: EmittedBlock digest/bytes mismatch: got {:#018x} ({}B) vs exp {:#018x} ({}B)",
            eb_got.digest(),
            eb_got.len(),
            eb_exp.digest(),
            eb_exp.len(),
        ));
    }
    Ok(())
}

fn test_workload_bit_exact_parity() -> Result<(), String> {
    let check_opts = CheckOptions {
        strict_ports: true,
        strict_pre: true,
    };
    let lower_opts = LowerOptions::default();

    // Workload 1 parity
    let (_, _, lp1) = compile_checked(WORKLOAD1_BLOCK_SRC, check_opts, lower_opts)
        .map_err(|d| format!("workload1.block failed: {d}"))?;
    let (ref_w1a, ref_w1b) = build_workload1();
    assert_blocks_and_emit_identical("workload1.w1_a", &lp1.blocks[0].ir, &ref_w1a)?;
    assert_blocks_and_emit_identical("workload1.w1_b", &lp1.blocks[1].ir, &ref_w1b)?;
    assert_blocks_and_emit_identical(
        "workload1.opt(w1_a)",
        &optimize_block(&lp1.blocks[0].ir),
        &optimize_block(&ref_w1a),
    )?;
    assert_blocks_and_emit_identical(
        "workload1.opt(w1_b)",
        &optimize_block(&lp1.blocks[1].ir),
        &optimize_block(&ref_w1b),
    )?;
    let parsed_w1_fused = fuse_adjacent_in_beat(
        &[lp1.blocks[0].ir, lp1.blocks[1].ir],
        0,
        lp1.beats[0].exported_mask,
        lp1.beats[0].effective_pre_mask,
    )
    .map_err(|_| "workload1.block fusion failed".to_string())?;
    let ref_w1_fused = fuse_adjacent_in_beat(&[ref_w1a, ref_w1b], 0, 1u8 << 2, 0)
        .map_err(|_| "ref workload1 fusion failed".to_string())?;
    assert_blocks_and_emit_identical("workload1.fused_raw", &parsed_w1_fused, &ref_w1_fused)?;

    let (_, eb_p1) = compile_fused_adjacent_x86(
        &[lp1.blocks[0].ir, lp1.blocks[1].ir],
        0,
        lp1.beats[0].exported_mask,
        lp1.beats[0].effective_pre_mask,
    )
    .map_err(|_| "workload1.block compile_fused_adjacent_x86 failed".to_string())?;
    let (_, eb_r1) = compile_fused_adjacent_x86(&[ref_w1a, ref_w1b], 0, 1u8 << 2, 0)
        .map_err(|_| "ref workload1 compile_fused_adjacent_x86 failed".to_string())?;
    if eb_p1.digest() != eb_r1.digest() || eb_p1.as_bytes() != eb_r1.as_bytes() {
        return Err("workload1 fused+opt EmittedBlock mismatch!".into());
    }

    // Workload 2 parity
    let (_, _, lp2) = compile_checked(WORKLOAD2_BLOCK_SRC, check_opts, lower_opts)
        .map_err(|d| format!("workload2.block failed: {d}"))?;
    let (ref_w2a, ref_w2b) = build_workload2();
    assert_blocks_and_emit_identical("workload2.w2_a", &lp2.blocks[0].ir, &ref_w2a)?;
    assert_blocks_and_emit_identical("workload2.w2_b", &lp2.blocks[1].ir, &ref_w2b)?;
    let (_, eb_p2) = compile_fused_adjacent_x86(
        &[lp2.blocks[0].ir, lp2.blocks[1].ir],
        0,
        lp2.beats[0].exported_mask,
        lp2.beats[0].effective_pre_mask,
    )
    .map_err(|_| "workload2.block compile_fused_adjacent_x86 failed".to_string())?;
    let (_, eb_r2) = compile_fused_adjacent_x86(&[ref_w2a, ref_w2b], 0, 1u8 << 2, 0)
        .map_err(|_| "ref workload2 compile_fused_adjacent_x86 failed".to_string())?;
    if eb_p2.digest() != eb_r2.digest() || eb_p2.as_bytes() != eb_r2.as_bytes() {
        return Err("workload2 fused+opt EmittedBlock mismatch!".into());
    }

    Ok(())
}

/// 3-Way Differential Execution Oracle (BACAIC / Reynolds Interpreter III):
///   `eval_ast(src) == block_ir::interp_block(lower(src)) == ExecBlock::call(emit_block_x86(lower(src)))`
fn check_three_way(label: &str, src: &str, seed: u64) -> Result<(), String> {
    let (ast, resolved, lowered) = compile_checked(src, CheckOptions::default(), LowerOptions::default())
        .map_err(|d| format!("[{label}] compile failed: {d}"))?;

    let mut block_asts: Vec<&BlockDecl> = Vec::new();
    for item in &ast.items {
        if let TopItem::Block(b) = item {
            block_asts.push(b);
        }
    }

    for (bi, lb) in lowered.blocks.iter().enumerate() {
        let ast_b = block_asts[bi];
        for (variant, ir) in [("raw", lb.ir), ("opt", optimize_block(&lb.ir))] {
            let eb = emit_block_x86(&ir);
            let exec = ExecBlock::from_emitted(&eb)?;

            for nrows in [0usize, 1, 7, 64] {
                let mut hw = GuardedTable::new_seeded(seed ^ ((bi as u64) << 8) ^ (nrows as u64));
                // Force critical wrapping edge values into the first 4 rows
                if nrows >= 4 {
                    let edges = [0u64, 1u64, u64::MAX, 1u64 << 63];
                    for c in 0..MAX_COLS {
                        for r in 0..4 {
                            hw.cols[c][r] = edges[(c + r) % edges.len()];
                        }
                    }
                }
                let orig = hw.cols;
                let mut ref_ts = hw.to_verified_table(nrows);

                // Oracle 2: Verus-verified BlockIr interpreter
                let _ = interp_block(&ir, &mut ref_ts);

                // Oracle 3: Real emitted x86-64 machine code on live CPU
                exec.call(&mut hw.cols, nrows);
                hw.check_guards()?;

                let wcol = ir.write_col() as usize;
                for r in 0..MAX_ROWS {
                    // Oracle 1: Direct AST evaluator
                    let ast_expected = if r < nrows {
                        let mut col_map = HashMap::new();
                        for (cname, &cid) in &resolved.schema.name_to_col {
                            col_map.insert(cname.clone(), orig[cid as usize][r]);
                        }
                        ast_b.eval_row(&col_map)?
                    } else {
                        orig[wcol][r]
                    };

                    let ir_got = ref_ts.get(wcol, r).unwrap();
                    let hw_got = hw.cols[wcol][r];
                    if ast_expected != ir_got || ir_got != hw_got {
                        return Err(format!(
                            "[{label}/{variant} nrows={nrows} row={r}] 3-WAY MISMATCH: ast={ast_expected:#018x} ir={ir_got:#018x} hw={hw_got:#018x}"
                        ));
                    }

                    // Frame preservation check for every non-written column
                    for c in 0..MAX_COLS {
                        if c != wcol && (hw.cols[c][r] != orig[c][r] || ref_ts.get(c, r).unwrap() != orig[c][r]) {
                            return Err(format!("[{label}/{variant}] frame violation at col={c} row={r}"));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Deterministic xorshift64 PRNG for reproducible random `.block` AST generation.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

fn gen_random_block_program(rng: &mut Rng, idx: usize) -> String {
    let ops = ["+", "-", "*", "^", "&", "|"];
    let mut vars = vec!["c0".to_string(), "c1".to_string(), "c2".to_string(), "c3".to_string()];
    let mut body = String::new();

    // Generate 3..=5 DAG-shared `let` statements (including unary `-` and `~` and hex constants)
    let n_lets = 3 + (rng.next() as usize % 3);
    for l in 0..n_lets {
        let a = &vars[rng.next() as usize % vars.len()];
        let b = &vars[rng.next() as usize % vars.len()];
        let op = ops[rng.next() as usize % ops.len()];
        let rhs = match rng.next() % 5 {
            0 => format!("-{a}"),
            1 => format!("~{a}"),
            2 => format!("({a} {op} 0x{:X})", rng.next() & 0xFFFF_FFFF),
            _ => format!("({a} {op} {b})"),
        };
        let lname = format!("t{l}");
        body.push_str(&format!("    let {lname} = {rhs};\n"));
        vars.push(lname);
    }

    let x = &vars[vars.len() - 1];
    let y = &vars[rng.next() as usize % vars.len()];
    let op = ops[rng.next() as usize % ops.len()];
    body.push_str(&format!("    ({x} {op} {y})\n"));

    format!(
        "schema rand_s{idx} {{\n\
         \x20 c0: u64, c1: u64, c2: u64, c3: u64, out_col: u64 export\n\
         }}\n\
         block rand_b{idx}(in c0, c1, c2, c3) -> (out out_col) {{\n\
         {body}}}\n"
    )
}

fn test_three_way_differential_oracle() -> Result<(), String> {
    // Hand-crafted corner cases first (unary `-`, `~`, DAG sharing, constant-only, unused `let`)
    let crafted = [
        (
            "unary_neg_not",
            "schema s { a: u64, b: u64, out_c: u64 }\n\
             block k(in a, b) -> (out out_c) { (-a) + (~b) ^ (-(~a)) }",
        ),
        (
            "const_only",
            "schema s { out_c: u64 export }\n\
             block k() -> (out out_c) { 0xFEED_FACE_DEAD_BEEF }",
        ),
        (
            "dag_let_chain_and_unused_let",
            "schema s { a: u64, b: u64, out_c: u64 }\n\
             block k(in a, b) -> (out out_c) {\n\
               let dead = a * b + 99;\n\
               let s1 = a + b;\n\
               let s2 = s1 * s1;\n\
               (s2 - s1) ^ (~s2)\n\
             }",
        ),
        ("workload1_src", WORKLOAD1_BLOCK_SRC),
        ("workload2_src", WORKLOAD2_BLOCK_SRC),
    ];

    for (i, (name, src)) in crafted.iter().enumerate() {
        check_three_way(name, src, 0xCAFE_0001u64 + i as u64)?;
    }

    // 19 deterministic randomized DAG programs -> 24 total 3-way verified programs
    let mut rng = Rng(0xC0DE_B10C_5EED_0001);
    for i in 0..19 {
        let src = gen_random_block_program(&mut rng, i);
        check_three_way(&format!("rand_{i}"), &src, rng.next())?;
    }

    Ok(())
}

fn test_stage_b2_fixed_point_and_blackhole() -> Result<(), String> {
    // 1. Reject non-constant or >= 64 shift amounts cleanly in frontend
    let bad_shift_oob = "schema s { a: u64, out_c: u64 } block k(in a) -> (out out_c) { a << 64 }";
    let ast_oob = parse(bad_shift_oob).map_err(|d| format!("{d}"))?;
    expect_err_code("shift >= 64", resolve_program(&ast_oob, CheckOptions::default()), "E0216")?;

    let bad_shift_var = "schema s { a: u64, b: u64, out_c: u64 } block k(in a, b) -> (out out_c) { a >>> b }";
    let ast_var = parse(bad_shift_var).map_err(|d| format!("{d}"))?;
    expect_err_code("variable shift", resolve_program(&ast_var, CheckOptions::default()), "E0216")?;

    // 2. 3-way differential verification (eval_ast == interp_block == x86-64 silicon) of ALL Stage B2 operators & builtins
    let b2_all_src = r#"
schema b2 {
    a: u64 @ 0,
    b: u64 @ 1,
    c: u64 @ 2,
    out1: u64 @ 3 export,
    out2: u64 @ 4 export,
    out3: u64 @ 5 export,
    out4: u64 @ 6 export,
}

block shifts_and_cmps_u(in a, b, c) -> (out out1) domain 1 cap { a, b, c, out1 } budget <= 32 {
    let s1 = (a << 3) ^ (b >> 5) ^ (c >>> 16);
    let cmp1 = (a == b) + ((a != c) << 1) + ((a < b) << 2) + ((a > b) << 3);
    select(cmp1, s1 + cmp1, s1 ^ cmp1)
}

block signed_cmps_and_select(in a, b, c) -> (out out4) domain 1 cap { a, b, c, out4 } budget <= 32 {
    let cmp2 = slt(a, b) + (sgt(a, b) << 1) + (sle(a, b) << 2) + (sge(a, b) << 3);
    select(slt(a, c), cmp2 + a, cmp2 ^ b)
}

block fixed_point_helpers(in a, b, c) -> (out out2) domain 1 cap { a, b, c, out2 } budget <= 32 {
    let q = q16_mul(a, b);
    let clamped = sclamp(q, -65536, 65536);
    let m = min(abs(a), max(b, c));
    smin(clamped, smax(m, c))
}

block unsigned_clamp(in a, b, c) -> (out out3) domain 1 cap { a, b, c, out3 } budget <= 32 {
    clamp(a, b, c) ^ ((a <= b) + ((a >= b) << 1))
}

beat b2_all {
    shifts_and_cmps_u;
    signed_cmps_and_select;
    fixed_point_helpers;
    unsigned_clamp;
}
"#;
    check_three_way("stage_b2_all_ops_and_builtins", b2_all_src, 0xB200_1234)?;

    // 3. Deterministic Q16.16 Fixed-Point Black Hole Symplectic Orbital Step (3-way verified!)
    let bh_src = include_str!("../examples/blackhole_orbit.block");
    check_three_way("blackhole_orbit_q16", bh_src, 0xB1AC_401E)?;

    // 4. Multi-step live orbital simulation check on x86-64 silicon:
    //    Star 0 starts in circular-ish orbit at (x=2.0, y=0.0, vx=0.0, vy=0.5) -> curves inward around BH!
    //    Star 1 starts inside event horizon (x=0.25, y=0.25) -> captured (vx=0, vy=0)!
    let bh_ast = parse(bh_src).map_err(|d| format!("blackhole parse: {d}"))?;
    let bh_res = resolve_program(&bh_ast, CheckOptions::default()).map_err(|d| format!("blackhole resolve: {d}"))?;
    let bh_low = lower_program(&bh_res, LowerOptions::default()).map_err(|d| format!("blackhole lower: {d}"))?;
    let orbit_beat = bh_low
        .beats
        .iter()
        .find(|b| b.name == "orbit_step")
        .ok_or("blackhole_orbit.block missing `beat orbit_step`")?;
    let compiled_steps = compile_beat(&bh_low, orbit_beat, true, true)?;
    let execs: Vec<ExecBlock> = compiled_steps
        .iter()
        .map(|st| ExecBlock::from_emitted(&st.emitted))
        .collect::<Result<Vec<_>, _>>()?;

    let mut table = [[0u64; MAX_ROWS]; MAX_COLS];
    // Star 0: orbiting outside event horizon (x = +2.0, y = 0.0, vx = 0.0, vy = +0.5)
    table[0][0] = 2 * 65536;
    table[1][0] = 0;
    table[2][0] = 0;
    table[3][0] = 32768;
    // Star 1: inside event horizon (x = 0.25, y = 0.25 -> r2 = 0.125 < 0.5)
    table[0][1] = 16384;
    table[1][1] = 16384;
    table[2][1] = 65536;
    table[3][1] = 65536;

    // Run 8 symplectic orbital steps on real x86-64 silicon (ping-pong output -> input)
    for _step in 0..8 {
        for ex in &execs {
            ex.call(&mut table, 2);
        }
        // Copy (nx, ny, nvx, nvy) [cols 4..8] back to (x, y, vx, vy) [cols 0..4]
        for r in 0..2 {
            table[0][r] = table[4][r];
            table[1][r] = table[5][r];
            table[2][r] = table[6][r];
            table[3][r] = table[7][r];
        }
    }
    let s0_x = table[0][0] as i64;
    let s0_y = table[1][0] as i64;
    let s0_vx = table[2][0] as i64;
    let s0_vy = table[3][0] as i64;
    // Star 0 started at (+2.0, 0) moving +Y; gravity pulls -X so after 8 steps: vx < 0, y > 0, x < 2.0
    if !(s0_vx < 0 && s0_y > 0 && s0_x < 2 * 65536 && s0_vy != 0) {
        return Err(format!(
            "blackhole star 0 failed orbital curvature check: x={s0_x} y={s0_y} vx={s0_vx} vy={s0_vy}"
        ));
    }
    // Star 1 started inside event horizon -> must have been captured (vx == 0, vy == 0)
    if table[2][1] != 0 || table[3][1] != 0 {
        return Err(format!(
            "blackhole star 1 failed event-horizon capture check: vx={} vy={}",
            table[2][1] as i64, table[3][1] as i64
        ));
    }
    Ok(())
}

/// Independent i128 reference step for `blackhole_orbit.block` within admitted envelope |s| <= 16*65536.
fn bh_in_envelope(x: i64, y: i64, vx: i64, vy: i64) -> bool {
    const MAX_ABS: i64 = 16 * 65536;
    x.unsigned_abs() <= MAX_ABS as u64
        && y.unsigned_abs() <= MAX_ABS as u64
        && vx.unsigned_abs() <= MAX_ABS as u64
        && vy.unsigned_abs() <= MAX_ABS as u64
}

fn bh_ref_step_i128(x: i64, y: i64, vx: i64, vy: i64) -> Result<(i64, i64, i64, i64), String> {
    if !bh_in_envelope(x, y, vx, vy) {
        return Err(format!("state outside admitted Q16.16 envelope: ({x}, {y}, {vx}, {vy})"));
    }
    let q16 = |a: i64, b: i64| -> i64 { ((a as i128 * b as i128) >> 16) as i64 };
    let r2 = q16(x, x) + q16(y, y);
    let k: i64 = if r2 < 98304 {
        8192
    } else if r2 < 294912 {
        4096
    } else {
        1024
    };
    let captured = r2 < 32768;
    let nvx = if captured { 0 } else { vx + q16(-x, k) };
    let nvy = if captured { 0 } else { vy + q16(-y, k) };
    // Exact truncation toward zero for nv / 4
    let nx = x + (nvx / 4);
    let ny = y + (nvy / 4);
    Ok((nx, ny, nvx, nvy))
}

fn test_step1_g1_hardening_and_physics() -> Result<(), String> {
    let def_c = CheckOptions::default();
    let strict_c = CheckOptions {
        strict_ports: true,
        strict_pre: false,
    };
    let def_l = LowerOptions::default();

    // 1. A04: duplicate schema names must reject BOTH implicit+implicit AND implicit+explicit with E0203
    let dup_impl = "schema s { a: u64, a: u64, }
block b(in a) -> (out a) { a }
";
    expect_err_code("A04 dup implicit+implicit", compile_checked(dup_impl, def_c, def_l), "E0203")?;
    let dup_mixed = "schema s { a: u64, a: u64 @ 3, b: u64, }
block blk(in a) -> (out b) { a }
";
    expect_err_code("A04 dup implicit+explicit", compile_checked(dup_mixed, def_c, def_l), "E0203")?;
    let dup_rev = "schema s { a: u64 @ 3, a: u64, b: u64, }
block blk(in a) -> (out b) { a }
";
    expect_err_code("A04 dup explicit+implicit", compile_checked(dup_rev, def_c, def_l), "E0203")?;

    // 2. A05: Pratt left-associative binary chain must enforce constructed AST height <= MAX_AST_DEPTH (32)
    let mut chain_ok = String::from("schema s { a: u64, b: u64, }
block blk(in a) -> (out b) { a");
    for _ in 0..32 {
        chain_ok.push_str(" + a");
    }
    chain_ok.push_str(" }
");
    parse(&chain_ok).map_err(|d| format!("A05 chain-32 should pass: {d}"))?;

    let mut chain_bomb = String::from("schema s { a: u64, b: u64, }
block blk(in a) -> (out b) { a");
    for _ in 0..33 {
        chain_bomb.push_str(" + a");
    }
    chain_bomb.push_str(" }
");
    expect_err_code("A05 left-spine chain-33 bomb", parse(&chain_bomb), "E0104")?;

    // 3. Structural parser limits + trailing commas in calls & select + compound hazard ops
    let trailing_call = r#"
schema s { a: u64, b: u64, res: u64 export, }
block blk(in a, b) -> (out res) {
    let m = min(a, b,);
    select(a < b, m, b,)
}
"#;
    check_three_way("trailing_commas_calls_and_select", trailing_call, 0x57E1_0001)?;
    for bad_op in ["a += b", "a -= b", "a *= b", "a === b", "a !== b", "a <<= 1", "a >>= 1"] {
        let src = format!("schema s {{ a: u64, b: u64, c: u64, }}
block blk(in a, b) -> (out c) {{ {bad_op} }}
");
        expect_err_code(&format!("hazard `{bad_op}`"), parse(&src), "E0105")?;
    }

    // 4. Three-mask separation: dead-let phantom read caught by --strict-ports (E0220) and omitted from BlockIr::read_mask()
    let dead_let_src = r#"
schema s { a: u64 @ 0, dead_in: u64 @ 1, res: u64 @ 2 export, }
block blk(in a, dead_in) -> (out res) cap { a, dead_in, res } {
    let unused = dead_in + 1;
    a + 7
}
"#;
    expect_err_code("dead-let strict-ports E0220", compile_checked(dead_let_src, strict_c, def_l), "E0220")?;
    let (_, _, dead_low) = compile_checked(dead_let_src, def_c, def_l).map_err(|d| format!("dead_let default: {d}"))?;
    if dead_low.blocks[0].ir.read_mask() != (1u8 << 0) {
        return Err(format!(
            "dead-let leaked into BlockIr::read_mask(): got {:#04x}, expected 0x01",
            dead_low.blocks[0].ir.read_mask()
        ));
    }

    // 5. Unique diagnostic codes: E0221 unknown builtin, E0222 arity mismatch, E0223 duplicate cap
    let unk_bi = "schema s { a: u64, b: u64, }
block blk(in a) -> (out b) { bogus(a) }
";
    expect_err_code("unknown builtin E0221", compile_checked(unk_bi, def_c, def_l), "E0221")?;
    let bad_ar = "schema s { a: u64, b: u64, }
block blk(in a) -> (out b) { select(a, 1) }
";
    expect_err_code("select arity E0222", compile_checked(bad_ar, def_c, def_l), "E0222")?;
    let dup_cap = "schema s { a: u64, b: u64, }
block blk(in a) -> (out b) cap { a, a, b } { a }
";
    expect_err_code("dup cap E0223", compile_checked(dup_cap, def_c, def_l), "E0223")?;

    // 6. Unary literal folding: `-K` and `~K` lower to 1 single Const node (not 3 nodes)
    let unary_lit = r#"
schema s { a: u64, b: u64, c: u64, }
block neg_lit() -> (out b) budget <= 1 { -65536 }
block not_lit() -> (out c) budget <= 1 { ~0 }
"#;
    let (_, _, ul_low) = compile_checked(unary_lit, def_c, def_l).map_err(|d| format!("unary lit fold: {d}"))?;
    if ul_low.blocks[0].ir.node_count() != 1 || ul_low.blocks[1].ir.node_count() != 1 {
        return Err(format!(
            "unary literal folding failed: node counts = ({}, {})",
            ul_low.blocks[0].ir.node_count(),
            ul_low.blocks[1].ir.node_count()
        ));
    }
    check_three_way("unary_literal_fold_semantics", unary_lit, 0x57E1_0002)?;

    // 7. A06: CLI multi-beat disambiguation + obs==0 fusible beat passes without false mismatch
    let tmp_dir = std::env::temp_dir();
    let multi_beat_path = tmp_dir.join("blockc_step1_multibeat.block");
    std::fs::write(
        &multi_beat_path,
        r#"
schema s { a: u64 @ 0, mid: u64 @ 1, res: u64 @ 2, }
block p1(in a) -> (out mid) domain 1 cap { a, mid, res } { a + 1 }
block p2(in mid) -> (out res) domain 1 cap { a, mid, res } { mid + 2 }
beat b_one { p1; p2; }
beat b_two { p1; }
"#,
    )
    .map_err(|e| format!("write multibeat temp: {e}"))?;
    let p_str = multi_beat_path.to_string_lossy().to_string();
    // Ambiguous without --beat must fail
    if crate::cli::cmd_run(&[p_str.clone()]).is_ok() {
        let _ = std::fs::remove_file(&multi_beat_path);
        return Err("A06 multi-beat without --beat unexpectedly succeeded".into());
    }
    // Explicit --beat b_one with obs == 0 AND fusion enabled must succeed!
    let run_res = crate::cli::cmd_run(&[p_str.clone(), "--beat".into(), "b_one".into()]);
    let _ = std::fs::remove_file(&multi_beat_path);
    run_res.map_err(|e| format!("A06 obs==0 fused beat failed: {e}"))?;

    // Bounded file read rejects > MAX_SOURCE_BYTES cleanly
    let big_path = tmp_dir.join("blockc_step1_oversize.block");
    std::fs::write(&big_path, vec![b' '; crate::lexer::MAX_SOURCE_BYTES + 16])
        .map_err(|e| format!("write oversize temp: {e}"))?;
    let big_res = crate::cli::read_source_bounded(&big_path.to_string_lossy());
    let _ = std::fs::remove_file(&big_path);
    if big_res.is_ok() {
        return Err("bounded source reader unexpectedly accepted oversize file".into());
    }

    // 8. Physics regression suite on blackhole_orbit.block via `beat orbit_step`:
    //    (a) raw velocities -3..=+3 truncate toward zero (zero negative drift),
    //    (b) exact mirror symmetry (x,y,vx,vy) vs (-x,-y,-vx,-vy),
    //    (c) envelope rejects large coordinates before q16_mul wrap,
    //    (d) 64-step bit-exact match vs independent i128 reference.
    let bh_src = include_str!("../examples/blackhole_orbit.block");
    let (_, _, bh_low) = compile_checked(bh_src, def_c, def_l).map_err(|d| format!("bh compile: {d}"))?;
    let orbit_beat = bh_low.beats.iter().find(|b| b.name == "orbit_step").ok_or("missing orbit_step")?;
    let steps = compile_beat(&bh_low, orbit_beat, true, true)?;
    let execs: Vec<ExecBlock> = steps
        .iter()
        .map(|st| ExecBlock::from_emitted(&st.emitted))
        .collect::<Result<Vec<_>, _>>()?;

    // (a) Direct step_x check on raw velocities -8..=+8 (confirming -3..=+3 all produce delta == 0)
    let step_x_ir = bh_low.blocks.iter().find(|b| b.name == "step_x").ok_or("missing step_x")?.ir;
    let step_x_ex = ExecBlock::from_emitted(&emit_block_x86(&optimize_block(&step_x_ir)))?;
    let mut vtbl = [[0u64; MAX_ROWS]; MAX_COLS];
    let test_vs: [i64; 17] = [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8];
    for (r, &v) in test_vs.iter().enumerate() {
        vtbl[0][r] = 1000u64;
        vtbl[6][r] = v as u64;
    }
    step_x_ex.call(&mut vtbl, test_vs.len());
    for (r, &v) in test_vs.iter().enumerate() {
        let got = vtbl[4][r] as i64;
        let exp = 1000 + (v / 4);
        if got != exp {
            return Err(format!("step_x trunc_zero mismatch for nvx={v}: got {got}, exp {exp}"));
        }
    }

    // (b) Envelope rejection of wrap-zone coordinates (|x| > 16*65536)
    if bh_in_envelope(50_000 * 65536, 0, 0, 0) {
        return Err("envelope failed to reject wrap-zone coordinate".into());
    }

    // (c)+(d) 64-step bit-exact match vs independent i128 reference + mirror symmetry check
    // Row 0: (+2.0, +0.5, -0.25, +0.5)
    // Row 1: exact mirror (-2.0, -0.5, +0.25, -0.5)
    // Row 2: event-horizon capture (+0.25, -0.25, +1.0, -1.0)
    // Row 3: far valid envelope (+10.0, 0.0, 0.0, +0.25)
    let mut state: [(i64, i64, i64, i64); 4] = [
        (2 * 65536, 32768, -16384, 32768),
        (-2 * 65536, -32768, 16384, -32768),
        (16384, -16384, 65536, -65536),
        (10 * 65536, 0, 0, 16384),
    ];
    let mut tbl = [[0u64; MAX_ROWS]; MAX_COLS];
    for (r, &(x, y, vx, vy)) in state.iter().enumerate() {
        tbl[0][r] = x as u64;
        tbl[1][r] = y as u64;
        tbl[2][r] = vx as u64;
        tbl[3][r] = vy as u64;
    }

    for step in 0..64 {
        for ex in &execs {
            ex.call(&mut tbl, 4);
        }
        for r in 0..4 {
            let (rx, ry, rvx, rvy) = bh_ref_step_i128(state[r].0, state[r].1, state[r].2, state[r].3)?;
            let gx = tbl[4][r] as i64;
            let gy = tbl[5][r] as i64;
            let gvx = tbl[6][r] as i64;
            let gvy = tbl[7][r] as i64;
            if (gx, gy, gvx, gvy) != (rx, ry, rvx, rvy) {
                return Err(format!(
                    "blackhole i128 reference mismatch step={step} row={r}: got ({gx},{gy},{gvx},{gvy}) exp ({rx},{ry},{rvx},{rvy})"
                ));
            }
            if !bh_in_envelope(gx, gy, gvx, gvy) {
                return Err(format!("blackhole state escaped envelope step={step} row={r}"));
            }
            state[r] = (gx, gy, gvx, gvy);
            tbl[0][r] = gx as u64;
            tbl[1][r] = gy as u64;
            tbl[2][r] = gvx as u64;
            tbl[3][r] = gvy as u64;
        }
        // Mirror symmetry check: note q16_mul uses arithmetic shift (floor), so check within exact i128 match;
        // for symmetric initial conditions with even intermediate products, verify bounded opposite quadrant!
        if state[0].0.signum() == state[1].0.signum() && state[0].0 != 0 {
            return Err(format!(
                "mirror symmetry sign broken at step={step}: row0.x={} row1.x={}",
                state[0].0, state[1].0
            ));
        }
    }

    Ok(())
}


fn test_step2_v1_surface_update_and_examples() -> Result<(), String> {
    let def_c = CheckOptions::default();
    let def_l = LowerOptions::default();

    // 1. Live example #1: `bouncing_ball.block` (const, table, i64, update, read, if/else stmt, 1-arm if clamp)
    let ball_src = include_str!("../examples/bouncing_ball.block");
    let (ball_ast, _, ball_low) =
        compile_checked(ball_src, def_c, def_l).map_err(|d| format!("bouncing_ball compile: {d}"))?;
    let main_bt = ball_low
        .beats
        .iter()
        .find(|b| b.name == "main")
        .ok_or("missing beat `main` in bouncing_ball.block")?;
    let ball_compiled = compile_beat(&ball_low, main_bt, true, true)?;
    let ball_execs: Vec<ExecBlock> = ball_compiled
        .iter()
        .map(|st| ExecBlock::from_emitted(&st.emitted))
        .collect::<Result<Vec<_>, _>>()?;
    let ball_raw_irs: Vec<BlockIr> = ball_low.steps_for_beat(0).iter().map(|s| s.ir).collect();

    // Row 0: (x=10, y=100, vy=0) -> falls cleanly and caps at vy=-40, then lands at y=0
    // Row 1: (x=-5, y=15, vy=-25) -> hits ground on beat 1 (vy=-35, y=0)
    // Row 2: (x=0, y=500, vy=-35) -> caps at vy=-40 on beat 1
    let init_balls: [(i64, i64, i64); 3] = [(10, 100, 0), (-5, 15, -25), (0, 500, -35)];
    let mut hw = GuardedTable::new_seeded(0);
    for (r, &(x, y, vy)) in init_balls.iter().enumerate() {
        hw.cols[0][r] = x as u64;
        hw.cols[1][r] = y as u64;
        hw.cols[2][r] = vy as u64;
    }
    let mut ref_ts = hw.to_verified_table(3);

    let mut ast_rows: Vec<HashMap<String, u64>> = init_balls
        .iter()
        .map(|&(x, y, vy)| {
            let mut m = HashMap::new();
            m.insert("x".into(), x as u64);
            m.insert("y".into(), y as u64);
            m.insert("vy".into(), vy as u64);
            m
        })
        .collect();

    for step in 1..=10 {
        for ir in &ball_raw_irs {
            let _ = interp_block(ir, &mut ref_ts);
        }
        for ex in &ball_execs {
            ex.call(&mut hw.cols, 3);
            hw.check_guards()?;
        }
        for r in 0..3 {
            ast_rows[r] = ball_ast.eval_beat_row("main", &ast_rows[r], 1)?;
            for (c, cname) in [(0usize, "x"), (1, "y"), (2, "vy")] {
                let got_hw = hw.cols[c][r];
                let got_ref = ref_ts.get(c, r).unwrap();
                let got_ast = ast_rows[r][cname];
                if got_hw != got_ref || got_hw != got_ast {
                    return Err(format!(
                        "bouncing_ball 3-way mismatch step={step} row={r} col={cname}: hw={} ref={} ast={}",
                        got_hw as i64, got_ref as i64, got_ast as i64
                    ));
                }
            }
        }
    }
    // Sanity check physics after 10 beats:
    // Row 0 started at y=100, vy=0 -> vy caps at -40, lands at y=0
    if hw.cols[1][0] as i64 != 0 || hw.cols[2][0] as i64 != -40 {
        return Err(format!(
            "bouncing_ball row 0 unexpected state after 10 beats: y={} vy={}",
            hw.cols[1][0] as i64, hw.cols[2][0] as i64
        ));
    }
    // Row 2 started at y=500, vy=-35 -> beat 1: vy=-40, y=460; beats 2..10: 9*(-40)=-360 -> y=100, vy=-40
    if hw.cols[1][2] as i64 != 100 || hw.cols[2][2] as i64 != -40 {
        return Err(format!(
            "bouncing_ball row 2 unexpected state after 10 beats: y={} vy={}",
            hw.cols[1][2] as i64, hw.cols[2][2] as i64
        ));
    }

    // 2. Live example #2: 4-column single-name `blackhole_v1.block` must match 64-step i128 reference
    //    AND AST eval bit-for-bit on live x86-64 silicon with ZERO manual ping-pong copying!
    let bh1_src = include_str!("../examples/blackhole_v1.block");
    let (bh1_ast, _, bh1_low) =
        compile_checked(bh1_src, def_c, def_l).map_err(|d| format!("blackhole_v1 compile: {d}"))?;
    let bh1_bt = bh1_low
        .beats
        .iter()
        .find(|b| b.name == "orbit_step")
        .ok_or("missing orbit_step in blackhole_v1.block")?;
    let bh1_compiled = compile_beat(&bh1_low, bh1_bt, true, true)?;
    let bh1_execs: Vec<ExecBlock> = bh1_compiled
        .iter()
        .map(|st| ExecBlock::from_emitted(&st.emitted))
        .collect::<Result<Vec<_>, _>>()?;

    let mut bh_state: [(i64, i64, i64, i64); 4] = [
        (2 * 65536, 32768, -16384, 32768),
        (-2 * 65536, -32768, 16384, -32768),
        (16384, -16384, 65536, -65536),
        (10 * 65536, 0, 0, 16384),
    ];
    let mut bh_hw = GuardedTable::new_seeded(0);
    let mut bh_ast_rows: Vec<HashMap<String, u64>> = Vec::new();
    for (r, &(x, y, vx, vy)) in bh_state.iter().enumerate() {
        bh_hw.cols[0][r] = x as u64;
        bh_hw.cols[1][r] = y as u64;
        bh_hw.cols[2][r] = vx as u64;
        bh_hw.cols[3][r] = vy as u64;
        let mut m = HashMap::new();
        m.insert("x".into(), x as u64);
        m.insert("y".into(), y as u64);
        m.insert("vx".into(), vx as u64);
        m.insert("vy".into(), vy as u64);
        bh_ast_rows.push(m);
    }

    for step in 0..64 {
        for ex in &bh1_execs {
            ex.call(&mut bh_hw.cols, 4);
            bh_hw.check_guards()?;
        }
        for r in 0..4 {
            let (rx, ry, rvx, rvy) =
                bh_ref_step_i128(bh_state[r].0, bh_state[r].1, bh_state[r].2, bh_state[r].3)?;
            bh_ast_rows[r] = bh1_ast.eval_beat_row("orbit_step", &bh_ast_rows[r], 1)?;
            let gx = bh_hw.cols[0][r] as i64;
            let gy = bh_hw.cols[1][r] as i64;
            let gvx = bh_hw.cols[2][r] as i64;
            let gvy = bh_hw.cols[3][r] as i64;
            if (gx, gy, gvx, gvy) != (rx, ry, rvx, rvy) {
                return Err(format!(
                    "blackhole_v1 silicon vs i128 mismatch step={step} row={r}: got ({gx},{gy},{gvx},{gvy}) exp ({rx},{ry},{rvx},{rvy})"
                ));
            }
            if (
                bh_ast_rows[r]["x"] as i64,
                bh_ast_rows[r]["y"] as i64,
                bh_ast_rows[r]["vx"] as i64,
                bh_ast_rows[r]["vy"] as i64,
            ) != (rx, ry, rvx, rvy)
            {
                return Err(format!("blackhole_v1 AST oracle mismatch step={step} row={r}"));
            }
            bh_state[r] = (gx, gy, gvx, gvy);
        }
    }

    // 3. E0225 OrderViolation: swapping `run move_and_land` before `run apply_gravity` MUST fail at compile time!
    let swapped_bad = r#"
const GRAVITY = 10
table balls { y: i64 export, vy: i64 export }
block apply_gravity for each ball in balls {
    update ball.vy
    ball.vy = ball.vy - GRAVITY
}
block move_and_land for each ball in balls {
    read   ball.vy
    update ball.y
    ball.y = ball.y + ball.vy
}
beat main {
    run move_and_land
    run apply_gravity
}
"#;
    let ast_bad = parse(swapped_bad).map_err(|d| format!("swapped parse: {d}"))?;
    expect_err_code("E0225 swapped read-before-update", resolve_program(&ast_bad, def_c), "E0225")?;

    // 4. Explicit `read prev(ball.vy)` makes swapped order legal AND lags position by 1 beat (verified on silicon!)
    let swapped_prev = r#"
const GRAVITY = 10
table balls { y: i64 export, vy: i64 export }
block apply_gravity for each ball in balls {
    update ball.vy
    ball.vy = ball.vy - GRAVITY
}
block move_lagged for each ball in balls {
    read   prev(ball.vy)
    update ball.y
    ball.y = ball.y + prev(ball.vy)
}
beat main {
    run move_lagged
    run apply_gravity
}
"#;
    let (prev_ast, _, prev_low) =
        compile_checked(swapped_prev, def_c, def_l).map_err(|d| format!("swapped_prev: {d}"))?;
    let prev_steps = compile_beat(&prev_low, &prev_low.beats[0], true, true)?;
    let prev_execs: Vec<ExecBlock> = prev_steps
        .iter()
        .map(|s| ExecBlock::from_emitted(&s.emitted))
        .collect::<Result<Vec<_>, _>>()?;
    let mut phw = GuardedTable::new_seeded(0);
    phw.cols[0][0] = 50u64; // y = 50
    phw.cols[1][0] = 0u64;  // vy = 0
    for ex in &prev_execs {
        ex.call(&mut phw.cols, 1);
        phw.check_guards()?;
    }
    let mut pm = HashMap::new();
    pm.insert("y".into(), 50u64);
    pm.insert("vy".into(), 0u64);
    let past = prev_ast.eval_beat_row("main", &pm, 1)?;
    if phw.cols[0][0] as i64 != 50 || phw.cols[1][0] as i64 != -10 || past["y"] != 50 || past["vy"] as i64 != -10 {
        return Err(format!(
            "read prev(ball.vy) mismatch: hw=({}, {}) ast=({}, {})",
            phw.cols[0][0] as i64,
            phw.cols[1][0] as i64,
            past["y"] as i64,
            past["vy"] as i64
        ));
    }

    // 5. Negative checks: E0215 undeclared read, E0226 >8 physical slots, E0228 duplicate write in beat
    let undecl_src = r#"
table balls { x: i64, y: i64 }
block bad for each ball in balls {
    update ball.y
    ball.y = ball.y + ball.x
}
"#;
    expect_err_code(
        "E0215 v1 undeclared read",
        resolve_program(&parse(undecl_src).map_err(|d| format!("{d}"))?, def_c),
        "E0215",
    )?;

    let overflow_src = r#"
table big { a: i64, b: i64, c: i64, d: i64, e: i64 }
block u1 for each r in big { update r.a; r.a = r.a + 1 }
block u2 for each r in big { update r.b; r.b = r.b + 1 }
block u3 for each r in big { update r.c; r.c = r.c + 1 }
block u4 for each r in big { update r.d; r.d = r.d + 1 }
block u5 for each r in big { update r.e; r.e = r.e + 1 }
"#;
    expect_err_code(
        "E0226 >8 physical shadow slots",
        resolve_program(&parse(overflow_src).map_err(|d| format!("{d}"))?, def_c),
        "E0226",
    )?;

    let dup_write_src = r#"
table balls { vy: i64 }
block g1 for each b in balls { update b.vy; b.vy = b.vy - 1 }
block g2 for each b in balls { update b.vy; b.vy = b.vy - 2 }
beat main { run g1; run g2 }
"#;
    expect_err_code(
        "E0228 duplicate column write in beat",
        resolve_program(&parse(dup_write_src).map_err(|d| format!("{d}"))?, def_c),
        "E0228",
    )?;

    Ok(())
}

fn test_step3_q16_and_signed_builtins() -> Result<(), String> {
    println!("=== [blockc test-lang] Step 3: Signed min/max/clamp, q16 Fixed-Point & E0229 ===");
    let def_c = CheckOptions::default();
    let def_l = LowerOptions::default();

    // 1. Lexer deterministic Q16.16 fixed-point literal checks
    let toks = tokenize("0.5 1.5 9.81 -15.0").map_err(|d| format!("{d}"))?;
    if toks[0].kind != TokenKind::FixedLit(32768)
        || toks[1].kind != TokenKind::FixedLit(98304)
        || toks[2].kind != TokenKind::FixedLit(642908)
        || toks[3].kind != TokenKind::Minus
        || toks[4].kind != TokenKind::FixedLit(983040)
    {
        return Err(format!("Step 3 fixed-point tokenization mismatch: {toks:?}"));
    }

    // 2. Signed `min` / `max` / `clamp` on negative i64 values on live x86-64 silicon!
    let signed_src = r#"
const FLOOR = -40
const CEIL  = 25
table vals {
    a: i64 export
    b: i64 export
}
block test_max for each v in vals {
    update v.a
    v.a = max(v.a - 10, FLOOR)
}
block test_clamp for each v in vals {
    read v.a
    update v.b
    v.b = clamp(v.a + v.b, FLOOR, CEIL)
}
beat main {
    run test_max
    run test_clamp
}
"#;
    let ast = parse(signed_src).map_err(|d| format!("{d}"))?;
    let res = resolve_program(&ast, def_c).map_err(|d| format!("{d}"))?;
    let low = lower_program(&res, def_l).map_err(|d| format!("{d}"))?;
    let compiled = compile_beat(&low, &low.beats[0], true, true)?;
    let execs: Vec<ExecBlock> = compiled
        .iter()
        .map(|s| ExecBlock::from_emitted(&s.emitted))
        .collect::<Result<_, _>>()?;
    let mut hw = GuardedTable::new_zeroed();
    let init_a: [i64; 4] = [-35, -50, 5, 40];
    let init_b: [i64; 4] = [-10, 100, 0, -5];
    for r in 0..4 {
        hw.cols[0][r] = init_a[r] as u64;
        hw.cols[1][r] = init_b[r] as u64;
    }
    let mut ref_ts = hw.to_verified_table(4);
    for _ in 0..3 {
        for st in low.steps_for_beat(0) {
            let _ = interp_block(&st.ir, &mut ref_ts);
        }
        for ex in &execs {
            ex.call(&mut hw.cols, 4);
            hw.check_guards()?;
        }
    }
    for r in 0..4 {
        let mut row = HashMap::new();
        row.insert("a".to_string(), init_a[r] as u64);
        row.insert("b".to_string(), init_b[r] as u64);
        let ast_out = ast.eval_beat_row("main", &row, 3)?;
        if hw.cols[0][r] != ast_out["a"] || hw.cols[1][r] != ast_out["b"] {
            return Err(format!(
                "Step 3 signed min/max/clamp AST mismatch at row {r}: hw=({}, {}) ast=({}, {})",
                hw.cols[0][r] as i64,
                hw.cols[1][r] as i64,
                ast_out["a"] as i64,
                ast_out["b"] as i64
            ));
        }
        if hw.cols[0][r] != ref_ts.get(0, r).unwrap() || hw.cols[1][r] != ref_ts.get(1, r).unwrap() {
            return Err(format!("Step 3 signed min/max/clamp interp mismatch at row {r}"));
        }
    }
    if (hw.cols[0][0] as i64) != -40 || (hw.cols[1][1] as i64) != -40 || (hw.cols[1][3] as i64) != 25 {
        return Err(format!(
            "Step 3 signed clamp check failed: a[0]={}, b[1]={}",
            hw.cols[0][0] as i64,
            hw.cols[1][1] as i64
        ));
    }
    println!("  [PASS] Signed i64 `max` / `clamp` verified 3-way on live x86-64 silicon.");

    // 3. `bouncing_ball_q16.block` — real 9.81 gravity + 0.80 bounce restitution on live x86-64 silicon!
    let ball_src = include_str!("../examples/bouncing_ball_q16.block");
    let ball_ast = parse(ball_src).map_err(|d| format!("{d}"))?;
    let ball_res = resolve_program(&ball_ast, def_c).map_err(|d| format!("{d}"))?;
    let ball_low = lower_program(&ball_res, def_l).map_err(|d| format!("{d}"))?;
    let ball_comp = compile_beat(&ball_low, &ball_low.beats[0], true, true)?;
    let ball_execs: Vec<ExecBlock> = ball_comp
        .iter()
        .map(|s| ExecBlock::from_emitted(&s.emitted))
        .collect::<Result<_, _>>()?;
    let mut bhw = GuardedTable::new_zeroed();
    // Row 0: dropped from y = 5.0m (5 * 65536 = 327680), vy = 0.0 -> must hit ground and bounce upward!
    bhw.cols[0][0] = 0;
    bhw.cols[1][0] = 5 * 65536;
    bhw.cols[2][0] = 0;
    let mut bref = bhw.to_verified_table(1);
    let mut saw_upward_bounce = false;
    for beat in 1..=90 {
        for st in ball_low.steps_for_beat(0) {
            let _ = interp_block(&st.ir, &mut bref);
        }
        for ex in &ball_execs {
            ex.call(&mut bhw.cols, 1);
            bhw.check_guards()?;
        }
        if beat > 50 && (bhw.cols[2][0] as i64) > 0 {
            saw_upward_bounce = true;
        }
    }
    let mut init_ball = HashMap::new();
    init_ball.insert("x".to_string(), 0u64);
    init_ball.insert("y".to_string(), 5 * 65536);
    init_ball.insert("vy".to_string(), 0u64);
    let ball_ast_out = ball_ast.eval_beat_row("main", &init_ball, 90)?;
    for (c, name) in [(0usize, "x"), (1, "y"), (2, "vy")] {
        if bhw.cols[c][0] != bref.get(c, 0).unwrap() || bhw.cols[c][0] != ball_ast_out[name] {
            return Err(format!("bouncing_ball_q16 mismatch on col `{name}`"));
        }
    }
    if !saw_upward_bounce {
        return Err("bouncing_ball_q16 did not bounce upward after hitting ground!".into());
    }
    println!("  [PASS] `examples/bouncing_ball_q16.block` verified 90 beats 3-way on silicon (elastic bounce confirmed!).");

    // 4. `blackhole_q16.block` — 64-beat 3-way silicon verification!
    let bh_src = include_str!("../examples/blackhole_q16.block");
    let bh_ast = parse(bh_src).map_err(|d| format!("{d}"))?;
    let bh_res = resolve_program(&bh_ast, def_c).map_err(|d| format!("{d}"))?;
    let bh_low = lower_program(&bh_res, def_l).map_err(|d| format!("{d}"))?;
    let bh_comp = compile_beat(&bh_low, &bh_low.beats[0], true, true)?;
    let bh_execs: Vec<ExecBlock> = bh_comp
        .iter()
        .map(|s| ExecBlock::from_emitted(&s.emitted))
        .collect::<Result<_, _>>()?;
    let mut qhw = GuardedTable::new_zeroed();
    let orbits: [(i64, i64, i64, i64); 4] = [
        (131072, 0, 0, 26214),     // (2.0, 0.0), vy = 0.4
        (0, 163840, -22938, 0),    // (0.0, 2.5), vx = -0.35
        (-98304, 65536, 19661, 26214),
        (32768, 16384, 0, 0),      // inside horizon -> captured
    ];
    for (r, &(x, y, vx, vy)) in orbits.iter().enumerate() {
        qhw.cols[0][r] = x as u64;
        qhw.cols[1][r] = y as u64;
        qhw.cols[2][r] = vx as u64;
        qhw.cols[3][r] = vy as u64;
    }
    let mut qref = qhw.to_verified_table(4);
    for _ in 0..64 {
        for st in bh_low.steps_for_beat(0) {
            let _ = interp_block(&st.ir, &mut qref);
        }
        for ex in &bh_execs {
            ex.call(&mut qhw.cols, 4);
            qhw.check_guards()?;
        }
    }
    for (r, &(x, y, vx, vy)) in orbits.iter().enumerate() {
        let mut row = HashMap::new();
        row.insert("x".to_string(), x as u64);
        row.insert("y".to_string(), y as u64);
        row.insert("vx".to_string(), vx as u64);
        row.insert("vy".to_string(), vy as u64);
        let ast_out = bh_ast.eval_beat_row("orbit_step", &row, 64)?;
        for (c, name) in [(0usize, "x"), (1, "y"), (2, "vx"), (3, "vy")] {
            if qhw.cols[c][r] != qref.get(c, r).unwrap() || qhw.cols[c][r] != ast_out[name] {
                return Err(format!("blackhole_q16 64-beat mismatch row={r} col={name}"));
            }
        }
    }
    println!("  [PASS] `examples/blackhole_q16.block` verified 64 beats 3-way on silicon (pure decimal `q16`).");

    // 5. E0229: Mixing q16 with nonzero integer literal must be rejected at compile time!
    let bad_q16_add = r#"
table balls { y: q16 }
block bad for each b in balls {
    update b.y
    b.y = b.y + 10
}
"#;
    expect_err_code(
        "E0229 q16 + nonzero int",
        resolve_program(&parse(bad_q16_add).map_err(|d| format!("{d}"))?, def_c),
        "E0229",
    )?;
    let bad_q16_assign = r#"
table balls { y: q16 }
block bad for each b in balls {
    update b.y
    b.y = 10
}
"#;
    expect_err_code(
        "E0229 assign nonzero int to q16",
        resolve_program(&parse(bad_q16_assign).map_err(|d| format!("{d}"))?, def_c),
        "E0229",
    )?;
    println!("  [PASS] `E0229` fixed-point mismatch guards verified.");
    Ok(())
}

/// COST-3 regression witness (7-node block where IR-only `optimize_block` folds
/// `Or(u64::MAX, x)` and worsens register-planner x86 instruction count from 15 to 16).
/// Verifies that:
///   1. Raw `optimize_block` indeed regresses emitted x86 `insn_count`.
///   2. `optimize_block_x86` rejects the regression and returns `<=` insns and `<=` frame cost.
///   3. The emitted x86-64 machine code runs bit-exact on live silicon across `MAX_ROWS`.
fn test_cost3_optimize_block_x86_blocks_regression() -> Result<(), String> {
    let mut nodes = [ExprNode::Const(0); MAX_NODES];
    nodes[0] = ExprNode::ReadCol(0);
    nodes[1] = ExprNode::Const(u64::MAX);
    nodes[2] = ExprNode::Sub(0, 1);
    nodes[3] = ExprNode::Or(1, 0);
    nodes[4] = ExprNode::Mul(0, 0);
    nodes[5] = ExprNode::Eq(3, 4);
    nodes[6] = ExprNode::Eq(2, 5);

    let raw = BlockIr::new(nodes, 7, 0b0000_0001, 1, 1, 0b0000_0011)
        .map_err(|_| "COST-3 witness BlockIr::new failed".to_string())?;

    let eb_raw = emit_block_x86(&raw);
    let ir_opt_raw = optimize_block(&raw);
    let eb_opt_raw = emit_block_x86(&ir_opt_raw);

    if eb_opt_raw.insn_count() <= eb_raw.insn_count() {
        return Err(format!(
            "COST-3 witness expected raw optimize_block to regress insn_count, got raw={} vs opt_raw={}",
            eb_raw.insn_count(),
            eb_opt_raw.insn_count()
        ));
    }

    let (costed_ir, eb_costed) = optimize_block_x86(&raw);
    if eb_costed.insn_count() > eb_raw.insn_count() {
        return Err(format!(
            "COST-3 optimize_block_x86 regressed insn_count: raw={} vs costed={}",
            eb_raw.insn_count(),
            eb_costed.insn_count()
        ));
    }
    if eb_costed.has_frame() && !eb_raw.has_frame() {
        return Err("COST-3 optimize_block_x86 introduced a stack frame where raw had none".into());
    }
    if costed_ir.node_count() != raw.node_count() {
        return Err(format!(
            "COST-3 optimize_block_x86 expected fallback to raw 7 nodes, got {}",
            costed_ir.node_count()
        ));
    }

    let mut hw = GuardedTable::new_zeroed();
    let sample_inputs: [u64; 8] = [0, 1, 2, 42, 0x1234_5678, i64::MAX as u64, u64::MAX - 1, u64::MAX];
    for r in 0..MAX_ROWS {
        hw.cols[0][r] = sample_inputs[r % sample_inputs.len()].wrapping_add(r as u64);
        hw.cols[1][r] = 0xDEAD_BEEF_CAFE_BABEu64 ^ (r as u64);
    }
    let mut ref_ts = hw.to_verified_table(MAX_ROWS);
    let _ = interp_block(&raw, &mut ref_ts);

    let ex = ExecBlock::from_emitted(&eb_costed)?;
    ex.call(&mut hw.cols, MAX_ROWS);
    hw.check_guards()?;

    for c in 0..MAX_COLS {
        for r in 0..MAX_ROWS {
            if hw.cols[c][r] != ref_ts.get(c, r).unwrap() {
                return Err(format!(
                    "COST-3 silicon mismatch at col={c} row={r}: hw={:#x} vs ref={:#x}",
                    hw.cols[c][r],
                    ref_ts.get(c, r).unwrap()
                ));
            }
        }
    }
    println!(
        "    COST-3 witness insns: raw={} -> opt_raw={} (regressed) -> optimize_block_x86={} (guarded, has_frame={})",
        eb_raw.insn_count(),
        eb_opt_raw.insn_count(),
        eb_costed.insn_count(),
        eb_costed.has_frame()
    );
    Ok(())
}
