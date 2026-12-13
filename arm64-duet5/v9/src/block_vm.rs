#![allow(dead_code)]
// CREATEOS V9 Block IR v1 VM: one EL0 interpreter, assembled twice from one .macro, once into
// .user_a_text (user_a_anim_frame) and once into .user_b_text (user_b_anim_frame).
//
// Entry (from the kernel): x0 = f (1..=360). No stack, no ret/blr/br, no literal pools.
// Data addresses: only `adrp x20, __secret_<o>` + `add :lo12:` (PC-relative). The only branch
// leaving the VM is the approved same-section `b user_<o>_render`.
//
// Private page layout, S = __secret_<o> (x20):
//   S - 32768  ops: 16-byte LE records [tag,dst,a,b,c,0,0,0, imm:i64], count records, then
//              one all-zero terminator record. Read only (never written by the VM).
//   S + 0      mem: 16 regions x 8 rows x i64 (region r row i at S + r*64 + i*8)
//   S + 1024   regs: 32 x i64
//   S + 1280   count (u64, 1..=255, excluding the terminator)   [kernel writes]
//   S + 1288   budget (u64, dispatched records)                 [kernel writes]
//   S + 1296   steps  (u64, fully executed records)             [VM writes]
//   S + 1304   status (u64, 0 ok / 1 fuel / 2 invalid)          [VM writes]
//   S + 1536   kernel-confirmed snapshot (renderer input), S + 1792..4095 renderer state.
//
// Flow: SYS_BEAT_BEGIN(f) must return 0, else SYS_EXIT(EXIT_x_BEGIN) without a commit.
// Preflight checks the count, every record (tag 1..=18, operand ranges, all unused bytes zero,
// imm zero unless SetConst) and the all-zero terminator before any mem/reg write; any failure
// is status 2 with steps 0. Execution charges one unit of budget per record before running it;
// on exhaustion it stops with status 1 and leaves the partly updated (dirty) candidate.
// steps/status are stored, then SYS_BEAT_COMMIT(f) is always called:
//   0 -> b user_<o>_render with x0 = f, x1 = S;  1 or 2 -> SYS_EXIT(result);
//   anything else -> SYS_EXIT(EXIT_x_COMMIT). A returning SYS_EXIT is followed by
//   SYS_EXIT(0xfe) forever.
//
// Canonical record rule (strict, checked per tag): fields that a tag does not use must be 0.
//   1 SetConst  dst<32 reg, a=b=c=0, imm any      2 Fill   dst<16, a<32 reg, b=c=0, imm=0
//   3..6 unary  dst,a<16, b=c=0, imm=0            7..16    dst,a,b<16, c=0, imm=0
//   17 MapSelect dst,a,b,c<16, imm=0              bytes 5..7 always 0.
//   18 Repeat with fuel=0 and empty body, condition register a, all else zero.
//   Also track reference work (S + 1312): one per instruction plus eight per map or fill.
// One `tst` per record against a per-tag mask does all of this.
//
// Semantics (wrapping i64, row by row; dst may alias any source):
//   3 Copy, 4 Neg, 5 LogNot (x==0 -> 1 else 0), 6 BitNot, 7 Add, 8 Sub, 9 Mul (low 64),
//   10 Q16MulWide = low 64 bits of floor(a*b / 65536) via mul + smulh + extr #16,
//   11 Eq, 12 LtS, 13 LtU (0/1), 14 And, 15 Or, 16 Xor, 17 MapSelect (a!=0 ? b : c).

pub const SYS_EXIT: u64 = 4;
pub const SYS_BEAT_BEGIN: u64 = 9;
pub const SYS_BEAT_COMMIT: u64 = 10;

/// Ops live this many bytes below the secret page (bottom of the private stack).
pub const OPS_BELOW_SECRET: u64 = 32768;
pub const RECORD_BYTES: u64 = 16;
pub const MAX_RECORDS: u64 = 255;
pub const MEM_OFF: u64 = 0;
pub const REGS_OFF: u64 = 1024;
pub const COUNT_OFF: u64 = 1280;
pub const BUDGET_OFF: u64 = 1288;
pub const STEPS_OFF: u64 = 1296;
pub const STATUS_OFF: u64 = 1304;
pub const SNAPSHOT_OFF: u64 = 1536;

pub const STATUS_OK: u64 = 0;
pub const STATUS_FUEL: u64 = 1;
pub const STATUS_INVALID: u64 = 2;

/// SYS_BEAT_BEGIN returned nonzero (no commit is attempted).
pub const EXIT_A_BEGIN: u64 = 0xe1;
/// SYS_BEAT_COMMIT returned something other than 0, 1 or 2.
pub const EXIT_A_COMMIT: u64 = 0xe2;
pub const EXIT_B_BEGIN: u64 = 0xe9;
pub const EXIT_B_COMMIT: u64 = 0xea;
pub const EXIT_RETURNED: u64 = 0xfe;

pub const TAG_END: u8 = 0;
pub const TAG_SET_CONST: u8 = 1;
pub const TAG_FILL: u8 = 2;
pub const TAG_COPY: u8 = 3;
pub const TAG_NEG: u8 = 4;
pub const TAG_LOG_NOT: u8 = 5;
pub const TAG_BIT_NOT: u8 = 6;
pub const TAG_ADD: u8 = 7;
pub const TAG_SUB: u8 = 8;
pub const TAG_MUL: u8 = 9;
pub const TAG_Q16_MUL_WIDE: u8 = 10;
pub const TAG_EQ: u8 = 11;
pub const TAG_LT_S: u8 = 12;
pub const TAG_LT_U: u8 = 13;
pub const TAG_AND: u8 = 14;
pub const TAG_OR: u8 = 15;
pub const TAG_XOR: u8 = 16;
pub const TAG_MAP_SELECT: u8 = 17;
pub const TAG_REPEAT_ZERO: u8 = 18;

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
// ---------------- Block IR v1 VM (macros prefixed bvm_, purged at the end) ----------------
// x19 f, x20 secret S, x21 ops base, x22 record cursor, x23 steps, x24 budget, x25 count,
// x9 status, x10..x17 scratch, x1..x4 row values. x18 is never touched.

.macro bvm_exit_x0
    mov x8, #4
    svc #0
1:  mov x0, #0xfe
    mov x8, #4
    svc #0
    b 1b
.endm

.macro bvm_owner o, ebegin, ecommit
.pushsection .user_\o\()_text, "ax", %progbits
.balign 4
.global user_\o\()_anim_frame
.type user_\o\()_anim_frame, %function
user_\o\()_anim_frame:
    mov x19, x0
    adrp x20, __secret_\o
    add x20, x20, :lo12:__secret_\o
    sub x21, x20, #8, lsl #12           // ops = S - 32768
    mov x8, #9                          // SYS_BEAT_BEGIN(f)
    svc #0
    cbnz x0, bvm_\o\()_begin_fail

    // ---- preflight: reads only ----
    mov x5, #0
    mov x23, #0                         // steps
    mov x9, #2                          // status: invalid until proven otherwise
    ldr x25, [x20, #1280]               // count
    ldr x24, [x20, #1288]               // budget
    sub x10, x25, #1
    cmp x10, #254
    b.hi bvm_\o\()_finish               // count outside 1..=255
    mov x22, x21
    mov x11, x25
bvm_\o\()_pf_next:
    ldp x12, x13, [x22], #16            // x12 = header bytes 0..7, x13 = imm
    ubfx x14, x12, #0, #8               // tag
    cbz x14, bvm_\o\()_finish
    cmp x14, #1
    b.ne bvm_\o\()_pf_not_const
    movn x15, #0x1fff                   // SetConst: dst<32, a=b=c=0, bytes 5..7 = 0
    b bvm_\o\()_pf_test
bvm_\o\()_pf_not_const:
    cbnz x13, bvm_\o\()_finish          // imm must be 0
    movn x15, #0x0fff                   // 0xffff_ffff_ffff_f000
    cmp x14, #2
    b.ne bvm_\o\()_pf_not_fill
    movk x15, #0xffe0, lsl #16          // Fill: dst<16, a<32, b=c=0
    b bvm_\o\()_pf_test
bvm_\o\()_pf_not_fill:
    cmp x14, #6
    b.hi bvm_\o\()_pf_wide
    movk x15, #0xfff0, lsl #16          // unary 3..6: dst,a<16, b=c=0
    b bvm_\o\()_pf_test
bvm_\o\()_pf_wide:
    movk x15, #0xf0f0, lsl #16          // binary 7..16: dst,a,b<16, c=0
    cmp x14, #16
    b.ls bvm_\o\()_pf_test
    cmp x14, #17
    b.eq bvm_\o\()_select_pf
    cmp x14, #18
    b.ne bvm_\o\()_finish
    movn x15, #0x00ff
    movk x15, #0xffe0, lsl #16
    b bvm_\o\()_pf_test
bvm_\o\()_select_pf:
    movk x15, #0xfff0, lsl #32          // MapSelect: dst,a,b,c<16
bvm_\o\()_pf_test:
    tst x12, x15
    b.ne bvm_\o\()_finish
    subs x11, x11, #1
    b.ne bvm_\o\()_pf_next
    ldp x12, x13, [x22]                 // terminator must be all zero
    orr x12, x12, x13
    cbnz x12, bvm_\o\()_finish

    // ---- execute ----
    mov x9, #0
    mov x22, x21
bvm_\o\()_rec:
    cmp x23, x24
    b.hs bvm_\o\()_fuel                 // budget spent before this record
    ldp x12, x13, [x22], #16
    ubfx x14, x12, #0, #8               // tag
    ubfx x15, x12, #8, #8               // dst
    ubfx x16, x12, #16, #8              // a
    add x5, x5, #1
    cmp x14, #18
    b.ne bvm_\o\()_normal
    add x16, x20, x16, lsl #3
    ldr x1, [x16, #1024]
    cmp x1, #0
    cset x1, ne
    orr x9, x9, x1
    b bvm_\o\()_done
bvm_\o\()_normal:
    cmp x14, #2
    b.lo bvm_\o\()_constant
    add x5, x5, #8
    b.hi bvm_\o\()_map
    b.eq bvm_\o\()_fill
bvm_\o\()_constant:
    add x15, x20, x15, lsl #3           // SetConst: regs[dst] = imm
    str x13, [x15, #1024]
    b bvm_\o\()_done
bvm_\o\()_fill:
    add x16, x20, x16, lsl #3
    ldr x1, [x16, #1024]                // regs[a]
    add x15, x20, x15, lsl #6
    stp x1, x1, [x15]
    stp x1, x1, [x15, #16]
    stp x1, x1, [x15, #32]
    stp x1, x1, [x15, #48]
    b bvm_\o\()_done
bvm_\o\()_map:
    ubfx x17, x12, #24, #8              // b
    ubfx x10, x12, #32, #8              // c
    add x15, x20, x15, lsl #6
    add x16, x20, x16, lsl #6
    add x17, x20, x17, lsl #6
    add x10, x20, x10, lsl #6
    mov x11, #0                         // row byte offset
bvm_\o\()_row:
    ldr x1, [x16, x11]
    ldr x2, [x17, x11]
    cmp x14, #9
    b.hi bvm_\o\()_t10_17
    cmp x14, #6
    b.hi bvm_\o\()_t7_9
    cmp x14, #4
    b.lo bvm_\o\()_copy
    b.eq bvm_\o\()_neg
    cmp x14, #5
    b.eq bvm_\o\()_lognot
    mvn x4, x1                          // 6 BitNot
    b bvm_\o\()_store
bvm_\o\()_copy:
    mov x4, x1
    b bvm_\o\()_store
bvm_\o\()_neg:
    neg x4, x1
    b bvm_\o\()_store
bvm_\o\()_lognot:
    cmp x1, #0
    cset x4, eq
    b bvm_\o\()_store
bvm_\o\()_t7_9:
    cmp x14, #8
    b.lo bvm_\o\()_add
    b.eq bvm_\o\()_sub
    mul x4, x1, x2                      // 9 Mul
    b bvm_\o\()_store
bvm_\o\()_add:
    add x4, x1, x2
    b bvm_\o\()_store
bvm_\o\()_sub:
    sub x4, x1, x2
    b bvm_\o\()_store
bvm_\o\()_t10_17:
    cmp x14, #13
    b.hi bvm_\o\()_t14_17
    cmp x14, #11
    b.lo bvm_\o\()_q16
    b.eq bvm_\o\()_eq
    cmp x1, x2                          // 12 LtS / 13 LtU
    cset x4, lt
    cset x3, lo
    cmp x14, #12
    csel x4, x4, x3, eq
    b bvm_\o\()_store
bvm_\o\()_q16:
    mul x3, x1, x2                      // 10 Q16MulWide: bits 16..79 of the i128 product
    smulh x4, x1, x2
    extr x4, x4, x3, #16
    b bvm_\o\()_store
bvm_\o\()_eq:
    cmp x1, x2
    cset x4, eq
    b bvm_\o\()_store
bvm_\o\()_t14_17:
    cmp x14, #15
    b.lo bvm_\o\()_and
    b.eq bvm_\o\()_or
    cmp x14, #16
    b.eq bvm_\o\()_xor
    ldr x3, [x10, x11]                  // 17 MapSelect: a != 0 ? b : c
    cmp x1, #0
    csel x4, x2, x3, ne
    b bvm_\o\()_store
bvm_\o\()_and:
    and x4, x1, x2
    b bvm_\o\()_store
bvm_\o\()_or:
    orr x4, x1, x2
    b bvm_\o\()_store
bvm_\o\()_xor:
    eor x4, x1, x2
bvm_\o\()_store:
    str x4, [x15, x11]
    add x11, x11, #8
    cmp x11, #64
    b.ne bvm_\o\()_row
bvm_\o\()_done:
    add x23, x23, #1
    cmp x23, x25
    b.ne bvm_\o\()_rec
    b bvm_\o\()_finish                  // x9 = 0
bvm_\o\()_fuel:
    mov x9, #1
bvm_\o\()_finish:
    str x23, [x20, #1296]
    str x9, [x20, #1304]
    str x5, [x20, #1312]
    mov x0, x19
    mov x8, #10                         // SYS_BEAT_COMMIT(f), also after fuel/invalid
    svc #0
    cbz x0, bvm_\o\()_render
    cmp x0, #2
    b.ls bvm_\o\()_exit                 // 1 or 2: withheld, SYS_EXIT(result)
    mov x0, #\ecommit
    b bvm_\o\()_exit
bvm_\o\()_begin_fail:
    mov x0, #\ebegin
bvm_\o\()_exit:
    bvm_exit_x0
bvm_\o\()_render:
    mov x0, x19
    mov x1, x20
    b user_\o\()_render
.size user_\o\()_anim_frame, . - user_\o\()_anim_frame
.popsection
.endm

bvm_owner a, 0xe1, 0xe2
bvm_owner b, 0xe9, 0xea

.purgem bvm_owner
.purgem bvm_exit_x0
"#,
    options(raw)
);
