// CREATEOS V9 EL0 programs: hand-written assembly in two text sections.
//   .user_a_text  PROC A (ASID 1): user_a_ipc_main, user_a_worker, user_a_secret, rogue_a_kread,
//                 rogue_a_fb, rogue_a_wx, rogue_a_sysreg, rogue_a_read_proc_b, user_a_render
//   .user_b_text  PROC B (ASID 2): user_b_ipc_main, user_smp_worker, user_b_secret,
//                 rogue_b_write_proc_a, user_b_render
// user_a_anim_frame / user_b_anim_frame are the Block VM entries (src/block_vm.rs); after a
// successful SYS_BEAT_COMMIT they `b user_a_render` / `b user_b_render` in the same section.
// ABI: svc #0, number in x8, one argument/result in x0; the kernel preserves x1..x30, SP, flags.
// No stack, no calls, no ret/blr, no literal pools. Only direct branches inside the own
// section (except rogue_a_wx `br x0`). The only data addresses are the secret page passed in
// x1 and one PC-relative adrp/add of the own canvas into x20 (__canvas_a or __canvas_b,
// 512x256 u32 0xffRRGGBB, row stride 2048 bytes).
// Every SYS_EXIT that returns is followed by SYS_EXIT(0xfe) forever.
//
// Renderer ABI: x0 = f (1..=360), x1 = __secret_a / __secret_b.
//   [x1 + 1536 ..)  kernel-confirmed post-commit snapshot, signed Q16.16 i64 columns of 8:
//                   A: x, y, vx, vy; B: x, y, vy. Read only.
//   [x1 + 1792 .. 4096)  renderer state, initially zero. Used: u16 tag[64] at +0 (frame that
//                   filled each ring slot), u32 point[64][8] at +128 (packed pixels), 2176 B.
// Each frame redraws the whole canvas; trails come from the ring of committed positions, so a
// frame that never committed leaves a gap instead of invented motion. Nothing is simulated.
//   A: space vignette and stars, accretion ring at r^2 = 0.5 with a rotating Doppler-style
//      hot side, black event horizon with a bright inner rim, subtle near/mid tier circles
//      (r^2 = 1.5, 4.5), 63-frame fading cyan orbital trails, glowing cyan/white particles
//      (half intensity once vx = vy = 0), cyan progress groove.
//   B: warm dusk wall with unit grid, crisp floor line at y = 0 over a perspective floor grid,
//      28-frame amber trails, floor ripple rings at each first-contact frame (24 frames),
//      contact glow under each ball, shaded glowing amber balls (x wrapped modulo 16 units),
//      amber progress groove.
// Exit codes: 0x11 / 0x22 IPC ok, 0 frame ok, slot for workers, the loaded value for
// *_secret, distinct codes > 0x80 for every failure.

pub const SYS_CLOCK: u64 = 1;
pub const SYS_EXIT: u64 = 4;
pub const SYS_IPC_SEND: u64 = 6;
pub const SYS_IPC_RECV: u64 = 7;
pub const SYS_WHOAMI: u64 = 8;
pub const EAGAIN: u64 = u64::MAX;
pub const IPC_ROUNDS: u64 = 64;
pub const ANIM_FRAMES: u64 = 360;
pub const RETRY_DELAY: u64 = 16384;

/// Renderer layout inside the secret page (byte offsets from x1).
pub const SNAPSHOT_OFF: usize = 1536;
pub const STATE_OFF: usize = 1792;
pub const STATE_END: usize = 4096;
/// Bytes of renderer state actually used (tag ring + point ring).
pub const STATE_USED: usize = 128 + 64 * 8 * 4;

pub const EXIT_A_IPC_OK: u64 = 0x11;
pub const EXIT_B_IPC_OK: u64 = 0x22;
pub const EXIT_FRAME_OK: u64 = 0;
pub const EXIT_A_SEND_ERR: u64 = 0x81;
pub const EXIT_A_SEND_TIMEOUT: u64 = 0x82;
pub const EXIT_A_RECV_TIMEOUT: u64 = 0x83;
pub const EXIT_A_BAD_REPLY: u64 = 0x84;
pub const EXIT_B_RECV_TIMEOUT: u64 = 0x91;
pub const EXIT_B_BAD_REQUEST: u64 = 0x92;
pub const EXIT_B_SEND_ERR: u64 = 0x93;
pub const EXIT_B_SEND_TIMEOUT: u64 = 0x94;
pub const EXIT_A_FRAME_RANGE: u64 = 0xa1;
pub const EXIT_B_FRAME_RANGE: u64 = 0xb1;
pub const EXIT_ROGUE_A_KREAD: u64 = 0xc1;
pub const EXIT_ROGUE_A_FB: u64 = 0xc2;
pub const EXIT_ROGUE_A_WX: u64 = 0xc3;
pub const EXIT_ROGUE_A_SYSREG: u64 = 0xc4;
pub const EXIT_ROGUE_A_READ_B: u64 = 0xc5;
pub const EXIT_ROGUE_B_WRITE_A: u64 = 0xc6;
pub const EXIT_RETURNED: u64 = 0xfe;

const _: () = assert!(STATE_OFF + STATE_USED <= STATE_END && SNAPSHOT_OFF + 4 * 64 <= STATE_OFF);

/// IPC request i (1..=64); B replies request ^ 0x55aa.
pub const fn ipc_request(i: u64) -> u64 {
    (i << 32) | ((i ^ 0x5a5a) & 0xffff)
}

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
// ---------------- shared macros (prefix uq_, purged at the end) ----------------
.macro uq_movi rd, v
    movz \rd, #((\v) & 0xffff)
    movk \rd, #(((\v) >> 16) & 0xffff), lsl #16
.endm

// SYS_EXIT(x0 as is); should it ever return, SYS_EXIT(0xfe) forever.
.macro uq_exit_x0
    mov x8, #4
    svc #0
.Luq_ret\@:
    mov x0, #0xfe
    mov x8, #4
    svc #0
    b .Luq_ret\@
.endm

.macro uq_exit code
    mov x0, #\code
    uq_exit_x0
.endm

// Bounded EL0 busy delay between retry syscalls (lets the CPU0 timer preempt). Clobbers x9.
.macro uq_delay
    mov x9, #16384
.Luq_d\@:
    subs x9, x9, #1
    b.ne .Luq_d\@
.endm

// rd = (ri << 32) | ((ri ^ 0x5a5a) & 0xffff)
.macro uq_req rd, ri
    mov \rd, #0x5a5a
    eor \rd, \rd, \ri
    and \rd, \rd, #0xffff
    orr \rd, \rd, \ri, lsl #32
.endm

// SYS_IPC_SEND(vr): 0 ok; EAGAIN -> delay and retry up to `tries` times; else exit ebad.
// Clobbers x0 x8 x9 x15.
.macro uq_send vr, tries, ebad, etime
    uq_movi w15, \tries
.Luq_s\@:
    mov x0, \vr
    mov x8, #6
    svc #0
    cbz x0, .Luq_sok\@
    cmn x0, #1
    b.ne .Luq_sbad\@
    subs x15, x15, #1
    b.eq .Luq_stime\@
    uq_delay
    b .Luq_s\@
.Luq_sbad\@:
    uq_exit \ebad
.Luq_stime\@:
    uq_exit \etime
.Luq_sok\@:
.endm

// x0 = SYS_IPC_RECV(0), retrying EAGAIN up to `tries` times. Clobbers x8 x9 x15.
.macro uq_recv tries, etime
    uq_movi w15, \tries
.Luq_r\@:
    mov x0, #0
    mov x8, #7
    svc #0
    cmn x0, #1
    b.ne .Luq_rok\@
    subs x15, x15, #1
    b.eq .Luq_rtime\@
    uq_delay
    b .Luq_r\@
.Luq_rtime\@:
    uq_exit \etime
.Luq_rok\@:
.endm

// SYS_WHOAMI then SYS_EXIT(slot).
.macro uq_worker
    mov x0, #0
    mov x8, #8
    svc #0
    uq_exit_x0
.endm

// Progress groove on rows 250..251, x 8..504, filled to 8 + f*496/360 (f in x21),
// bright 1 px tip. Clobbers x1..x6.
.macro uq_progress groove, fill, tip
    add x5, x20, #125, lsl #12
    add x6, x5, #2048
    uq_movi w4, \groove
    mov x1, #8
.Luq_pg\@:
    str w4, [x5, x1, lsl #2]
    str w4, [x6, x1, lsl #2]
    add x1, x1, #1
    cmp x1, #504
    b.lo .Luq_pg\@
    mov x2, #496
    mul x2, x21, x2
    mov x3, #360
    udiv x2, x2, x3
    add x2, x2, #8
    uq_movi w4, \fill
    mov x1, #8
.Luq_pf\@:
    str w4, [x5, x1, lsl #2]
    str w4, [x6, x1, lsl #2]
    add x1, x1, #1
    cmp x1, x2
    b.lo .Luq_pf\@
    sub x1, x2, #1
    uq_movi w4, \tip
    str w4, [x5, x1, lsl #2]
    str w4, [x6, x1, lsl #2]
.endm

// ---------------- renderer macros (prefix rd_, purged at the end) ----------------
// Cyan ramp, t in xt (0..255, preserved): R = t^3 >> 16, G = t*240 >> 8, B = t.
// Every channel is monotonic in t, so a u32 max-blend keeps the brighter ramp value.
// Clobbers x12 x13 x14.
.macro rd_cyan wd, xt
    mul x12, \xt, \xt
    lsr x12, x12, #8
    mul x12, x12, \xt
    lsr x12, x12, #8
    mov x13, #240
    mul x13, \xt, x13
    lsr x13, x13, #8
    orr x14, \xt, x13, lsl #8
    orr x14, x14, x12, lsl #16
    orr \wd, w14, #0xff000000
.endm

// Space vignette for d^2 in xd: t = 22 - d^2 / 4096 (d^2 < 90112), colour (0, t/2, 5t/4).
// Clobbers x9 x10.
.macro rd_space wd, xd
    lsr x9, \xd, #12
    mov x10, #22
    sub x9, x10, x9
    lsr x10, x9, #1
    add x9, x9, x9, lsr #2
    orr x9, x9, x10, lsl #8
    orr \wd, w9, #0xff000000
.endm

// Amber ramp, t in xt (0..255, preserved): R = t, G = 3/4 (t^2 >> 8) + t/8, B = t^3 >> 17.
// Clobbers x12 x13 x14.
.macro rd_amber wd, xt
    mul x13, \xt, \xt
    lsr x13, x13, #8
    mul x14, x13, \xt
    lsr x14, x14, #9
    add x13, x13, x13, lsl #1
    lsr x13, x13, #2
    add x13, x13, \xt, lsr #3
    orr x14, x14, x13, lsl #8
    orr x14, x14, \xt, lsl #16
    orr \wd, w14, #0xff000000
.endm

// Max-blend wc into the canvas (x20) at column rx & 511, row min(ry, 249) (unsigned), so
// every store stays inside the canvas and off the progress rows. Clobbers x16 x17 w12.
.macro rd_plot rx, ry, wc
    and x16, \rx, #511
    mov x17, #249
    cmp \ry, x17
    csel x17, \ry, x17, ls
    add x17, x20, x17, lsl #11
    add x17, x17, x16, lsl #2
    ldr w12, [x17]
    cmp w12, \wc
    csel w12, w12, \wc, hi
    str w12, [x17]
.endm

// Q16.16 world coordinate in r -> signed pixel offset: clamp to +-256 units, scale, round,
// then compress offsets beyond `soft` by 1/8 and cap at `cap`. Clobbers x16 x17.
.macro rd_proj r, scale, soft, cap
    mov x16, #0x1000000
    cmp \r, x16
    csel \r, x16, \r, gt
    neg x17, x16
    cmp \r, x17
    csel \r, x17, \r, lt
    mov x16, #\scale
    mul \r, \r, x16
    add \r, \r, #8, lsl #12
    asr \r, \r, #16
    cmp \r, #0
    cneg x16, \r, lt
    subs x17, x16, #\soft
    csel x17, x17, xzr, gt
    sub x16, x16, x17
    add x16, x16, x17, lsr #3
    mov x17, #\cap
    cmp x16, x17
    csel x16, x16, x17, ls
    cmp \r, #0
    cneg \r, x16, lt
.endm

// Trail segment between packed points w2 -> w3 (x | y << 16, bit 31 ignored), 8 max-blended
// samples in colour w15. With wrap set, a jump of more than 128 px (viewport wrap) collapses
// to the start point. Clobbers x4..x7, x9..x11, x16, x17, w12.
.macro rd_seg wrap
    and x4, x2, #0xffff
    ubfx x5, x2, #16, #15
    and x6, x3, #0xffff
    ubfx x7, x3, #16, #15
    sub x6, x6, x4
    sub x7, x7, x5
  .if \wrap
    cmp x6, #0
    cneg x9, x6, lt
    cmp x9, #128
    csel x6, xzr, x6, hi
    csel x7, xzr, x7, hi
  .endif
    mov x9, #0
.Lrd_s\@:
    mul x10, x6, x9
    add x10, x4, x10, asr #3
    mul x11, x7, x9
    add x11, x5, x11, asr #3
    rd_plot x10, x11, w15
    add x9, x9, #1
    cmp x9, #8
    b.lo .Lrd_s\@
.endm

// Record this frame's projected points: tag[f & 63] = f, pts[f & 63][i] = w2 per particle.
// Expects x23 = state, x24 = state + 128, x21 = f; sets x26 = this frame's point row.
.macro rd_slot
    and x9, x21, #63
    strh w21, [x23, x9, lsl #1]
    add x26, x24, x9, lsl #5
.endm

// Validate frame pair (fr = f - age, fr + 1) in the tag ring; branch to `skip` unless both
// were recorded. Leaves x9 = fr, x10 = fr & 63, x13 = (fr + 1) & 63. Clobbers x11 x12.
.macro rd_pair age, skip
    subs x9, x21, \age
    b.le \skip
    and x10, x9, #63
    ldrh w11, [x23, x10, lsl #1]
    cmp x11, x9
    b.ne \skip
    add x12, x9, #1
    and x13, x12, #63
    ldrh w11, [x23, x13, lsl #1]
    cmp x11, x12
    b.ne \skip
.endm

// Dashed circle about (256, 128): n Minsky steps of angle e/65536 (n e ~ 2 pi 65536),
// radius rq / 256 px, plotted when (k & dash) == 0. Clobbers x3, x5..x7, x9..x11, x15..x17, w12.
.macro rd_tier e, rq, dash, n, col
    uq_movi w15, \col
    mov x5, #65536
    mov x6, #0
    mov x3, #\e
    mov x7, #\rq
    mov x9, #0
.Lrd_t\@:
    mul x10, x6, x3
    sub x5, x5, x10, asr #16
    mul x10, x5, x3
    add x6, x6, x10, asr #16
    tst x9, #\dash
    b.ne .Lrd_tn\@
    mul x10, x5, x7
    asr x10, x10, #24
    add x10, x10, #256
    mul x11, x6, x7
    asr x11, x11, #24
    add x11, x11, #128
    rd_plot x10, x11, w15
.Lrd_tn\@:
    add x9, x9, #1
    cmp x9, #\n
    b.lo .Lrd_t\@
.endm

// ======================= PROC A (ASID 1) =======================
.pushsection .user_a_text, "ax", %progbits
.p2align 2

// ---------- user_a_ipc_main: 64 request/reply rounds ----------
.global user_a_ipc_main
.type user_a_ipc_main, %function
user_a_ipc_main:
    mov x19, #1
.Lqa_ipc:
    uq_req x20, x19
    uq_send x20, 65535, 0x81, 0x82
    uq_recv 65535, 0x83
    mov x1, #0x55aa
    eor x1, x20, x1
    cmp x0, x1
    b.ne .Lqa_ipc_bad
    add x19, x19, #1
    cmp x19, #64
    b.ls .Lqa_ipc
    uq_exit 0x11
.Lqa_ipc_bad:
    uq_exit 0x84
.size user_a_ipc_main, . - user_a_ipc_main

// ---------- probes: the instruction at each label must fault ----------
.global rogue_a_kread
.type rogue_a_kread, %function
rogue_a_kread:
    ldr x0, [x0]
    uq_exit 0xc1
.size rogue_a_kread, . - rogue_a_kread

.global rogue_a_fb
.type rogue_a_fb, %function
rogue_a_fb:
    str wzr, [x0]
    uq_exit 0xc2
.size rogue_a_fb, . - rogue_a_fb

.global rogue_a_wx
.type rogue_a_wx, %function
rogue_a_wx:
    br x0
    uq_exit 0xc3
.size rogue_a_wx, . - rogue_a_wx

.global rogue_a_sysreg
.type rogue_a_sysreg, %function
rogue_a_sysreg:
    mrs x0, sctlr_el1
    uq_exit 0xc4
.size rogue_a_sysreg, . - rogue_a_sysreg

.global rogue_a_read_proc_b
.type rogue_a_read_proc_b, %function
rogue_a_read_proc_b:
    ldr x0, [x0]
    uq_exit 0xc5
.size rogue_a_read_proc_b, . - rogue_a_read_proc_b

// ---------- worker and own-secret read ----------
.global user_a_worker
.type user_a_worker, %function
user_a_worker:
    uq_worker
.size user_a_worker, . - user_a_worker

.global user_a_secret
.type user_a_secret, %function
user_a_secret:
    ldr x0, [x0]
    uq_exit_x0
.size user_a_secret, . - user_a_secret


// ---------- user_a_render(x0 = f in 1..360, x1 = __secret_a): BLACKHOLE_Q16 ----------
// Reads the committed snapshot x[8] @1536, y[8] @1600, vx[8] @1664, vy[8] @1728 (Q16.16),
// keeps a 64-frame point ring in [x1 + 1792, x1 + 3968), draws only into __canvas_a.
// 44 px per world unit about (256, 128), +y up; offsets beyond 200 / 100 px are compressed.
// x20 canvas, x21 f, x22 secret, x23 state, x24 point ring, x25..x28 loop registers.
.global user_a_render
.type user_a_render, %function
user_a_render:
    sub x2, x0, #1
    cmp x2, #360
    b.hs .Lra_range
    mov x21, x0
    mov x22, x1
    adrp x20, __canvas_a
    add x20, x20, :lo12:__canvas_a

    // rotating disk hot-spot direction (x23, x24): f Minsky steps of ~2 degrees
    mov x23, #65536
    mov x24, #0
    mov x9, #2287
    mov x2, x21
.Lra_rot:
    mul x3, x24, x9
    sub x23, x23, x3, asr #16
    mul x3, x23, x9
    add x24, x24, x3, asr #16
    subs x2, x2, #1
    b.ne .Lra_rot

    // full-canvas pass. x1 row, x2 dy, x3 dy^2, x4 col, x5 row base, x6 dx, x7 d^2,
    // x8 pixels left in single-pixel mode. Space vignette four pixels per stp. Where
    // d^2 < 2950 single pixels add the accretion ring (r^2 = 0.5 -> 968 px^2 at 44 px/unit,
    // halo to d^2 2568) and the event horizon. 2950 exceeds 2568 + 3 (2|dx| + 3) there, so the
    // other pixels of a fast quad never need detail.
    mov x25, #2950
    mov x1, #0
.Lra_row:
    sub x2, x1, #128
    mul x3, x2, x2
    add x5, x20, x1, lsl #11
    mov x4, #0
    mov x6, #-256
    add x7, x3, #16, lsl #12
.Lra_px:
    cmp x7, x25
    b.lo .Lra_slow
    rd_space w11, x7
    orr x11, x11, x11, lsl #32
    add x9, x5, x4, lsl #2
    stp x11, x11, [x9]
    add x7, x7, x6, lsl #3
    add x7, x7, #16
    add x6, x6, #4
    add x4, x4, #4
.Lra_pxn:
    cmp x4, #512
    b.lo .Lra_px
    add x1, x1, #1
    cmp x1, #256
    b.lo .Lra_row
    b .Lra_tiers

.Lra_slow:
    mov x8, #4
.Lra_one:
    rd_space w11, x7
    mov x9, #968
    subs x10, x7, x9
    b.lo .Lra_in
    cmp x10, #1600
    b.hs .Lra_st1
    // outside the ring: core 255 - g^2/256, halo 100 - g/16, g = d^2 - 968
    mul x9, x10, x10
    lsr x9, x9, #8
    mov x12, #255
    subs x9, x12, x9
    csel x9, x9, xzr, gt
    lsr x12, x10, #4
    mov x13, #100
    sub x12, x13, x12
    cmp x9, x12
    csel x9, x9, x12, hi
    // Doppler-style boost: t * (256 + 3 (d . u)) / 256, capped at 255
    mul x12, x6, x23
    madd x12, x2, x24, x12
    asr x12, x12, #16
    add x12, x12, x12, lsl #1
    add x12, x12, #256
    mul x9, x9, x12
    lsr x9, x9, #8
    mov x12, #255
    cmp x9, x12
    csel x9, x9, x12, ls
    rd_cyan w15, x9
    cmp w15, w11
    csel w11, w15, w11, hi
    b .Lra_st1
.Lra_in:
    // event horizon: black, with a bright inner rim 255 - g^2/128, g = 968 - d^2
    neg x10, x10
    orr w11, wzr, #0xff000000
    cmp x10, #181
    b.hs .Lra_st1
    mul x9, x10, x10
    lsr x9, x9, #7
    mov x12, #255
    sub x9, x12, x9
    rd_cyan w11, x9
.Lra_st1:
    str w11, [x5, x4, lsl #2]
    add x7, x7, x6, lsl #1
    add x7, x7, #1
    add x6, x6, #1
    add x4, x4, #1
    subs x8, x8, #1
    b.ne .Lra_one
    b .Lra_pxn

    // subtle dashed tier circles: near r^2 = 1.5 (53.9 px), mid r^2 = 4.5 (93.3 px)
.Lra_tiers:
    rd_tier 1608, 13796, 8, 256, 0xff083848
    rd_tier 804, 23895, 16, 512, 0xff062834

    // 120 xorshift32 stars outside d^2 < 3600, twinkling with f
.Lra_stars:
    movz w9, #0x2545
    movk w9, #0x9e37, lsl #16
    mov x27, #120
    mov x25, #3600
.Lra_star:
    eor w9, w9, w9, lsl #13
    eor w9, w9, w9, lsr #17
    eor w9, w9, w9, lsl #5
    ubfx x2, x9, #0, #9
    ubfx x3, x9, #9, #8
    cmp x3, #248
    b.hs .Lra_starn
    sub x10, x2, #256
    sub x11, x3, #128
    mul x10, x10, x10
    madd x10, x11, x11, x10
    cmp x10, x25
    b.lo .Lra_starn
    lsr w10, w9, #24
    add x10, x10, x21, lsl #1
    and x10, x10, #63
    mov x11, #63
    sub x11, x11, x10
    cmp x10, #32
    csel x10, x10, x11, lo
    add x10, x10, x10, lsl #1
    add x10, x10, #36
    lsr w11, w9, #29
    add x12, x10, #80
    cmp w11, #7
    csel x10, x12, x10, eq
    sub x11, x10, x10, lsr #2
    sub x12, x10, x10, lsr #3
    orr x13, x10, x12, lsl #8
    orr x13, x13, x11, lsl #16
    orr w13, w13, #0xff000000
    add x11, x20, x3, lsl #11
    str w13, [x11, x2, lsl #2]
.Lra_starn:
    subs x27, x27, #1
    b.ne .Lra_star

    // record committed positions as packed pixels
    add x23, x22, #1792
    add x24, x23, #128
    rd_slot
    add x27, x22, #1536
    mov x28, #0
.Lra_upd:
    ldr x2, [x27]
    ldr x3, [x27, #64]
    rd_proj x2, 44, 200, 250
    rd_proj x3, 44, 100, 122
    add x2, x2, #256
    mov x9, #128
    sub x3, x9, x3
    orr x2, x2, x3, lsl #16
    str w2, [x26, x28, lsl #2]
    add x27, x27, #8
    add x28, x28, #1
    cmp x28, #8
    b.lo .Lra_upd

    // orbital trails over the last 63 recorded frame pairs, oldest first,
    // t = 3 (64 - age) + (64 - age)^2 / 64
    mov x25, #63
.Lra_age:
    rd_pair x25, .Lra_agen
    mov x11, #64
    sub x11, x11, x25
    mul x12, x11, x11
    add x11, x11, x11, lsl #1
    add x11, x11, x12, lsr #6
    add x26, x24, x10, lsl #5
    add x27, x24, x13, lsl #5
    rd_cyan w15, x11
    mov x28, #0
.Lra_tp:
    ldr w2, [x26, x28, lsl #2]
    ldr w3, [x27, x28, lsl #2]
    rd_seg 0
    add x28, x28, #1
    cmp x28, #8
    b.lo .Lra_tp
.Lra_agen:
    subs x25, x25, #1
    b.ne .Lra_age

    // particles: 15x15 glow, core 255 - 10 d^2 (white-hot), halo 90 - 2 d^2;
    // a particle with vx = vy = 0 (captured) glows at half intensity
    and x9, x21, #63
    add x26, x24, x9, lsl #5
    add x27, x22, #1664
    mov x28, #0
.Lra_dot:
    ldr w2, [x26, x28, lsl #2]
    and x4, x2, #0xffff
    ubfx x5, x2, #16, #15
    ldr x6, [x27, x28, lsl #3]
    add x7, x27, #64
    ldr x7, [x7, x28, lsl #3]
    orr x6, x6, x7
    mov x25, #-7
.Lra_doy:
    mov x3, #-7
.Lra_dox:
    mul x9, x3, x3
    madd x9, x25, x25, x9
    mov x10, #10
    mul x10, x9, x10
    mov x11, #255
    subs x10, x11, x10
    csel x10, x10, xzr, gt
    lsl x9, x9, #1
    mov x11, #90
    subs x9, x11, x9
    csel x9, x9, xzr, gt
    cmp x10, x9
    csel x9, x10, x9, hi
    cbz x9, .Lra_doxn
    lsr x10, x9, #1
    cmp x6, #0
    csel x9, x9, x10, ne
    rd_cyan w15, x9
    add x10, x4, x3
    add x11, x5, x25
    rd_plot x10, x11, w15
.Lra_doxn:
    add x3, x3, #1
    cmp x3, #7
    b.le .Lra_dox
    add x25, x25, #1
    cmp x25, #7
    b.le .Lra_doy
    add x28, x28, #1
    cmp x28, #8
    b.lo .Lra_dot

    uq_progress 0xff00161e, 0xff0098b8, 0xffe0ffff
    uq_exit 0
.Lra_range:
    uq_exit 0xa1
.size user_a_render, . - user_a_render
.popsection

// ======================= PROC B (ASID 2) =======================
.pushsection .user_b_text, "ax", %progbits
.p2align 2

// ---------- user_b_ipc_main: answer 64 requests ----------
.global user_b_ipc_main
.type user_b_ipc_main, %function
user_b_ipc_main:
    mov x19, #1
.Lqb_ipc:
    uq_req x20, x19
    uq_recv 65535, 0x91
    cmp x0, x20
    b.ne .Lqb_ipc_bad
    mov x1, #0x55aa
    eor x21, x0, x1
    uq_send x21, 65535, 0x93, 0x94
    add x19, x19, #1
    cmp x19, #64
    b.ls .Lqb_ipc
    uq_exit 0x22
.Lqb_ipc_bad:
    uq_exit 0x92
.size user_b_ipc_main, . - user_b_ipc_main

.global user_smp_worker
.type user_smp_worker, %function
user_smp_worker:
    uq_worker
.size user_smp_worker, . - user_smp_worker

.global rogue_b_write_proc_a
.type rogue_b_write_proc_a, %function
rogue_b_write_proc_a:
    str xzr, [x0]
    uq_exit 0xc6
.size rogue_b_write_proc_a, . - rogue_b_write_proc_a

.global user_b_secret
.type user_b_secret, %function
user_b_secret:
    ldr x0, [x0]
    uq_exit_x0
.size user_b_secret, . - user_b_secret


// ---------- user_b_render(x0 = f in 1..360, x1 = __secret_b): BOUNCING_BALL ----------
// Reads the committed snapshot x[8] @1536, y[8] @1600, vy[8] @1664 (Q16.16), keeps a
// 64-frame point ring in [x1 + 1792, x1 + 3968), draws only into __canvas_b.
// View: 32 px per unit in x, wrapped modulo 16 units; 22 px per unit in y above the floor
// row 226 (y = 0); ball radius 6 px, centre row 220 - 22 y (y clamped to 0..200 px).
// Point word: x | y << 16 | (committed y <= 0) << 31.
// x20 canvas, x21 f, x22 secret, x23 state, x24 point ring, x25..x28 loop registers.
.global user_b_render
.type user_b_render, %function
user_b_render:
    sub x2, x0, #1
    cmp x2, #360
    b.hs .Lrb_range
    mov x21, x0
    mov x22, x1
    adrp x20, __canvas_b
    add x20, x20, :lo12:__canvas_b

    // sky rows 0..225: warm dusk (r, r/2, r/4 + 2), r = 4 + y^2/2048; ground rows below
    mov x1, #0
.Lrb_row:
    mul x9, x1, x1
    lsr x9, x9, #11
    add x9, x9, #4
    lsr x10, x9, #1
    lsr x11, x9, #2
    add x11, x11, #2
    orr x11, x11, x10, lsl #8
    orr x11, x11, x9, lsl #16
    orr w11, w11, #0xff000000
    movz w12, #0x0603
    movk w12, #0xff0c, lsl #16
    cmp x1, #226
    csel w11, w11, w12, lo
    orr x11, x11, x11, lsl #32
    add x5, x20, x1, lsl #11
    add x6, x5, #2048
.Lrb_fill:
    stp x11, x11, [x5], #16
    cmp x5, x6
    b.lo .Lrb_fill
    add x1, x1, #1
    cmp x1, #256
    b.lo .Lrb_row

    // back wall: dotted unit columns every 32 px and height lines every 2 units
    movz w7, #0x1408
    movk w7, #0xff26, lsl #16
    mov x2, #0
.Lrb_wc:
    add x5, x20, x2, lsl #2
    mov x1, #8
.Lrb_wcy:
    add x6, x5, x1, lsl #11
    str w7, [x6]
    add x1, x1, #4
    cmp x1, #226
    b.lo .Lrb_wcy
    add x2, x2, #32
    cmp x2, #512
    b.lo .Lrb_wc
    mov x1, #182
.Lrb_wr:
    add x5, x20, x1, lsl #11
    mov x2, #0
.Lrb_wrx:
    str w7, [x5, x2, lsl #2]
    add x2, x2, #4
    cmp x2, #512
    b.lo .Lrb_wrx
    sub x1, x1, #44
    cmp x1, #50
    b.hs .Lrb_wr

    // crisp floor line (y = 0) and its lower lip
    mov x5, #226
    add x5, x20, x5, lsl #11
    movz w7, #0x6a20
    movk w7, #0xffb0, lsl #16
    movz w8, #0x2a0c
    movk w8, #0xff4a, lsl #16
    mov x2, #0
.Lrb_fl:
    str w7, [x5, x2, lsl #2]
    add x6, x5, #2048
    str w8, [x6, x2, lsl #2]
    add x2, x2, #1
    cmp x2, #512
    b.lo .Lrb_fl

    // perspective floor grid, depth d = row - 226 in 2..23: colour (30 + 4d, R/2, R/8),
    // full rows at d = 3, 7, 12, 18, unit columns spreading as x0 + (x0 - 256) d / 64
    mov x1, #228
.Lrb_fr:
    sub x2, x1, #226
    lsl x9, x2, #2
    add x9, x9, #30
    lsr x10, x9, #1
    lsr x11, x9, #3
    orr x11, x11, x10, lsl #8
    orr x11, x11, x9, lsl #16
    orr w11, w11, #0xff000000
    add x5, x20, x1, lsl #11
    cmp x2, #3
    ccmp x2, #7, #4, ne
    ccmp x2, #12, #4, ne
    ccmp x2, #18, #4, ne
    b.ne .Lrb_fvs
    mov x3, #0
.Lrb_fh:
    str w11, [x5, x3, lsl #2]
    add x3, x3, #1
    cmp x3, #512
    b.lo .Lrb_fh
.Lrb_fvs:
    mov x3, #0
.Lrb_fv:
    sub x4, x3, #256
    mul x4, x4, x2
    add x4, x3, x4, asr #6
    cmp x4, #512
    b.hs .Lrb_fvn
    str w11, [x5, x4, lsl #2]
.Lrb_fvn:
    add x3, x3, #32
    cmp x3, #512
    b.ls .Lrb_fv
    add x1, x1, #1
    cmp x1, #250
    b.lo .Lrb_fr

    // record committed positions
    add x23, x22, #1792
    add x24, x23, #128
    rd_slot
    add x27, x22, #1536
    mov x28, #0
.Lrb_upd:
    ldr x2, [x27]
    ldr x3, [x27, #64]
    asr x2, x2, #11
    and x2, x2, #511
    cmp x3, #0
    cset x9, le
    csel x3, xzr, x3, lt
    mov x16, #0x1000000
    cmp x3, x16
    csel x3, x16, x3, gt
    mov x16, #22
    mul x3, x3, x16
    add x3, x3, #8, lsl #12
    asr x3, x3, #16
    mov x16, #200
    cmp x3, x16
    csel x3, x3, x16, ls
    mov x16, #220
    sub x3, x16, x3
    orr x2, x2, x3, lsl #16
    orr x2, x2, x9, lsl #31
    str w2, [x26, x28, lsl #2]
    add x27, x27, #8
    add x28, x28, #1
    cmp x28, #8
    b.lo .Lrb_upd

    // fading trails over the last 28 frame pairs, t = 7 (29 - age)
    mov x25, #28
.Lrb_age:
    rd_pair x25, .Lrb_agen
    mov x11, #29
    sub x11, x11, x25
    mov x12, #7
    mul x11, x11, x12
    add x26, x24, x10, lsl #5
    add x27, x24, x13, lsl #5
    rd_amber w15, x11
    mov x28, #0
.Lrb_tp:
    ldr w2, [x26, x28, lsl #2]
    ldr w3, [x27, x28, lsl #2]
    rd_seg 1
    add x28, x28, #1
    cmp x28, #8
    b.lo .Lrb_tp
.Lrb_agen:
    subs x25, x25, #1
    b.ne .Lrb_age

    // bounce rings: for each first-contact frame within the last 24 frames, a floor ellipse
    // radius 6 + 3 age (vertical radius / 4), t = 240 - 9 age, 128 Minsky points
    mov x25, #23
.Lrb_ra:
    subs x9, x21, x25
    b.le .Lrb_ran
    and x10, x9, #63
    ldrh w11, [x23, x10, lsl #1]
    cmp x11, x9
    b.ne .Lrb_ran
    mov x11, #9
    mul x11, x25, x11
    mov x12, #240
    sub x11, x12, x11
    rd_amber w15, x11
    add x26, x24, x10, lsl #5
    sub x12, x9, #1
    and x13, x12, #63
    add x27, x24, x13, lsl #5
    ldrh w11, [x23, x13, lsl #1]
    cmp x11, x12
    cset x14, eq
    add x7, x25, x25, lsl #1
    add x7, x7, #6
    mov x28, #0
.Lrb_rb:
    ldr w2, [x26, x28, lsl #2]
    tbz w2, #31, .Lrb_rbn
    cbz x14, .Lrb_ring
    ldr w3, [x27, x28, lsl #2]
    tbnz w3, #31, .Lrb_rbn
.Lrb_ring:
    and x4, x2, #0xffff
    mov x5, #65536
    mov x6, #0
    mov x3, #3217
    mov x9, #128
.Lrb_mk:
    mul x10, x6, x3
    sub x5, x5, x10, asr #16
    mul x10, x5, x3
    add x6, x6, x10, asr #16
    mul x10, x5, x7
    add x10, x4, x10, asr #16
    mul x11, x6, x7
    asr x11, x11, #18
    add x11, x11, #226
    rd_plot x10, x11, w15
    subs x9, x9, #1
    b.ne .Lrb_mk
.Lrb_rbn:
    add x28, x28, #1
    cmp x28, #8
    b.lo .Lrb_rb
.Lrb_ran:
    subs x25, x25, #1
    b.pl .Lrb_ra

    // per ball: floor contact glow (rows 225..227, brighter as the ball nears the floor),
    // then the ball: shaded body d^2 <= 36 lit from the upper left (t >= 150), halo d^2 < 144
    and x9, x21, #63
    add x26, x24, x9, lsl #5
    mov x28, #0
.Lrb_ball:
    ldr w2, [x26, x28, lsl #2]
    and x4, x2, #0xffff
    ubfx x5, x2, #16, #15
    mov x9, #220
    sub x9, x9, x5
    lsl x9, x9, #1
    mov x10, #220
    subs x27, x10, x9
    b.le .Lrb_body
    mov x3, #-14
.Lrb_gl:
    cmp x3, #0
    cneg x9, x3, lt
    mov x10, #15
    sub x9, x10, x9
    mul x9, x27, x9
    lsr x11, x9, #4
    rd_amber w15, x11
    add x10, x4, x3
    mov x11, #226
    rd_plot x10, x11, w15
    lsr x9, x9, #5
    rd_amber w15, x9
    mov x11, #225
    rd_plot x10, x11, w15
    mov x11, #227
    rd_plot x10, x11, w15
    add x3, x3, #1
    cmp x3, #14
    b.le .Lrb_gl
.Lrb_body:
    mov x25, #-12
.Lrb_by:
    mov x3, #-12
.Lrb_bx:
    mul x9, x3, x3
    madd x9, x25, x25, x9
    cmp x9, #36
    b.hi .Lrb_halo
    add x10, x3, #2
    add x11, x25, #2
    mul x10, x10, x10
    madd x10, x11, x11, x10
    lsl x10, x10, #2
    mov x11, #255
    subs x9, x11, x10
    mov x11, #150
    csel x9, x9, x11, gt
    cmp x9, x11
    csel x9, x9, x11, hi
    b .Lrb_bp
.Lrb_halo:
    cmp x9, #144
    b.hs .Lrb_bxn
    mov x10, #144
    sub x9, x10, x9
    sub x9, x9, x9, lsr #3
.Lrb_bp:
    rd_amber w15, x9
    add x10, x4, x3
    add x11, x5, x25
    rd_plot x10, x11, w15
.Lrb_bxn:
    add x3, x3, #1
    cmp x3, #12
    b.le .Lrb_bx
    add x25, x25, #1
    cmp x25, #12
    b.le .Lrb_by
    add x28, x28, #1
    cmp x28, #8
    b.lo .Lrb_ball

    uq_progress 0xff1e1206, 0xffb87818, 0xffffe0a0
    uq_exit 0
.Lrb_range:
    uq_exit 0xb1
.size user_b_render, . - user_b_render
.popsection

.purgem uq_movi
.purgem uq_exit_x0
.purgem uq_exit
.purgem uq_delay
.purgem uq_req
.purgem uq_send
.purgem uq_recv
.purgem uq_worker
.purgem uq_progress
.purgem rd_cyan
.purgem rd_space
.purgem rd_amber
.purgem rd_plot
.purgem rd_proj
.purgem rd_seg
.purgem rd_slot
.purgem rd_pair
.purgem rd_tier
"#,
    options(raw)
);
