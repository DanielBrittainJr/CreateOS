// CREATEOS V8 EL0 programs: hand-written assembly in two text sections.
//   .user_a_text  PROC A (ASID 1): user_a_ipc_main, user_a_anim_frame, user_a_worker,
//                 user_a_secret, rogue_a_kread, rogue_a_fb, rogue_a_wx, rogue_a_sysreg,
//                 rogue_a_read_proc_b
//   .user_b_text  PROC B (ASID 2): user_b_ipc_main, user_b_anim_frame, user_smp_worker,
//                 user_b_secret, rogue_b_write_proc_a
// ABI: svc #0, number in x8, one argument/result in x0; the kernel preserves x1..x30, SP, flags.
// No stack, no calls, no ret/blr, no literal pools. Only direct branches inside the own
// section (except rogue_a_wx `br x0`). The only data addresses are PC-relative adrp/add of
// the own canvas (__canvas_a or __canvas_b, 512x256 u32 0xffRRGGBB, row stride 2048 bytes).
// Every SYS_EXIT that returns is followed by SYS_EXIT(0xfe) forever.
//
// Exit codes (see EXIT_* below): 0x11 / 0x22 IPC ok, 0 frame ok, slot for workers, the loaded
// value for *_secret, distinct codes > 0x80 for every failure.
//
// Frame f (1..=360) is a fresh context; each frame redraws its whole canvas from f alone.
//   A: SEND token, then a cyan orbital: vignette, dot grid, glowing core body, the full
//      epicycle path (dim ahead, lit behind), a 256-substep comet trail fading with age,
//      a white-hot head and a progress groove. ~6k Minsky substeps per frame.
//   B: RECV and check the token, then an amber dual-wave scope: warm vignette, dotted
//      graticule with centre ticks, a fundamental (2 cycles, 3 px/frame right-to-left) and
//      its 3rd harmonic (6 cycles, drifting the other way), each with two phosphor ghosts,
//      max-blended halo + core, and a progress groove.

pub const SYS_CLOCK: u64 = 1;
pub const SYS_EXIT: u64 = 4;
pub const SYS_IPC_SEND: u64 = 6;
pub const SYS_IPC_RECV: u64 = 7;
pub const SYS_WHOAMI: u64 = 8;
pub const EAGAIN: u64 = u64::MAX;
pub const IPC_ROUNDS: u64 = 64;
pub const ANIM_FRAMES: u64 = 360;
pub const RETRY_DELAY: u64 = 16384;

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
pub const EXIT_A_FRAME_SEND_ERR: u64 = 0xa2;
pub const EXIT_A_FRAME_SEND_TIMEOUT: u64 = 0xa3;
pub const EXIT_B_FRAME_RANGE: u64 = 0xb1;
pub const EXIT_B_FRAME_TOKEN: u64 = 0xb2;
pub const EXIT_B_FRAME_RECV_TIMEOUT: u64 = 0xb3;
pub const EXIT_ROGUE_A_KREAD: u64 = 0xc1;
pub const EXIT_ROGUE_A_FB: u64 = 0xc2;
pub const EXIT_ROGUE_A_WX: u64 = 0xc3;
pub const EXIT_ROGUE_A_SYSREG: u64 = 0xc4;
pub const EXIT_ROGUE_A_READ_B: u64 = 0xc5;
pub const EXIT_ROGUE_B_WRITE_A: u64 = 0xc6;
pub const EXIT_RETURNED: u64 = 0xfe;

/// IPC request i (1..=64); B replies request ^ 0x55aa.
pub const fn ipc_request(i: u64) -> u64 {
    (i << 32) | ((i ^ 0x5a5a) & 0xffff)
}
/// Frame token posted by A before drawing frame f (1..=360) and received by B.
pub const fn frame_token(f: u64) -> u64 {
    (f << 32) | (f ^ 0x5a5a)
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

// Clamp xreg into [lo, hi] (signed). Clobbers x16.
.macro uq_clamp xreg, lo, hi
    mov x16, #\lo
    cmp \xreg, x16
    csel \xreg, x16, \xreg, lt
    mov x16, #\hi
    cmp \xreg, x16
    csel \xreg, x16, \xreg, gt
.endm

// Max-blend store at [base, #off]: keeps the larger u32. Clobbers w12.
.macro uq_max base, off, wcol
    ldr w12, [\base, #\off]
    cmp w12, \wcol
    csel w12, w12, \wcol, hi
    str w12, [\base, #\off]
.endm

// Fill the whole canvas at x20 with a vertical vignette. Per row y, d = |y - 128|:
// colour = 0xff000000 | (r0 - d>>rs) << 16 | (g0 - d>>gs) << 8 | (b0 - d>>bs).
// Clobbers x1..x6.
.macro uq_vignette r0, rs, g0, gs, b0, bs
    mov x1, #0
.Luq_vr\@:
    subs x2, x1, #128
    cneg x2, x2, mi
    lsr x3, x2, #\rs
    mov x4, #\r0
    sub x4, x4, x3
    lsr x3, x2, #\gs
    mov x5, #\g0
    sub x5, x5, x3
    lsl x4, x4, #16
    orr x4, x4, x5, lsl #8
    lsr x3, x2, #\bs
    mov x5, #\b0
    sub x5, x5, x3
    orr x4, x4, x5
    orr x4, x4, #0xff000000
    orr x4, x4, x4, lsl #32
    add x5, x20, x1, lsl #11
    add x6, x5, #2048
.Luq_vp\@:
    stp x4, x4, [x5], #16
    cmp x5, x6
    b.lo .Luq_vp\@
    add x1, x1, #1
    cmp x1, #256
    b.lo .Luq_vr\@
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

// wd = cyan of intensity wt (0..255): R 1..0x50 (always > background R 0), G 0x3a..0xf9,
// B 0x52..0xfd. Brightness is monotonic in t on every channel. Clobbers w9 w10 w11.
.macro uq_cyan wd, wt
    mov w9, #0x50
    mul w9, \wt, w9
    lsr w9, w9, #8
    add w9, w9, #1
    mov w10, #0xc0
    mul w10, \wt, w10
    lsr w10, w10, #8
    add w10, w10, #0x3a
    mov w11, #0xac
    mul w11, \wt, w11
    lsr w11, w11, #8
    add w11, w11, #0x52
    lsl w9, w9, #16
    orr w9, w9, #0xff000000
    orr w9, w9, w10, lsl #8
    orr \wd, w9, w11
.endm

// One scope trace on canvas x20 for frame x21: phase = max(f - age, 0) * spf Minsky steps
// of angle e/65536 (inverse direction if inv), then sweep x = 0..511, y = 128 - v*amp>>16,
// joining consecutive samples with a vertical core run and a 2 px halo on columns x, x+1.
// Clobbers x1..x7, x9..x14, x16, x17, x24..x27.
.macro uq_wave e, inv, spf, amp, age, halo, core
    subs x1, x21, #\age
    csel x1, x1, xzr, gt
    mov x2, #\spf
    mul x1, x1, x2
    mov x24, #65536
    mov x25, #0
    mov x2, #\e
    cbz x1, .Luq_wpd\@
.Luq_wp\@:
  .if \inv
    mul x3, x24, x2
    sub x25, x25, x3, asr #16
    mul x3, x25, x2
    add x24, x24, x3, asr #16
  .else
    mul x3, x25, x2
    sub x24, x24, x3, asr #16
    mul x3, x24, x2
    add x25, x25, x3, asr #16
  .endif
    subs x1, x1, #1
    b.ne .Luq_wp\@
.Luq_wpd\@:
    uq_movi w13, \halo
    uq_movi w14, \core
    mov x5, #\amp
    mov x4, #128
    mul x3, x25, x5
    sub x27, x4, x3, asr #16
    mov x26, #0
.Luq_wc\@:
    mul x3, x25, x5
    sub x3, x4, x3, asr #16
    uq_clamp x3, 3, 252
    cmp x3, x27
    csel x6, x3, x27, lt
    csel x7, x27, x3, lt
    mov x27, x3
    add x16, x20, x26, lsl #2
    mov x17, #4
    cmp x26, #511
    csel x17, x17, xzr, lo
    sub x1, x6, #2
.Luq_wh\@:
    add x9, x16, x1, lsl #11
    ldr w12, [x9]
    cmp w12, w13
    csel w12, w12, w13, hi
    str w12, [x9]
    ldr w12, [x9, x17]
    cmp w12, w13
    csel w12, w12, w13, hi
    str w12, [x9, x17]
    add x1, x1, #1
    add x10, x7, #2
    cmp x1, x10
    b.ls .Luq_wh\@
    mov x1, x6
.Luq_wk\@:
    add x9, x16, x1, lsl #11
    ldr w12, [x9]
    cmp w12, w14
    csel w12, w12, w14, hi
    str w12, [x9]
    add x1, x1, #1
    cmp x1, x7
    b.ls .Luq_wk\@
    mul x3, x25, x2
    sub x24, x24, x3, asr #16
    mul x3, x24, x2
    add x25, x25, x3, asr #16
    add x26, x26, #1
    cmp x26, #512
    b.lo .Luq_wc\@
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

// ---------- user_a_anim_frame(x0 = f in 1..360): cyan orbital ----------
// x19/x29 head, x20 canvas, x21 f, x23 N = 16f, x24/x25 orbit osc, x26/x27 epicycle osc,
// x28 substep n.
.global user_a_anim_frame
.type user_a_anim_frame, %function
user_a_anim_frame:
    sub x1, x0, #1
    cmp x1, #360
    b.hs .Lqa_frange
    mov x21, x0
    uq_req x22, x21
    uq_send x22, 8, 0xa2, 0xa3
    adrp x20, __canvas_a
    add x20, x20, :lo12:__canvas_a

    // deep teal vignette, R always 0
    uq_vignette 0, 9, 0x0e, 4, 0x26, 3

    // dot grid every 32 px
    uq_movi w7, 0xff00304c
    mov x1, #16
.Lqa_dgy:
    add x5, x20, x1, lsl #11
    mov x2, #16
.Lqa_dgx:
    str w7, [x5, x2, lsl #2]
    add x2, x2, #32
    cmp x2, #512
    b.lo .Lqa_dgx
    add x1, x1, #32
    cmp x1, #256
    b.lo .Lqa_dgy

    // central body: radius 14 glow at (256, 128), t = (196 - d^2) * 83 >> 6
    mov x1, #0
.Lqa_by:
    sub x3, x1, #14
    mul x3, x3, x3
    mov x2, #0
.Lqa_bx:
    sub x4, x2, #14
    madd x4, x4, x4, x3
    cmp x4, #196
    b.hs .Lqa_bn
    mov x5, #196
    sub x5, x5, x4
    mov x6, #83
    mul x5, x5, x6
    lsr x5, x5, #6
    uq_cyan w7, w5
    add x6, x1, #114
    add x17, x20, x6, lsl #11
    add x6, x2, #242
    add x17, x17, x6, lsl #2
    uq_max x17, 0, w7
.Lqa_bn:
    add x2, x2, #1
    cmp x2, #29
    b.lo .Lqa_bx
    add x1, x1, #1
    cmp x1, #29
    b.lo .Lqa_by

    // orbit: P = (150 u1 + 58 u2, 78 v1 + 34 v2) / 65536 + (256, 128), osc2 counter-rotating 5x
    lsl x23, x21, #4
    mov x24, #65536
    mov x25, #0
    mov x26, #65536
    mov x27, #0
    mov x28, #0
    mov x19, #256
    mov x29, #128
.Lqa_orbit:
    mov x1, #71
    mul x2, x25, x1
    sub x24, x24, x2, asr #16
    mul x2, x24, x1
    add x25, x25, x2, asr #16
    mov x1, #357
    mul x2, x26, x1
    sub x27, x27, x2, asr #16
    mul x2, x27, x1
    add x26, x26, x2, asr #16
    mov x1, #150
    mul x3, x24, x1
    mov x1, #58
    madd x3, x26, x1, x3
    asr x3, x3, #16
    add x3, x3, #256
    uq_clamp x3, 2, 509
    mov x1, #78
    mul x4, x25, x1
    mov x1, #34
    madd x4, x27, x1, x4
    asr x4, x4, #16
    add x4, x4, #128
    uq_clamp x4, 2, 245
    sub x5, x23, x28
    cmp x5, #0
    b.le .Lqa_dim
    cmp x5, #256
    b.gt .Lqa_lit
    // comet trail, t = 256 - (N - n) in 0..255 (255 = newest)
    cmp x5, #1
    b.ne .Lqa_tail
    mov x19, x3
    mov x29, x4
.Lqa_tail:
    mov x6, #256
    sub x6, x6, x5
    uq_cyan w13, w6
    lsr x7, x6, #1
    uq_cyan w14, w7
    lsr x7, x6, #2
    uq_cyan w15, w7
    sub x7, x4, #2
    add x17, x20, x7, lsl #11
    sub x7, x3, #2
    add x17, x17, x7, lsl #2
    uq_max x17, 8, w15
    uq_max x17, 4096, w15
    uq_max x17, 4112, w15
    uq_max x17, 8200, w15
    uq_max x17, 2052, w14
    uq_max x17, 2056, w14
    uq_max x17, 2060, w14
    uq_max x17, 4100, w14
    uq_max x17, 4108, w14
    uq_max x17, 6148, w14
    uq_max x17, 6152, w14
    uq_max x17, 6156, w14
    uq_max x17, 4104, w13
    b .Lqa_next
.Lqa_lit:
    uq_movi w7, 0xff003a52
    b .Lqa_px
.Lqa_dim:
    uq_movi w7, 0xff001a2a
.Lqa_px:
    add x17, x20, x4, lsl #11
    add x17, x17, x3, lsl #2
    uq_max x17, 0, w7
.Lqa_next:
    add x28, x28, #1
    mov x1, #5760
    cmp x28, x1
    b.lo .Lqa_orbit

    // head: 5x5 bloom, white core
    sub x7, x29, #2
    add x17, x20, x7, lsl #11
    sub x7, x19, #2
    add x17, x17, x7, lsl #2
    mov w6, #255
    uq_cyan w14, w6
    uq_movi w13, 0xffa8fcff
    uq_movi w15, 0xffffffff
    uq_max x17, 4, w14
    uq_max x17, 8, w14
    uq_max x17, 12, w14
    uq_max x17, 2048, w14
    uq_max x17, 2064, w14
    uq_max x17, 4096, w14
    uq_max x17, 4112, w14
    uq_max x17, 6144, w14
    uq_max x17, 6160, w14
    uq_max x17, 8196, w14
    uq_max x17, 8200, w14
    uq_max x17, 8204, w14
    uq_max x17, 2052, w13
    uq_max x17, 2056, w13
    uq_max x17, 2060, w13
    uq_max x17, 4100, w13
    uq_max x17, 4108, w13
    uq_max x17, 6148, w13
    uq_max x17, 6152, w13
    uq_max x17, 6156, w13
    uq_max x17, 4104, w15

    uq_progress 0xff00161e, 0xff0098b8, 0xffe0ffff
    uq_exit 0
.Lqa_frange:
    uq_exit 0xa1
.size user_a_anim_frame, . - user_a_anim_frame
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

// ---------- user_b_anim_frame(x0 = f in 1..360): amber dual-wave scope ----------
.global user_b_anim_frame
.type user_b_anim_frame, %function
user_b_anim_frame:
    sub x1, x0, #1
    cmp x1, #360
    b.hs .Lqb_frange
    mov x21, x0
    uq_req x22, x21
    uq_recv 8, 0xb3
    cmp x0, x22
    b.ne .Lqb_token
    adrp x20, __canvas_b
    add x20, x20, :lo12:__canvas_b

    // warm dark vignette (R <= 0x12)
    uq_vignette 0x12, 4, 0x0c, 5, 0x07, 6

    // border (solid)
    uq_movi w7, 0xff3a2812
    add x5, x20, #127, lsl #12
    add x5, x5, #2048
    mov x1, #0
.Lqb_bh:
    str w7, [x20, x1, lsl #2]
    str w7, [x5, x1, lsl #2]
    add x1, x1, #1
    cmp x1, #512
    b.lo .Lqb_bh
    mov x5, x20
    mov x1, #0
.Lqb_bv:
    str w7, [x5]
    str w7, [x5, #2044]
    add x5, x5, #2048
    add x1, x1, #1
    cmp x1, #256
    b.lo .Lqb_bv

    // dotted divisions: rows 32k every 4 px, columns 64k every 4 px
    uq_movi w7, 0xff2c1e0e
    mov x1, #32
.Lqb_gr:
    add x5, x20, x1, lsl #11
    mov x2, #4
.Lqb_grx:
    str w7, [x5, x2, lsl #2]
    add x2, x2, #4
    cmp x2, #512
    b.lo .Lqb_grx
    add x1, x1, #32
    cmp x1, #256
    b.lo .Lqb_gr
    mov x2, #64
.Lqb_gc:
    add x5, x20, x2, lsl #2
    mov x1, #4
.Lqb_gcy:
    add x6, x5, x1, lsl #11
    str w7, [x6]
    add x1, x1, #4
    cmp x1, #256
    b.lo .Lqb_gcy
    add x2, x2, #64
    cmp x2, #512
    b.lo .Lqb_gc

    // centre axes dotted every 2 px, 5 px ticks every 8 px
    uq_movi w7, 0xff46301a
    add x5, x20, #64, lsl #12
    mov x1, #0
.Lqb_ax:
    str w7, [x5, x1, lsl #2]
    add x1, x1, #2
    cmp x1, #512
    b.lo .Lqb_ax
    mov x1, #0
.Lqb_tx:
    sub x6, x5, #4096
    add x6, x6, x1, lsl #2
    str w7, [x6]
    str w7, [x6, #2048]
    str w7, [x6, #6144]
    str w7, [x6, #8192]
    add x1, x1, #8
    cmp x1, #512
    b.lo .Lqb_tx
    add x5, x20, #1024
    mov x1, #0
.Lqb_ay:
    add x6, x5, x1, lsl #11
    str w7, [x6]
    add x1, x1, #2
    cmp x1, #256
    b.lo .Lqb_ay
    mov x1, #8
.Lqb_ty:
    add x6, x5, x1, lsl #11
    stp w7, w7, [x6, #-8]
    stp w7, w7, [x6, #4]
    add x1, x1, #8
    cmp x1, #256
    b.lo .Lqb_ty

    uq_progress 0xff1e1206, 0xffb87818, 0xffffe0a0

    // phosphor ghosts first, newest last; every trace R > graticule R so max-blend wins.
    // fundamental: e 1608 (2 cycles / 512 px), 3 steps per frame, amp 84
    // 3rd harmonic: e 4825 (6 cycles), 1 inverse step per frame, amp 34
    uq_wave 1608, 0, 3, 84, 6, 0xff4e2a06, 0xff7a4a10
    uq_wave 4825, 1, 1, 34, 6, 0xff4c1c08, 0xff783010
    uq_wave 1608, 0, 3, 84, 3, 0xff683a0a, 0xffb07018
    uq_wave 4825, 1, 1, 34, 3, 0xff662610, 0xffa84418
    uq_wave 1608, 0, 3, 84, 0, 0xff8a4c0c, 0xffffc860
    uq_wave 4825, 1, 1, 34, 0, 0xff883010, 0xffff9a50
    uq_exit 0
.Lqb_token:
    uq_exit 0xb2
.Lqb_frange:
    uq_exit 0xb1
.size user_b_anim_frame, . - user_b_anim_frame
.popsection

.purgem uq_movi
.purgem uq_exit_x0
.purgem uq_exit
.purgem uq_delay
.purgem uq_req
.purgem uq_send
.purgem uq_recv
.purgem uq_worker
.purgem uq_clamp
.purgem uq_max
.purgem uq_vignette
.purgem uq_progress
.purgem uq_cyan
.purgem uq_wave
"#
);
