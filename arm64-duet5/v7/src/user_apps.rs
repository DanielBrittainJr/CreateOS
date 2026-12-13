// CREATEOS V7 EL0 programs. Entirely hand-written assembly in .user_text.
// ABI: syscall number x8, one argument x0, result x0; svc #0 only; kernel preserves x1..x30.
// No stack, no ret/blr, no literal pools, no data references except PC-relative
// adrp/add of __user_canvas (1024x256 u32, 0xffRRGGBB). Only direct branches inside
// .user_text, except rogue_wx_exec whose one purpose is `br x0`.
//
// Exit codes (SYS_EXIT argument):
//   user_ping_main     0x5a ok, 0x5b wrong echo
//   user_anim_main     0 ok, 0x61 zero frequency, 0x62 clock stalled (>2^20 clock calls),
//                      0x65 clock went backwards, 0x63 SYS_WAIT_VBLANK failed, 0x64 SYS_PRESENT failed
//   rogue_kread 0x71, rogue_mmio_fb 0x72, rogue_wx_exec 0x73, rogue_priv_sysreg 0x74
//   (only reached if the probe was NOT stopped by the expected exception).
//
// Animation (canvas 1024x256): frame 0 paints the static background once (navy gradient,
// grid, panels, rails, progress groove). Each frame then advances two integer Minsky
// oscillators (3:2 Lissajous, 16 substeps/frame, 5760 substeps = one figure) and draws
// with max-blend glow stamps (never darkens), a strip chart of both oscillators, two rail
// cursors (old cursor erased, new drawn) and the next progress-bar columns. Per-frame work
// is a few thousand instructions; no full-canvas redraw after frame 0.

pub const SYS_CLOCK: u64 = 1;
pub const SYS_PRESENT: u64 = 2;
pub const SYS_WAIT_VBLANK: u64 = 3;
pub const SYS_EXIT: u64 = 4;
pub const SYS_PING: u64 = 5;
pub const ANIM_FRAMES: u64 = 360;
pub const EXIT_PING_OK: u64 = 0x5a;
pub const EXIT_PING_BAD: u64 = 0x5b;
pub const EXIT_ANIM_OK: u64 = 0;
pub const EXIT_ANIM_NOFREQ: u64 = 0x61;
pub const EXIT_ANIM_STALL: u64 = 0x62;
pub const EXIT_ANIM_VBLANK: u64 = 0x63;
pub const EXIT_ANIM_PRESENT: u64 = 0x64;
pub const EXIT_ANIM_CLOCK: u64 = 0x65;
pub const EXIT_ROGUE_KREAD: u64 = 0x71;
pub const EXIT_ROGUE_MMIO: u64 = 0x72;
pub const EXIT_ROGUE_WX: u64 = 0x73;
pub const EXIT_ROGUE_SYSREG: u64 = 0x74;

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.pushsection .user_text, "ax"
.p2align 2

// ---------- macros (prefixed ua_, purged at the end) ----------
.macro ua_movi rd, v
    movz \rd, #((\v) & 0xffff)
    movk \rd, #(((\v) >> 16) & 0xffff), lsl #16
.endm

// SYS_EXIT(code), repeated forever should the kernel ever return.
.macro ua_exit code
    mov x0, #\code
    mov x8, #4
.Lua_exit\@:
    svc #0
    b .Lua_exit\@
.endm

// Fill rect at (xreg, yreg), width w, height h (immediates >= 1) with wcol. Clobbers x5 x6 x9.
.macro ua_rect xreg, yreg, w, h, wcol
    add x9, x20, \yreg, lsl #12
    add x9, x9, \xreg, lsl #2
    mov x5, #\h
.Lua_r\@:
    mov x6, #0
.Lua_c\@:
    str \wcol, [x9, x6, lsl #2]
    add x6, x6, #1
    cmp x6, #\w
    b.lo .Lua_c\@
    add x9, x9, #4096
    subs x5, x5, #1
    b.ne .Lua_r\@
.endm

// Constant-position rect. Clobbers x1 x2 x5 x6 x9.
.macro ua_crect x0, y0, w, h, wcol
    mov x1, #\x0
    mov x2, #\y0
    ua_rect x1, x2, \w, \h, \wcol
.endm

// 1 px outline of rect x0..x0+w, y0..y0+h.
.macro ua_box x0, y0, w, h, wcol
    ua_crect \x0, \y0, \w, 1, \wcol
    ua_crect \x0, (\y0 + \h - 1), \w, 1, \wcol
    ua_crect \x0, \y0, 1, \h, \wcol
    ua_crect (\x0 + \w - 1), \y0, 1, \h, \wcol
.endm

// Max-blend store at [base, #off]: keeps the brighter of old and wcol. Clobbers w12.
.macro ua_max base, off, wcol
    ldr w12, [\base, #\off]
    cmp w12, \wcol
    csel w12, w12, \wcol, hi
    str w12, [\base, #\off]
.endm

// 3x3 glow stamp centred at (xreg, yreg): ring wring, centre + cross wcore. Clobbers x10 x12.
.macro ua_stamp3 xreg, yreg, wring, wcore
    sub x10, \yreg, #1
    add x10, x20, x10, lsl #12
    add x10, x10, \xreg, lsl #2
    sub x10, x10, #4
    ua_max x10, 0, \wring
    ua_max x10, 8, \wring
    ua_max x10, 8192, \wring
    ua_max x10, 8200, \wring
    ua_max x10, 4, \wring
    ua_max x10, 4096, \wring
    ua_max x10, 4104, \wring
    ua_max x10, 8196, \wring
    ua_max x10, 4100, \wcore
.endm

// Clamp xreg into [lo, hi]. Clobbers x11.
.macro ua_clamp xreg, lo, hi
    mov x11, #\lo
    cmp \xreg, x11
    csel \xreg, x11, \xreg, lt
    mov x11, #\hi
    cmp \xreg, x11
    csel \xreg, x11, \xreg, gt
.endm

// ---------- user_ping_main ----------
.global user_ping_main
.type user_ping_main, %function
user_ping_main:
    mov x19, #1
.Lua_ping_loop:
    mov x0, x19
    mov x8, #5
    svc #0
    cmp x0, x19
    b.ne .Lua_ping_bad
    add x19, x19, #1
    cmp x19, #64
    b.ls .Lua_ping_loop
    ua_exit 0x5a
.Lua_ping_bad:
    ua_exit 0x5b
.size user_ping_main, . - user_ping_main

// ---------- negative probes (each must be stopped by the expected exception) ----------
.global rogue_kread
.type rogue_kread, %function
rogue_kread:
    ldr x1, [x0]
    ua_exit 0x71
.size rogue_kread, . - rogue_kread

.global rogue_mmio_fb
.type rogue_mmio_fb, %function
rogue_mmio_fb:
    str wzr, [x0]
    ua_exit 0x72
.size rogue_mmio_fb, . - rogue_mmio_fb

.global rogue_wx_exec
.type rogue_wx_exec, %function
rogue_wx_exec:
    br x0
    ua_exit 0x73
.size rogue_wx_exec, . - rogue_wx_exec

.global rogue_priv_sysreg
.type rogue_priv_sysreg, %function
rogue_priv_sysreg:
    mrs x0, sctlr_el1
    ua_exit 0x74
.size rogue_priv_sysreg, . - rogue_priv_sysreg

// ---------- user_anim_main(x0 = counter frequency Hz) ----------
// x17 old left-rail cursor y, x19 old bottom-rail cursor x, x20 canvas, x21 frame,
// x22/x23 X oscillator (u, v), x24/x25 Y oscillator, x26 substep count,
// x27 progress frontier, x28 frequency, x29 clock sample at selected edges.
.global user_anim_main
.type user_anim_main, %function
user_anim_main:
    mov x28, x0
    cbz x28, .Lua_nofreq
    adrp x20, __user_canvas
    add x20, x20, :lo12:__user_canvas
    mov x21, #0
    mov x22, #0
    mov x23, #65536
    movz x24, #46341
    movz x25, #46341
    mov x26, #0
    mov x27, #18
    mov x19, #384
    mov x17, #116

.Lua_frame:
    add x0, x21, #1
    mov x8, #3
    svc #0
    cbnz x0, .Lua_vblank_bad
    // Measure preemption during the movie itself. Include rendering in the
    // elapsed time so these bounded samples never add 11 ms to a late draw.
    mov x29, xzr
    cmp x21, #59
    b.eq .Lua_measure
    cmp x21, #180
    b.eq .Lua_measure
    cmp x21, #301
    b.ne .Lua_continue
.Lua_measure:
    mov x8, #1
    svc #0
    mov x29, x0
.Lua_continue:
    cbnz x21, .Lua_draw

    // ---- frame 0: static background, drawn once ----
    mov x1, #0
.Lua_bg_row:
    lsr x2, x1, #4
    add x2, x2, #0x0a
    lsr x3, x1, #3
    add x3, x3, #0x14
    movz w4, #0xff04, lsl #16
    orr w4, w4, w2, lsl #8
    orr w4, w4, w3
    orr x4, x4, x4, lsl #32
    add x5, x20, x1, lsl #12
    add x6, x5, #4096
.Lua_bg_px:
    stp x4, x4, [x5], #16
    cmp x5, x6
    b.lo .Lua_bg_px
    add x1, x1, #1
    cmp x1, #256
    b.lo .Lua_bg_row

    // grid (R 0x0a), axes (R 0x10)
    ua_movi w7, 0xff0a2230
    ua_crect 17, 41, 734, 1, w7
    ua_crect 17, 66, 734, 1, w7
    ua_crect 17, 91, 734, 1, w7
    ua_crect 17, 141, 734, 1, w7
    ua_crect 17, 166, 734, 1, w7
    ua_crect 17, 191, 734, 1, w7
    ua_crect 769, 41, 238, 1, w7
    ua_crect 769, 66, 238, 1, w7
    ua_crect 769, 91, 238, 1, w7
    ua_crect 769, 141, 238, 1, w7
    ua_crect 769, 166, 238, 1, w7
    ua_crect 769, 191, 238, 1, w7
    mov x13, #62
.Lua_vgrid:
    mov x14, #17
    ua_rect x13, x14, 1, 198, w7
    add x13, x13, #46
    cmp x13, #751
    b.lo .Lua_vgrid
    mov x13, #798
.Lua_sgrid:
    mov x14, #17
    ua_rect x13, x14, 1, 198, w7
    add x13, x13, #30
    cmp x13, #1007
    b.lo .Lua_sgrid
    ua_movi w7, 0xff103446
    ua_crect 17, 116, 734, 1, w7
    ua_crect 769, 116, 238, 1, w7
    ua_crect 384, 17, 1, 198, w7

    // rails and groove interior (R 0x06..0x0a)
    ua_movi w7, 0xff0a1e28
    ua_crect 16, 220, 736, 6, w7
    ua_crect 4, 16, 6, 200, w7
    ua_movi w7, 0xff06121a
    ua_crect 17, 233, 990, 14, w7

    // panel borders (R 0x1e)
    ua_movi w7, 0xff1e4a5c
    ua_box 16, 16, 736, 200, w7
    ua_box 768, 16, 240, 200, w7
    ua_box 16, 232, 992, 16, w7

.Lua_draw:
    // glow palettes (u32-ordered: background < grid < halo < border < mid < core)
    ua_movi w13, 0xff164a6a
    ua_movi w14, 0xff2c9cc8
    ua_movi w15, 0xffb8f6ff
    mov x7, #16
.Lua_sub:
    // Minsky rotations: u -= v*K >> 16; v += u*K >> 16 (Kx = 214 ~ 3w, Ky = 143 ~ 2w)
    mov x1, #214
    mul x2, x23, x1
    sub x22, x22, x2, asr #16
    mul x2, x22, x1
    add x23, x23, x2, asr #16
    mov x1, #143
    mul x2, x25, x1
    sub x24, x24, x2, asr #16
    mul x2, x24, x1
    add x25, x25, x2, asr #16
    // Lissajous point (x2, x3)
    mov x1, #352
    mul x2, x22, x1
    asr x2, x2, #16
    add x2, x2, #384
    ua_clamp x2, 20, 747
    mov x1, #88
    mul x3, x24, x1
    asr x3, x3, #16
    add x3, x3, #116
    ua_clamp x3, 20, 211
    // 5x5 glow: outer ring (no corners) halo, inner 3x3 mid, centre core
    sub x4, x3, #2
    add x10, x20, x4, lsl #12
    sub x4, x2, #2
    add x10, x10, x4, lsl #2
    add x11, x10, #8192
    ua_max x10, 4, w13
    ua_max x10, 8, w13
    ua_max x10, 12, w13
    ua_max x10, 4096, w13
    ua_max x10, 4112, w13
    ua_max x11, 0, w13
    ua_max x11, 16, w13
    ua_max x11, 4096, w13
    ua_max x11, 4112, w13
    ua_max x11, 8196, w13
    ua_max x11, 8200, w13
    ua_max x11, 8204, w13
    ua_max x10, 4100, w14
    ua_max x10, 4104, w14
    ua_max x10, 4108, w14
    ua_max x11, 4, w14
    ua_max x11, 12, w14
    ua_max x11, 4100, w14
    ua_max x11, 4104, w14
    ua_max x11, 4108, w14
    ua_max x11, 8, w15
    // strip chart column: 771 + n/25 (0..230)
    mov x1, #25
    udiv x4, x26, x1
    add x4, x4, #771
    ua_clamp x4, 771, 1001
    ua_stamp3 x4, x3, w13, w15
    // X oscillator trace in amber
    mov x1, #88
    mul x6, x22, x1
    asr x6, x6, #16
    add x6, x6, #116
    ua_clamp x6, 20, 211
    ua_movi w8, 0xff4a2c10
    ua_movi w9, 0xffffd27a
    ua_stamp3 x4, x6, w8, w9
    add x26, x26, #1
    subs x7, x7, #1
    b.ne .Lua_sub

    // rail cursors: erase old, draw new (x2 in 20..747, x3 in 20..211)
    ua_movi w7, 0xff0a1e28
    sub x13, x19, #4
    mov x14, #220
    ua_rect x13, x14, 9, 6, w7
    sub x13, x17, #4
    mov x14, #4
    ua_rect x14, x13, 6, 9, w7
    mov x19, x2
    mov x17, x3
    ua_movi w7, 0xff5ce0ff
    sub x13, x19, #4
    mov x14, #220
    ua_rect x13, x14, 9, 6, w7
    sub x13, x17, #4
    mov x14, #4
    ua_rect x14, x13, 6, 9, w7

    // progress: frontier e = 18 + (f+1)*988/360, fill columns x27..e
    add x1, x21, #1
    mov x2, #988
    mul x1, x1, x2
    mov x2, #360
    udiv x1, x1, x2
    add x1, x1, #18
    ua_clamp x1, 18, 1006
    ua_movi w15, 0x00303030
.Lua_col:
    cmp x27, x1
    b.hs .Lua_col_done
    sub x3, x27, #18
    lsr x4, x3, #5
    add x4, x4, #0x10
    lsr x5, x3, #4
    add x5, x5, #0x90
    lsr x6, x3, #3
    mov x2, #0xc0
    sub x6, x2, x6
    movz w2, #0xff00, lsl #16
    orr w2, w2, w4, lsl #16
    orr w2, w2, w5, lsl #8
    orr w2, w2, w6
    add w14, w2, w15
    mov x13, #234
    add x9, x20, x13, lsl #12
    add x9, x9, x27, lsl #2
    str w14, [x9]
    str w14, [x9, #4096]
    mov x5, #10
    add x9, x9, #8192
.Lua_col_px:
    str w2, [x9]
    add x9, x9, #4096
    subs x5, x5, #1
    b.ne .Lua_col_px
    add x27, x27, #1
    b .Lua_col
.Lua_col_done:
    // 2 px glowing leading edge, overwritten by the next frame's fill
    ua_movi w7, 0xffe8fff8
    mov x13, x27
.Lua_edge:
    cmp x13, #1006
    b.hs .Lua_edge_done
    add x2, x27, #2
    cmp x13, x2
    b.hs .Lua_edge_done
    mov x14, #234
    ua_rect x13, x14, 1, 12, w7
    add x13, x13, #1
    b .Lua_edge
.Lua_edge_done:

    add x0, x21, #1
    mov x8, #2
    svc #0
    cbnz x0, .Lua_present_bad
    cbz x29, .Lua_next
    // After presenting frames 60/181/302, exercise the unprivileged clock
    // ABI for the remainder of a 1/90 s observation window. All pixels for
    // this frame have already been copied and checked. No direct timer access.
    mov x1, #90
    udiv x4, x28, x1
    mov x5, x29
    mov x6, #0x100000
.Lua_clock_sample:
    mov x2, #1024
    mov x3, #0x9e37
.Lua_spin:
    eor x3, x3, x2, ror #7
    add x3, x3, x3, lsr #3
    subs x2, x2, #1
    b.ne .Lua_spin
    mov x8, #1
    svc #0
    cmp x0, x5
    b.lo .Lua_clockback
    mov x5, x0
    subs x6, x6, #1
    b.eq .Lua_stall
    sub x1, x0, x29
    cmp x1, x4
    b.lo .Lua_clock_sample
.Lua_next:
    add x21, x21, #1
    cmp x21, #360
    b.lo .Lua_frame
    ua_exit 0

.Lua_nofreq:
    ua_exit 0x61
.Lua_stall:
    ua_exit 0x62
.Lua_vblank_bad:
    ua_exit 0x63
.Lua_present_bad:
    ua_exit 0x64
.Lua_clockback:
    ua_exit 0x65
.size user_anim_main, . - user_anim_main

.purgem ua_movi
.purgem ua_exit
.purgem ua_rect
.purgem ua_crect
.purgem ua_box
.purgem ua_max
.purgem ua_stamp3
.purgem ua_clamp
.popsection
"#
);
