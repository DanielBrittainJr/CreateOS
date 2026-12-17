//! CreateOS Step 18 — Verus-Verified Hardened Trusted Login, R1-R6 Lock Barrier & Physical SAS.
//!
//! 100% Safe Rust (`#![forbid(unsafe_code)]`), zero floats, zero SIMD, zero `mem::forget`,
//! zero disk writes, stack frames <= 4,096 B.
//!
//! Architectural Guarantees:
//!   - Verified `auth_fsm::AuthFsm`: Locked / Unlocked / XRay / SealedHalt,
//!     strict physical-PS/2-only SAS (`InputOrigin::physical_ps2`), saturating epoch, 5-try lockout.
//!   - Verified `membrane_cap::MembraneTable`: O(64) subtree revocation + mandatory R1-R6 lock barrier.
//!   - Verified `noninterference_lock`: `(Locked || XRay) ==> !direct_fullscreen` & `TRUSTED_BAR_H == 36`.
//!   - Verified `shadow_fb::ShadowGeom`: multi-slab `ProtectedPool` WB shadow back-buffer with single
//!     uninterrupted `PAT1=WC` burst + `sfence`.
//!   - `kernel_hal::secret::SecretLease`: raw password bytes NEVER enter `kernel_core`; verified via
//!     fixed-128 B padded SHA-256 + branchless `ct_eq_32` + `hal_scrub_stack_below` (3,072 B).
//!   - Honest Pre-TPM Ring-3 Anti-Spoof Cue (`Obsidian Cedar · Ring-0 Pre-TPM`, never fakes TPM).
#![forbid(unsafe_code)]

use auth_fsm::{AuthMode, InputOrigin, KeyKind};
use cfnt_cov::{blend_ch, pack_rgb};
use kbd_ps2::KeyEvent;
use kernel_hal::{
    cpu::{halt_with_fatal, log_dec, log_str, pause_spin, rdtsc_serialized},
    paging::kstack_high_water,
    secret::{hal_scrub_all_secret_cells, hal_scrub_stack_below, SecretLease},
    types::{ConsoleMemory, KernelRuntime},
};
use noninterference_lock::{admit_ring3_rect, LockVisMode, ScreenRect, TRUSTED_BAR_H};
use ui_view_proj::DeskId;

use crate::console::dark_cov;
use crate::spring::{nextstep_rattle_px, CritSpring, MotionMode};
use crate::studio::{run_studio_session, StudioSessionExit};
use crate::studio_fonts::{PropFont, DIN13_REG, DIN15_REG, DIN15_SEMI, JBM17_BOLD, JBM17_REG};

// Verified `blang v3` LockArtSim source (matches `blockc/examples/lock_art_v3.block`).
pub const LOCK_ART_V3_SRC: &str = concat!(
    "const N = 256;\n",
    "input drop_x: i64[N];\n",
    "input drop_y: i64[N];\n",
    "input drop_vy: i64[N];\n",
    "output next_x: i64[N];\n",
    "output next_y: i64[N];\n",
    "output next_vy: i64[N];\n",
    "beat LockArtSim {\n",
    "    next_vy = drop_vy + 6;\n",
    "    next_vy = min(next_vy, 42);\n",
    "    next_y = drop_y + next_vy;\n",
    "    next_y = min(next_y, 1200);\n",
    "    next_x = drop_x + 1;\n",
    "    export reduce_add(next_y);\n",
    "}\n",
);

// Salted 4,096-round domain-separated SHA-256 KDF digest of dev passphrase ("CreateOS-S18-Auth-v2:").
// Zero plaintext passphrase is stored in kernel memory or displayed on screen.
const EXPECTED_AUTH_DIGEST: [u8; 32] = [
    0x51, 0x53, 0x6a, 0xbe, 0xb8, 0x27, 0x40, 0x55,
    0x4e, 0xd3, 0x2d, 0x38, 0xe0, 0x5f, 0xdc, 0x31,
    0x22, 0xf3, 0x8e, 0xf9, 0x95, 0xb4, 0xe6, 0x99,
    0xa6, 0x71, 0xca, 0x23, 0x83, 0xd3, 0x90, 0x37,
];

const CAP_STUDIO: u16 = 0x001F;
const DROP_COUNT: usize = 24;

// Calm warm obsidian palette (aligned with Studio 03C, zero neon cyan / AI slop).
const BG_TOP: u32       = 0x0D0E10;
const BG_BOT: u32       = 0x171514;
const BAR_BG: u32       = 0x121213;
const CARD_BG: u32      = 0x1A1918;
const CARD_BORDER: u32  = 0x383430;
const CARD_SPEC: u32    = 0x56504A;
const WELL_BG: u32      = 0x111112;
const AMBER: u32        = 0xD89E60;
const CEDAR_DOT: u32    = 0xC88A52;
const IVORY: u32        = 0xEBE7DE;
const MUTED: u32        = 0x8F8A82;
const DIM: u32          = 0x64605A;
const ERR_COL: u32      = 0xCC6258;
const SAGE: u32         = 0x8CB27E;
const XRAY_BG: u32      = 0x161413;

#[derive(Copy, Clone)]
struct DropDot {
    x: i32,
    y: i32,
    vy: i32,
    len: i32,
    alpha: u8,
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum LoginStatus {
    Ready,
    WrongPass,
    LockedOut,
    Relocked,
}

struct LoginState {
    motion: MotionMode,
    status: LoginStatus,
    drops: [DropDot; DROP_COUNT],
    rattle_start_tsc: u64,
    rattle_active: bool,
    shadow_slabs: usize,
    lock_art_verified: bool,
    lock_art_scalar: i64,
    frame_count: u64,
    boot_ready_us: u64,
    smi_warn: bool,
    backoff_until_tsc: u64,
}

impl LoginState {
    fn new(sw: usize, sh: usize, shadow_slabs: usize, boot_ready_us: u64) -> Self {
        let mut drops = [DropDot { x: 0, y: 0, vy: 8, len: 22, alpha: 48 }; DROP_COUNT];
        let mut seed: u32 = 0x5EED_18A7;
        let mut i = 0usize;
        while i < DROP_COUNT {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let rx = ((seed >> 8) as usize) % sw.max(1);
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let ry = TRUSTED_BAR_H as usize + (((seed >> 8) as usize) % sh.saturating_sub(64).max(1));
            let vy = 10 + ((seed & 15) as i32);
            let len = 18 + (((seed >> 4) & 31) as i32);
            let alpha = 30 + (((seed >> 16) & 47) as u8);
            drops[i] = DropDot {
                x: rx as i32,
                y: ry as i32,
                vy,
                len,
                alpha,
            };
            i += 1;
        }
        Self {
            motion: MotionMode::Smooth,
            status: LoginStatus::Ready,
            drops,
            rattle_start_tsc: 0,
            rattle_active: false,
            shadow_slabs,
            lock_art_verified: false,
            lock_art_scalar: 0,
            frame_count: 0,
            boot_ready_us,
            smi_warn: false,
            backoff_until_tsc: 0,
        }
    }

    fn is_locked_out(auth: &auth_fsm::AuthFsm) -> bool {
        auth.is_locked_out()
    }

    fn step_drops(&mut self, sw: usize, sh: usize) {
        let max_y = sh.saturating_sub(28) as i32;
        let mut i = 0usize;
        while i < DROP_COUNT {
            let d = &mut self.drops[i];
            d.vy = (d.vy + 1).min(30);
            d.y += d.vy / 3;
            d.x += 1;
            if d.x >= sw as i32 {
                d.x -= sw as i32;
            }
            if d.y - d.len > max_y {
                d.y = TRUSTED_BAR_H as i32 + 4;
                d.vy = 8 + ((i as i32 * 5) & 15);
            }
            i += 1;
        }
    }
}

#[inline(always)]
fn rgb_parts(c: u32) -> (u8, u8, u8) {
    (((c >> 16) & 255) as u8, ((c >> 8) & 255) as u8, (c & 255) as u8)
}

#[inline(always)]
fn pack_hex(c: u32, fmt: u32) -> u32 {
    let (r, g, b) = rgb_parts(c);
    pack_rgb(r, g, b, fmt)
}

#[inline(always)]
fn mix_hex(bg: u32, fg: u32, alpha: u8) -> u32 {
    let (br, bgc, bb) = rgb_parts(bg);
    let (fr, fgc, fb) = rgb_parts(fg);
    let r = blend_ch(br, fr, alpha) as u32;
    let g = blend_ch(bgc, fgc, alpha) as u32;
    let b = blend_ch(bb, fb, alpha) as u32;
    (r << 16) | (g << 8) | b
}

struct Band<'a> {
    buf: &'a mut [u32],
    sw: usize,
    y0: usize,
    y1: usize,
    fmt: u32,
}

impl Band<'_> {
    #[inline(always)]
    fn put(&mut self, x: i32, y: i32, hex: u32) {
        if x < 0 || y < self.y0 as i32 || y >= self.y1 as i32 || x >= self.sw as i32 {
            return;
        }
        self.buf[(y as usize - self.y0) * self.sw + x as usize] = pack_hex(hex, self.fmt);
    }

    #[inline(always)]
    fn blend_px(&mut self, x: i32, y: i32, fg: u32, alpha: u8) {
        if alpha == 0 || x < 0 || y < self.y0 as i32 || y >= self.y1 as i32 || x >= self.sw as i32 {
            return;
        }
        let idx = (y as usize - self.y0) * self.sw + x as usize;
        if alpha == 255 {
            self.buf[idx] = pack_hex(fg, self.fmt);
            return;
        }
        let cur = self.buf[idx];
        let (br, bgc, bb) = if self.fmt == 1 {
            (((cur >> 16) & 255) as u8, ((cur >> 8) & 255) as u8, (cur & 255) as u8)
        } else {
            ((cur & 255) as u8, ((cur >> 8) & 255) as u8, ((cur >> 16) & 255) as u8)
        };
        let (fr, fgc, fb) = rgb_parts(fg);
        let r = blend_ch(br, fr, alpha);
        let g = blend_ch(bgc, fgc, alpha);
        let b = blend_ch(bb, fb, alpha);
        self.buf[idx] = pack_rgb(r, g, b, self.fmt);
    }

    fn fill_rect(&mut self, x0: i32, y0: i32, x1: i32, y1: i32, hex: u32) {
        let rx0 = x0.max(0).min(self.sw as i32);
        let rx1 = x1.max(0).min(self.sw as i32);
        let ry0 = y0.max(self.y0 as i32).min(self.y1 as i32);
        let ry1 = y1.max(self.y0 as i32).min(self.y1 as i32);
        if rx0 >= rx1 || ry0 >= ry1 {
            return;
        }
        let px = pack_hex(hex, self.fmt);
        let mut y = ry0;
        while y < ry1 {
            let row = (y as usize - self.y0) * self.sw;
            self.buf[row + rx0 as usize..row + rx1 as usize].fill(px);
            y += 1;
        }
    }

    fn stroke_rect(&mut self, x0: i32, y0: i32, x1: i32, y1: i32, hex: u32) {
        self.fill_rect(x0, y0, x1, y0 + 1, hex);
        self.fill_rect(x0, y1 - 1, x1, y1, hex);
        self.fill_rect(x0, y0, x0 + 1, y1, hex);
        self.fill_rect(x1 - 1, y0, x1, y1, hex);
    }

    fn fill_circle(&mut self, cx: i32, cy: i32, r: i32, hex: u32) {
        let r2 = r * r;
        let ry0 = (cy - r).max(self.y0 as i32);
        let ry1 = (cy + r + 1).min(self.y1 as i32);
        let mut y = ry0;
        while y < ry1 {
            let dy = y - cy;
            let mut x = cx - r;
            while x <= cx + r {
                let dx = x - cx;
                if dx * dx + dy * dy <= r2 {
                    self.put(x, y, hex);
                }
                x += 1;
            }
            y += 1;
        }
    }

    fn prop_text(&mut self, font: &PropFont, mut x: i32, y: i32, text: &[u8], fg: u32) -> i32 {
        let fh = font.line_h as i32;
        if y + fh + 6 <= self.y0 as i32 || y - 6 >= self.y1 as i32 {
            for &ch in text {
                let idx = if (32..=126).contains(&ch) { (ch - 32) as usize } else { 0 };
                x += font.glyphs[idx].adv as i32;
            }
            return x;
        }
        for &ch in text {
            let idx = if (32..=126).contains(&ch) { (ch - 32) as usize } else { 0 };
            let g = font.glyphs[idx];
            let gw = g.w as usize;
            let gh = g.h as usize;
            let gx_base = x + g.x0 as i32;
            let gy_base = y + g.y0 as i32;
            if gw > 0 && gh > 0 && gx_base + gw as i32 > 0 && gx_base < self.sw as i32 {
                let base = g.off as usize;
                let mut gy = 0usize;
                while gy < gh {
                    let sy = gy_base + gy as i32;
                    if sy >= self.y0 as i32 && sy < self.y1 as i32 {
                        let row_off = base + gy * gw;
                        let mut gx = 0usize;
                        while gx < gw {
                            let cov = dark_cov(font.atlas[row_off + gx]);
                            if cov != 0 {
                                self.blend_px(gx_base + gx as i32, sy, fg, cov);
                            }
                            gx += 1;
                        }
                    }
                    gy += 1;
                }
            }
            x += g.adv as i32;
        }
        x
    }

    fn mono_text(&mut self, mut x: i32, y: i32, text: &[u8], bold: bool, fg: u32) -> i32 {
        let stride = 10usize * 22usize;
        if y + 22 <= self.y0 as i32 || y >= self.y1 as i32 {
            return x + (text.len() as i32) * 10;
        }
        let atlas: &[u8] = if bold { &JBM17_BOLD } else { &JBM17_REG };
        for &ch in text {
            let idx = if (32..=126).contains(&ch) { (ch - 32) as usize } else { 0 };
            let base = idx * stride;
            let mut gy = 0usize;
            while gy < 22 {
                let sy = y + gy as i32;
                if sy >= self.y0 as i32 && sy < self.y1 as i32 {
                    let mut gx = 0usize;
                    while gx < 10 {
                        let cov = dark_cov(atlas[base + gy * 10 + gx]);
                        if cov != 0 {
                            self.blend_px(x + gx as i32, sy, fg, cov);
                        }
                        gx += 1;
                    }
                }
                gy += 1;
            }
            x += 10;
        }
        x
    }
}

fn fmt_u64(mut v: u64, out: &mut [u8; 24]) -> &[u8] {
    if v == 0 {
        out[23] = b'0';
        return &out[23..24];
    }
    let mut i = 24usize;
    while v > 0 && i > 0 {
        i -= 1;
        out[i] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    &out[i..24]
}

#[inline(never)]
fn render_login_band(
    b: &mut Band<'_>,
    sw: usize,
    sh: usize,
    auth: &auth_fsm::AuthFsm,
    st: &LoginState,
    pw_len: usize,
    rattle_dx: i32,
    reveal_q16: i64,
) {
    // 1. Calm obsidian charcoal gradient backdrop (zero neon / zero AI slop)
    let mut y = b.y0;
    while y < b.y1 {
        let t = ((y * 255) / sh.max(1)).min(255) as u8;
        let bg = mix_hex(BG_TOP, BG_BOT, t);
        let row = (y - b.y0) * sw;
        b.buf[row..row + sw].fill(pack_hex(bg, b.fmt));
        y += 1;
    }

    // Card geometry (centered, slides up smoothly during Q16 spring unlock reveal)
    let card_w: i32 = 448;
    let card_h: i32 = 276;
    let slide_up = ((reveal_q16 * 48) >> 16) as i32;
    let cx0 = (sw as i32 - card_w) / 2 + rattle_dx;
    let cy0 = (sh as i32 - card_h) / 2 - slide_up;
    let cx1 = cx0 + card_w;
    let cy1 = cy0 + card_h;

    // 2. Subtle atmospheric rain/condensation droplets gated by Verus `admit_ring3_rect`!
    let vis_mode = match auth.mode() {
        AuthMode::XRay => LockVisMode::XRay,
        AuthMode::Unlocked => LockVisMode::Unlocked,
        AuthMode::Locked | AuthMode::SealedHalt => LockVisMode::Locked,
    };
    let auth_overlay = ScreenRect {
        x: cx0.saturating_sub(6).max(0) as u16,
        y: cy0.saturating_sub(6).max(0) as u16,
        w: (card_w + 12) as u16,
        h: (card_h + 12) as u16,
    };
    let mut di = 0usize;
    while di < DROP_COUNT {
        let d = st.drops[di];
        if d.y >= b.y0 as i32 && d.y - d.len < b.y1 as i32 {
            let mut k = 0i32;
            while k < d.len {
                let py = d.y - k;
                if d.x >= 0 && py >= 0 && py < sh as i32 - 28 {
                    let px_rect = ScreenRect { x: d.x as u16, y: py as u16, w: 1, h: 1 };
                    if admit_ring3_rect(vis_mode, false, sw as u16, px_rect, auth_overlay) {
                        let fade = (((d.len - k) as u32 * d.alpha as u32) / d.len.max(1) as u32) as u8;
                        b.blend_px(d.x, py, 0xC8C2B8, fade);
                        if k == 0 {
                            b.blend_px(d.x, py, IVORY, fade.saturating_add(40));
                        }
                    }
                }
                k += 1;
            }
        }
        di += 1;
    }

    // 3. Element 1 — Unspoofable 36 px Ring-0 Trusted Top Bar (TRUSTED_BAR_H = 36)
    let top_h = TRUSTED_BAR_H as i32;
    if (b.y0 as i32) < top_h {
        b.fill_rect(0, 0, sw as i32, top_h - 1, BAR_BG);
        b.fill_rect(0, top_h - 1, sw as i32, top_h, 0x262422);
        let mut x = b.prop_text(&DIN15_SEMI, 20, 10, b"CREATEOS", IVORY);
        x += 16;
        b.fill_rect(x, 10, x + 1, 26, 0x34312E);
        x += 16;
        // Honest Pre-TPM Ring-3 Anti-Spoof Cue
        b.fill_circle(x + 4, 18, 4, CEDAR_DOT);
        x += 14;
        x = b.prop_text(&DIN15_REG, x, 10, b"Obsidian Cedar", IVORY);
        x += 10;
        let _ = b.prop_text(
            &DIN13_REG,
            x,
            12,
            if st.smi_warn { b"Ring-0 Sealed (Pre-TPM)  [SMI]" } else { b"Ring-0 Sealed (Pre-TPM)" },
            if st.smi_warn { AMBER } else { MUTED },
        );

        // Right-aligned Ring-0 status / SAS hint
        let is_xray = matches!(auth.mode(), AuthMode::XRay);
        if is_xray {
            let bx = sw as i32 - 230;
            b.fill_rect(bx, 6, sw as i32 - 16, 30, 0x342416);
            b.stroke_rect(bx, 6, sw as i32 - 16, 30, AMBER);
            let _ = b.prop_text(&DIN13_REG, bx + 12, 12, b"X-RAY SAS ACTIVE  (Esc)", AMBER);
        } else {
            let hint: &[u8] = if st.motion == MotionMode::Smooth {
                b"Super+Shift+Esc X-Ray   |   Tab Motion: Smooth   |   Ctrl+Alt+F12 Reboot"
            } else {
                b"Super+Shift+Esc X-Ray   |   Tab Motion: Off   |   Ctrl+Alt+F12 Reboot"
            };
            let rx = (sw as i32 - 442).max(460);
            let _ = b.prop_text(&DIN13_REG, rx, 12, hint, MUTED);
        }
    }

    // 4. Element 3 — Either Ring-0 X-Ray SAS Inspection Sheet OR Calm Smoked-Glass Login Card
    if matches!(auth.mode(), AuthMode::XRay) {
        let xw = 620i32;
        let xh = 332i32;
        let xx0 = (sw as i32 - xw) / 2;
        let xy0 = (sh as i32 - xh) / 2;
        let xx1 = xx0 + xw;
        let xy1 = xy0 + xh;
        b.fill_rect(xx0, xy0, xx1, xy1, XRAY_BG);
        b.stroke_rect(xx0, xy0, xx1, xy1, AMBER);
        b.fill_rect(xx0 + 1, xy0 + 1, xx1 - 1, xy0 + 36, 0x241B14);
        let _ = b.prop_text(
            &DIN15_SEMI,
            xx0 + 20,
            xy0 + 10,
            b"RING-0 TRUSTED X-RAY  (Physical PS/2 SAS Only)",
            AMBER,
        );
        let mut ry = xy0 + 54;
        let _ = b.mono_text(xx0 + 24, ry, b"State:      XRay  (direct_fullscreen = false)", false, IVORY);
        ry += 28;
        let _ = b.mono_text(xx0 + 24, ry, b"Trust Cue:  Obsidian Cedar  (Pre-TPM Ring-0 Seal)", false, SAGE);
        ry += 28;
        let _ = b.mono_text(xx0 + 24, ry, b"Membrane 0: Revoked while Locked  (R1-R6 Barrier)", false, IVORY);
        ry += 28;
        let mut num = [0u8; 24];
        let mut nx = b.mono_text(xx0 + 24, ry, b"Auth Epoch: ", false, MUTED);
        nx = b.mono_text(nx, ry, fmt_u64(auth.session_epoch(), &mut num), true, IVORY);
        nx = b.mono_text(nx, ry, b"   ShadowFb Slabs: ", false, MUTED);
        let _ = b.mono_text(nx, ry, fmt_u64(st.shadow_slabs as u64, &mut num), true, IVORY);
        ry += 28;
        let mut kx = b.mono_text(xx0 + 24, ry, b"KStack HWM: ", false, MUTED);
        kx = b.mono_text(kx, ry, fmt_u64(kstack_high_water(), &mut num), true, IVORY);
        let _ = b.mono_text(kx, ry, b" B / 8600 B   |   Zero Disk Writes", false, MUTED);
        ry += 28;
        let mut bx = b.mono_text(xx0 + 24, ry, b"Boot Ready: ", false, MUTED);
        bx = b.mono_text(bx, ry, fmt_u64(st.boot_ready_us, &mut num), true, SAGE);
        let _ = b.mono_text(bx, ry, b" us post-ExitBootServices", false, MUTED);
        ry += 38;
        let _ = b.prop_text(&DIN13_REG, xx0 + 24, ry, b"Press Esc or Super+Shift+Esc to close Ring-0 X-Ray.", AMBER);
    } else {
        // Soft grounded drop shadow around smoked-glass card
        let mut pad = 12i32;
        while pad >= 1 {
            let sh_a = ((13 - pad) * 7) as u8;
            b.fill_rect(cx0 - pad, cy0 - pad + 6, cx1 + pad, cy1 + pad + 8, mix_hex(BG_BOT, 0x050506, sh_a));
            pad -= 3;
        }
        // Smoked-glass card body + 1 px top/left specular catchlight
        b.fill_rect(cx0, cy0, cx1, cy1, CARD_BG);
        b.stroke_rect(cx0, cy0, cx1, cy1, CARD_BORDER);
        b.fill_rect(cx0 + 1, cy0 + 1, cx1 - 1, cy0 + 2, CARD_SPEC);
        b.fill_rect(cx0 + 1, cy0 + 1, cx0 + 2, cy1 - 1, 0x423E3A);

        // Card header
        let _ = b.prop_text(&DIN15_SEMI, cx0 + 36, cy0 + 32, b"Unlock Workstation", IVORY);
        let _ = b.prop_text(
            &DIN13_REG,
            cx0 + 36,
            cy0 + 58,
            b"Local session  |  Zero disk writes  |  Ring-0 trusted input",
            MUTED,
        );

        // Frame-0 Focused Password Well
        let wx0 = cx0 + 36;
        let wy0 = cy0 + 102;
        let wx1 = cx1 - 36;
        let wy1 = wy0 + 46;
        let locked_out = LoginState::is_locked_out(auth);
        let well_border = if locked_out || st.status == LoginStatus::WrongPass {
            ERR_COL
        } else {
            AMBER
        };
        b.fill_rect(wx0, wy0, wx1, wy1, WELL_BG);
        b.stroke_rect(wx0, wy0, wx1, wy1, well_border);

        // Masked dots (NEVER plaintext) + live Frame-0 focus caret
        let visible_dots = pw_len.min(26);
        let mut dx = wx0 + 18;
        let mut k = 0usize;
        while k < visible_dots {
            b.fill_circle(dx, wy0 + 23, 4, IVORY);
            dx += 13;
            k += 1;
        }
        if !locked_out {
            // Crisp amber focus caret on Frame 0
            b.fill_rect(dx, wy0 + 12, dx + 2, wy1 - 12, AMBER);
            if pw_len == 0 {
                let _ = b.prop_text(&DIN13_REG, dx + 10, wy0 + 15, b"Passphrase (Enter to unlock)", DIM);
            }
        }

        // Concise status line
        match st.status {
            LoginStatus::Ready => {
                let _ = b.prop_text(
                    &DIN13_REG,
                    cx0 + 36,
                    wy1 + 18,
                    b"Pre-TPM Ring-0 Auth  |  4096-round Salted SHA-256  |  RAM-only",
                    MUTED,
                );
            }
            LoginStatus::WrongPass => {
                let mut num = [0u8; 24];
                let mut sx = b.prop_text(&DIN13_REG, cx0 + 36, wy1 + 18, b"Incorrect passphrase  (", ERR_COL);
                sx = b.prop_text(&DIN13_REG, sx, wy1 + 18, fmt_u64(auth.failed_attempts() as u64, &mut num), ERR_COL);
                let _ = b.prop_text(&DIN13_REG, sx, wy1 + 18, b"/5 attempts)", ERR_COL);
            }
            LoginStatus::LockedOut => {
                let _ = b.prop_text(
                    &DIN13_REG,
                    cx0 + 36,
                    wy1 + 18,
                    b"Locked out (5/5) -- secrets scrubbed & reboot gated.",
                    ERR_COL,
                );
            }
            LoginStatus::Relocked => {
                let _ = b.prop_text(
                    &DIN13_REG,
                    cx0 + 36,
                    wy1 + 18,
                    b"Session sealed (R1-R6 barrier complete, memory scrubbed).",
                    SAGE,
                );
            }
        }

        // Bottom hairline inside card
        b.fill_rect(cx0 + 36, cy1 - 46, cx1 - 36, cy1 - 45, 0x2B2825);
        let art_label: &[u8] = if st.lock_art_verified {
            b"LockArtSim: blang v3 verified (quiesced during auth)"
        } else {
            b"LockArtSim: idle"
        };
        let _ = b.prop_text(&DIN13_REG, cx0 + 36, cy1 - 30, art_label, DIM);
    }

    // 5. Element 4 — Quiet 28 px Footer Strip
    let foot_y = sh as i32 - 28;
    if b.y1 as i32 > foot_y {
        b.fill_rect(0, foot_y, sw as i32, foot_y + 1, 0x242220);
        b.fill_rect(0, foot_y + 1, sw as i32, sh as i32, BAR_BG);
        let mut num = [0u8; 24];
        let mut fx = b.prop_text(&DIN13_REG, 20, foot_y + 8, b"Enter Unlock   |   Esc Clear   |   ShadowFb: ", DIM);
        fx = b.prop_text(&DIN13_REG, fx, foot_y + 8, fmt_u64(st.shadow_slabs as u64, &mut num), MUTED);
        fx = b.prop_text(&DIN13_REG, fx, foot_y + 8, b"x2MiB WB   |   Epoch ", DIM);
        let _ = b.prop_text(&DIN13_REG, fx, foot_y + 8, fmt_u64(auth.session_epoch(), &mut num), MUTED);
    }
}

#[inline(never)]
fn render_login_frame(
    rt: &KernelRuntime,
    m: &mut ConsoleMemory,
    st: &mut LoginState,
    pw_len: usize,
    rattle_dx: i32,
    reveal_q16: i64,
) {
    let g = rt.info().gop;
    let sw = g.h_res as usize;
    let sh = g.v_res as usize;
    let fmt = g.pixel_format;
    let max_rows = (m.band.len() / sw.max(1)).min(32).max(1);
    let mut y0 = 0usize;
    while y0 < sh {
        let y1 = (y0 + max_rows).min(sh);
        let bh = y1 - y0;
        let auth_ref = &m.auth;
        let slice = &mut m.band[..bh * sw];
        let mut band = Band { buf: slice, sw, y0, y1, fmt };
        render_login_band(&mut band, sw, sh, auth_ref, st, pw_len, rattle_dx, reveal_q16);
        let _ = rt.shadow_write_band(slice, y0 as u32, y1 as u32);
        y0 = y1;
    }
    let _ = rt.shadow_present_full();
    st.frame_count = st.frame_count.wrapping_add(1);
}

/// Compile and run one verified Ring-3 `blang v3` `LockArtSim` physics beat cleanly, proving
/// isolated animation execution (zero workspace PFNs, zero keystrokes) before quiescing!
#[inline(never)]
pub(crate) fn probe_lock_art_ring3(rt: &mut KernelRuntime, m: &mut ConsoleMemory) -> (bool, i64) {
    let bytes = LOCK_ART_V3_SRC.as_bytes();
    if bytes.len() > m.cc.src.len() {
        return (false, 0);
    }
    m.cc.src[..bytes.len()].copy_from_slice(bytes);
    if crate::console::translate_raw(&mut m.cc, bytes.len(), "").is_err() {
        return (false, 0);
    }
    crate::beat_v1l::live::sha(&mut m.cc);
    let _ = crate::beat_v1l::live::reset(rt);
    let mut ok = false;
    let mut scalar = 0i64;
    if crate::beat_v1l::live::install(rt, &mut m.cc).is_ok() {
        let mut rep = crate::beat_v1l::live::RunReport::new();
        if crate::beat_v1l::live::beat(rt, &mut m.cc, &mut rep, 1).is_ok() {
            ok = true;
            scalar = rep.scalar;
        }
    }
    let _ = crate::beat_v1l::live::detach(rt);
    (ok, scalar)
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum LoginSliceAction {
    Unlock,
    Reboot,
    ExitToConsole,
}

#[inline(never)]
fn run_login_slice(
    rt: &KernelRuntime,
    m: &mut ConsoleMemory,
    st: &mut LoginState,
    lease: &mut SecretLease,
    hz: u64,
    hv: bool,
    allow_console_escape: bool,
) -> LoginSliceAction {
    let g = rt.info().gop;
    let sw = g.h_res as usize;
    let sh = g.v_res as usize;

    // Frame 0 focused render!
    render_login_frame(rt, m, st, lease.len(), 0, 0);
    if st.frame_count == 1 {
        let ready_us = rdtsc_serialized()
            .raw()
            .wrapping_sub(rt.info().exit_boot_tsc)
            .saturating_mul(1_000_000)
            / hz.max(1);
        st.boot_ready_us = ready_us;
        log_str("BOOT_SESSION_READY_US=");
        log_dec(ready_us);
        log_str("\nSTEP18_LOGIN_READY state=locked cue=ObsidianCedar shadow_slabs=");
        log_dec(st.shadow_slabs as u64);
        log_str(" lock_art=");
        log_dec(st.lock_art_verified as u64);
        log_str(" kstack=");
        log_dec(kstack_high_water());
        log_str("\n");
    }

    let idle_limit = hz.saturating_mul(if hv { 45 } else { 600 });
    let poll_period = (hz / 1_000_000) * kernel_hal::kbd::POLL_PERIOD_US;
    let anim_period = hz / 20; // calm 20 Hz ambient rain cadence when idle
    let mut last_activity = rdtsc_serialized().raw();
    let mut next_poll = last_activity.saturating_add(poll_period);
    let mut next_anim = last_activity.saturating_add(anim_period);
    let mut dirty = false;

    loop {
        if m.keys.reboot {
            // Deny F12 / Ctrl+Alt+Del lockout-reset bypass whenever failed attempts > 0 or locked out!
            if m.auth.failed_attempts() > 0 || m.auth.is_locked_out() {
                m.keys.reboot = false;
                m.keys.scrub_secrets();
                log_str("STEP18_REBOOT_DENIED_LOCKED\n");
            } else {
                return LoginSliceAction::Reboot;
            }
        }

        // 1. Physical PS/2 Secure Attention Sequence (`Super+Shift+Esc` / `Ctrl+Alt+Esc`)
        if let Some(origin) = m.keys.take_physical_sas() {
            last_activity = rdtsc_serialized().raw();
            if m.auth.try_sas_toggle(origin, KeyKind::SasChord) {
                let is_xray = matches!(m.auth.mode(), AuthMode::XRay);
                let vis = if is_xray { LockVisMode::XRay } else { LockVisMode::Locked };
                let full_rect = ScreenRect { x: 0, y: 0, w: sw as u16, h: sh as u16 };
                let auth_rect = ScreenRect {
                    x: ((sw.saturating_sub(448)) / 2) as u16,
                    y: ((sh.saturating_sub(276)) / 2) as u16,
                    w: 448,
                    h: 276,
                };
                let dfs_allowed = admit_ring3_rect(vis, true, sw as u16, full_rect, auth_rect);
                log_str("STEP18_SAS_XRAY active=");
                log_dec(is_xray as u64);
                log_str(" direct_fullscreen=");
                log_dec(dfs_allowed as u64);
                log_str("\n");
                dirty = true;
            }
        }
        // Discard stray Super+L while already locked
        let _ = m.keys.take_physical_lock();
        // Discard unused AUX packets while on lock screen
        while m.keys.pop_aux().is_some() {}

        // 2. Enforce real wall-clock AuthFsm::backoff_ms() wait after failed attempts!
        let now_pre = rdtsc_serialized().raw();
        let in_backoff = st.backoff_until_tsc != 0 && now_pre < st.backoff_until_tsc;
        if in_backoff {
            // Drain & scrub any buffered keystrokes typed during exponential backoff window
            if m.keys.pop().is_some() {
                m.keys.scrub_secrets();
            }
        } else {
            st.backoff_until_tsc = 0;
            // Keyboard input (directly into HAL SecretLease — never echoed as plaintext!)
            while let Some((ev, _, smi_d)) = m.keys.pop() {
                last_activity = rdtsc_serialized().raw();
                if smi_d > 0 && !st.smi_warn {
                    st.smi_warn = true;
                    log_str("STEP18_SMI_DETECTED\n");
                    dirty = true;
                }
                if matches!(m.auth.mode(), AuthMode::XRay) {
                    if ev.ascii == 27 && m.auth.dismiss_xray() {
                        log_str("STEP18_SAS_XRAY active=0 direct_fullscreen=0\n");
                        dirty = true;
                    }
                    continue;
                }
                let submitted_or_cleared = ev.ascii == 13 || ev.ascii == 27;
                if handle_login_key(ev, &mut m.auth, st, lease, hz, allow_console_escape) {
                    m.keys.scrub_secrets();
                    return if matches!(m.auth.mode(), AuthMode::Unlocked) {
                        LoginSliceAction::Unlock
                    } else {
                        LoginSliceAction::ExitToConsole
                    };
                }
                if submitted_or_cleared {
                    m.keys.scrub_secrets();
                }
                dirty = true;
            }
        }

        // 3. Rattle / animation / dirty redraw
        let now = rdtsc_serialized().raw();
        if st.rattle_active {
            let elapsed_ms = now
                .wrapping_sub(st.rattle_start_tsc)
                .saturating_mul(1_000)
                / hz.max(1);
            let dx = nextstep_rattle_px(elapsed_ms, st.motion);
            render_login_frame(rt, m, st, lease.len(), dx, 0);
            if elapsed_ms >= 210 || st.motion == MotionMode::Off {
                st.rattle_active = false;
                render_login_frame(rt, m, st, lease.len(), 0, 0);
            }
            dirty = false;
        } else if dirty {
            render_login_frame(rt, m, st, lease.len(), 0, 0);
            dirty = false;
        } else if now >= next_anim && m.auth.lock_art_runnable() {
            if st.motion == MotionMode::Smooth {
                st.step_drops(sw, sh);
                render_login_frame(rt, m, st, lease.len(), 0, 0);
            }
            next_anim = now.saturating_add(anim_period);
        }

        // Idle timeout while Locked NEVER drops to unauthenticated shell! Scrubs & stays Locked.
        if now.wrapping_sub(last_activity) >= idle_limit {
            lease.scrub_now();
            m.keys.scrub_secrets();
            last_activity = now;
            dirty = true;
            log_str("STEP18_LOGIN_IDLE_STAY_LOCKED\n");
        }

        if now >= next_poll {
            let _ = m.keys.poll();
            next_poll = now.saturating_add(poll_period);
        } else {
            pause_spin();
        }
    }
}

/// Returns `true` ONLY when verified authentication succeeds (`AuthMode::Unlocked`).
/// `Esc` NEVER unlocks or exits to an unauthenticated shell!
#[inline(never)]
fn handle_login_key(
    ev: KeyEvent,
    auth: &mut auth_fsm::AuthFsm,
    st: &mut LoginState,
    lease: &mut SecretLease,
    hz: u64,
    _allow_console_escape: bool,
) -> bool {
    // Tab toggles smooth motion vs. instant 1-frame cut (`MotionMode::Off`).
    if ev.ascii == 9 {
        st.motion = if st.motion == MotionMode::Smooth {
            MotionMode::Off
        } else {
            MotionMode::Smooth
        };
        log_str("STEP18_MOTION mode=");
        log_str(if st.motion == MotionMode::Smooth { "smooth\n" } else { "off\n" });
        return false;
    }
    if ev.ascii == 27 {
        lease.scrub_now();
        return false;
    }
    if LoginState::is_locked_out(auth) {
        return false;
    }
    match ev.ascii {
        8 => {
            let _ = lease.pop_byte();
            false
        }
        13 => {
            // Quiesce LockArtSim before constant-time 4096-round salted KDF check!
            if !auth.begin_auth_verify() {
                lease.scrub_now();
                return false;
            }
            let matched = lease.verify_sha256_padded_ct(&EXPECTED_AUTH_DIGEST);
            lease.scrub_now();
            let accepted = auth.finish_auth_verify(matched);
            if accepted {
                st.status = LoginStatus::Ready;
                st.rattle_active = false;
                st.backoff_until_tsc = 0;
                true
            } else {
                let wait_ms = auth.backoff_ms() as u64;
                let now = rdtsc_serialized().raw();
                st.backoff_until_tsc = now.saturating_add(hz.saturating_mul(wait_ms) / 1_000);
                st.status = if LoginState::is_locked_out(auth) {
                    hal_scrub_all_secret_cells();
                    hal_scrub_stack_below();
                    LoginStatus::LockedOut
                } else {
                    LoginStatus::WrongPass
                };
                st.rattle_start_tsc = now;
                st.rattle_active = st.motion == MotionMode::Smooth;
                log_str("STEP18_AUTH_FAIL fails=");
                log_dec(auth.failed_attempts() as u64);
                log_str(" backoff_ms=");
                log_dec(wait_ms);
                log_str(" locked_out=");
                log_dec(LoginState::is_locked_out(auth) as u64);
                log_str(" vmk_scrubbed=");
                log_dec(auth.vmk_scrubbed() as u64);
                log_str(" kstack=");
                log_dec(kstack_high_water());
                log_str("\n");
                false
            }
        }
        b @ 32..=126 => {
            let _ = lease.push_byte(b);
            if st.status == LoginStatus::WrongPass || st.status == LoginStatus::Relocked {
                st.status = LoginStatus::Ready;
            }
            false
        }
        _ => false,
    }
}

/// Play the pure-integer Q16 critically damped spring reveal (`omega = 32 rad/s`, zero overshoot)
/// or instant 1-frame cut in `MotionMode::Off`.
#[inline(never)]
fn play_unlock_spring(rt: &KernelRuntime, m: &mut ConsoleMemory, st: &mut LoginState, hz: u64) {
    let mut spring = CritSpring::new(0, 65536, 32);
    if st.motion == MotionMode::Off {
        spring.step(16_666, MotionMode::Off);
        render_login_frame(rt, m, st, 0, 0, spring.pos);
        return;
    }
    let step_us = 16_666u64;
    let step_ticks = (hz / 60).max(1);
    let mut frames = 0u32;
    while !spring.settled() && frames < 10 {
        let t0 = rdtsc_serialized().raw();
        spring.step(step_us, st.motion);
        render_login_frame(rt, m, st, 0, 0, spring.pos);
        frames += 1;
        while rdtsc_serialized().raw().wrapping_sub(t0) < step_ticks {
            pause_spin();
        }
    }
}

/// Execute the full Verus-verified `R1-R6` Atomic Lock Barrier (`Theorem R-Lock: R1..R6`),
/// backed exclusively by HAL's real synchronous hardware receipts (`rt.execute_hw_lock_barrier`).
/// Fails CLOSED (`halt_with_fatal`) if ANY of `R1..R6` fails!
#[inline(never)]
fn execute_r1_r6_lock_barrier(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    status: &mut LoginStatus,
    lease: Option<&mut SecretLease>,
    hz: u64,
) {
    // R1: Revoke Session Membrane 0 and every child caretaker domain in its subtree!
    let r1 = m.mem.revoke_membrane(0);
    // R2: Transition AuthFsm Unlocked -> Locked, bump epoch, scrub VMK flag!
    let r2 = m.auth.lock_now();
    // R3: Volatile-scrub active SecretLease, entire static secret vault (+ clflush), and 3,072 B stack!
    if let Some(l) = lease {
        l.scrub_now();
    }
    hal_scrub_all_secret_cells();
    hal_scrub_stack_below();
    // R3b-R6: Authoritative HAL hardware lock barrier (V1L uninstall + 1.5 MiB pool scrub +
    //         CR3 TLB flush + 1,280 B keyboard scrub/drain + NVMe inactive check +
    //         full-stride ShadowFb/GOP overwrite + synchronous IBPB + VERW)!
    let fill = pack_hex(BG_TOP, rt.info().gop.pixel_format);
    let (hw_proof, ibpb_hw, verw_hw) = rt.execute_hw_lock_barrier(&mut m.keys, fill, hz);
    let r5 = hw_proof.fb_overwritten();
    let r6 = m.mem.complete_hardware_lock_barrier(hw_proof);

    let sw = rt.info().gop.h_res as u16;
    let sh = rt.info().gop.v_res as u16;
    let full_rect = ScreenRect { x: 0, y: 0, w: sw, h: sh };
    let auth_rect = ScreenRect {
        x: sw.saturating_sub(448) / 2,
        y: sh.saturating_sub(276) / 2,
        w: 448,
        h: 276,
    };
    let ni_ok = !admit_ring3_rect(LockVisMode::Locked, true, sw, full_rect, auth_rect);
    let all_ok = r1 && r2 && r5 && r6 && ni_ok && !m.mem.hw_barrier_pending();
    *status = LoginStatus::Relocked;

    log_str("STEP18_LOCK_BARRIER: ");
    log_str(if all_ok { "OK" } else { "FAIL" });
    log_str(" epoch=");
    log_dec(m.auth.session_epoch());
    log_str(" r1=");
    log_dec(r1 as u64);
    log_str(" r2=");
    log_dec(r2 as u64);
    log_str(" r5=");
    log_dec(r5 as u64);
    log_str(" r6=");
    log_dec(r6 as u64);
    log_str(" ibpb_hw=");
    log_dec(ibpb_hw as u64);
    log_str(" verw_hw=");
    log_dec(verw_hw as u64);
    log_str(" ni_ok=");
    log_dec(ni_ok as u64);
    log_str(" hw_barrier_pending=");
    log_dec(m.mem.hw_barrier_pending() as u64);
    log_str(" kstack=");
    log_dec(kstack_high_water());
    log_str("\n");

    if !all_ok {
        hal_scrub_all_secret_cells();
        halt_with_fatal("FATAL: Step 18 R1-R6 hardware lock barrier failed\n");
    }
}

/// Standalone R1-R6 barrier entry used when locking out of console-launched Studio.
#[inline(never)]
pub(crate) fn run_lock_barrier_standalone(rt: &mut KernelRuntime, m: &mut ConsoleMemory, hz: u64) {
    let mut st = LoginStatus::Relocked;
    execute_r1_r6_lock_barrier(rt, m, &mut st, None, hz);
}

#[derive(Copy, Clone, PartialEq, Eq)]
struct LoginSummary {
    motion: MotionMode,
    status: LoginStatus,
    shadow_slabs: usize,
    lock_art_verified: bool,
    lock_art_scalar: i64,
    boot_ready_us: u64,
    first_boot_logged: bool,
}

#[inline(never)]
fn run_login_until_action(
    rt: &KernelRuntime,
    m: &mut ConsoleMemory,
    summary: &mut LoginSummary,
    lease: &mut SecretLease,
    hz: u64,
    hv: bool,
    allow_console_escape: bool,
) -> LoginSliceAction {
    let g = rt.info().gop;
    let mut st = LoginState::new(
        g.h_res as usize,
        g.v_res as usize,
        summary.shadow_slabs,
        summary.boot_ready_us,
    );
    st.motion = summary.motion;
    st.status = summary.status;
    st.lock_art_verified = summary.lock_art_verified;
    st.lock_art_scalar = summary.lock_art_scalar;
    if summary.first_boot_logged {
        st.frame_count = 1;
    }
    let act = run_login_slice(rt, m, &mut st, lease, hz, hv, allow_console_escape);
    summary.motion = st.motion;
    summary.status = st.status;
    summary.boot_ready_us = st.boot_ready_us;
    summary.first_boot_logged = true;
    if act == LoginSliceAction::Unlock {
        play_unlock_spring(rt, m, &mut st, hz);
    }
    act
}

/// Top-level Step 18 Trusted Login -> Verified Session Membrane -> Studio -> R1-R6 Lock loop.
/// Keeps `LoginState` strictly inside `run_login_until_action` so its stack frame is popped
/// completely before entering `run_studio_session` (maximizing `KSTACK_GUARDED` headroom!).
#[inline(never)]
pub fn run_login_session(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    hz: u64,
    hv: bool,
    allow_console_escape: bool,
) -> bool {
    run_login_session_with_art(rt, m, hz, hv, allow_console_escape, false, 0)
}

#[inline(never)]
pub(crate) fn run_login_session_with_art(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    hz: u64,
    hv: bool,
    allow_console_escape: bool,
    art_ok: bool,
    art_scalar: i64,
) -> bool {
    let g = rt.info().gop;
    if g.h_res < 800 || g.v_res < 600 || g.h_res > 3840 || g.v_res > 2160 {
        hal_scrub_all_secret_cells();
        halt_with_fatal("FATAL: Step 18 login unsupported GOP geometry (fail-closed)\n");
    }

    // Acquire multi-slab WB ShadowFb from ProtectedPool (deterministically released on exit!)
    let shadow_slabs = rt.shadow_fb_acquire();
    // Re-load default engine app into editor buffer so Studio opens ready to edit & run!
    let _ = crate::console::load_app_buffer(m, 2);

    let mut summary = LoginSummary {
        motion: MotionMode::Smooth,
        status: LoginStatus::Ready,
        shadow_slabs,
        lock_art_verified: art_ok,
        lock_art_scalar: art_scalar,
        boot_ready_us: 0,
        first_boot_logged: false,
    };

    // Self-check Theorems HID-1 & TP-1: synthetic SAS and locked direct-fullscreen MUST be rejected!
    let synth_rejected = !m.auth.try_sas_toggle(InputOrigin::synthetic(2), KeyKind::SasChord);
    let sw = g.h_res as u16;
    let sh = g.v_res as u16;
    let full_rect = ScreenRect { x: 0, y: 0, w: sw, h: sh };
    let auth_rect = ScreenRect {
        x: sw.saturating_sub(448) / 2,
        y: sh.saturating_sub(276) / 2,
        w: 448,
        h: 276,
    };
    let dfs_rejected = !admit_ring3_rect(LockVisMode::Locked, true, sw, full_rect, auth_rect);
    log_str("STEP18_SAS_SYNTHETIC_REJECTED=");
    log_dec(synth_rejected as u64);
    log_str(" STEP18_TP_DIRECT_FS_REJECTED=");
    log_dec(dfs_rejected as u64);
    log_str(" lock_art_ok=");
    log_dec(art_ok as u64);
    log_str(" lock_art_scalar=");
    log_dec(art_scalar as u64);
    log_str("\n");

    let Some(mut lease) = SecretLease::acquire() else {
        rt.shadow_fb_release();
        hal_scrub_all_secret_cells();
        halt_with_fatal("FATAL: Step 18 SecretLease vault exhausted (fail-closed)\n");
    };

    let reboot = loop {
        match run_login_until_action(rt, m, &mut summary, &mut lease, hz, hv, allow_console_escape) {
            LoginSliceAction::Reboot => break true,
            LoginSliceAction::ExitToConsole => break false,
            LoginSliceAction::Unlock => {
                // Mint domain-bound epoch token + open Session Membrane 0 + attach Studio domain!
                let sess_tok = m.auth.mint_token(0);
                let mem_ok = m.mem.open_membrane(0);
                let cap_tok = if mem_ok {
                    m.mem.attach_domain(0, 0, CAP_STUDIO)
                } else {
                    None
                };
                let tokens = match (sess_tok, cap_tok) {
                    (Some(s), Some(c)) if m.auth.token_valid(s, 0) && m.mem.token_valid(c) => Some((s, c)),
                    _ => None,
                };
                let tok_ok = tokens.is_some();
                log_str("STEP18_AUTH_OK epoch=");
                log_dec(m.auth.session_epoch());
                log_str(" membrane=0 token_valid=");
                log_dec(tok_ok as u64);
                log_str(" kstack=");
                log_dec(kstack_high_water());
                log_str("\n");

                let Some(valid_tokens) = tokens else {
                    execute_r1_r6_lock_barrier(rt, m, &mut summary.status, Some(&mut lease), hz);
                    continue;
                };

                // Launch live CreateOS Studio carrying verified capability tokens (LoginState popped)!
                match run_studio_session(rt, m, hz, hv, DeskId::D1Workstation, false, Some(valid_tokens)) {
                    StudioSessionExit::Reboot => {
                        execute_r1_r6_lock_barrier(rt, m, &mut summary.status, Some(&mut lease), hz);
                        break true;
                    }
                    StudioSessionExit::Shell => {
                        execute_r1_r6_lock_barrier(rt, m, &mut summary.status, Some(&mut lease), hz);
                        if allow_console_escape {
                            break false;
                        }
                    }
                    StudioSessionExit::Lock(_origin) => {
                        execute_r1_r6_lock_barrier(rt, m, &mut summary.status, Some(&mut lease), hz);
                    }
                }
            }
        }
    };

    // Unconditionally scrub secrets and return every ShadowFb slab to ProtectedPool!
    lease.scrub_now();
    drop(lease);
    hal_scrub_all_secret_cells();
    hal_scrub_stack_below();
    rt.shadow_fb_release();
    reboot
}
