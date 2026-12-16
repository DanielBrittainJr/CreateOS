//! CreateOS Step 18 — Pure-Integer Q16 Critically Damped Spring & Motion Controller.
//!
//! Zero `unsafe`, zero floats, zero SIMD, zero heap allocation (`#![forbid(unsafe_code)]`).
//! Provides:
//!   - Closed-form critically damped spring (`zeta = 1`, zero overshoot, `omega = 32 rad/s`)
//!     using a 129-entry Q16 `exp(-k/16)` LUT (`u in [0, 8.0]`, 258 bytes ROM).
//!   - Explicit `MotionMode::Off` 1-frame cut (accessibility / instant workstation reveal).
//!   - NeXTSTEP-inspired ~200 ms damped horizontal rattle for wrong-password feedback.
#![forbid(unsafe_code)]

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum MotionMode {
    Smooth,
    Off,
}

// Q16 LUT of round(65536 * exp(-k / 16)) for k = 0..=128 (u in [0.0, 8.0]).
const EXP_NEG_Q16: [u16; 129] = [
    65535, 61565, 57836, 54333, 51042, 47950, 45045, 42316,
    39753, 37345, 35083, 32958, 30961, 29086, 27324, 25669,
    24114, 22653, 21281, 19992, 18781, 17643, 16575, 15571,
    14627, 13741, 12909, 12127, 11392, 10702, 10054,  9445,
     8873,  8335,  7830,  7356,  6910,  6492,  6098,  5729,
     5382,  5056,  4750,  4462,  4192,  3938,  3699,  3475,
     3265,  3067,  2881,  2707,  2543,  2389,  2244,  2108,
     1980,  1860,  1748,  1642,  1542,  1449,  1361,  1279,
     1201,  1128,  1060,   996,   935,   879,   826,   776,
      729,   684,   643,   604,   567,   533,   501,   470,
      442,   415,   390,   366,   344,   323,   304,   285,
      268,   252,   237,   222,   209,   196,   184,   173,
      163,   153,   143,   135,   127,   119,   112,   105,
       99,    93,    87,    82,    77,    72,    68,    64,
       60,    56,    53,    50,    47,    44,    41,    39,
       36,    34,    32,    30,    28,    27,    25,    23,
       22,
];

// Quarter-wave sine LUT (0..=64 -> 0..=256) for damped rattle oscillation.
const SIN_Q: [i16; 65] = [
      0,   6,  13,  19,  25,  31,  38,  44,  50,  56,  62,  68,  74,  80,  86,  92,
     98, 104, 109, 115, 121, 126, 132, 137, 142, 147, 152, 157, 162, 167, 172, 177,
    181, 185, 190, 194, 198, 202, 206, 209, 213, 216, 220, 223, 226, 229, 231, 234,
    237, 239, 241, 243, 245, 247, 248, 250, 251, 252, 253, 254, 255, 255, 256, 256,
    256,
];

#[inline(always)]
fn isin256(a: i32) -> i32 {
    let idx = (a & 255) as usize;
    if idx <= 64 {
        SIN_Q[idx] as i32
    } else if idx <= 128 {
        SIN_Q[128 - idx] as i32
    } else if idx <= 192 {
        0i32.wrapping_sub(SIN_Q[idx - 128] as i32)
    } else {
        0i32.wrapping_sub(SIN_Q[256 - idx] as i32)
    }
}

/// Evaluate `exp(-u)` in Q16 (`0..=65536`) for nonnegative `u_q16` (`u = u_q16 / 65536`).
#[inline(always)]
pub fn exp_neg_q16(u_q16: u32) -> i64 {
    // 1 step = 1/16 = 4096 in Q16; index 128 = 8.0 = 524_288.
    if u_q16 >= 524_288 {
        return 0;
    }
    let idx = (u_q16 >> 12) as usize;
    let frac = (u_q16 & 0xFFF) as i64;
    let y0 = if idx == 0 { 65536i64 } else { EXP_NEG_Q16[idx] as i64 };
    let y1 = EXP_NEG_Q16[idx + 1] as i64;
    y0 - (((y0 - y1) * frac) >> 12)
}

#[derive(Copy, Clone)]
pub struct CritSpring {
    /// Position in Q16 (`1.0 == 65536`).
    pub pos: i64,
    /// Velocity in Q16 units per second.
    pub vel: i64,
    /// Target position in Q16.
    pub goal: i64,
    /// Natural frequency `omega` in rad/s (default `32`).
    pub omega: i64,
}

impl CritSpring {
    pub const fn new(initial_q16: i64, goal_q16: i64, omega: i64) -> Self {
        Self {
            pos: initial_q16,
            vel: 0,
            goal: goal_q16,
            omega,
        }
    }

    /// Advance the spring by `dt_us` microseconds.
    /// In `MotionMode::Off`, snaps immediately to `(goal, 0)` on the very first frame.
    pub fn step(&mut self, dt_us: u64, mode: MotionMode) {
        if mode == MotionMode::Off {
            self.pos = self.goal;
            self.vel = 0;
            return;
        }
        let dt_clamped = dt_us.min(100_000); // cap single step at 100 ms
        if dt_clamped == 0 {
            return;
        }
        // dt_q16 = dt_us * 65536 / 1_000_000
        let dt_q16 = ((dt_clamped as i64) * 65536) / 1_000_000;
        let raw_u = self.omega.wrapping_mul(dt_q16);
        let u_q16 = if raw_u <= 0 {
            0u32
        } else if raw_u >= 524_288 {
            524_288u32
        } else {
            raw_u as u32
        };
        let e = exp_neg_q16(u_q16);
        let dx = self.pos.wrapping_sub(self.goal);
        let c2 = self.vel.wrapping_add(self.omega.wrapping_mul(dx));
        let c2_dt = (c2.wrapping_mul(dt_q16)) >> 16;
        let dx_new = (e.wrapping_mul(dx.wrapping_add(c2_dt))) >> 16;
        let v_new = (e.wrapping_mul(self.vel.wrapping_sub(self.omega.wrapping_mul(c2_dt)))) >> 16;
        self.pos = self.goal.wrapping_add(dx_new);
        self.vel = v_new;
        if self.pos.wrapping_sub(self.goal).unsigned_abs() <= 16 && self.vel.unsigned_abs() <= 256 {
            self.pos = self.goal;
            self.vel = 0;
        }
    }

    pub fn settled(&self) -> bool {
        self.pos == self.goal && self.vel == 0
    }
}

/// NeXTSTEP-inspired ~200 ms damped horizontal password-card rattle offset in pixels.
/// Returns `0` once `elapsed_ms >= 210` or when `MotionMode::Off`.
pub fn nextstep_rattle_px(elapsed_ms: u64, mode: MotionMode) -> i32 {
    if mode == MotionMode::Off || elapsed_ms >= 210 {
        return 0;
    }
    // 3 full crisp horizontal oscillations over 210 ms with smooth exponential decay.
    let u_q16 = ((elapsed_ms * 1200) as u32).min(524_288);
    let env = exp_neg_q16(u_q16); // 0..65536
    let phase = ((elapsed_ms * 37) / 10) as i32; // ~3 cycles in 210 ms
    let s = isin256(phase) as i64; // -256..256
    ((14i64 * env * s) >> 24) as i32
}
