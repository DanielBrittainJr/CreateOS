//! Phase 8B Pure-Integer Q16 Critically Damped Spring (`#![forbid(unsafe_code)]`).
//!
//! Zero `unsafe`, zero floats, zero SIMD, zero heap allocation.
//! Closed-form critically damped response (`zeta = 1`, zero overshoot) using a 65-entry
//! Q16 `exp(-k/8)` LUT (`130 B` in `.rdata`) plus explicit `MotionMode::Off` instant snap.
#![forbid(unsafe_code)]

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum MotionMode {
    Smooth,
    Off,
}

// Q16 LUT of round(65536 * exp(-k / 8)) for k = 0..=64 (u in [0.0, 8.0]).
const EXP_NEG_Q16: [u16; 65] = [
    65535, 57836, 51042, 45045, 39753, 35083, 30961, 27324,
    24114, 21281, 18781, 16575, 14627, 12909, 11392, 10054,
     8873,  7830,  6910,  6098,  5382,  4750,  4192,  3699,
     3265,  2881,  2543,  2244,  1980,  1748,  1542,  1361,
     1201,  1060,   935,   826,   729,   643,   567,   501,
      442,   390,   344,   304,   268,   237,   209,   184,
      163,   143,   127,   112,    99,    87,    77,    68,
       60,    53,    47,    41,    36,    32,    28,    25,
       22,
];

/// Evaluates `exp(-u)` in Q16 (`0..=65536`) for `u_q16 = round(u * 65536)`.
#[inline(always)]
pub fn exp_neg_q16(u_q16: u32) -> u32 {
    if u_q16 >= 524_288 {
        return 0;
    }
    // 1 table step = 1/8 = 8192 in Q16 (`u_q16 >> 13`)
    let idx = (u_q16 >> 13) as usize;
    let frac = u_q16 & 0x1FFF;
    let y0 = if idx == 0 { 65536u32 } else { EXP_NEG_Q16[idx] as u32 };
    let y1 = EXP_NEG_Q16[idx + 1] as u32;
    let diff = y0.saturating_sub(y1);
    y0.saturating_sub((diff * frac) >> 13)
}

/// Critically damped ease-out progress (`0..=65536`) at normalized step `step / total` (`zeta = 1`,
/// zero overshoot: `1 - exp(-u) * (1 + u)` with `u = 5.5 * step / total`).
#[inline(always)]
pub fn crit_damp_progress_q16(step: u32, total: u32, mode: MotionMode) -> u32 {
    if mode == MotionMode::Off || total == 0 || step >= total {
        return 65536;
    }
    if step == 0 {
        return 0;
    }
    // u = 5.5 * step / total -> in Q16: (360_448 * step) / total
    let u_q16 = (360_448u64 * (step as u64) / (total as u64)) as u32;
    let e = exp_neg_q16(u_q16) as u64;
    let one_plus_u = 65536u64 + (u_q16 as u64);
    let rem = (e * one_plus_u) >> 16;
    if rem >= 65536 {
        0
    } else {
        (65536 - rem) as u32
    }
}
