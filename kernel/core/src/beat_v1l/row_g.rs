//! Row G wire table, also read by decode_step10_optical.py.
//! Byte 0 = E7. Bits below start at byte 1, least significant bit first.
//! Byte 13 = CRC-8/SMBUS of bytes 0..12. See beat_v1l::optical.
//! Fields are (bit, magnitude width, overflow bit). Flags are exact.
//! A clipped magnitude is all ones. Reserved bits are zero.
//! second uses Row F units (16 << 2*scale). patrol_q uses 16 TSC ticks.
//! max_index is zero based among clean samples, first maximum wins.
struct Field(usize, usize, Option<usize>);

impl Field {
    fn put(&self, row: &mut [u8; 14], value: u64) {
        let limit = (1u64 << self.1) - 1;
        let word = value.min(limit);
        for i in 0..self.1 {
            let b = self.0 + i;
            row[1 + b/8] |= (((word >> i) & 1) as u8) << (b%8);
        }
        if let Some(sat) = self.2 {
            if value > limit { row[1 + sat/8] |= 1 << (sat%8); }
        }
    }
}

const SECOND: Field = Field(0, 13, Some(13));
const MAX_INDEX: Field = Field(14, 5, Some(19));
const SLOT_CHECKS: Field = Field(20, 4, Some(24));
const SLOW_AUDITS: Field = Field(25, 4, Some(29));
const PATROL_Q: Field = Field(30, 16, Some(46));
const RATIO_MILLI: Field = Field(47, 16, Some(63));
const PASSED: Field = Field(64, 5, Some(69));
const APERF_AVAIL: Field = Field(70, 1, None);
const SERIAL_DEAD: Field = Field(71, 1, None);
const MAX_PATROL: Field = Field(72, 1, None);
const MAX_SLOW: Field = Field(73, 1, None);
const PATROL_N: Field = Field(74, 7, Some(81));
const KEPT: Field = Field(82, 5, Some(87));
const SCALE: Field = Field(88, 2, Some(90));
const TRUNCATED: Field = Field(91, 1, None);

pub(super) struct RowG {
    pub(super) second: u64,
    pub(super) max_index: u64,
    pub(super) slot_checks: u64,
    pub(super) slow_audits: u64,
    pub(super) patrol_q: u64,
    pub(super) ratio_milli: u64,
    pub(super) passed: u64,
    pub(super) aperf_avail: u64,
    pub(super) serial_dead: u64,
    pub(super) max_patrol: u64,
    pub(super) max_slow: u64,
    pub(super) patrol_n: u64,
    pub(super) kept: u64,
    pub(super) scale: u64,
    pub(super) truncated: u64,
}

impl RowG {
    pub(super) fn encode(&self) -> [u8; 14] {
        let mut row = [0; 14];
        SECOND.put(&mut row, self.second);
        MAX_INDEX.put(&mut row, self.max_index);
        SLOT_CHECKS.put(&mut row, self.slot_checks);
        SLOW_AUDITS.put(&mut row, self.slow_audits);
        PATROL_Q.put(&mut row, self.patrol_q);
        RATIO_MILLI.put(&mut row, self.ratio_milli);
        PASSED.put(&mut row, self.passed);
        APERF_AVAIL.put(&mut row, self.aperf_avail);
        SERIAL_DEAD.put(&mut row, self.serial_dead);
        MAX_PATROL.put(&mut row, self.max_patrol);
        MAX_SLOW.put(&mut row, self.max_slow);
        PATROL_N.put(&mut row, self.patrol_n);
        KEPT.put(&mut row, self.kept);
        SCALE.put(&mut row, self.scale);
        TRUNCATED.put(&mut row, self.truncated);
        row
    }
}

// Avoid a u128 division runtime dependency. 65536 encodes as saturated.
// Both products fit in 80 bits, even across a counter wrap.
pub(super) fn ratio(before: Option<(u64, u64)>, after: Option<(u64, u64)>) -> Option<u64> {
    let (a0, m0) = before?;
    let (a1, m1) = after?;
    let m = m1.wrapping_sub(m0) as u128;
    if m == 0 { return None; }
    let a = a1.wrapping_sub(a0) as u128 * 1000;
    let (mut lo, mut hi) = (0u64, 65537u64);
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if m * mid as u128 <= a { lo = mid; } else { hi = mid; }
    }
    Some(lo)
}
