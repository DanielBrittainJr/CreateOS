//! EL1 owns the active state, expected frame number, and signed program.
//! Each fixed worker has exclusive access to exactly one BeatPublisher. CPU0
//! initializes before release, and reads B only after acquiring its final ACK.
use crate::{
    arch,
    beat::{BeatPublisher, Sha256},
    read_cntpct_el0 as now, LogBuf,
};
use core::ptr::{copy_nonoverlapping, read_volatile, write_volatile};
type Rows = [[i64; 8]; 4];
pub const LIVE: u64 = 0;
pub const FUEL: u64 = 1;
pub const OOB: u64 = 2;
const INVALID: u64 = u64::MAX;
#[repr(align(128))]
struct State {
    pubr: BeatPublisher,
    entered: u64,
    min: u64,
    max: u64,
    total: u64,
    events: u64,
    mask: u64,
    phase: u64,
    goal: u64,
    kind: u64,
    result: u64,
    steps: u64,
    veto: u64,
}
impl State {
    const fn empty() -> Self {
        Self {
            pubr: BeatPublisher::empty(),
            entered: 0,
            min: 0,
            max: 0,
            total: 0,
            events: 0,
            mask: 0,
            phase: 0,
            goal: 0,
            kind: 0,
            result: 0,
            steps: 0,
            veto: 0,
        }
    }
}
static mut STATES: [State; 2] = [State::empty(), State::empty()];
fn state(id: usize) -> *mut State {
    debug_assert!(matches!(id, 1 | 2));
    unsafe { core::ptr::addr_of_mut!(STATES).cast::<State>().add(id - 1) }
}
pub fn clean_b() {
    arch::clean_range(state(2) as usize, core::mem::size_of::<State>());
    arch::clean_range(arch::secret(2) - 32768, 4096);
    arch::clean_range(arch::secret(2), 4096)
}
fn width(id: usize) -> usize {
    if id == 1 {
        4
    } else {
        3
    }
}
fn program(id: usize, kind: u64) -> &'static [u8] {
    if kind == FUEL {
        include_bytes!("../generated/fuel.ir")
    } else if kind == OOB {
        include_bytes!("../generated/oob.ir")
    } else if id == 1 {
        include_bytes!("../generated/a.ir")
    } else {
        include_bytes!("../generated/b.ir")
    }
}
fn map(id: usize) -> &'static [u8; 8] {
    if id == 1 {
        include_bytes!("../generated/a.map")
    } else {
        include_bytes!("../generated/b.map")
    }
}
fn expected(id: usize) -> &'static [u8; 32] {
    if id == 1 {
        include_bytes!("../generated/a.sha")
    } else {
        include_bytes!("../generated/b.sha")
    }
}
fn address(id: usize) -> *mut i64 {
    arch::secret(id) as *mut i64
}
fn code(id: usize) -> *mut u8 {
    (arch::secret(id) - 32768) as *mut u8
}
fn control(id: usize, i: usize) -> *mut u64 {
    unsafe { address(id).cast::<u64>().add(160 + i) }
}
pub fn reset(id: usize) {
    let data = if id == 1 {
        include_bytes!("../generated/a.initial")
    } else {
        include_bytes!("../generated/b.initial")
    };
    // Little-endian target. Unaligned load from the signed immutable seed.
    let seed = unsafe { core::ptr::read_unaligned(data.as_ptr().cast::<Rows>()) };
    let s = unsafe { &mut *state(id) };
    *s = State::empty();
    s.pubr.reset(seed, width(id));
    s.min = INVALID;
    unsafe { core::ptr::write_bytes(address(id), 0, 512) }
}
pub fn prepare(id: usize, f: u64, kind: u64) -> bool {
    let s = unsafe { &mut *state(id) };
    if f < 1
        || f > 360
        || f != s.pubr.cursor() + 1
        || s.phase != 0
        || (kind != LIVE && (id != 1 || f != 1 || kind > OOB))
    {
        return false;
    }
    let mem = address(id);
    let ir = program(id, kind);
    let ops = ir.len() / 16 - 1;
    if ops == 0 || ir.len() > 4096 || ir.len() % 16 != 0 {
        return false;
    }
    unsafe {
        copy_nonoverlapping(ir.as_ptr(), code(id), ir.len());
        core::ptr::write_bytes(mem.cast::<u8>(), 0x5a, 1024);
        for i in 128..160 {
            write_volatile(mem.add(i), 0x1234)
        }
        if kind == LIVE {
            for i in 0..width(id) {
                let r = map(id)[i] as usize;
                if r >= 16 {
                    return false;
                }
                copy_nonoverlapping(s.pubr.active()[i].as_ptr(), mem.add(8 * r), 8);
            }
        }
        write_volatile(control(id, 0), ops as u64);
        write_volatile(control(id, 1), ops as u64);
        write_volatile(control(id, 2), INVALID);
        write_volatile(control(id, 3), INVALID);
        write_volatile(control(id, 4), INVALID);
    }
    s.kind = kind;
    s.goal = f;
    s.phase = 1;
    s.result = INVALID;
    true
}
pub fn begin(id: usize, f: u64) -> u64 {
    let s = unsafe { &mut *state(id) };
    if s.goal != f || s.phase != 1 {
        return INVALID;
    }
    s.phase = 2;
    s.entered = now();
    0
}
fn output_valid(id: usize, f: u64, candidate: Rows) -> bool {
    // Validate this frame against the signed SHA-256 from the independent
    // PC reference. The final full-stream hash is computed independently.
    if !(1..=360).contains(&f) {
        return false;
    }
    let tags = if id == 1 {
        include_bytes!("../generated/a.tags")
    } else {
        include_bytes!("../generated/b.tags")
    };
    let mut one = Sha256::new();
    for col in &candidate[..width(id)] {
        for value in col {
            one.update(&value.to_le_bytes());
        }
    }
    let at = (f as usize - 1) * 32;
    one.finish()[..] == tags[at..at + 32]
}
#[inline(never)]
pub fn submit(id: usize, f: u64) -> u64 {
    let stop = now();
    let s = unsafe { &mut *state(id) };
    if s.phase != 2 || s.goal != f {
        return INVALID;
    }
    s.phase = 3;
    let dt = stop.wrapping_sub(s.entered);
    let kind = s.kind;
    let ir = program(id, kind);
    let n = (ir.len() / 16 - 1) as u64;
    let (len, budget, steps, status) = unsafe {
        (
            read_volatile(control(id, 0)),
            read_volatile(control(id, 1)),
            read_volatile(control(id, 2)),
            read_volatile(control(id, 3)),
        )
    };
    if len != n
        || budget != n
        || status != kind
        || (0..ir.len()).any(|j| unsafe { read_volatile(code(id).add(j)) != ir[j] })
    {
        return INVALID;
    }
    let work = unsafe { read_volatile(control(id, 4)) };
    if work
        != match kind {
            OOB => 0,
            FUEL => 11,
            _ => {
                if id == 1 {
                    412
                } else {
                    253
                }
            }
        }
    {
        return INVALID;
    }
    s.steps = steps;
    let mem = address(id);
    let mut rows = [[0i64; 8]; 4];
    let old = *s.pubr.active();
    if kind != LIVE {
        let ok = if kind == OOB {
            steps == 0
                && (0..160).all(|i| unsafe {
                    read_volatile(mem.add(i)) == if i < 128 { 0x5a5a5a5a5a5a5a5a } else { 0x1234 }
                })
        } else {
            steps == 3 && (32..40).all(|i| unsafe { read_volatile(mem.add(i)) == 10 })
        };
        if !ok {
            return INVALID;
        }
        for i in 0..4 {
            for j in 0..8 {
                rows[i][j] = unsafe { read_volatile(mem.add((4 + i) * 8 + j)) }
            }
        }
        let hash = s.pubr.digest();
        let dirty = rows != old;
        let withheld = s.pubr.withheld();
        let accepted = s.pubr.attempt(f, rows, kind == FUEL, kind != OOB, true);
        if accepted
            || s.pubr.withheld() != withheld + 1
            || !dirty
            || s.pubr.version() != 0
            || s.pubr.cursor() != 0
            || *s.pubr.active() != old
            || s.pubr.digest() != hash
        {
            return INVALID;
        }
        s.result = kind;
        return kind;
    }
    if s.pubr.width() != width(id) || dt == 0 || steps != n {
        return INVALID;
    }
    for i in 0..width(id) {
        let ro = map(id)[i] as usize;
        let dst = map(id)[4 + i] as usize;
        if ro >= 16 || dst >= 16 || ro == dst {
            return INVALID;
        }
        for j in 0..8 {
            if unsafe { read_volatile(mem.add(8 * ro + j)) } != old[i][j] {
                return INVALID;
            }
            rows[i][j] = unsafe { read_volatile(mem.add(8 * dst + j)) };
        }
    }
    let valid = output_valid(id, f, rows);
    if !valid {
        let before = s.pubr.digest();
        let published = s.pubr.attempt(f, rows, false, true, false);
        s.veto = if !published
            && s.pubr.version() == f - 1
            && s.pubr.cursor() == f - 1
            && s.pubr.digest() == before
            && old == *s.pubr.active()
        {
            1
        } else {
            2
        };
        return INVALID;
    }
    if !s.pubr.attempt(f, rows, false, true, valid) || s.pubr.version() != f || s.pubr.cursor() != f
    {
        return INVALID;
    }
    let active = s.pubr.active();
    for i in 0..8 {
        if id == 1 {
            // Count distinct particles immobilized by a previous r^2 below 0.5.
            let x = old[0][i];
            let y = old[1][i];
            if (x.wrapping_mul(x) >> 16) + (y.wrapping_mul(y) >> 16) < 32768
                && active[0][i] == x
                && active[1][i] == y
                && active[2][i] == 0
                && active[3][i] == 0
            {
                if s.mask & (1 << i) == 0 {
                    s.events += 1;
                }
                s.mask |= 1 << i;
            }
        } else if old[2][i] < 0 && active[1][i] == 0 && active[2][i] > 0 {
            s.mask |= 1 << i;
            s.events += 1
        }
    }
    unsafe { copy_nonoverlapping(active.as_ptr(), mem.add(192).cast::<[i64; 8]>(), 4) }
    s.min = s.min.min(dt);
    s.max = s.max.max(dt);
    s.total += dt;
    s.result = 0;
    0
}
pub fn completed(id: usize, kind: u64) -> bool {
    let s = unsafe { &mut *state(id) };
    let ok = s.phase == 3 && s.result == kind && s.kind == kind;
    s.phase = 0;
    ok
}
pub fn negative(log: &mut LogBuf) -> bool {
    reset(1);
    let mut both = true;
    for kind in [FUEL, OOB] {
        let ok = prepare(1, 1, kind) && crate::dispatch::withhold(kind) && completed(1, kind);
        let s = unsafe { &*state(1) };
        log.value(
            if kind == FUEL {
                b"withhold_fuel_ops"
            } else {
                b"withhold_oob_ops"
            },
            s.steps,
        );
        log.value(
            if kind == FUEL {
                b"withhold_fuel_ok"
            } else {
                b"withhold_oob_ok"
            },
            ok as u64,
        );
        log.value(
            if kind == FUEL {
                b"withhold_fuel_steps"
            } else {
                b"withhold_oob_steps"
            },
            unsafe { read_volatile(control(1, 4)) },
        );
        log.value(b"withhold_version", s.pubr.version());
        log.value(b"withhold_cursor", s.pubr.cursor());
        both &= ok;
    }
    log.value(b"beat_withhold_ok", both as u64);
    reset(1);
    reset(2);
    both
}
pub fn report(id: usize, log: &mut LogBuf) -> bool {
    let s = unsafe { &*state(id) };
    let a = id == 1;
    let sha = s.pubr.digest();
    let ok = s.pubr.version() == 360 && s.pubr.cursor() == 360 && &sha == expected(id);
    log.value(
        if a {
            b"blackhole_beats"
        } else {
            b"balls_beats"
        },
        s.pubr.version(),
    );
    log.value(
        if a {
            b"blackhole_cursor"
        } else {
            b"balls_cursor"
        },
        s.pubr.cursor(),
    );
    for j in 0..4 {
        let mut key = *b"blackhole_sha256_0";
        let mut other = *b"balls_sha256_0";
        key[17] += j as u8;
        other[13] += j as u8;
        let mut h = 0;
        for k in 0..8 {
            h = h << 8 | sha[j * 8 + k] as u64
        }
        log.value(if a { &key } else { &other }, h)
    }
    log.value(
        if a {
            b"blackhole_pc_match"
        } else {
            b"balls_pc_match"
        },
        ok as u64,
    );
    log.value(
        if a {
            b"blackhole_captured_count"
        } else {
            b"balls_bounce_count"
        },
        s.events,
    );
    log.value(
        if a {
            b"blackhole_capture_mask"
        } else {
            b"balls_bounce_mask"
        },
        s.mask,
    );
    log.value(
        if a {
            b"ir_vm_min_ticks_a"
        } else {
            b"ir_vm_min_ticks_b"
        },
        s.min,
    );
    log.value(
        if a {
            b"ir_vm_max_ticks_a"
        } else {
            b"ir_vm_max_ticks_b"
        },
        s.max,
    );
    log.value(
        if a {
            b"ir_vm_total_ticks_a"
        } else {
            b"ir_vm_total_ticks_b"
        },
        s.total,
    );
    log.value(if a { b"ir_vm_ops_a" } else { b"ir_vm_ops_b" }, s.steps);
    ok && s.min > 0 && s.min <= s.max && if a { s.mask & 1 != 0 } else { s.mask == 255 }
}
pub fn report_a_on_error(log: &mut LogBuf) {
    let s = unsafe { &*state(1) };
    log.value(b"withhold_output_unchanged", s.veto);
    log.value(b"last_a_version", s.pubr.version());
    log.value(b"last_a_cursor", s.pubr.cursor());
}
