//! Application snapshots and timing. The guest receives only data and code.
use super::app_bytes::CASES;
use super::app_data::Case;
use super::*;
use ElemType::{I64, U32, U8};
pub(super) type Rows = [[u8; 14]; 7];
pub(super) fn value(g: usize, r: usize, i: usize) -> i64 {
    let j = i as i64;
    match g {
        0..=2 => match r {
            0..=2 if g == 1 => [2, 1, 7][r],
            0 => j & 15,
            1 => (j >> 4) & 15,
            2 => (j >> 8) * 4,
            3..=5 => {
                if g == 1 {
                    0
                } else {
                    (j + r as i64) & 1
                }
            }
            6 => {
                if g == 2 {
                    0
                } else {
                    j % 13 + 1
                }
            }
            7 => {
                if i % 29 == 0 {
                    0xffff_ffff
                } else {
                    (7 * j) % 3072
                }
            }
            _ => j % 3 + 1,
        },
        3..=5 => match r {
            0 => 4,
            1 => j & 1,
            2 => (i % 7 != 0) as i64,
            3 => (4 + (j & 3)) << 14,
            4 => j % 9,
            5 => j % 5,
            6 => [1, 11, 31][i],
            7 => [5, 7, 4][i],
            8 => [2, 1, 2][i],
            _ => {
                if g == 4 {
                    1
                } else {
                    3
                }
            }
        },
        6..=11 => match r {
            0 => j & 255,
            1 => j + [224, 0, 224, 224, 254, 224][g - 6],
            _ => [[1, 0], [1, 1], [31, 31], [32, 32], [1, 32], [32, 33]][g - 6][i],
        },
        12 => j,
        13 => 4095 - j,
        _ => 1,
    }
}
fn typed(a: &mut PageRange, c: &Case, r: usize) {
    a.elem = match c.widths[r] {
        1 => U8,
        4 => U32,
        8 => I64,
        _ => halt_with_fatal("FATAL: application width\n"),
    };
    a.page_count = (c.lens[r] as usize * a.elem.bytes()).div_ceil(4096).max(1) as u16;
}
#[inline(never)]
fn install(rt: &mut KernelRuntime, c: &Case) -> ProgramKey {
    bind_chunks(rt, 21, c.chunks)
}

#[inline(never)]
pub(super) fn bind_chunks(rt: &mut KernelRuntime, version: u64, chunks: &[&[u8]]) -> ProgramKey {
    rt.v1l_uninstall_program();
    let mut sums = [[0u32; 8]; 8];
    let mut list = [0; 256];
    for (i, &bytes) in chunks.iter().enumerate() {
        sums[i] = sha256::sha256_bytes(bytes).words;
        for j in 0..32 {
            list[32 * i + j] = sums[i][j / 4].to_be_bytes()[j % 4];
        }
    }
    let n = chunks.len();
    let hash = sha256::sha256_bytes(list.get(..32 * n).unwrap()).words;
    let key = core::array::from_fn(|i| hash[i / 4].to_be_bytes()[i % 4]);
    require(
        rt.v1l_install_program(version, key, chunks, sums.get(..n).unwrap())
            .is_ok(),
        "FATAL: application binding\n",
    );
    (version, key)
}
#[inline(never)]
fn seed(rt: &mut KernelRuntime, p: &mut PublisherV2, g: usize) {
    let c = &CASES[g];
    let n = if g < 3 { 7 } else { c.ro };
    let mut d = ingress(rt.v1l_pool_geometry(), 0, 0, n, |i| c.lens[i] as usize);
    for i in 0..n {
        typed(&mut d.grant.rw_out[i], c, i);
    }
    rt.v1l_install_inputs(p, d, |r, i| value(g, r, i));
}
// RO region 0 for an edit is the playhead published by playback.
// New ingress replaces only the event columns. All other frames are borrowed.
fn physical(g: usize, r: usize) -> usize {
    match (g, r) {
        (4 | 5, 0) => 19,
        (5, 6..=9) => r + 4,
        (4 | 5, 16..) => r + 8,
        _ => r,
    }
}
fn find(v: &SnapViewV2, m: usize) -> usize {
    (0..v.nblocks as usize)
        .find(|&i| v.blocks[i] as usize == m)
        .unwrap()
}
#[inline(never)]
fn plan_ingress(rt: &KernelRuntime, p: &mut PublisherV2, g: usize) -> IngressCapV2 {
    let c = &CASES[g];
    let keep = if g < 3 { 7 } else { 6 };
    let version = p.version();
    let mut d = ingress(
        rt.v1l_pool_geometry(),
        version,
        physical(g, keep),
        c.ro - keep,
        |i| c.lens[keep + i] as usize,
    );
    for i in 0..c.ro - keep {
        typed(&mut d.grant.rw_out[i], c, keep + i);
    }
    d.carry.count = keep as u8;
    for r in 0..keep {
        d.carry.entries[r].src_out_idx = find(p.read_active(), physical(g, r)) as u8;
    }
    p.begin_ingress_v2(d).ok().unwrap()
}
#[inline(never)]
fn update(rt: &mut KernelRuntime, p: &mut PublisherV2, g: usize) {
    let version = p.version();
    let keep = if g < 3 { 7 } else { 6 };
    let cap = plan_ingress(rt, p, g);
    rt.v1l_commit_ingress(p, cap, |r, i| value(g, r + keep, i));
    require(
        p.version() == version + 1,
        "FATAL: application ingress version\n",
    );
}
#[inline(never)]
fn prepare(
    rt: &KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    g: usize,
    key: ProgramKey,
) {
    let c = &CASES[g];
    let v = p.read_active();
    let mut d = ingress(
        rt.v1l_pool_geometry(),
        v.version,
        physical(g, 16),
        c.rw,
        |_| 0,
    );
    d.beat_id = v.cursor + 1;
    d.program_ver = key.0;
    d.program_digest = key.1;
    d.ro_mask = (1u32 << c.ro) - 1;
    d.rw_mask = ((1u32 << c.rw) - 1) << 16;
    d.grant.ro_in_count = c.ro;
    d.grant.declared_out_count = c.outputs;
    d.grant.region_lens = c.lens;
    for i in 0..c.ro {
        let j = find(v, physical(g, i));
        let a = v.out[j];
        require(
            a.elem.bytes() == c.widths[i] as usize && v.lens[j] == c.lens[i] as u32,
            "FATAL: application RO shape\n",
        );
        d.grant.ro_in[i] = a;
    }
    for j in 0..c.rw {
        typed(&mut d.grant.rw_out[j], c, 16 + j);
    }
    d.carry.count = c.carry.len() as u8;
    for (j, &r) in c.carry.iter().enumerate() {
        d.carry.entries[j].src_out_idx = find(v, physical(g, r as usize)) as u8;
    }
    *slot = p.begin_attempt_v2(d).ok();
    require(slot.is_some(), "FATAL: application attempt\n");
}
#[inline(never)]
fn retire(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    g: usize,
    version: u64,
    free: usize,
    revision_ok: bool,
    observe: bool,
) -> u64 {
    let c = &CASES[g];
    let start = stamp();
    let receipt = rt.v1l_finish(slot.take().unwrap(), revision_ok);
    let revoke = stamp().wrapping_sub(start);
    require(
        receipt.fuel_exhausted() == c.fuel,
        "FATAL: application fuel\n",
    );
    let result = p.commit_attempt_v2(receipt);
    if c.fuel || !revision_ok {
        let why = if c.fuel {
            WithholdReasonV2::FuelExhausted
        } else {
            WithholdReasonV2::Interrupted
        };
        require(
            result == Ok(PublishOutcomeV2::Withheld(why))
                && p.version() == version
                && p.free_blocks() == free,
            "FATAL: application rollback\n",
        );
        if observe {
            log_str(if c.fuel {
                "M50 Withheld(FuelExhausted)"
            } else {
                "FastCut expected_revision withheld"
            });
            log_str(" version=");
            log_dec(version);
            log_str("->");
            log_dec(p.version());
            log_str(" free=");
            log_dec(free as u64);
            log_str("->");
            log_dec(p.free_blocks() as u64);
            log_str(" PASS\n");
        }
    } else {
        let v = p.read_active();
        require(
            result == Ok(PublishOutcomeV2::Published)
                && v.version == version + 1
                && v.nblocks as usize == c.outputs + c.carry.len()
                && v.scalar == c.scalar,
            "FATAL: application commit\n",
        );
        for i in 0..c.outputs {
            require(
                v.lens[i] == c.active[16 + i] as u32
                    && v.out[i].elem.bytes() == c.widths[16 + i] as usize,
                "FATAL: application result shape\n",
            );
        }
        for (j, &r) in c.carry.iter().enumerate() {
            require(
                v.blocks[j + c.outputs] as usize == physical(g, r as usize),
                "FATAL: carry frame\n",
            );
        }
    }
    revoke
}
#[derive(Default, Clone, Copy)]
struct Sample {
    ticks: u64,
    map: u64,
    revoke: u64,
    digest: u64,
}
#[inline(never)]
fn run(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    g: usize,
    budget: u64,
    observe: bool,
) -> Sample {
    let c = &CASES[g];
    let key = install(rt, c);
    let version = p.version();
    let free = p.free_blocks();
    rt.v1l_force_ibpb_next();
    let start = stamp();
    prepare(rt, p, slot, g, key);
    let before = stamp();
    rt.v1l_map_attempt(p, slot.as_mut().unwrap());
    let map = stamp().wrapping_sub(before);
    let cap = slot.as_ref().unwrap();
    for (i, bytes) in c.chunks.iter().enumerate() {
        run_probe(rt, cap, i, bytes, budget);
    }
    let pause = stamp();
    let scalar = rt.v1l_scalar(cap);
    let digest = rt.v1l_prefix_digest(cap, &c.active).unwrap();
    require(
        scalar == c.scalar && digest == c.digest,
        "FATAL: application reference\n",
    );
    let revision_ok = !matches!(g, 4 | 5) || scalar as u64 == version;
    require(revision_ok == (g != 4), "FATAL: revision check\n");
    #[cfg(plant_v1l_freeze_mixed)]
    if observe {
        rt.v1l_checkpoint(38 + 2 * g as u8);
    }
    let resume = stamp();
    let revoke = retire(rt, p, slot, g, version, free, revision_ok, observe);
    let ticks = pause.wrapping_sub(start) + stamp().wrapping_sub(resume);
    #[cfg(plant_v1l_freeze_mixed)]
    if observe {
        rt.v1l_checkpoint(39 + 2 * g as u8);
    }
    Sample {
        ticks,
        map,
        revoke,
        digest,
    }
}
fn initial(r: usize, i: usize) -> i64 {
    value(3, r, i)
}
// The per-case matrices and wire buffer never travel through the ingress,
// auditor or commit call chain. Each stage borrows the previous stage's result.
struct History {
    times: [[[u64; 31]; 3]; 3],
    digest: [u64; 3],
}
static SAMPLES: KCell<History> = KCell::new();
static DISPLAY: KCell<Rows> = KCell::new();
pub(crate) fn paint(rt: &mut KernelRuntime) {
    DISPLAY.with(|data| rt.paint_optical_rows(data.as_ref().unwrap()));
}

#[inline(never)]
fn watermark(stage: &str) {
    let peak = kstack_high_water();
    log_str("V1L_STACK ");
    log_str(stage);
    log_str(" ");
    log_dec(peak);
    log_str("\n");
    require(peak > 0 && peak <= 8600, "FATAL: application stack\n");
}
#[inline(never)]
fn pin_reader(p: &mut PublisherV2) -> ReaderPinV2 {
    p.pin_active().ok().unwrap()
}

#[inline(never)]
fn retire_warmup(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    version: u64,
    free: usize,
) {
    let receipt = rt.v1l_finish(slot.take().unwrap(), false);
    let result = p.commit_attempt_v2(receipt);
    require(
        matches!(result, Ok(PublishOutcomeV2::Withheld(_)))
            && p.version() == version
            && p.free_blocks() == free,
        "FATAL: application warmup\n",
    );
}

// Untimed first-map warm-up beat for each timed publisher: exercises the
// mandatory P2 first-map slow audit and warms resident caches, then withholds
// cleanly so active snapshot, version, pins, and pool state stay unchanged.
#[inline(never)]
fn warmup(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    g: usize,
    budget: u64,
) {
    let c = &CASES[g];
    let key = install(rt, c);
    let version = p.version();
    let free = p.free_blocks();
    prepare(rt, p, slot, g, key);
    rt.v1l_map_attempt(p, slot.as_mut().unwrap());
    let cap = slot.as_ref().unwrap();
    for (i, bytes) in c.chunks.iter().enumerate() {
        run_probe(rt, cap, i, bytes, budget);
    }
    retire_warmup(rt, p, slot, version, free);
}

#[inline(never)]
fn cycle(
    rt: &mut KernelRuntime,
    owner: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>,
    g: usize,
    budget: u64,
    index: usize,
    h: &mut History,
    timed_checks: &mut u32,
    timed_slow: &mut u32,
) {
    new_empty(owner, rt.v1l_pool_geometry());
    let p = owner.as_mut().unwrap();
    seed(rt, p, g);
    let observe = index == 0;
    if observe && g == 0 {
        watermark("after_seed");
    }
    let pin = if g == 3 { Some(pin_reader(p)) } else { None };
    let count = if g == 3 { 3 } else { 1 };
    for j in 0..count {
        if g < 3 || j > 0 {
            update(rt, p, g + j);
        }
        if observe && g == 0 {
            watermark("after_ingress");
        }
        if !observe && j == 0 {
            warmup(rt, p, slot, g, budget);
        }
        let (_, before_c, before_s) = rt.v1l_patrol_counts();
        let s = run(rt, p, slot, g + j, budget, observe);
        if !observe {
            let (_, after_c, after_s) = rt.v1l_patrol_counts();
            *timed_checks = timed_checks.wrapping_add(after_c.wrapping_sub(before_c));
            *timed_slow = timed_slow.wrapping_add(after_s.wrapping_sub(before_s));
        }
        if let Some(token) = pin.as_ref() {
            require(
                rt.v1l_reader_matches(p, token, initial)
                    && p.read_pinned(token).unwrap().nblocks == 6,
                "FATAL: FastCut pinned bytes\n",
            );
        }
        if observe {
            h.digest[j] = s.digest;
        } else {
            require(h.digest[j] == s.digest, "FATAL: application changed\n");
            h.times[j][0][index - 1] = s.ticks;
            h.times[j][1][index - 1] = s.map;
            h.times[j][2][index - 1] = s.revoke;
        }
    }
    if let Some(token) = pin {
        require(
            p.unpin(token).is_ok() && p.free_blocks() + p.nblocks() as usize == 48,
            "FATAL: FastCut pool\n",
        );
        if observe {
            log_str("M51 FastCut pinned across playback ingress withhold edit PASS\n");
        }
    }
    if observe && g == 0 {
        watermark("after_first_beat");
    }
}

// Each 12-bit duration is an 8-bit mantissa with a four-bit exponent,
// in units of 16 ticks. 0xfff gives a lower bound only.
fn duration(v: u64) -> u64 {
    let mut m = v >> 4;
    let mut e = 0;
    while m > 255 && e < 15 {
        m >>= 1;
        e += 1;
    }
    (e << 8) | m.min(255)
}
const SERIES: [usize; 9] = [0, 1, 2, 3, 5, 9, 12, 13, 14];
const TAGS: [u8; 7] = [0xd1, 0xd2, 0xd7, 0xd8, 0xdb, 0xdd, 0xde];

#[inline(never)]
fn summarize(rows: &mut Rows, g: usize, j: usize, k: usize, h: &mut History) {
    let x = g + j;
    let s = stats(&mut h.times[j][0], k);
    let a = stats(&mut h.times[j][1], k).med;
    let b = stats(&mut h.times[j][2], k).med;
    let digest = h.digest[j];
    if let Some(i) = SERIES.iter().position(|&v| v == x) {
        let fold = digest ^ (digest >> 16) ^ (digest >> 32) ^ (digest >> 48);
        let packed = duration(s.med)
            | (duration(s.max) << 12)
            | (duration(a) << 24)
            | (duration(b) << 36)
            | (fold << 48);
        for (z, byte) in packed.to_le_bytes().into_iter().enumerate() {
            let off = i * 8 + z;
            rows[off / 12][1 + off % 12] = byte;
        }
    }
    log_str("V1L_APP ");
    log_str(CASES[x].name);
    log_str(" k=");
    log_dec(k as u64);
    log_str(" med=");
    log_dec(s.med);
    log_str(" max=");
    log_dec(s.max);
    log_str(" t_map=");
    log_dec(a);
    log_str(" t_revoke=");
    log_dec(b);
    log_str(" digest=");
    log_hex(digest);
    log_str(" PASS\n");
}

#[inline(never)]
fn seal(
    rows: &mut Rows,
    pass: u16,
    k: usize,
    rt: &KernelRuntime,
    checks: u32,
    slow: u32,
    ratio: Option<u64>,
) {
    let mhz = (rt.timer_report().tsc_hz + 500_000) / 1_000_000;
    require(
        mhz > 0 && mhz <= 65535 && pass == 0x7fff,
        "FATAL: app metadata\n",
    );
    let meta = &mut rows[6];
    put(meta, 1, pass.to_le_bytes());
    meta[3] = k as u8;
    meta[4] = rt.info().features.is_hypervisor as u8
        | ((kernel_hal::cpu::serial_dead() as u8) << 1)
        | ((ratio.is_some() as u8) << 2)
        | (((ratio.unwrap_or(0) > 65535) as u8) << 3)
        | (((checks > 65535) as u8) << 4)
        | (((slow > 65535) as u8) << 5);
    put(meta, 5, (mhz as u16).to_le_bytes());
    put(
        meta,
        7,
        (ratio.unwrap_or(0).min(65535) as u16).to_le_bytes(),
    );
    put(meta, 9, (checks.min(65535) as u16).to_le_bytes());
    put(meta, 11, (slow.min(65535) as u16).to_le_bytes());
    log_str("V1L_G2 checks=");
    log_dec(checks as u64);
    log_str(" slow=");
    log_dec(slow as u64);
    log_str(" ratio_milli=");
    log_dec(ratio.unwrap_or(0));
    log_str(" flags=");
    log_dec(meta[4] as u64);
    log_str("\nV1L_APPS_OPTICAL:");
    for (i, row) in rows.iter_mut().enumerate() {
        row[0] = TAGS[i];
        row[13] = crc8(row.get(..13).unwrap());
        log_str([" A=", " B=", " C=", " D=", " E=", " F=", " G="][i]);
        for &byte in row.iter() {
            for nibble in [byte >> 4, byte & 15] {
                log_str(
                    [
                        "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "A", "B", "C", "D", "E",
                        "F",
                    ][nibble as usize],
                );
            }
        }
    }
    log_str("\n");
}

#[inline(never)]
fn suite(
    rt: &mut KernelRuntime,
    owner: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>,
    budget: u64,
    k: usize,
    h: &mut History,
    rows: &mut Rows,
) {
    let mut timed_checks = 0u32;
    let mut timed_slow = 0u32;
    let perf = kernel_hal::cpu::perf_counters();
    let mut mask = 0u16;
    for g in 0..CASES.len() {
        if g == 4 || g == 5 {
            continue;
        }
        for i in 0..=k {
            cycle(rt, owner, slot, g, budget, i, h, &mut timed_checks, &mut timed_slow);
        }
        for j in 0..if g == 3 { 3 } else { 1 } {
            summarize(rows, g, j, k, h);
            mask |= 1 << (g + j);
        }
        if g == 3 {
            watermark("after_timeline");
        }
    }
    let ratio = row_g::ratio(perf, kernel_hal::cpu::perf_counters());
    seal(
        rows,
        mask,
        k,
        rt,
        timed_checks,
        timed_slow,
        ratio,
    );
    rt.v1l_uninstall_program();
    watermark("after_apps");
}

#[inline(never)]
pub(super) fn exercise(
    rt: &mut KernelRuntime,
    owner: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>,
    budget: u64,
    k: usize,
) {
    watermark("before_apps");
    SAMPLES.with(|history| {
        DISPLAY.with(|screen| {
            let h = history.get_or_insert_with(|| History {
                times: [[[0; 31]; 3]; 3],
                digest: [0; 3],
            });
            let rows = screen.get_or_insert_with(|| [[0; 14]; 7]);
            suite(rt, owner, slot, budget, k, h, rows);
        })
    });
}
