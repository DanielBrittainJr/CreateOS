//! Step 10B. The two generated programs have the same column ABI.
// Only the publisher owns the snapshot ranges. The arena is a separate IR oracle.
use crate::beat_v1_blobs::*;
use beat_pub_v2::*;
use block_ir_v1::{exec_prog_v1, OpV1, RegionDesc};
use kernel_hal::{
    cpu::{halt_with_fatal, has_ibpb, log_dec, log_hex, log_str, rdtsc_serialized, read_smi_count},
    paging::{
        guard_va, kstack_high_water, kstack_paint, region_va, USER_CODE_VA, USER_STACK_VA,
        V1_CTX_VA,
    },
    types::{KernelRuntime, V1LArena},
    KCell,
};
use validator::LiveSwapSlot;

const SIZES: [usize; 4] = [8, 512, 1024, 4096];
const EMPTY: PageRange = PageRange {
    base_pfn: 0,
    page_count: 0,
};
static PUBLISHER: KCell<PublisherV2> = KCell::new();
static ATTEMPT: KCell<AttemptCapV2> = KCell::new();

struct Program {
    version: u64,
    digest: &'static [u8; 32],
    init: &'static [[i64; 8]; 8],
    chunks: &'static [&'static [u8]],
    sha: &'static [[u32; 8]],
    ranges: &'static [(u16, u16)],
    ops: &'static [OpV1],
    exports: &'static [bool],
}
static ORBIT: Program = Program {
    version: 2,
    digest: &ORBIT_PROGRAM_DIGEST,
    init: &ORBIT_INIT_COLS,
    chunks: &ORBIT_CHUNK_BYTES,
    sha: &ORBIT_CHUNK_SHA,
    ranges: &ORBIT_CHUNK_RANGE,
    ops: &ORBIT_OPS,
    exports: &ORBIT_HAS_EXPORT,
};
static OPT: Program = Program {
    version: 3,
    digest: &OPT_PROGRAM_DIGEST,
    init: &OPT_INIT_COLS,
    chunks: &OPT_CHUNK_BYTES,
    sha: &OPT_CHUNK_SHA,
    ranges: &OPT_CHUNK_RANGE,
    ops: &OPT_OPS,
    exports: &OPT_HAS_EXPORT,
};

fn require(ok: bool, why: &str) {
    if !ok {
        halt_with_fatal(why);
    }
}

fn check_programs() {
    for (w, ro, rw, obs, inputs, outputs, reg, cols) in [
        (
            &ORBIT,
            ORBIT_RO_INPUT_MASK,
            ORBIT_RW_MASK,
            ORBIT_OBS_MASK,
            ORBIT_COL_RO_REGIONS,
            ORBIT_COL_OUT_REGIONS,
            ORBIT_EXPORT_REG,
            ORBIT_NCOLS,
        ),
        (
            &OPT,
            OPT_RO_INPUT_MASK,
            OPT_RW_MASK,
            OPT_OBS_MASK,
            OPT_COL_RO_REGIONS,
            OPT_COL_OUT_REGIONS,
            OPT_EXPORT_REG,
            OPT_NCOLS,
        ),
    ] {
        require(
            ro == 15
                && rw == 0x3ff0
                && obs & 240 == 240
                && cols == 4
                && reg == 31
                && inputs == [0, 1, 2, 3]
                && outputs == [4, 5, 6, 7]
                && w.chunks.len() == w.sha.len()
                && w.chunks.len() == w.ranges.len()
                && w.exports.len() == w.ranges.len(),
            "FATAL: V1L binding\n",
        );
        let mut end = 0;
        for (i, &(lo, hi)) in w.ranges.iter().enumerate() {
            require(
                lo == end && hi > lo && w.exports[i] == (i + 1 == w.ranges.len()),
                "FATAL: V1L chunk shape\n",
            );
            end = hi;
        }
        require(end as usize == w.ops.len(), "FATAL: V1L missing IR\n");
    }
}

fn block(h: PoolGeom, m: usize, n: usize) -> PageRange {
    PageRange {
        base_pfn: h.base_pfn + m as u64 * h.block_pages,
        page_count: ((n + 511) / 512) as u16,
    }
}

#[inline(never)]
fn install(rt: &mut KernelRuntime, slot: &mut Option<PublisherV2>, w: &Program, n: usize) {
    let h = rt.v1l_pool_geometry();
    let mut out = [EMPTY; 8];
    let mut lens = [0; 8];
    for i in 0..4 {
        out[i] = block(h, i, n);
        lens[i] = n as u32;
    }
    *slot = PublisherV2::new(h, [0, 1, 2, 3, 0, 0, 0, 0], 4, out, lens).ok();
    let p = slot.as_ref().unwrap();
    rt.v1l_install_inputs(p, w.init, n);
}

#[inline(never)]
fn v1l_begin(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    w: &Program,
    n: usize,
) {
    let h = rt.v1l_pool_geometry();
    let mut rw = [EMPTY; 12];
    let mut count = 0;
    for m in 0..V1L_BLOCKS {
        if p.block_owner(m) == Some(OWNER_FREE) {
            rw[count] = block(h, m, n);
            count += 1;
            if count == 10 {
                break;
            }
        }
    }
    require(slot.is_none() && count == 10, "FATAL: V1L allocation\n");
    let b = h.base_pfn - 4;
    let d = AttemptDescriptorV2 {
        beat_id: p.version() + 1,
        base_version: p.version(),
        program_ver: w.version,
        program_digest: *w.digest,
        ro_mask: 15,
        rw_mask: 0x3ff0,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L,
            code_pfn: b,
            stack_pfn: b + 1,
            ctx_pfn: b + 2,
            scalar_out_pfn: b + 3,
            ro_in: p.out(),
            ro_in_count: 4,
            rw_out: rw,
            rw_out_count: count,
            declared_out_count: 4,
            expected_nrows: n,
            region_lens: core::array::from_fn(|r| if r < 14 { n } else { 0 }),
        },
    };
    *slot = p.begin_attempt_v2(d).ok();
    let cap = slot.as_mut().unwrap();
    rt.v1l_map_attempt(p, cap);
    require(cap.start_dispatch().is_ok(), "FATAL: V1L start\n");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Case {
    Clean,
    Ro,
    Ctx,
    GuardR,
    GuardW,
    Interrupt,
    Tamper,
}
const WRITE_RO: &[u8] = &[
    0x4c, 0x8b, 0x89, 0, 0, 0, 0, 0x4d, 0x31, 0xc0, 0x4b, 0x89, 4, 0xc1, 0xf, 0xb,
];
const WRITE_CTX: &[u8] = &[0x48, 0x89, 1, 0xf, 0xb];
const GUARD_R: &[u8] = &[0x4c, 0x8b, 0x89, 0, 0, 0, 0, 0x49, 0x8b, 4, 0xd1, 0xf, 0xb];
const GUARD_W: &[u8] = &[
    0x4c, 0x8b, 0x89, 0x68, 0, 0, 0, 0x49, 0x89, 4, 0xd1, 0xf, 0xb,
];
const UD2: &[u8] = &[0xf, 0xb];

#[derive(PartialEq)]
enum Admission {
    Invalid,
    WrongDigest,
    Staged,
}

#[inline(never)]
fn stage(rt: &mut KernelRuntime, cap: &AttemptCapV2, bytes: &[u8], sha: &[u32; 8]) -> Admission {
    let mut slot = LiveSwapSlot::new();
    if slot.try_admit_and_swap(bytes, 512, false).is_err() || slot.active_uses_avx2() {
        return Admission::Invalid;
    }
    if slot.active_sha256().words != *sha {
        return Admission::WrongDigest;
    }
    rt.v1l_stage_chunk_sealed(cap, bytes, &slot);
    Admission::Staged
}

#[inline(never)]
fn reject_tamper(rt: &mut KernelRuntime, cap: &AttemptCapV2) {
    let mut bad = [0u8; OPT_CHUNK_BYTES[0].len()];
    for (i, b) in bad.iter_mut().enumerate() {
        *b = OPT.chunks[0][i];
    }
    bad[bad.len() - 2] = 0xc3;
    require(
        stage(rt, cap, &bad, &OPT.sha[0]) == Admission::Invalid,
        "FATAL: V1L RET\n",
    );
    rt.v1l_require_scrubbed(cap);
    let mut digest = OPT.sha[0];
    digest[0] ^= 1;
    require(
        stage(rt, cap, OPT.chunks[0], &digest) == Admission::WrongDigest,
        "FATAL: V1L SHA\n",
    );
    rt.v1l_require_scrubbed(cap);
}

#[derive(PartialEq)]
enum Dispatch {
    Expected,
    Timeout,
    Unexpected,
}

#[inline(never)]
fn dispatch(
    rt: &mut KernelRuntime,
    cap: &AttemptCapV2,
    w: &Program,
    case: Case,
    budget: u64,
    arena: &mut V1LArena,
) -> Dispatch {
    if case == Case::Tamper {
        reject_tamper(rt, cap);
        return Dispatch::Expected;
    }
    let n = cap.grant().expected_nrows;
    let probe = match case {
        Case::Ro => Some((WRITE_RO, 7, 10, region_va(0))),
        Case::Ctx => Some((WRITE_CTX, 7, 0, V1_CTX_VA)),
        Case::GuardR => Some((GUARD_R, 4, 7, guard_va(0))),
        Case::GuardW => Some((GUARD_W, 6, 7, guard_va(13))),
        _ => None,
    };
    for (i, &normal) in w.chunks.iter().enumerate() {
        let (bytes, digest) = match probe {
            Some((b, ..)) => (b, sha256::sha256_bytes(b).words),
            None => (normal, w.sha[i]),
        };
        if stage(rt, cap, bytes, &digest) != Admission::Staged {
            log_str("V1L admission rejected\n");
            return Dispatch::Unexpected;
        }
        let irq = case == Case::Interrupt && i == 1;
        let (t, _) = rt.v1l_run_chunk(cap, n as u64, if irq { 1 } else { budget });
        let args = t.cs == 0x33
            && t.rcx == V1_CTX_VA
            && t.rdx == n as u64
            && t.user_rsp == USER_STACK_VA + 4088;
        let clean =
            args && t.vec == 6 && t.err == 0 && t.rip == USER_CODE_VA + bytes.len() as u64 - 2;
        if !clean || irq || probe.is_some() {
            log_str("V1L exit vec=");
            log_dec(t.vec);
            log_str(" err=");
            log_hex(t.err);
            log_str(" rip=");
            log_hex(t.rip);
            log_str(" cr2=");
            log_hex(t.cr2);
            log_str("\n");
            // An asynchronous interrupt may follow SUB RSP or any other
            // instruction. Only synchronous probes have the entry ABI here.
            if t.cs == 0x33
                && t.vec == 64
                && (USER_CODE_VA..USER_CODE_VA + bytes.len() as u64).contains(&t.rip)
            {
                if irq {
                    return Dispatch::Expected;
                }
                if case == Case::Clean {
                    return Dispatch::Timeout;
                }
            }
            if let Some((_, err, off, addr)) = probe {
                if args
                    && t.vec == 14
                    && t.err == err
                    && t.cr2 == addr
                    && t.rip == USER_CODE_VA + off
                {
                    return Dispatch::Expected;
                }
            }
            return Dispatch::Unexpected;
        }
        if case == Case::Interrupt && i == 0 {
            // The first chunk must have dirtied a candidate before preemption.
            let zero = arena.cells().get_mut(15 * n..16 * n).unwrap();
            zero.fill(0);
            if (4..14).all(|r| rt.v1l_region_matches(cap, r, zero)) {
                return Dispatch::Unexpected;
            }
        }
    }
    if case == Case::Clean {
        Dispatch::Expected
    } else {
        Dispatch::Unexpected
    }
}

// The previous interpreter outputs survive in regions 4..7 until we have
// compared the next attempt's physical inputs. This also detects a bad swap.
#[inline(never)]
fn inputs_match(rt: &KernelRuntime, cap: &AttemptCapV2, w: &Program, arena: &mut V1LArena) -> bool {
    let n = cap.grant().expected_nrows;
    let mem = arena.cells();
    for r in 0..4 {
        let offset = (4 + r) * n;
        let expected = mem.get_mut(offset..offset + n).unwrap();
        if cap.desc().base_version == 0 {
            for (j, v) in expected.iter_mut().enumerate() {
                *v = w.init[r][j & 7].wrapping_add(16 * (j >> 3) as i64);
            }
        }
        if !rt.v1l_region_matches(cap, r, expected) {
            return false;
        }
    }
    true
}

#[inline(never)]
fn parity(rt: &KernelRuntime, cap: &AttemptCapV2, w: &Program, arena: &mut V1LArena) -> bool {
    if !inputs_match(rt, cap, w, arena) {
        return false;
    }
    let n = cap.grant().expected_nrows;
    let mem = arena.cells().get_mut(..16 * n).unwrap();
    for r in 0..4 {
        rt.v1l_copy_region(cap, r, mem.get_mut(r * n..(r + 1) * n).unwrap());
    }
    mem.get_mut(4 * n..).unwrap().fill(0);
    let regions = core::array::from_fn(|r| RegionDesc {
        offset: r * n,
        len: n,
    });
    let mut regs = [0i64; 32];
    for &(lo, hi) in w.ranges {
        let chunk = w.ops.get(lo as usize..hi as usize).unwrap();
        let res = exec_prog_v1(chunk, &regions, mem, &mut regs);
        if !res.ok || res.fuel_exhausted {
            return false;
        }
    }
    for r in 0..14 {
        if !rt.v1l_region_matches(cap, r, mem.get(r * n..(r + 1) * n).unwrap()) {
            return false;
        }
    }
    rt.v1l_scalar(cap) == regs[31]
}

#[inline(never)]
fn finish(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    clean: bool,
) {
    let cap = slot.take().unwrap();
    let n = cap.grant().expected_nrows;
    let scalar = rt.v1l_scalar(&cap);
    let before = *p.read_active();
    let outputs: [PageRange; 4] = core::array::from_fn(|i| cap.grant().rw_out[i]);
    rt.v1l_unmap_and_scrub(&cap);
    let exit = if clean {
        ExitV2::Clean {
            nrows: n,
            ncols: 4,
            scalar,
        }
    } else {
        ExitV2::Interrupted
    };
    let receipt = cap.complete_and_revoke(exit);
    let result = p.publish_or_withhold_attempt(receipt);
    let now = p.read_active();
    let valid = if clean {
        result == PublishOutcomeV2::Published
            && now.version == before.version + 1
            && now.cursor == before.cursor + 1
            && now.scalar == scalar
            && now.nblocks == 4
            && (0..4).all(|i| now.out[i] == outputs[i] && now.lens[i] as usize == n)
    } else {
        result == PublishOutcomeV2::Withheld(WithholdReasonV2::Interrupted)
            && now.version == before.version
            && now.cursor == before.cursor
            && now.nblocks == before.nblocks
            && now.scalar == before.scalar
            && now.blocks == before.blocks
            && now.out == before.out
            && now.lens == before.lens
    };
    require(valid, "FATAL: V1L publication or withhold\n");
}

fn stamp() -> u64 {
    rdtsc_serialized().raw()
}

#[inline(never)]
fn attempt(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    arena: &mut V1LArena,
    w: &Program,
    n: usize,
    case: Case,
    budget: u64,
) -> Option<u64> {
    v1l_begin(rt, p, slot, w, n);
    let cap = slot.as_ref().unwrap();
    let status = dispatch(rt, cap, w, case, budget, arena);
    if status == Dispatch::Timeout {
        // Check the old snapshot, withhold and release the entire candidate
        // before the caller decides whether the SMI bracket permits a retry.
        let valid = inputs_match(rt, cap, w, arena);
        finish(rt, p, slot, false);
        require(valid, "FATAL: V1L timeout changed inputs\n");
        return None;
    }
    let expected = status == Dispatch::Expected;
    let t = stamp();
    let ok = if case == Case::Clean {
        expected && parity(rt, cap, w, arena)
    } else {
        expected && inputs_match(rt, cap, w, arena)
    };
    let span = stamp().wrapping_sub(t);
    finish(rt, p, slot, case == Case::Clean && ok);
    require(ok, "FATAL: V1L unexpected trap, snapshot or parity\n");
    Some(span)
}

#[inline(never)]
fn functional(
    rt: &mut KernelRuntime,
    publisher: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>,
    arena: &mut V1LArena,
    budget: u64,
) {
    check_programs();
    for n in SIZES {
        for (w, count, label) in [(&ORBIT, 2, "V1L ORBIT n="), (&OPT, 3, "V1L OPT n=")] {
            install(rt, publisher, w, n);
            let p = publisher.as_mut().unwrap();
            let pin = p.pin_active().ok().unwrap();
            for _ in 0..count {
                require(
                    attempt(rt, p, slot, arena, w, n, Case::Clean, budget).is_some(),
                    "FATAL: V1L functional timeout\n",
                );
            }
            require(
                p.version() == count
                    && p.cursor() == count
                    && p.free_blocks() == 20
                    && matches!(p.pin_active(), Err(PubErrV2::PinBusy))
                    && rt.v1l_initial_pin_matches(p, &pin, w.init, n)
                    && p.unpin(pin).is_ok()
                    && p.free_blocks() == 24,
                "FATAL: V1L retained view\n",
            );
            log_str(label);
            log_dec(n as u64);
            log_str(" PASS beats=");
            log_dec(count);
            log_str(" parity=1 pinned=1\n");
        }
    }
    let p = publisher.as_mut().unwrap();
    for (case, label) in [
        (Case::Ro, "N-RO-L"),
        (Case::Ctx, "N-CTX-L"),
        (Case::GuardR, "N-GUARD-R"),
        (Case::GuardW, "N-GUARD-W"),
        (Case::Interrupt, "N-INT-L"),
        (Case::Clean, "retry"),
        (Case::Tamper, "N-TAMPER-L RET+SHA"),
    ] {
        require(
            attempt(rt, p, slot, arena, &OPT, 4096, case, budget).is_some(),
            "FATAL: V1L control timeout\n",
        );
        require(p.free_blocks() == 24, "FATAL: V1L candidate leaked\n");
        log_str("V1L ");
        log_str(label);
        if case == Case::Clean {
            require(p.version() == 4 && p.cursor() == 4, "FATAL: V1L retry\n");
            log_str(" published once\n");
        } else {
            log_str(" WithheldInterrupted unchanged\n");
        }
    }
}

#[derive(Copy, Clone, Default)]
struct Stats {
    count: usize,
    min: u64,
    med: u64,
    max: u64,
}

struct Samples {
    values: [u64; 31],
    oracle: [u64; 31],
}
static SAMPLES: KCell<Samples> = KCell::new();

fn stats(values: &mut [u64; 31], k: usize) -> Stats {
    require(
        (1..=values.len()).contains(&k),
        "FATAL: V1L no clean samples\n",
    );
    for i in 1..k {
        let v = values[i];
        let mut j = i;
        while j > 0 && values[j - 1] > v {
            values[j] = values[j - 1];
            j -= 1;
        }
        values[j] = v;
    }
    Stats {
        count: k,
        min: values[0],
        med: values[k / 2],
        max: values[k - 1],
    }
}

fn print_stats(s: Stats) {
    log_str(" k=");
    log_dec(s.count as u64);
    log_str(" min=");
    log_dec(s.min);
    log_str(" med=");
    log_dec(s.med);
    log_str(" max=");
    log_dec(s.max);
}

struct Timing {
    points: [Stats; 5],
    unforced: Stats,
    k: usize,
    excluded: u8,
    fence: u64,
    hv: bool,
}

fn discard(t: &mut Timing, retries: &mut usize) -> bool {
    *retries += 1;
    if *retries > 2 * t.k {
        t.excluded = 0xff;
        return false;
    }
    t.excluded = t.excluded.saturating_add(1);
    true
}

#[inline(never)]
fn time_crossings(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    s: &mut Samples,
    t: &mut Timing,
    budget: u64,
) {
    v1l_begin(rt, p, slot, &OPT, 8);
    let cap = slot.as_ref().unwrap();
    let digest = sha256::sha256_bytes(UD2).words;
    // Two warmups total. Unforced samples immediately follow the forced series.
    for force in [true, false] {
        let mut warm = if force { 2 } else { 0 };
        let mut i = 0;
        let mut retries = 0;
        while i < t.k {
            require(
                stage(rt, cap, UD2, &digest) == Admission::Staged,
                "FATAL: V1L UD2 stage\n",
            );
            if force {
                rt.v1l_force_ibpb_next();
            }
            let smi = read_smi_count(t.hv);
            let start = stamp();
            let (trap, _) = rt.v1l_run_chunk(cap, 8, budget);
            let elapsed = stamp().wrapping_sub(start);
            let changed = smi != read_smi_count(t.hv);
            if changed && trap.cs == 0x33 && trap.vec == 64 && trap.rip == USER_CODE_VA {
                if !discard(t, &mut retries) {
                    break;
                }
                continue;
            }
            require(
                trap.vec == 6
                    && trap.err == 0
                    && trap.rip == USER_CODE_VA
                    && trap.cs == 0x33
                    && trap.rcx == V1_CTX_VA
                    && trap.rdx == 8
                    && trap.user_rsp == USER_STACK_VA + 4088,
                "FATAL: V1L UD2 crossing\n",
            );
            if warm > 0 {
                warm -= 1;
                continue;
            }
            if changed {
                if !discard(t, &mut retries) {
                    break;
                }
                continue;
            }
            s.values[i] = elapsed.saturating_sub(t.fence);
            i += 1;
        }
        let point = stats(&mut s.values, i);
        if force {
            t.points[0] = point;
        } else {
            t.unforced = point;
        }
    }
    finish(rt, p, slot, false);
    log_str("V1L_TIMING ud2");
    print_stats(t.points[0]);
    log_str(" noibpb_k=");
    log_dec(t.unforced.count as u64);
    log_str(" noibpb_med=");
    log_dec(t.unforced.med);
    log_str(" noibpb_min=");
    log_dec(t.unforced.min);
    log_str(" noibpb_max=");
    log_dec(t.unforced.max);
    log_str(" fence=");
    log_dec(t.fence);
    log_str(" smi_excl=");
    log_dec(t.excluded as u64);
    log_str(" ibpb=");
    log_dec(has_ibpb() as u64);
    log_str("\n");
}

#[inline(never)]
fn timing(
    rt: &mut KernelRuntime,
    publisher: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>,
    arena: &mut V1LArena,
    s: &mut Samples,
    t: &mut Timing,
    budget: u64,
) {
    for _ in 0..31 {
        let start = stamp();
        t.fence = t.fence.min(stamp().wrapping_sub(start));
    }
    install(rt, publisher, &OPT, 8);
    time_crossings(rt, publisher.as_mut().unwrap(), slot, s, t, budget);
    for (point, n) in SIZES.into_iter().enumerate() {
        install(rt, publisher, &OPT, n);
        let p = publisher.as_mut().unwrap();
        let mut warm = 2;
        let mut retries = 0;
        let mut i = 0;
        while i < t.k {
            rt.v1l_force_ibpb_next();
            let smi_before = read_smi_count(t.hv);
            let start = stamp();
            let sample = attempt(rt, p, slot, arena, &OPT, n, Case::Clean, budget);
            let elapsed = stamp().wrapping_sub(start);
            let changed = smi_before != read_smi_count(t.hv);
            if changed {
                if !discard(t, &mut retries) {
                    break;
                }
                continue;
            }
            let Some(oracle) = sample else {
                halt_with_fatal("FATAL: V1L timeout without SMI\n");
            };
            if warm > 0 {
                warm -= 1;
                continue;
            }
            require(
                elapsed > oracle + t.fence,
                "FATAL: V1L invalid TSC interval\n",
            );
            s.values[i] = elapsed - oracle - t.fence;
            s.oracle[i] = oracle.saturating_sub(t.fence);
            i += 1;
        }
        let result = stats(&mut s.values, i);
        t.points[point + 1] = result;
        log_str("V1L_TIMING beat n=");
        log_dec(n as u64);
        print_stats(result);
        log_str(" parity_med=");
        log_dec(stats(&mut s.oracle, i).med);
        log_str(" smi_excl=");
        log_dec(retries as u64);
        log_str("\n");
    }
}

fn crc8(data: &[u8]) -> u8 {
    let mut crc = 0u8;
    for &byte in data {
        crc ^= byte;
        for _ in 0..8 {
            crc = (crc << 1) ^ if crc & 128 != 0 { 7 } else { 0 };
        }
    }
    crc
}

fn compact(mut v: u64) -> u16 {
    let mut exp = 0;
    while v > 4095 && exp < 15 {
        v >>= 1;
        exp += 1;
    }
    if v > 4095 {
        0xffff
    } else {
        (exp << 12) | v as u16
    }
}

pub type Bars = [[u8; 14]; 4];
fn put<const N: usize>(row: &mut [u8; 14], offset: usize, bytes: [u8; N]) {
    for (i, b) in bytes.into_iter().enumerate() {
        row[offset + i] = b;
    }
}

fn optical(rt: &KernelRuntime, t: &Timing) -> Bars {
    // Reaching this point requires both suites, all four parity sizes, the
    // fault/IRQ controls and the measured watermark to have passed.
    let flags = 0x47fbu16
        | ((rt.spec_report().bsp_is_pcore as u16) << 2)
        | (((t.excluded == 0) as u16) << 11)
        | ((has_ibpb() as u16) << 12)
        | ((rt.verw_enabled() as u16) << 13)
        | ((rt.deadline_enabled() as u16) << 15);
    let mhz = (rt.timer_report().tsc_hz + 500_000) / 1_000_000;
    require(
        mhz > 0 && mhz <= 65535 && crc8(b"123456789") == 0xf4,
        "FATAL: V1L telemetry\n",
    );
    let mut bars = [[0; 14]; 4];
    put(&mut bars[0], 1, (mhz as u16).to_le_bytes());
    put(&mut bars[0], 3, flags.to_le_bytes());
    for (i, point) in t.points.iter().enumerate() {
        require(point.med <= u32::MAX as u64, "FATAL: V1L median overflow\n");
        put(
            &mut bars[(i + 1) / 3],
            1 + 4 * ((i + 1) % 3),
            (point.med as u32).to_le_bytes(),
        );
        put(
            &mut bars[2],
            1 + 2 * i,
            compact(point.med - point.min).to_le_bytes(),
        );
        put(
            &mut bars[3],
            1 + 2 * i,
            compact(point.max - point.med).to_le_bytes(),
        );
    }
    bars[2][11] = t.excluded;
    // Only one count fits on the wire. Report the smallest actual count
    // across all six series. Serial carries the exact per-series counts.
    bars[2][12] = t
        .points
        .iter()
        .fold(t.unforced.count, |k, s| k.min(s.count)) as u8;
    put(&mut bars[3], 11, compact(t.unforced.med).to_le_bytes());
    log_str("V1L_OPTICAL:");
    for (i, bar) in bars.iter_mut().enumerate() {
        bar[0] = [0xa1, 0xb2, 0xc3, 0xd4][i];
        bar[13] = crc8(bar.get(..13).unwrap());
        log_str([" A=", " B=", " C=", " D="][i]);
        for &byte in bar.iter() {
            for digit in [byte >> 4, byte & 15] {
                log_str(
                    [
                        "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "A", "B", "C", "D", "E",
                        "F",
                    ][digit as usize],
                );
            }
        }
    }
    log_str("\n");
    bars
}

#[inline(never)]
pub fn run(rt: &mut KernelRuntime, ticks: u64) -> Bars {
    log_str("V1L suite start\n");
    kstack_paint();
    let start = stamp();
    let mut arena = rt.take_v1l_arena().unwrap();
    require(
        rt.take_v1l_arena().is_none(),
        "FATAL: V1L arena duplicate\n",
    );
    let hv = rt.info().features.is_hypervisor;
    let budget = if hv { ticks.saturating_mul(8) } else { ticks };
    let mut t = Timing {
        points: [Stats::default(); 5],
        unforced: Stats::default(),
        k: if hv { 3 } else { 31 },
        hv,
        excluded: 0,
        fence: u64::MAX,
    };
    PUBLISHER.with(|p| {
        ATTEMPT.with(|slot| {
            functional(rt, p, slot, &mut arena, budget);
            SAMPLES.with(|s| {
                *s = Some(Samples {
                    values: [0; 31],
                    oracle: [0; 31],
                });
                timing(rt, p, slot, &mut arena, s.as_mut().unwrap(), &mut t, budget);
            });
        })
    });
    let elapsed = stamp().wrapping_sub(start);
    let depth = kstack_high_water();
    log_str("V1L_KSTACK_HWM: ");
    log_dec(depth);
    log_str("\nV1L_TCG suite_tsc=");
    log_dec(elapsed);
    log_str(" tsc_hz=");
    log_dec(rt.timer_report().tsc_hz);
    log_str(" hypervisor=");
    log_dec(hv as u64);
    log_str(" smi_excl=");
    log_dec(t.excluded as u64);
    log_str("\n");
    require(
        depth > 0 && depth <= 12288,
        "FATAL: V1L guarded stack watermark\n",
    );
    let bars = optical(rt, &t);
    log_str("V1L suite PASS\n");
    bars
}
