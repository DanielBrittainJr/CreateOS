//! Step 10B plus a separate Stage 11a-0 OPT 8 phase measurement.
// Only the publisher owns the snapshot ranges. The arena is a separate IR oracle.
mod flagship;
mod soldier_data;
mod soldier_bytes;
mod soldiers;
pub(crate) mod live;
pub(crate) use soldiers::run_step12_soldiers_10k;
pub(super) mod apps;
mod app_data;
mod app_bytes;
mod row_g;
mod unified;
#[cfg(plant_v1l_freeze_mixed)]
mod typed;
#[cfg(plant_v1l_freeze_mixed)]
mod typed_bytes;
use crate::beat_v1_blobs::*;
use beat_pub_v2::*;
use block_ir_v1::{exec_prog_v1, OpV1, RegionDesc, MAX_PROG_OPS};
use kernel_hal::{
    cpu::{halt_with_fatal, has_ibpb, log_dec, log_hex, log_str, rdtsc_serialized, read_smi_count},
    paging::{
        guard_va, kstack_high_water, kstack_paint, region_va, USER_CODE_VA, USER_STACK_VA,
        V1_CTX_VA,
    },
    types::{KernelRuntime, V1LArena, V1LCacheError},
    KCell,
};

const SIZES: [usize; 4] = [8, 512, 1024, 4096];
const EMPTY: PageRange = PageRange {
    elem: ElemType::I64,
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
                lo == end
                    && hi > lo
                    && (hi - lo) as usize <= MAX_PROG_OPS
                    && w.exports[i] == (i + 1 == w.ranges.len()),
                "FATAL: V1L chunk shape\n",
            );
            end = hi;
        }
        require(end as usize == w.ops.len(), "FATAL: V1L missing IR\n");
        // The reference interpreter may split only straight-line IR. Never
        // cut through a branch or reset a loop's fuel at a slice boundary.
        require(
            !w.ops.iter().any(|op| matches!(op, OpV1::If { .. } | OpV1::Repeat { .. })),
            "FATAL: V1L parity needs straight-line IR\n",
        );
    }
}

fn block(h: PoolGeom, m: usize, n: usize) -> PageRange {
    PageRange {
        elem: ElemType::I64,
        base_pfn: u32::try_from(h.base_pfn + m as u64 * h.block_pages).ok().unwrap(),
        page_count: n.div_ceil(512).max(1) as u16,
    }
}

#[inline(never)]
fn new_empty(slot: &mut Option<PublisherV2>, h: PoolGeom) {
    *slot = PublisherV2::new(h,[0; MAX_SNAP_BLOCKS],0,[EMPTY; MAX_SNAP_BLOCKS],[0; MAX_SNAP_BLOCKS]).ok();
}

fn ingress(h: PoolGeom, base_version: u64, start: usize, count: usize, len: impl Fn(usize)->usize) -> AttemptDescriptorV2 {
    let b = h.base_pfn as u32 - 11;
    let mut rw = [EMPTY; MAX_RW_RANGES];
    let mut lens = [0; MAX_LOGICAL_REGIONS];
    for i in 0..count {
        let n = len(i);
        rw[i] = block(h,start+i,n);
        lens[i] = u16::try_from(n).ok().unwrap();
    }
    AttemptDescriptorV2 {
        carry: NO_CARRY, beat_id: base_version, base_version, program_ver: 0, program_digest: [0; 32],
        ro_mask: 0, rw_mask: (1u32 << count)-1,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L, code_pfn: b, stack_pfn: b+8, ctx_pfn: b+9, scalar_out_pfn: b+10,
            ro_in: [EMPTY; MAX_RO_RANGES], ro_in_count: 0, rw_out: rw, rw_out_count: count,
            declared_out_count: count, expected_nrows: 0, region_lens: lens,
        },
    }
}

#[inline(never)]
fn install(rt: &mut KernelRuntime, slot: &mut Option<PublisherV2>, w: &Program, n: usize) {
    let h = rt.v1l_pool_geometry();
    new_empty(slot,h);
    let d = ingress(h,0,0,4, |_| n);
    rt.v1l_install_inputs(slot.as_mut().unwrap(), d, |c,j| w.init[c][j & 7].wrapping_add(16 * (j >> 3) as i64));
    bind(rt, w);
}

#[inline(never)]
fn v1l_begin(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    key: ProgramKey,
    n: usize,
) {
    prepare_uniform(rt, p, slot, key, n);
    rt.v1l_map_attempt(p, slot.as_mut().unwrap());
}

// Release the descriptor temporaries before entering the HAL audit.
#[inline(never)]
fn prepare_uniform(
    rt: &KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    key: ProgramKey,
    n: usize,
) {
    let h = rt.v1l_pool_geometry();
    let mut rw = [EMPTY; MAX_RW_RANGES];
    let mut count = 0;
    for m in 0..V1L_BLOCKS {
        if p.block_owner(m) == Some(0) {
            rw[count] = block(h, m, n);
            count += 1;
            if count == 10 {
                break;
            }
        }
    }
    require(slot.is_none() && count == 10, "FATAL: V1L allocation\n");
    let b = h.base_pfn as u32 - V1L_CODE_SLOTS as u32 - 3;
    let d = AttemptDescriptorV2 {
        carry: NO_CARRY,
        beat_id: p.version() + 1,
        base_version: p.version(),
        program_ver: key.0,
        program_digest: key.1,
        ro_mask: 15,
        rw_mask: 0x3ff0,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L,
            code_pfn: b,
            stack_pfn: b + 8,
            ctx_pfn: b + 9,
            scalar_out_pfn: b + 10,
            ro_in: p.out(),
            ro_in_count: 4,
            rw_out: rw,
            rw_out_count: count,
            declared_out_count: 4,
            expected_nrows: n,
            region_lens: core::array::from_fn(|r| if r < 14 { n as u16 } else { 0 }),
        },
    };
    *slot = p.begin_attempt_v2(d).ok();
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Case {
    Clean,
    Ro,
    Ctx,
    GuardR,
    GuardW,
    Interrupt,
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

fn probe(case: Case) -> Option<(&'static [u8], u64, u64, u64)> {
    match case {
        Case::Ro => Some((WRITE_RO, 7, 10, region_va(0))),
        Case::Ctx => Some((WRITE_CTX, 7, 0, V1_CTX_VA)),
        Case::GuardR => Some((GUARD_R, 4, 7, guard_va(0))),
        Case::GuardW => Some((GUARD_W, 6, 7, guard_va(13))),
        _ => None,
    }
}

type ProgramKey = (u64, [u8; 32]);

#[inline(never)]
fn bind(rt: &mut KernelRuntime, w: &Program) {
    rt.v1l_uninstall_program();
    require(
        rt.v1l_install_program(w.version, *w.digest, w.chunks, w.sha).is_ok(),
        "FATAL: V1L program install\n",
    );
}

// A single-chunk diagnostic has its own program identity. It must never
// masquerade as OPT, even when using OPT's input data and grant geometry.
#[inline(never)]
fn bind_probe(rt: &mut KernelRuntime, bytes: &[u8]) -> ProgramKey {
    let sha = sha256::sha256_bytes(bytes).words;
    let digest = core::array::from_fn(|i| sha[i / 4].to_be_bytes()[i % 4]);
    rt.v1l_uninstall_program();
    require(
        rt.v1l_install_program(4, digest, &[bytes], &[sha]).is_ok(),
        "FATAL: V1L probe install\n",
    );
    (4, digest)
}

#[inline(never)]
fn reject_tamper(rt: &mut KernelRuntime) {
    rt.v1l_uninstall_program();
    let mut bad = [0u8; OPT_CHUNK_BYTES[0].len()];
    for (i, byte) in bad.iter_mut().enumerate() { *byte = OPT.chunks[0][i]; }
    bad[bad.len() - 2] = 0xc3;
    require(
        rt.v1l_install_program(OPT.version, *OPT.digest, &[&bad], &OPT.sha[..1])
            == Err(V1LCacheError::Invalid),
        "FATAL: V1L RET\n",
    );
    // A bad second digest also exercises rollback of a fully sealed first slot.
    let mut sha = OPT_CHUNK_SHA;
    sha[1][0] ^= 1;
    require(
        rt.v1l_install_program(OPT.version, *OPT.digest, OPT.chunks, &sha)
            == Err(V1LCacheError::WrongSha),
        "FATAL: V1L SHA\n",
    );
    log_str("V1L N-TAMPER-L RET+SHA rejected, rollback 8 CC/S_RO PASS\n");
}

#[inline(never)]
fn cache_controls(rt: &mut KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>) {
    let key = (OPT.version, *OPT.digest);
    reject_tamper(rt);
    v1l_begin(rt, p, slot, key, 8);
    require(
        rt.v1l_select_chunk(slot.as_ref().unwrap(), 0) == Err(V1LCacheError::Empty),
        "FATAL: V1L empty dispatch\n",
    );
    finish(rt, p, slot, false);
    log_str("V1L empty dispatch withheld PASS\n");

    bind(rt, &OPT);
    let mut wrong = key.1;
    wrong[0] ^= 1;
    for mismatch in [(key.0 + 1, key.1), (key.0, wrong)] {
        v1l_begin(rt, p, slot, mismatch, 8);
        require(
            rt.v1l_select_chunk(slot.as_ref().unwrap(), 0) == Err(V1LCacheError::Identity),
            "FATAL: V1L wrong program\n",
        );
        finish(rt, p, slot, false);
    }
    log_str("V1L digest and version mismatch withheld PASS\n");
    // Cross one real patrol boundary without a single Ring-3 entry.
    for i in 0..256 {
        v1l_begin(rt, p, slot, key, 8);
        let cap = slot.as_ref().unwrap();
        if i == 0 {
            require(
                rt.v1l_install_program(ORBIT.version, *ORBIT.digest, ORBIT.chunks, ORBIT.sha)
                    == Err(V1LCacheError::Linked),
                "FATAL: V1L linked install\n",
            );
        }
        require(
            rt.v1l_select_chunk(cap, OPT.chunks.len()) == Err(V1LCacheError::OutOfRange),
            "FATAL: V1L invalid index\n",
        );
        finish(rt, p, slot, false);
    }
    require(p.version() == 0 && p.free_blocks() == 44, "FATAL: V1L rejected attempts\n");
    log_str("V1L linked install refused, 256 out-of-range dispatches withheld PASS\n");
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
    let n = cap.grant().expected_nrows;
    let probe = probe(case);
    for (i, &normal) in w.chunks.iter().enumerate() {
        let bytes = probe.map_or(normal, |(b, ..)| b);
        if rt.v1l_select_chunk(cap, i).is_err() {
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
        // Bound the locked certifier's and interpreter's recursion on the
        // guarded stack. One memory image and register file span every part.
        // Flat ops have additive work. Retain the whole chunk overflow check.
        let mut work = 0u64;
        for part in chunk.chunks(16) {
            let res = exec_prog_v1(part, &regions, mem, &mut regs);
            if !res.ok || res.fuel_exhausted {
                return false;
            }
            let Some(total) = work.checked_add(res.cert.work_bound) else {
                return false;
            };
            work = total;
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
    let receipt = rt.v1l_finish(cap, clean);
    let result = p.commit_attempt_v2(receipt).ok().unwrap();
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
    let key = match probe(case) {
        Some((bytes, ..)) => bind_probe(rt, bytes),
        None => (w.version, *w.digest),
    };
    v1l_begin(rt, p, slot, key, n);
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
                    && p.free_blocks() == 40
                    && matches!(p.pin_active(), Err(PubErrV2::PinBusy))
                    && rt.v1l_initial_pin_matches(p, &pin, w.init, n)
                    && p.unpin(pin).is_ok()
                    && p.free_blocks() == 44,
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
    ] {
        if case == Case::Interrupt { bind(rt, &OPT); }
        require(
            attempt(rt, p, slot, arena, &OPT, 4096, case, budget).is_some(),
            "FATAL: V1L control timeout\n",
        );
        require(p.free_blocks() == 44, "FATAL: V1L candidate leaked\n");
        log_str("V1L ");
        log_str(label);
        if case == Case::Clean {
            require(p.version() == 4 && p.cursor() == 4, "FATAL: V1L retry\n");
            log_str(" published once\n");
        } else {
            log_str(" WithheldInterrupted unchanged\n");
        }
    }
    install(rt, publisher, &OPT, 8);
    cache_controls(rt, publisher.as_mut().unwrap(), slot);
}

// These short programs go through the resident cache, validator and normal
// deadline path. RCX and RDX are preserved for the host TCG trace.
const WRITE_REGS: &[u8] = &[
    0x4c, 0x8b, 0x89, 128, 0, 0, 0, // r9 = ctx.scalar_out_ptr
    0x4d, 0x31, 0xc0,               // r8 = 0
    0x49, 0xff, 0xc0,               // ++r8 (1..=32)
    0x4f, 0x89, 0x44, 0xc1, 8,      // regs[r8-1] = r8
    0x49, 0x83, 0xf8, 32, 0x75, 0xf2,
    0x4c, 0x89, 0xc0, 0x0f, 0x0b,   // rax = r8, ud2
];
const READ_REGS: &[u8] = &[
    0x4c, 0x8b, 0x89, 128, 0, 0, 0,
    0x49, 0xc7, 0xc0, 32, 0, 0, 0,
    0x48, 0x31, 0xc0,               // sum = 0
    0x4b, 0x03, 0x44, 0xc1, 8,      // sum += regs[r8-1]
    0x49, 0xff, 0xc8, 0x75, 0xf6,   // --r8, jnz
    0x49, 0x89, 1, 0x0f, 0x0b,      // scalar_export = sum, ud2
];
const FUEL: &[u8] = &[
    0x4c, 0x8b, 0x89, 128, 0, 0, 0,
    0x49, 0xc7, 0x41, 8, 1, 0, 0, 0, // fuel_exhausted = 1
    0x49, 0x8b, 0x41, 8, 0x0f, 0x0b,
];
const OVERSIZE: &[u8] = &[
    0x4c, 0x8b, 0x89, 128, 0, 0, 0,
    0x49, 0xc7, 0x81, 0x48, 1, 0, 0, 9, 0, 0, 0, // active_lens[7] = 9 > 8
    0x49, 0x8b, 0x81, 0x48, 1, 0, 0, 0x0f, 0x0b,
];

// Both ranges are filled to their *physical* end, including page padding.
// Use sparse outputs 9 and 15 to separate output ordinal from region ID.
const SHORTEN: &[u8] = &[
    0x4c, 0x8b, 0x49, 72,          // r9 = ctx.region_ptrs[9]
    0x4c, 0x8b, 0x51, 120,         // r10 = ctx.region_ptrs[15]
    0x4c, 0x8b, 0x99, 128, 0, 0, 0,
    0x49, 0xc7, 0xc0, 0, 2, 0, 0, // r8 = 512
    0x48, 0xc7, 0xc0, 55, 0, 0, 0,
    0x49, 0xff, 0xc8,
    0x4b, 0x89, 4, 0xc1,
    0x4b, 0x89, 4, 0xc2,
    0x4b, 0x89, 0x84, 0xc2, 0, 0x10, 0, 0,
    0x75, 0xeb,                    // jnz to dec r8
    0x49, 0xc7, 0x83, 0x58, 1, 0, 0, 0, 0, 0, 0, // active_lens[9] = 0
    0x49, 0xc7, 0x83, 0x88, 1, 0, 0, 5, 0, 0, 0, // active_lens[15] = 5
    0x49, 0x8b, 0x83, 0x88, 1, 0, 0, 0x0f, 0x0b,
];

fn run_probe(rt: &mut KernelRuntime, cap: &AttemptCapV2, i: usize, bytes: &[u8], budget: u64) {
    require(rt.v1l_select_chunk(cap, i).is_ok(), "FATAL: V1L probe selection\n");
    let n = cap.grant().expected_nrows as u64;
    let (t, _) = rt.v1l_run_chunk(cap, n, budget);
    require(
        t.vec == 6 && t.err == 0 && t.rip == USER_CODE_VA + bytes.len() as u64 - 2
            && t.cs == 0x33 && t.rcx == V1_CTX_VA && t.rdx == n && t.user_rsp == USER_STACK_VA + 4088,
        "FATAL: V1L probe exit\n",
    );
}

#[inline(never)]
fn register_probe(rt: &mut KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>, budget: u64) {
    let chunks = [WRITE_REGS, READ_REGS];
    let sha = chunks.map(|bytes| sha256::sha256_bytes(bytes).words);
    let identity: [u8; 64] = core::array::from_fn(|i| sha[i / 32][i / 4 % 8].to_be_bytes()[i % 4]);
    let hash = sha256::sha256_bytes(&identity).words;
    let digest = core::array::from_fn(|i| hash[i / 4].to_be_bytes()[i % 4]);
    rt.v1l_uninstall_program();
    require(rt.v1l_install_program(5, digest, &chunks, &sha).is_ok(), "FATAL: V1L W9 install\n");
    v1l_begin(rt, p, slot, (5, digest), 8);
    let cap = slot.as_ref().unwrap();
    require(rt.v1l_scalar_state_matches(cap, 0, &[0; 32]), "FATAL: V1L W9 map\n");
    run_probe(rt, cap, 0, WRITE_REGS, budget);
    run_probe(rt, cap, 1, READ_REGS, budget);
    let expected = core::array::from_fn(|i| (i+1) as i64);
    require(rt.v1l_scalar_state_matches(cap, 528, &expected), "FATAL: V1L W9 sum\n");
    finish(rt, p, slot, true);
    require(p.read_active().scalar == 528 && p.version() == 1, "FATAL: V1L W9 receipt\n");
    log_str("V1L W9 32 registers across 2 chunks scalar=528 PASS\n");
}

#[inline(never)]
fn withhold_probe(rt: &mut KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>,
    budget: u64, bytes: &[u8], reason: WithholdReasonV2) {
    let key = bind_probe(rt, bytes);
    let old = *p.read_active();
    v1l_begin(rt, p, slot, key, 8);
    run_probe(rt, slot.as_ref().unwrap(), 0, bytes, budget);
    let receipt = rt.v1l_finish(slot.take().unwrap(), true);
    require(
        receipt.fuel_exhausted() == (reason == WithholdReasonV2::FuelExhausted)
            && (reason != WithholdReasonV2::Fault || receipt.out_lens()[3] == 9)
            && p.commit_attempt_v2(receipt) == Ok(PublishOutcomeV2::Withheld(reason)),
        "FATAL: V1L probe was not withheld\n",
    );
    let now = p.read_active();
    require(
        now.version == old.version && now.cursor == old.cursor && now.scalar == old.scalar
            && now.nblocks == old.nblocks && now.blocks == old.blocks
            && now.out == old.out && now.lens == old.lens && p.free_blocks() == 44
            && (0..4).all(|j| rt.v1l_published_matches(p, j, &[0; 8], 1)),
        "FATAL: V1L withhold changed snapshot\n",
    );
}

const MIXED_LENS: [u32; 8] = [8, 64, 513, 0, 512, 1, 4095, 4096];

#[inline(never)]
fn mixed_install(rt: &mut KernelRuntime, publisher: &mut Option<PublisherV2>) {
    let h = rt.v1l_pool_geometry();
    new_empty(publisher,h);
    let d = ingress(h,0,0,MIXED_LENS.len(),|i| MIXED_LENS[i] as usize);
    rt.v1l_install_inputs(publisher.as_mut().unwrap(), d, |c, j| (10000 * (c + 1) + j) as i64);
}

#[inline(never)]
fn prepare_mixed(rt: &KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>, key: ProgramKey) {
    let h = rt.v1l_pool_geometry();
    let b = h.base_pfn as u32 - 11;
    let mut rw = [EMPTY; MAX_RW_RANGES];
    rw[0] = block(h, 8, 8);
    rw[1] = block(h, 9, 513);
    let d = AttemptDescriptorV2 {
        carry: NO_CARRY,
        beat_id: 1, base_version: 0, program_ver: key.0, program_digest: key.1,
        ro_mask: 0xff, rw_mask: 0x8200,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L, code_pfn: b, stack_pfn: b+8, ctx_pfn: b+9, scalar_out_pfn: b+10,
            ro_in: p.out(), ro_in_count: 8, rw_out: rw, rw_out_count: 2, declared_out_count: 2,
            expected_nrows: 0, region_lens: [8,64,513,0,512,1,4095,4096,0,8,0,0,0,0,0,513,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
        },
    };
    require(slot.is_none(), "FATAL: V1L mixed slot\n");
    *slot = p.begin_attempt_v2(d).ok();
}

#[inline(never)]
fn mixed_publish(rt: &mut KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>,
    arena: &mut V1LArena, budget: u64) {
    let key = bind_probe(rt, SHORTEN);
    prepare_mixed(rt, p, slot, key);
    rt.v1l_map_attempt(p, slot.as_mut().unwrap());
    let cap = slot.as_ref().unwrap();
    run_probe(rt, cap, 0, SHORTEN, budget);
    for (c, &n) in MIXED_LENS.iter().enumerate() {
        let rows = arena.cells().get_mut(..n as usize).unwrap();
        for (j, cell) in rows.iter_mut().enumerate() { *cell = (10000 * (c+1) + j) as i64; }
        require(rt.v1l_region_matches(cap, c, rows), "FATAL: V1L mixed inputs\n");
    }
    require(rt.v1l_candidate_filled(cap, 0, 55) && rt.v1l_candidate_filled(cap, 1, 55),
        "FATAL: V1L missing pre-clear sentinel\n");
    let receipt = rt.v1l_finish(slot.take().unwrap(), true);
    require(receipt.out_lens()[0] == 0 && receipt.out_lens()[1] == 5
        && p.commit_attempt_v2(receipt) == Ok(PublishOutcomeV2::Published),
        "FATAL: V1L shortened receipt\n");
    let v = p.read_active();
    require(v.nblocks == 2 && v.version == 1 && v.cursor == 1 && p.free_blocks() == 46
        && v.blocks[0] == 8 && v.blocks[1] == 9 && v.out[0].page_count == 1 && v.out[1].page_count == 1
        && v.lens[0] == 0 && v.lens[1] == 5 && rt.v1l_published_matches(p, 0, &[], 1)
        && rt.v1l_published_matches(p, 1, &[55; 5], 2), "FATAL: V1L C1 tails\n");
    log_str("V1L C1 mixed 8 RO, sentinel=55 x1536, lens=0/5, zero tails=512/1019 PASS\n");
}

#[inline(never)]
fn stale_reader(rt: &KernelRuntime, p: &mut PublisherV2) {
    let b = rt.v1l_pool_geometry().base_pfn as u32 - 11;
    let mut d = AttemptDescriptorV2 {
        carry: NO_CARRY,
        beat_id: 2, base_version: 1, program_ver: 4, program_digest: [0; 32],
        ro_mask: 0x8000, rw_mask: 0,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L, code_pfn: b, stack_pfn: b+8, ctx_pfn: b+9, scalar_out_pfn: b+10,
            ro_in: p.out(), ro_in_count: 1, rw_out: [EMPTY; MAX_RW_RANGES], rw_out_count: 0, declared_out_count: 0,
            expected_nrows: 0, region_lens: [0; MAX_LOGICAL_REGIONS],
        },
    };
    // A zero-row reader on the same physical page is valid. Only the length changes.
    let pending = p.begin_attempt_v2(d).ok().unwrap();
    require(p.abort_attempt(pending).is_ok(), "FATAL: V1L pending abort\n");
    let id = p.attempt_id();
    d.grant.region_lens[15] = 1;
    require(matches!(p.begin_attempt_v2(d), Err(PubErrV2::BlockBusy))
        && p.attempt_id() == id && p.version() == 1 && p.free_blocks() == 46,
        "FATAL: V1L stale reader\n");
    log_str("V1L zero-row reader accepted, one-row reader BlockBusy PASS\n");
}

// Beat 2 reads the shortened RO column in user mode. Copy each row to
// a separate scalar register and return their sum to the TCG observer.
const READ_FIVE: &[u8] = &[
    0x4c, 0x8b, 0x49, 120, 0x4c, 0x8b, 0x91, 128, 0, 0, 0, 0x48, 0x31, 0xc0,
    0x4d, 0x8b, 0x41,  0, 0x4d, 0x89, 0x42, 16, 0x4c, 0x01, 0xc0,
    0x4d, 0x8b, 0x41,  8, 0x4d, 0x89, 0x42, 24, 0x4c, 0x01, 0xc0,
    0x4d, 0x8b, 0x41, 16, 0x4d, 0x89, 0x42, 32, 0x4c, 0x01, 0xc0,
    0x4d, 0x8b, 0x41, 24, 0x4d, 0x89, 0x42, 40, 0x4c, 0x01, 0xc0,
    0x4d, 0x8b, 0x41, 32, 0x4d, 0x89, 0x42, 48, 0x4c, 0x01, 0xc0,
    0x49, 0x89, 0x02, 0x0f, 0x0b,
];

#[inline(never)]
fn prepare_reread(rt: &KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>, key: ProgramKey) {
    let b = rt.v1l_pool_geometry().base_pfn as u32 - 11;
    let mut d = AttemptDescriptorV2 {
        carry: NO_CARRY,
        beat_id: 2, base_version: 1, program_ver: key.0, program_digest: key.1,
        ro_mask: 0x8000, rw_mask: 0,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L, code_pfn: b, stack_pfn: b+8, ctx_pfn: b+9, scalar_out_pfn: b+10,
            ro_in: [EMPTY; MAX_RO_RANGES], ro_in_count: 1, rw_out: [EMPTY; MAX_RW_RANGES], rw_out_count: 0,
            declared_out_count: 0, expected_nrows: 5, region_lens: [0; MAX_LOGICAL_REGIONS],
        },
    };
    let a = p.read_active().out[1];
    let id = p.attempt_id();
    for n in [6, 513] {
        d.grant.region_lens[15] = n;
        d.grant.ro_in[0] = PageRange { elem: a.elem, base_pfn: a.base_pfn, page_count: if n == 6 { 1 } else { 2 } };
        require(matches!(p.begin_attempt_v2(d), Err(PubErrV2::BlockBusy))
            && p.attempt_id() == id && p.free_blocks() == 46, "FATAL: V1L Beat 2 overread\n");
    }
    d.grant.ro_in[0] = a;
    d.grant.region_lens[15] = 5;
    *slot = p.begin_attempt_v2(d).ok();
}

#[inline(never)]
fn reread(rt: &mut KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>, budget: u64) {
    let pin = p.pin_active().ok().unwrap();
    let key = bind_probe(rt, READ_FIVE);
    prepare_reread(rt, p, slot, key);
    rt.v1l_map_attempt(p, slot.as_mut().unwrap());
    let cap = slot.as_ref().unwrap();
    run_probe(rt, cap, 0, READ_FIVE, budget);
    let mut expected = [0; 32];
    expected[..5].fill(55);
    require(rt.v1l_region_matches(cap, 15, &[55; 5]) && rt.v1l_scalar_state_matches(cap, 275, &expected),
        "FATAL: V1L Beat 2 parity\n");
    let receipt = rt.v1l_finish(slot.take().unwrap(), true);
    require(p.commit_attempt_v2(receipt) == Ok(PublishOutcomeV2::Published)
        && p.version() == 2 && p.read_active().scalar == 275 && p.free_blocks() == 46
        && p.read_pinned(&pin).unwrap().out[1].page_count == 1
        && p.unpin(pin).is_ok() && p.free_blocks() == 48, "FATAL: V1L Beat 2 commit\n");
    log_str("V1L Beat 2 513->5 one page RO parity=5/5 scalar=275 BlockBusy 6/513 PASS\n");
}

#[inline(never)]
fn contracts(rt: &mut KernelRuntime, publisher: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>, arena: &mut V1LArena, budget: u64) {
    install(rt, publisher, &OPT, 8);
    let p = publisher.as_mut().unwrap();
    register_probe(rt, p, slot, budget);
    withhold_probe(rt, p, slot, budget, FUEL, WithholdReasonV2::FuelExhausted);
    log_str("V1L fuel=1 clean UD2 Withheld(FuelExhausted) unchanged PASS\n");
    withhold_probe(rt, p, slot, budget, OVERSIZE, WithholdReasonV2::Fault);
    log_str("V1L C2 length=9 capacity=8 Withheld(Fault) unchanged PASS\n");
    mixed_install(rt, publisher);
    let p = publisher.as_mut().unwrap();
    mixed_publish(rt, p, slot, arena, budget);
    stale_reader(rt, p);
    reread(rt, p, slot, budget);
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
// The profiler's live arrays and summary must not compete with the page-table
// audits for the guarded stack. Acquired once for the entire boot suite.
struct Measurements {
    timing: Timing,
    whole: Samples,
    phases: [[u64; 31]; 4],
}
static MEASUREMENTS: KCell<Measurements> = KCell::new();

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
    let key = bind_probe(rt, UD2);
    v1l_begin(rt, p, slot, key, 8);
    let cap = slot.as_ref().unwrap();
    // Two warmups total. Unforced samples immediately follow the forced series.
    for force in [true, false] {
        let mut warm = if force { 2 } else { 0 };
        let mut i = 0;
        let mut retries = 0;
        while i < t.k {
            require(
                rt.v1l_select_chunk(cap, 0).is_ok(),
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

// A-D complete before this pass. Keep the original attempt, dispatch and
// timing loops free of even a conditional timing hook. As in timing(), force
// one crossing per attempt, check parity before publishing, and exclude it.
#[inline(never)]
fn phase_attempt(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    arena: &mut V1LArena,
    budget: u64,
    fence: u64,
) -> Option<[u64; 4]> {
    // Subtract the calibrated back-to-back stamp cost once per interval.
    let span = |a: u64, b: u64| b.wrapping_sub(a).saturating_sub(fence);
    let start = stamp();
    v1l_begin(rt, p, slot, (OPT.version, *OPT.digest), 8);
    let mapped = stamp();
    let cap = slot.as_ref().unwrap();
    let (mut staging, mut execution) = (0u64, 0u64);
    for (i, &bytes) in OPT.chunks.iter().enumerate() {
        let before = stamp();
        if rt.v1l_select_chunk(cap, i).is_err() {
            finish(rt, p, slot, false);
            halt_with_fatal("FATAL: V1L phase admission\n");
        }
        let staged = stamp();
        let (trap, _) = rt.v1l_run_chunk(cap, 8, budget);
        let ran = stamp();
        staging = staging.saturating_add(span(before, staged));
        execution = execution.saturating_add(span(staged, ran));

        // Same clean and timer exits as dispatch(Clean). A timeout is only
        // retryable after withholding, checking the inputs and observing SMI.
        let end = USER_CODE_VA + bytes.len() as u64;
        if trap.cs == 0x33 && trap.vec == 64 && (USER_CODE_VA..end).contains(&trap.rip) {
            let valid = inputs_match(rt, cap, &OPT, arena);
            finish(rt, p, slot, false);
            require(valid, "FATAL: V1L timeout changed inputs\n");
            return None;
        }
        if trap.cs != 0x33
            || trap.rcx != V1_CTX_VA
            || trap.rdx != 8
            || trap.user_rsp != USER_STACK_VA + 4088
            || trap.vec != 6
            || trap.err != 0
            || trap.rip != end - 2
        {
            finish(rt, p, slot, false);
            halt_with_fatal("FATAL: V1L phase exit\n");
        }
    }
    let ok = parity(rt, cap, &OPT, arena);
    let before = stamp();
    finish(rt, p, slot, ok);
    let revoked = stamp();
    require(ok, "FATAL: V1L phase parity\n");
    Some([
        span(start, mapped),
        staging,
        execution,
        span(before, revoked),
    ])
}

#[inline(never)]
fn time_phases(
    rt: &mut KernelRuntime,
    publisher: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>,
    arena: &mut V1LArena,
    samples: &mut [[u64; 31]; 4],
    t: &Timing,
    budget: u64,
) -> [u8; 14] {
    require(OPT.chunks.len() == 2, "FATAL: V1L phase chunk count\n");
    install(rt, publisher, &OPT, 8);
    let p = publisher.as_mut().unwrap();
    let (mut warm, mut retries, mut k) = (2, 0, 0);
    while k < t.k {
        rt.v1l_force_ibpb_next();
        let smi = read_smi_count(t.hv);
        let sample = phase_attempt(rt, p, slot, arena, budget, t.fence);
        if smi != read_smi_count(t.hv) {
            // Same bound as discard(), with a separate counter for E.
            retries += 1;
            if retries > 2 * t.k {
                break;
            }
            continue;
        }
        let Some(values) = sample else {
            halt_with_fatal("FATAL: V1L timeout without SMI\n");
        };
        if warm > 0 {
            warm -= 1;
            continue;
        }
        for (series, value) in samples.iter_mut().zip(values) {
            series[k] = value;
        }
        k += 1;
    }
    let mut med = [0; 4];
    for (i, series) in samples.iter_mut().enumerate() {
        let point = stats(series, k);
        med[i] = point.med;
        log_str("V1L_PHASE ");
        log_str(["map", "stage", "exec", "revoke"][i]);
        print_stats(point);
        log_str(" smi_excl=");
        log_dec(retries as u64);
        log_str("\n");
    }
    phase_row(med, t.hv, retries != 0, k < t.k)
}

// E[0] = E5, E[1..9] = four LE u16 floor(median / unit), clamped
// to 65535. E[9..11] = exact LE u16 stack bytes (filled after the suite).
// E[11] bits 0..2 = L1d / 16 KiB, 3..7 = L2 / 256 KiB. Zero in either
// field means missing or not exactly encodable, never a rounded cache size.
// E[12] bits 0 HV, 1 any phase SMI, 2..5 map/stage/exec/revoke overflow,
// 6 unit (0 = 16 ticks, 1 = 256), 7 retry limit hit. E[13] = CRC-8/SMBUS.
fn phase_row(med: [u64; 4], hv: bool, excluded: bool, short: bool) -> [u8; 14] {
    let mut row = [0; 14];
    let wide = med.iter().any(|&v| v >> 4 > 65535);
    row[12] = hv as u8 | ((excluded as u8) << 1) | ((wide as u8) << 6) | ((short as u8) << 7);
    for (i, ticks) in med.into_iter().enumerate() {
        let scaled = ticks >> if wide { 8 } else { 4 };
        if scaled > 65535 {
            row[12] |= 1 << (2 + i);
        }
        put(
            &mut row,
            1 + 2 * i,
            (scaled.min(65535) as u16).to_le_bytes(),
        );
    }
    let (l1d, l2) = kernel_hal::cpu::cache_sizes_kib();
    if l1d % 16 == 0 && l1d / 16 <= 7 {
        row[11] = (l1d / 16) as u8;
    }
    if l2 % 256 == 0 && l2 / 256 <= 31 {
        row[11] |= ((l2 / 256) as u8) << 3;
    }
    log_str("V1L_CACHE l1d_kib=");
    log_dec(l1d);
    log_str(" l2_kib=");
    log_dec(l2);
    log_str("\n");
    row
}

pub(crate) fn crc8(data: &[u8]) -> u8 {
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

pub type Bars = [[u8; 14]; 7];
fn put<const N: usize>(row: &mut [u8; 14], offset: usize, bytes: [u8; N]) {
    for (i, b) in bytes.into_iter().enumerate() {
        row[offset + i] = b;
    }
}

fn optical(rt: &KernelRuntime, t: &Timing, phase: [u8; 14], flagships: [[u8; 14]; 2], depth: u16) -> Bars {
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
    let mut bars = [[0; 14]; 7];
    bars[4] = phase;
    bars[5] = flagships[0];
    bars[6] = flagships[1];
    put(&mut bars[4], 9, depth.to_le_bytes());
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
        bar[0] = [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0xe7][i];
        bar[13] = crc8(bar.get(..13).unwrap());
        log_str([" A=", " B=", " C=", " D=", " E=", " F=", " G="][i]);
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
    MEASUREMENTS.with(|storage| {
        let m = storage.get_or_insert_with(|| Measurements {
            timing: Timing {
                points: [Stats::default(); 5],
                unforced: Stats::default(),
                k: if hv { 3 } else { 31 },
                hv,
                excluded: 0,
                fence: u64::MAX,
            },
            whole: Samples {
                values: [0; 31],
                oracle: [0; 31],
            },
            phases: [[0; 31]; 4],
        });
        let t = &mut m.timing;
        let (phase, flagships) = PUBLISHER.with(|p| {
            ATTEMPT.with(|slot| {
                functional(rt, p, slot, &mut arena, budget);
                timing(rt, p, slot, &mut arena, &mut m.whole, t, budget);
                let phase = time_phases(rt, p, slot, &mut arena, &mut m.phases, t, budget);
                let flagships = flagship::run(rt, p, slot, &mut arena, &mut m.whole.values, t, budget);
                unified::exercise(rt,p,slot,budget);
                #[cfg(plant_v1l_freeze_mixed)]
                typed::exercise(rt,p,slot,budget);
                apps::exercise(rt,p,slot,budget,t.k);
                // Preserve the existing mixed snapshot for the inactive QMP walk.
                contracts(rt, p, slot, &mut arena, budget);
                (phase, flagships)
            })
        });
        rt.v1l_uninstall_program();
        log_str("V1L explicit uninstall 8 CC/S_RO PASS\n");
        let elapsed = stamp().wrapping_sub(start);
        let (sweeps, checks, audits) = rt.v1l_patrol_counts();
        require(sweeps > 0 && checks / V1L_CODE_SLOTS as u32 == sweeps && audits > 0,
            "FATAL: V1L patrol counters\n");
        log_str("V1L_PATROL_SUMMARY sweeps=");
        log_dec(sweeps as u64);
        log_str(" slot_checks=");
        log_dec(checks as u64);
        log_str(" slow_audits=");
        log_dec(audits as u64);
        log_str(" PASS\n");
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
            depth > 0 && depth <= 8600,
            "FATAL: V1L guarded stack watermark\n",
        );
        let bars = optical(rt, t, phase, flagships, depth as u16);
        log_str("V1L suite PASS\n");
        bars
    })
}
