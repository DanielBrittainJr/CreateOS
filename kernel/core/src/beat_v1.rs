//! One grant and one publisher transaction span all chunks. Only clean,
//! parity-checked attempts may advance the active snapshot.
use crate::beat_v1_blobs::*;
use beat_pub::*;
use block_ir_v1::{exec_prog_v1, OpV1, RegionDesc};
use kernel_hal::{
    cpu::{halt_with_fatal, log_dec, log_hex, log_str},
    paging::{kstack_high_water, kstack_paint, USER_CODE_VA, USER_STACK_VA, V1_CTX_VA},
    types::KernelRuntime,
    KCell,
};
use validator::LiveSwapSlot;

type Table = [[i64; 8]; 8];
struct Workload {
    version: u64,
    digest: &'static [u8; 32],
    init: &'static Table,
    chunks: &'static [&'static [u8]],
    sha: &'static [[u32; 8]],
    ops: &'static [OpV1],
    ranges: &'static [(u16, u16)],
    exports: &'static [bool],
    reg: u8,
    rows: usize,
    cols: usize,
    inputs: &'static [u8],
    outputs: &'static [u8],
    ro: u16,
    rw: u16,
    obs: u16,
}

static SOURCE: Workload = Workload {
    version: 1,
    digest: &SOURCE_PROGRAM_DIGEST,
    init: &SOURCE_INIT_COLS,
    chunks: &SOURCE_CHUNK_BYTES,
    sha: &SOURCE_CHUNK_SHA,
    ops: &SOURCE_OPS,
    ranges: &SOURCE_CHUNK_RANGE,
    exports: &SOURCE_HAS_EXPORT,
    reg: SOURCE_EXPORT_REG,
    rows: SOURCE_NROWS,
    cols: SOURCE_NCOLS,
    inputs: &SOURCE_COL_RO_REGIONS,
    outputs: &SOURCE_COL_OUT_REGIONS,
    ro: SOURCE_RO_INPUT_MASK,
    rw: SOURCE_RW_MASK,
    obs: SOURCE_OBS_MASK,
};
static ORBIT: Workload = Workload {
    version: 2,
    digest: &ORBIT_PROGRAM_DIGEST,
    init: &ORBIT_INIT_COLS,
    chunks: &ORBIT_CHUNK_BYTES,
    sha: &ORBIT_CHUNK_SHA,
    ops: &ORBIT_OPS,
    ranges: &ORBIT_CHUNK_RANGE,
    exports: &ORBIT_HAS_EXPORT,
    reg: ORBIT_EXPORT_REG,
    rows: ORBIT_NROWS,
    cols: ORBIT_NCOLS,
    inputs: &ORBIT_COL_RO_REGIONS,
    outputs: &ORBIT_COL_OUT_REGIONS,
    ro: ORBIT_RO_INPUT_MASK,
    rw: ORBIT_RW_MASK,
    obs: ORBIT_OBS_MASK,
};
static OPT: Workload = Workload {
    version: 3,
    digest: &OPT_PROGRAM_DIGEST,
    init: &OPT_INIT_COLS,
    chunks: &OPT_CHUNK_BYTES,
    sha: &OPT_CHUNK_SHA,
    ops: &OPT_OPS,
    ranges: &OPT_CHUNK_RANGE,
    exports: &OPT_HAS_EXPORT,
    reg: OPT_EXPORT_REG,
    rows: OPT_NROWS,
    cols: OPT_NCOLS,
    inputs: &OPT_COL_RO_REGIONS,
    outputs: &OPT_COL_OUT_REGIONS,
    ro: OPT_RO_INPUT_MASK,
    rw: OPT_RW_MASK,
    obs: OPT_OBS_MASK,
};

struct AttemptScratch {
    base: Option<SnapView>,
    cap: Option<AttemptCap>,
    receipt: Option<AttemptReceipt>,
    cand: Table,
    scalar: i64,
    ir_mem: [i64; 128],
    ir_regs: [i64; 32],
    map: [u8; 16],
    outputs: [u8; 8],
}

static PUBLISHER: KCell<BeatPublisher> = KCell::new();
static ATTEMPT: KCell<AttemptScratch> = KCell::new();

#[derive(Copy, Clone, PartialEq, Eq)]
enum Case {
    Clean,
    Ro,
    Ctx,
    Interrupt,
    Tamper,
}

fn require(ok: bool, why: &str) {
    if !ok {
        halt_with_fatal(why);
    }
}

fn covers(w: &Workload, obs: u16) -> bool {
    let mut declared = 0;
    for &r in w.outputs {
        if r >= 16 || declared & (1 << r) != 0 {
            return false;
        }
        declared |= 1u16 << r;
    }
    declared & !obs == 0 && declared & !w.rw == 0
}

#[inline(never)]
fn v1_install_publisher(slot: &mut Option<BeatPublisher>, w: &Workload) {
    require(
        w.cols == w.outputs.len()
            && w.cols == w.inputs.len()
            && w.cols <= 8
            && w.cols > 0
            && w.rows <= 8
            && w.ro & w.rw == 0
            && w.reg == 31
            && covers(w, w.obs)
            && !covers(w, w.obs & !(1 << w.outputs[0])),
        "FATAL: V1 N-F2\n",
    );
    let mut end = 0;
    for (i, &(lo, hi)) in w.ranges.iter().enumerate() {
        require(
            lo == end && hi > lo && w.exports[i] == (i + 1 == w.chunks.len()),
            "FATAL: V1 range/export\n",
        );
        end = hi;
    }
    require(
        end as usize == w.ops.len()
            && w.chunks.len() == w.ranges.len()
            && w.sha.len() == w.chunks.len(),
        "FATAL: V1 shape\n",
    );
    // The locked factory returns a large Result by value. Keeping that
    // result live across one yield puts its return slot in HAL INIT_SPACE.
    kernel_hal::run_static_init(async {
        let mut a = PublisherAuthority::new().ok().unwrap();
        let result = a.create_publisher(0, *w.init, w.rows, w.cols, 0);
        let mut first = true;
        core::future::poll_fn(|_| {
            if core::mem::take(&mut first) {
                core::task::Poll::Pending
            } else {
                core::task::Poll::Ready(())
            }
        })
        .await;
        match result {
            Ok(p) => *slot = Some(p),
            Err(_) => halt_with_fatal("FATAL: V1 create publisher\n"),
        }
    });
}

#[inline(never)]
fn v1_begin(rt: &KernelRuntime, p: &mut BeatPublisher, s: &mut AttemptScratch, w: &Workload) {
    p.acquire_lock().ok().unwrap();
    s.base = p.read_active().ok();
    let base = s.base.as_ref().unwrap();
    let pf = rt.v1_grant_pfns();
    let desc = AttemptDescriptor {
        beat_id: base.version + 1,
        program_ver: w.version,
        program_digest: *w.digest,
        base_version: base.version,
        base_cursor: base.cursor,
        target_cursor: base.cursor + 1,
        expected_nrows: w.rows,
        grant: AttemptPageGrant {
            dom_id: 4,
            code_pfn: pf.code,
            ctx_pfn: pf.ctx,
            stack_pfn: pf.stack,
            scalar_out_pfn: pf.scalar,
            ro_in_pfns: pf.ro,
            rw_out_pfns: pf.rw,
            ro_in_count: w.ro.count_ones() as usize,
            rw_out_count: w.rw.count_ones() as usize,
            declared_out_count: w.cols,
        },
    };
    match p.begin_attempt(&desc) {
        Ok(BeginOutcome::Started {
            cap,
            base_version,
            base_cursor,
        }) if base_version == base.version && base_cursor == base.cursor => s.cap = Some(cap),
        _ => halt_with_fatal("FATAL: V1 begin\n"),
    }
    p.release_lock().ok().unwrap();
}

#[inline(never)]
fn v1_stage(rt: &mut KernelRuntime, s: &mut AttemptScratch, w: &Workload) {
    let cap = s.cap.as_mut().unwrap();
    s.ir_mem.fill(0);
    s.ir_regs.fill(0);
    for r in 0..16 {
        let mask = if w.ro & (1 << r) != 0 { w.ro } else { w.rw };
        s.map[r] = (mask & ((1u16 << r) - 1)).count_ones() as u8;
    }
    let base = s.base.as_ref().unwrap();
    for i in 0..w.cols {
        let r = w.inputs[i] as usize;
        if r != 255 {
            require(r < 16 && w.ro & (1 << r) != 0, "FATAL: V1 input region\n");
            rt.v1_write_inputs(cap, s.map[r] as usize, &base.cols[i]);
            for j in 0..w.rows {
                s.ir_mem[r * w.rows + j] = base.cols[i][j];
            }
        }
        s.outputs[i] = s.map[w.outputs[i] as usize];
    }
    rt.v1_map_attempt(cap, &s.map, w.ro, w.rw);
    require(
        cap.start_dispatch().is_ok(),
        "FATAL: V1 dispatch transition\n",
    );
}

static WRITE_RO: [u8; 16] = [
    0x4c, 0x8b, 0x89, 0, 0, 0, 0, 0x4d, 0x31, 0xc0, 0x4b, 0x89, 0x04, 0xc1, 0x0f, 0x0b,
];
static WRITE_CTX: [u8; 5] = [0x48, 0x89, 0x01, 0x0f, 0x0b];

#[derive(PartialEq, Eq)]
enum Admission {
    Invalid,
    WrongDigest,
    Staged,
}

#[inline(never)]
fn admit_and_stage(
    rt: &mut KernelRuntime,
    cap: &AttemptCap,
    bytes: &[u8],
    sha: &[u32; 8],
) -> Admission {
    let mut slot = LiveSwapSlot::new();
    if slot.try_admit_and_swap(bytes, 512, false).is_err() || slot.active_uses_avx2() {
        return Admission::Invalid;
    }
    if slot.active_sha256().words != *sha {
        return Admission::WrongDigest;
    }
    rt.v1_stage_chunk_sealed(cap, bytes, &slot);
    Admission::Staged
}

#[inline(never)]
fn reject_tamper(rt: &mut KernelRuntime, cap: &AttemptCap) {
    let mut bad = [0u8; SOURCE_CHUNK_BYTES[0].len()];
    for (i, b) in bad.iter_mut().enumerate() {
        *b = SOURCE.chunks[0][i];
    }
    bad[bad.len() - 2] = 0xc3;
    require(
        admit_and_stage(rt, cap, &bad, &SOURCE.sha[0]) == Admission::Invalid,
        "FATAL: V1 RET admitted\n",
    );
    rt.v1_require_scrubbed(cap);
    let mut digest = SOURCE.sha[0];
    digest[0] ^= 1;
    require(
        admit_and_stage(rt, cap, SOURCE.chunks[0], &digest) == Admission::WrongDigest,
        "FATAL: V1 bad SHA accepted\n",
    );
    rt.v1_require_scrubbed(cap);
}

// True means all chunks exited cleanly. An unexpected exit still takes
// the revoke/withhold path before the suite reports failure.
#[inline(never)]
fn v1_dispatch(
    rt: &mut KernelRuntime,
    s: &AttemptScratch,
    w: &Workload,
    case: Case,
    budget: u64,
) -> (bool, bool) {
    let cap = s.cap.as_ref().unwrap();
    if case == Case::Tamper {
        reject_tamper(rt, cap);
        return (false, true);
    }
    for (i, &normal) in w.chunks.iter().enumerate() {
        let bytes: &[u8] = match case {
            Case::Ro => &WRITE_RO,
            Case::Ctx => &WRITE_CTX,
            _ => normal,
        };
        // These two validator probes are deliberately outside the emitted program.
        let digest = match case {
            Case::Ro => sha256::sha256_bytes(&WRITE_RO).words,
            Case::Ctx => sha256::sha256_bytes(&WRITE_CTX).words,
            _ => w.sha[i],
        };
        if admit_and_stage(rt, cap, bytes, &digest) != Admission::Staged {
            log_str("V1 admission rejected\n");
            return (false, false);
        }
        let interrupt = case == Case::Interrupt && i == 1;
        let (t, _) = rt.v1_run_chunk(cap, w.rows as u64, if interrupt { 1 } else { budget });
        require(t.cs & 3 == 3, "FATAL: CPL0 V1 trap\n");
        let args = t.cs == 0x33 && t.rcx == V1_CTX_VA && t.rdx == w.rows as u64;
        let clean = args
            && t.vec == 6
            && t.err == 0
            && t.rip == USER_CODE_VA + bytes.len() as u64 - 2
            && t.user_rsp == USER_STACK_VA + 4088;
        if !clean || interrupt || matches!(case, Case::Ro | Case::Ctx) {
            log_str("V1 exit vec=");
            log_dec(t.vec);
            log_str(" err=");
            log_hex(t.err);
            log_str(" rip=");
            log_hex(t.rip);
            log_str(" cr2=");
            log_hex(t.cr2);
            log_str("\n");
            let expected = match case {
                Case::Ro => {
                    t.vec == 14
                        && t.err == 7
                        && t.cr2 == USER_CODE_VA + 0x8000
                        && t.rip == USER_CODE_VA + 10
                }
                Case::Ctx => {
                    t.vec == 14 && t.err == 7 && t.cr2 == V1_CTX_VA && t.rip == USER_CODE_VA
                }
                Case::Interrupt => {
                    interrupt
                        && t.vec == 64
                        && t.rip >= USER_CODE_VA
                        && t.rip < USER_CODE_VA + bytes.len() as u64
                }
                _ => false,
            };
            return (false, args && expected);
        }
        if case == Case::Interrupt && i == 0 {
            let mut written = false;
            for page in 0..w.rw.count_ones() as usize {
                for j in 0..w.rows {
                    written |= rt.v1_read_cell(cap, false, page, j) != 0;
                }
            }
            if !written {
                return (false, false);
            }
        }
    }
    (true, case == Case::Clean)
}

#[inline(never)]
fn v1_parity(rt: &KernelRuntime, s: &mut AttemptScratch, w: &Workload) -> bool {
    let regions = core::array::from_fn(|i| RegionDesc {
        offset: i * w.rows,
        len: w.rows,
    });
    let mem = s.ir_mem.get_mut(..16 * w.rows).unwrap();
    for &(lo, hi) in w.ranges {
        let chunk = w.ops.get(lo as usize..hi as usize).unwrap();
        let r = exec_prog_v1(chunk, &regions, mem, &mut s.ir_regs);
        if !r.ok || r.fuel_exhausted {
            return false;
        }
    }
    let cap = s.cap.as_ref().unwrap();
    for r in 0..16 {
        if (w.ro | w.rw) & (1 << r) != 0 {
            let ro = w.ro & (1 << r) != 0;
            for j in 0..8 {
                let expected = if j < w.rows { mem[r * w.rows + j] } else { 0 };
                if rt.v1_read_cell(cap, ro, s.map[r] as usize, j) != expected {
                    return false;
                }
            }
        }
    }
    for i in 0..w.cols {
        for j in 0..w.rows {
            if s.cand[i][j] != mem[w.outputs[i] as usize * w.rows + j] {
                return false;
            }
        }
    }
    s.scalar == s.ir_regs[w.reg as usize]
}

#[inline(never)]
fn collect(rt: &KernelRuntime, s: &mut AttemptScratch, w: &Workload) {
    (s.cand, s.scalar) = rt.v1_collect(s.cap.as_ref().unwrap(), &s.outputs, w.cols, w.rows);
}

#[inline(never)]
fn v1_collect_revoke(rt: &mut KernelRuntime, s: &mut AttemptScratch, w: &Workload, clean: bool) {
    let cap = s.cap.take().unwrap();
    rt.v1_unmap_and_scrub(&cap);
    s.receipt = match cap.complete_and_revoke(false, !clean, s.cand, w.rows, w.cols, s.scalar) {
        Ok(rcpt) => Some(rcpt),
        Err(_) => halt_with_fatal("FATAL: V1 revoke\n"),
    };
}

#[inline(never)]
fn v1_publish(p: &mut BeatPublisher, s: &mut AttemptScratch, w: &Workload, clean: bool) {
    p.acquire_lock().ok().unwrap();
    let receipt = s.receipt.as_mut().unwrap();
    let result = p.publish_or_withhold_attempt(receipt).ok().unwrap();
    let view = p.read_active().ok().unwrap();
    let base = s.base.as_ref().unwrap();
    let valid = match result {
        PublishOutcome::Published {
            slot,
            version,
            cursor,
        } => {
            clean
                && slot == view.slot
                && version == base.version + 1
                && cursor == base.cursor + 1
                && view.version == version
                && view.cursor == cursor
                && view.beat_id == version
                && view.program_ver == w.version
                && view.ncols == w.cols
                && view.nrows == w.rows
                && view.cols == s.cand
                && view.scalar_export == s.scalar
        }
        PublishOutcome::WithheldInterrupted => !clean && view == *base,
        _ => false,
    };
    require(
        valid && receipt.is_retired() && !p.has_active_attempt(),
        "FATAL: V1 atomic publication\n",
    );
    p.release_lock().ok().unwrap();
    s.receipt = None;
}

#[inline(never)]
fn attempt(
    rt: &mut KernelRuntime,
    p: &mut BeatPublisher,
    s: &mut AttemptScratch,
    w: &Workload,
    case: Case,
    ticks: u64,
) {
    v1_begin(rt, p, s, w);
    v1_stage(rt, s, w);
    let (clean, expected) = v1_dispatch(rt, s, w, case, ticks);
    collect(rt, s, w);
    let parity = !clean || v1_parity(rt, s, w);
    v1_collect_revoke(rt, s, w, clean && parity);
    v1_publish(p, s, w, clean && parity);
    require(parity && expected, "FATAL: V1 parity or unexpected trap\n");
}

#[inline(never)]
fn run_cases(
    rt: &mut KernelRuntime,
    slot: &mut Option<BeatPublisher>,
    s: &mut AttemptScratch,
    ticks: u64,
) {
    for (w, count, label) in [(&SOURCE, 3, "S1"), (&ORBIT, 2, "S2a"), (&OPT, 5, "S2b")] {
        v1_install_publisher(slot, w);
        let p = slot.as_mut().unwrap();
        for _ in 0..count {
            attempt(rt, p, s, w, Case::Clean, ticks);
        }
        require(
            p.committed_cursor() == count && p.committed_version() == count,
            "FATAL: V1 monotonicity\n",
        );
        log_str("V1 ");
        log_str(label);
        log_str(" PASS beats=");
        log_dec(count);
        log_str("\n");
    }
    let p = slot.as_mut().unwrap();
    for (case, label) in [
        (Case::Ro, "N-RO"),
        (Case::Ctx, "N-CTX"),
        (Case::Interrupt, "N-INT"),
    ] {
        attempt(rt, p, s, &OPT, case, ticks);
        log_str("V1 ");
        log_str(label);
        log_str(" WithheldInterrupted unchanged\n");
    }
    attempt(rt, p, s, &OPT, Case::Clean, ticks);
    require(
        p.committed_version() == 6 && p.committed_cursor() == 6,
        "FATAL: V1 retry\n",
    );
    log_str("V1 retry published once\n");
    v1_install_publisher(slot, &SOURCE);
    attempt(rt, slot.as_mut().unwrap(), s, &SOURCE, Case::Tamper, ticks);
    log_str("V1 N-TAMPER WithheldInterrupted unchanged\nV1 N-F2 PASS\n");
}

#[inline(never)]
pub fn run_step9_v1_ring3_suite(rt: &mut KernelRuntime, ticks: u64) {
    log_str("V1 suite start\n");
    kstack_paint();
    PUBLISHER.with(|p| {
        ATTEMPT.with(|a| {
            *a = Some(AttemptScratch {
                base: None,
                cap: None,
                receipt: None,
                cand: [[0; 8]; 8],
                scalar: 0,
                ir_mem: [0; 128],
                ir_regs: [0; 32],
                map: [0; 16],
                outputs: [0; 8],
            });
            run_cases(rt, p, a.as_mut().unwrap(), ticks);
        })
    });
    let depth = kstack_high_water();
    log_str("V1_KSTACK_HWM: ");
    log_dec(depth);
    log_str("\n");
    require(
        depth > 0 && depth <= 12288,
        "FATAL: V1 guarded stack watermark\n",
    );
    log_str("V1 suite PASS\n");
}
