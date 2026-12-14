//! Whole-beat measurements for the two generated V2 programs. Columns in the
//! independent reference occupy the existing parity arena, never pool storage.
use super::*;
use crate::beat_v1l_flagship_blobs::*;

const N: usize = 4096;
struct Plan {
    version: u64,
    digest: &'static [u8; 32],
    chunks: &'static [&'static [u8]],
    sha: &'static [[u32; 8]],
    lens: &'static [usize; 16],
    ro: u32,
    rw: u32,
    out: u32,
    feedback: &'static [u8],
    rows: usize,
    compact: Option<usize>,
}

static ENGINE: Plan = Plan {
    version: 11,
    digest: &CREATE_ENGINE_PROGRAM_DIGEST,
    chunks: &CREATE_ENGINE_CHUNK_BYTES,
    sha: &CREATE_ENGINE_CHUNK_SHA,
    lens: &CREATE_ENGINE_REGION_LENS,
    ro: CREATE_ENGINE_RO_INPUT_MASK as u32,
    rw: CREATE_ENGINE_RW_MASK as u32,
    out: CREATE_ENGINE_OUT_MASK as u32,
    feedback: &CREATE_ENGINE_FEEDBACK,
    rows: N,
    compact: Some(12),
};
static TIMELINE: Plan = Plan {
    version: 12,
    digest: &FASTCUT_PROGRAM_DIGEST,
    chunks: &FASTCUT_CHUNK_BYTES,
    sha: &FASTCUT_CHUNK_SHA,
    lens: &FASTCUT_REGION_LENS,
    ro: FASTCUT_RO_INPUT_MASK as u32,
    rw: FASTCUT_RW_MASK as u32,
    out: FASTCUT_OUT_MASK as u32,
    feedback: &FASTCUT_FEEDBACK,
    rows: 1024,
    compact: Some(9),
};
static INDEX: Plan = Plan {
    version: 13,
    digest: &HOSTILE_PROGRAM_DIGEST,
    chunks: &HOSTILE_CHUNK_BYTES,
    sha: &HOSTILE_CHUNK_SHA,
    lens: &HOSTILE_REGION_LENS,
    ro: HOSTILE_RO_INPUT_MASK as u32,
    rw: HOSTILE_RW_MASK as u32,
    out: HOSTILE_OUT_MASK as u32,
    feedback: &HOSTILE_FEEDBACK,
    rows: 6,
    compact: None,
};

#[derive(Copy, Clone, PartialEq, Eq)]
enum Work {
    Uniform,
    Sustained,
    Clustered,
    Empty,
    Hostile,
    Timeline,
    Playback,
}

impl Work {
    fn plan(self) -> &'static Plan {
        match self {
            Self::Timeline | Self::Playback => &TIMELINE,
            Self::Hostile => &INDEX,
            _ => &ENGINE,
        }
    }
    fn initial(self, c: usize, i: usize) -> i64 {
        let j = i as i64;
        match self {
            Self::Timeline | Self::Playback => match c {
                // 40 frames of dense clip starts. Leave work for every
                // subsequent frame through the bounded SMI retry window.
                0 if self == Self::Playback => {
                    if j < 960 {
                        j / 24
                    } else {
                        j - 920
                    }
                }
                0 => j / 64 % 8,
                1 => (j * 37 + 11) % 64,
                2 => (j * 7919) % 65536 + 1,
                _ => 0,
            },
            Self::Hostile => {
                if c == 0 {
                    [-1, 256, 4096, 4608, -513, i64::MIN][i]
                } else {
                    j + 37
                }
            }
            _ => match c {
                0 => {
                    (match self {
                        Self::Clustered => j % 8,
                        Self::Empty => 224 + j % 16,
                        _ => j % 16 * 16 + 8,
                    }) << 16
                }
                1 => {
                    (match self {
                        Self::Clustered => j % 11,
                        Self::Empty => 200 + j % 32,
                        _ => j / 16 % 16 * 16 + 8,
                    }) << 16
                }
                2 if self == Self::Sustained => (j % 17 - 8) * 256,
                2 => {
                    if self == Self::Clustered {
                        0
                    } else {
                        (j % 17 - 8) * 2048
                    }
                }
                3 if self == Self::Sustained => (j % 13 - 6) * 512,
                3 => {
                    if self == Self::Clustered {
                        0
                    } else {
                        (j % 13 - 6) * 4096
                    }
                }
                _ if self == Self::Sustained && j % 13 < 3 => 0,
                _ => {
                    if self == Self::Uniform {
                        j % 13 - 1
                    } else {
                        100
                    }
                }
            },
        }
    }
}

// The two steady layouts publish their input columns first. Do not reload the
// executable when changing only the initial distribution of the engine.
#[inline(never)]
fn load(rt: &mut KernelRuntime, w: &Plan) {
    let inputs = w.ro.count_ones() as usize;
    let outputs = w.out.count_ones() as usize;
    require(
        w.ro as u32 == (1u32 << inputs) - 1
            && w.out as u32 == ((1u32 << outputs) - 1) << inputs
            && w.rw as u32 == ((1u32 << w.rw.count_ones()) - 1) << inputs
            && (w.compact.is_none()
                || (w.feedback.len() == inputs
                    && w.chunks.len() == 6
                    && w.feedback.iter().enumerate().all(|(r, &id)| {
                        id as usize == inputs + r && w.lens[r] == w.lens[inputs + r]
                    }))),
        "FATAL: V1L flagship layout\n",
    );
    rt.v1l_uninstall_program();
    require(
        rt.v1l_install_program(w.version, *w.digest, w.chunks, w.sha)
            .is_ok(),
        "FATAL: V1L flagship install\n",
    );
}

#[inline(never)]
fn seed(rt: &mut KernelRuntime, publisher: &mut Option<PublisherV2>, a: &mut [i64], work: Work) {
    let w = work.plan();
    let h = rt.v1l_pool_geometry();
    let n = w.ro.count_ones() as usize;
    for c in 0..n {
        let len = w.lens[c];
        for i in 0..len {
            a[c * N + i] = work.initial(c, i);
        }
    }
    new_empty(publisher,h);
    let d = ingress(h,0,0,n,|c| w.lens[c]);
    rt.v1l_install_inputs(publisher.as_mut().unwrap(), d, |c, i| work.initial(c, i));
}

#[inline(never)]
fn begin(
    rt: &KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    w: &Plan,
    base: u64,
) -> Result<(), PubErrV2> {
    let h = rt.v1l_pool_geometry();
    let b = h.base_pfn as u32 - 11;
    let inputs = w.ro.count_ones() as usize;
    let writes = w.rw.count_ones() as usize;
    let mut rw = [EMPTY; MAX_RW_RANGES];
    let mut j = 0;
    for m in 0..V1L_BLOCKS {
        if p.block_owner(m) == Some(0) {
            rw[j] = block(h, m, w.lens[inputs + j]);
            j += 1;
            if j == writes {
                break;
            }
        }
    }
    require(
        j == writes && slot.is_none(),
        "FATAL: V1L flagship allocation\n",
    );
    // ro_in_count restricts this to the live feedback prefix of the snapshot.
    let d = AttemptDescriptorV2 {
        carry: NO_CARRY,
        beat_id: p.version() + 1,
        base_version: base,
        program_ver: w.version,
        program_digest: *w.digest,
        ro_mask: w.ro,
        rw_mask: w.rw,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L,
            code_pfn: b,
            stack_pfn: b + 8,
            ctx_pfn: b + 9,
            scalar_out_pfn: b + 10,
            ro_in: p.out(),
            ro_in_count: inputs,
            rw_out: rw,
            rw_out_count: writes,
            declared_out_count: w.out.count_ones() as usize,
            expected_nrows: w.rows,
            region_lens: core::array::from_fn(|r| w.lens.get(r).copied().unwrap_or(0) as u16),
        },
    };
    *slot = Some(p.begin_attempt_v2(d)?);
    Ok(())
}

// Independent integer recurrence. Count bins, turn counts into starts, and
// allocate positions in source order. No accumulator lives on the kernel stack.
#[inline(never)]
fn model(a: &mut [i64], work: Work, version: u64) -> usize {
    let w = work.plan();
    let inputs = w.ro.count_ones() as usize;
    if version != 0 {
        for (r, &out) in w.feedback.iter().enumerate() {
            let from = out as usize * N;
            for i in 0..w.lens[r] {
                a[r * N + i] = a[from + i];
            }
        }
    }
    for r in inputs..inputs + w.rw.count_ones() as usize {
        a.get_mut(r * N..r * N + w.lens[r]).unwrap().fill(0);
    }
    if work == Work::Hostile {
        for i in 0..256 {
            a[2 * N + i] = a[N + i];
        }
        a.get_mut(3 * N..3 * N + 9).unwrap().fill(-1);
        a.get_mut(5 * N..6 * N).unwrap().fill(-41);
        return 0;
    }
    let mut visible = 0;
    let timeline = matches!(work, Work::Timeline | Work::Playback);
    let (bins, sorted) = if timeline { (32, 8) } else { (256, 11) };
    if timeline {
        for r in 0..3 {
            for i in 0..w.lens[r] {
                a[(r + 4) * N + i] = a[r * N + i];
            }
        }
        a[7 * N] = a[3 * N] + 1;
    }
    for i in 0..w.rows {
        let bin = if timeline {
            let track = a[N + i] as usize;
            let local = a[3 * N] - a[i];
            if (0..4).contains(&local) {
                let gain = a[2 * N + 4 * i + local as usize];
                a[9 * N + visible] = i as i64;
                visible += 1;
                a[10 * N + track] += gain;
                a[11 * N + track] += gain * gain / 65536;
            }
            track % 32
        } else {
            let x = (a[i] + a[2 * N + i]).rem_euclid(256 * 65536);
            let y = (a[N + i] + a[3 * N + i]).rem_euclid(256 * 65536);
            let hp = (a[4 * N + i] - 1).max(0);
            a[5 * N + i] = x;
            a[6 * N + i] = y;
            a[7 * N + i] = (a[2 * N + i] * 255).div_euclid(256);
            a[8 * N + i] = (a[3 * N + i] * 255).div_euclid(256);
            a[9 * N + i] = hp;
            if hp > 0 && x < 192 * 65536 && y < 160 * 65536 {
                a[12 * N + visible] = i as i64;
                visible += 1;
            }
            let cell = (x / 1048576 + 16 * (y / 1048576)) as usize;
            require(
                work != Work::Clustered || cell == 0,
                "FATAL: V1L pileup escaped\n",
            );
            require(
                work != Work::Sustained || cell == i % 256,
                "FATAL: nonuniform timed grid\n",
            );
            cell
        };
        a[14 * N + bin] += 1;
        a[15 * N + i] = bin as i64;
    }
    let mut offset = 0;
    for bin in 0..bins {
        let count = a[14 * N + bin];
        if !timeline {
            a[10 * N + bin] = offset;
        }
        a[14 * N + bin] = offset;
        offset += count;
    }
    require(offset == w.rows as i64, "FATAL: V1L histogram\n");
    for i in 0..w.rows {
        let cursor = 14 * N + a[15 * N + i] as usize;
        let dest = a[cursor] as usize;
        a[sorted * N + dest] = i as i64;
        a[cursor] += 1;
    }
    require(
        (work != Work::Empty || visible == 0) && (work != Work::Clustered || visible == N),
        "FATAL: V1L frustum\n",
    );
    visible
}

#[inline(never)]
fn check_snapshot(rt: &KernelRuntime, p: &PublisherV2, w: &Plan, a: &[i64], count: usize) {
    let v = p.read_active();
    let outputs = w.out.count_ones() as usize;
    require(
        v.nblocks as usize == outputs
            && v.cursor == v.version
            && v.scalar == count as i64
            && p.free_blocks() == V1L_BLOCKS - outputs,
        "FATAL: V1L flagship ownership\n",
    );
    for j in 0..outputs {
        let r = w.ro.count_ones() as usize + j;
        let n = if Some(r) == w.compact {
            count
        } else {
            w.lens[r]
        };
        // Check all originally granted pages, including complete dropped pages.
        let pages = w.lens[r].div_ceil(512).max(1) as u16;
        require(
            v.lens[j] as usize == n
                && rt.v1l_published_matches(p, j, a.get(r * N..r * N + n).unwrap(), pages),
            "FATAL: V1L flagship published data or C1\n",
        );
    }
}

#[inline(never)]
fn rollback(
    rt: &KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    a: &[i64],
    count: usize,
) {
    let before = *p.read_active();
    let owners: [_; V1L_BLOCKS] = core::array::from_fn(|m| p.block_owner(m));
    let id = p.attempt_id();
    require(
        p.free_blocks() == 40
            && matches!(
                begin(rt, p, slot, &TIMELINE, before.version - 1),
                Err(PubErrV2::BaseMismatch)
            ),
        "FATAL: FastCut stale revision accepted\n",
    );
    let v = p.read_active();
    require(
        slot.is_none()
            && id == p.attempt_id()
            && v.version == before.version
            && v.cursor == before.cursor
            && v.nblocks == before.nblocks
            && v.blocks == before.blocks
            && v.out == before.out
            && v.scalar == before.scalar
            && v.lens == before.lens
            && (0..V1L_BLOCKS).all(|m| p.block_owner(m) == owners[m]),
        "FATAL: FastCut stale revision modified snapshot\n",
    );
    check_snapshot(rt, p, &TIMELINE, a, count);
    log_str("V1L FastCut BaseMismatch unchanged snapshot + owners free=40 leaked=0 PASS\n");
}

#[inline(never)]
fn check_empty(rt: &KernelRuntime, p: &mut PublisherV2) {
    let b = rt.v1l_pool_geometry().base_pfn as u32 - 11;
    let v = p.read_active();
    require(
        v.lens[7] == 0 && rt.v1l_published_matches(p, 7, &[], 8),
        "FATAL: empty draw tail\n",
    );
    let mut ro = [EMPTY; MAX_RO_RANGES];
    ro[0] = v.out[7];
    let mut d = AttemptDescriptorV2 {
        carry: NO_CARRY,
        beat_id: 2,
        base_version: v.version,
        program_ver: 11,
        program_digest: CREATE_ENGINE_PROGRAM_DIGEST,
        ro_mask: 1,
        rw_mask: 0,
        grant: AttemptPageGrantV2 {
            dom_id: DOM_V1L,
            code_pfn: b,
            stack_pfn: b + 8,
            ctx_pfn: b + 9,
            scalar_out_pfn: b + 10,
            ro_in: ro,
            ro_in_count: 1,
            rw_out: [EMPTY; MAX_RW_RANGES],
            rw_out_count: 0,
            declared_out_count: 0,
            expected_nrows: 0,
            region_lens: [0; MAX_LOGICAL_REGIONS],
        },
    };
    let twin = p.begin_attempt_v2(d).ok().unwrap();
    require(p.abort_attempt(twin).is_ok(), "FATAL: empty reader abort\n");
    let id = p.attempt_id();
    d.grant.region_lens[0] = 1;
    require(
        matches!(p.begin_attempt_v2(d), Err(PubErrV2::BlockBusy))
            && p.attempt_id() == id
            && p.free_blocks() == 40,
        "FATAL: draw stale reader\n",
    );
    log_str("V1L CreateEngine one-shot empty-frustum draw lens=0 C1=4096 empty reader OK one row BlockBusy PASS\n");
}

// Keep descriptor copies and receipts off the stack during map and dispatch.
#[inline(never)]
fn complete(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    clean: bool,
) {
    let receipt = rt.v1l_finish(slot.take().unwrap(), clean);
    let expected = if clean {
        PublishOutcomeV2::Published
    } else {
        PublishOutcomeV2::Withheld(WithholdReasonV2::Interrupted)
    };
    require(
        p.commit_attempt_v2(receipt) == Ok(expected),
        "FATAL: V1L flagship commit\n",
    );
}

#[inline(never)]
fn compare(rt: &KernelRuntime, cap: &AttemptCapV2, w: &Plan, a: &[i64], count: usize) -> bool {
    let mut regs = [0; 32];
    regs[0] = count as i64;
    rt.v1l_scalar_state_matches(cap, count as i64, &regs)
        && (0..(w.ro | w.out).count_ones() as usize)
            .all(|r| rt.v1l_region_matches(cap, r, a.get(r * N..r * N + w.lens[r]).unwrap()))
}

#[inline(never)]
fn execute(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    w: &Plan,
    a: &[i64],
    count: usize,
    budget: u64,
) -> Option<u64> {
    require(
        begin(rt, p, slot, w, p.version()).is_ok(),
        "FATAL: V1L flagship grant\n",
    );
    rt.v1l_map_attempt(p, slot.as_mut().unwrap());
    let cap = slot.as_ref().unwrap();
    for (i, bytes) in w.chunks.iter().enumerate() {
        require(
            rt.v1l_select_chunk(cap, i).is_ok(),
            "FATAL: V1L flagship stage\n",
        );
        let (trap, _) = rt.v1l_run_chunk(cap, w.rows as u64, budget);
        if trap.vec == 64
            && trap.cs == 0x33
            && trap.err == 0
            && (USER_CODE_VA..USER_CODE_VA + bytes.len() as u64).contains(&trap.rip)
        {
            complete(rt, p, slot, false);
            return None;
        }
        require(
            trap.cs == 0x33
                && trap.vec == 6
                && trap.err == 0
                && trap.rcx == V1_CTX_VA
                && trap.rdx == w.rows as u64
                && trap.user_rsp == USER_STACK_VA + 4088
                && trap.rip == USER_CODE_VA + bytes.len() as u64 - 2,
            "FATAL: V1L flagship exit\n",
        );
    }
    let start = stamp();
    let ok = compare(rt, cap, w, a, count);
    let oracle = stamp().wrapping_sub(start);
    complete(rt, p, slot, ok);
    require(ok, "FATAL: V1L flagship parity\n");
    Some(oracle)
}

#[derive(Default, Copy, Clone)]
struct Series {
    med: u64,
    max: u64,
    excluded: usize,
    second: u64,
    max_index: usize,
    checks: u32,
    slow: u32,
    max_patrol: bool,
    max_slow: bool,
    ratio: Option<u64>,
}

#[inline(never)]
fn series(
    rt: &mut KernelRuntime,
    publisher: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>,
    a: &mut [i64],
    samples: &mut [u64; 31],
    timing: &Timing,
    budget: u64,
    work: Work,
) -> Series {
    let w = work.plan();
    seed(rt, publisher, a, work);
    let p = publisher.as_mut().unwrap();
    let timed = matches!(work, Work::Sustained | Work::Clustered | Work::Playback);
    let mut kept = 0;
    let mut excluded = 0;
    let mut warm = timed;
    let mut result_series = Series::default();
    // The counters cover the whole series (warmup, retries and SMI exclusions
    // included). References, program installation and printing are outside.
    let (_, checks, slow) = rt.v1l_patrol_counts();
    let perf = if work == Work::Clustered { kernel_hal::cpu::perf_counters() } else { None };
    // Canonical reference cases are separate initial snapshots, with the same
    // cached code. Timed samples never include a reset or an empty playhead.
    loop {
        let version = p.version();
        let count = model(a, work, version);
        let clean_ticks = loop {
            let (_, prev_checks, prev_slow) = rt.v1l_patrol_counts();
            rt.v1l_force_ibpb_next();
            let smi = read_smi_count(timing.hv);
            let start = stamp();
            let result = execute(rt, p, slot, w, a, count, budget);
            let elapsed = stamp().wrapping_sub(start);
            let changed = smi != read_smi_count(timing.hv);
            if changed {
                excluded += 1;
                require(excluded <= 2 * timing.k, "FATAL: V1L flagship SMI limit\n");
            }
            if let Some(oracle) = result {
                require(
                    p.version() == version + 1 && elapsed > oracle + timing.fence,
                    "FATAL: V1L flagship timing\n",
                );
                check_snapshot(rt, p, w, a, count);
                break if changed {
                    None
                } else {
                    let ticks = elapsed - oracle - timing.fence;
                    // Capture the event flags before sorting destroys beat order.
                    if timed && !warm && (kept == 0 || ticks > result_series.max) {
                        let (_, now_checks, now_slow) = rt.v1l_patrol_counts();
                        result_series.max = ticks;
                        result_series.max_index = kept;
                        result_series.max_patrol = now_checks != prev_checks;
                        result_series.max_slow = now_slow != prev_slow;
                    }
                    Some(ticks)
                };
            }
            // An interrupted candidate was withheld, so retry this exact input.
            require(
                changed
                    && p.version() == version
                    && p.free_blocks() + p.nblocks() as usize == V1L_BLOCKS,
                "FATAL: V1L flagship timeout\n",
            );
        };
        if work == Work::Uniform {
            if p.version() < 3 {
                continue;
            }
            log_str("V1L CreateEngine reference 3 beats parity+C1 PASS\n");
            return Series::default();
        }
        if work == Work::Timeline {
            if p.version() < 12 {
                continue;
            }
            require(count == 0, "FATAL: FastCut empty playhead\n");
            log_str("V1L FastCut reference 12 beats all keys and empty C1 PASS\n");
            return Series::default();
        }
        if !timed {
            if work == Work::Empty {
                check_empty(rt, p);
            } else {
                log_str("V1L one-shot hostile six indices fetch=-1 gather=0 table+slots intact PASS\n");
            }
            return Series::default();
        }
        require(count > 0, "FATAL: V1L empty timing input\n");
        if work == Work::Playback && version == 0 {
            rollback(rt, p, slot, a, count);
        }
        if warm {
            warm = false;
        } else if let Some(ticks) = clean_ticks {
            if kept < timing.k {
                samples[kept] = ticks;
                kept += 1;
            }
        }
        if kept == timing.k {
            break;
        }
    }
    if perf.is_some() {
        result_series.ratio = row_g::ratio(perf, kernel_hal::cpu::perf_counters());
    }
    let (_, end_checks, end_slow) = rt.v1l_patrol_counts();
    result_series.checks = end_checks.wrapping_sub(checks);
    result_series.slow = end_slow.wrapping_sub(slow);
    let s = stats(samples, kept);
    require(s.max == result_series.max && kept >= 2, "FATAL: V1L sample order\n");
    result_series.second = samples[kept - 2];
    result_series.med = s.med;
    result_series.excluded = excluded;
    log_str("V1L_FLAGSHIP ");
    log_str(match work {
        Work::Sustained => "ce_uniform",
        Work::Clustered => "ce_clustered",
        _ => "fc_steady",
    });
    print_stats(s);
    log_str(" smi_excl=");
    log_dec(excluded as u64);
    log_str(" beats=");
    log_dec(p.version());
    log_str(" final_rows=");
    log_dec(p.read_active().scalar as u64);
    log_str(" parity+C1 PASS\n");
    log_str("V1L_SERIES second=");
    log_dec(result_series.second);
    log_str(" max_index=");
    log_dec(result_series.max_index as u64);
    log_str(" slot_checks=");
    log_dec(result_series.checks as u64);
    log_str(" slow_audits=");
    log_dec(result_series.slow as u64);
    log_str(" max_patrol=");
    log_dec(result_series.max_patrol as u64);
    log_str(" max_slow=");
    log_dec(result_series.max_slow as u64);
    log_str(" ratio_milli=");
    log_dec(result_series.ratio.unwrap_or(0));
    log_str(" aperf_avail=");
    log_dec(result_series.ratio.is_some() as u64);
    log_str("\n");
    result_series
}

// F6 | six 14-bit fields (13-bit magnitude, one explicit overflow bit),
// four bits of exclusion count (15 means >=15), pass mask, SMI bit, scale,
// CRC-8. Field bits are little-endian. Truncation always rounds down.
fn row(series: &[Series; 3], passed: u8) -> [u8; 14] {
    let worst = series.iter().map(|s| s.max).max().unwrap();
    let mut scale = 0;
    while scale < 3 && worst >> (4 + 2 * scale) > 8191 {
        scale += 1;
    }
    let mut row = [0; 14];
    let mut excluded = 0;
    for (i, s) in series.iter().enumerate() {
        excluded += s.excluded;
        for (j, ticks) in [s.med, s.max].into_iter().enumerate() {
            let q = ticks >> (4 + 2 * scale);
            let word = if q > 8191 { 0x3fff } else { q as u16 };
            for bit in 0..14 {
                let n = (2 * i + j) * 14 + bit;
                row[1 + n / 8] |= (((word >> bit) & 1) as u8) << (n % 8);
            }
        }
    }
    row[11] |= (excluded.min(15) as u8) << 4;
    row[12] = passed | (((excluded != 0) as u8) << 5) | (scale << 6);
    log_str("V1L_FLAGSHIP flags=");
    log_dec(passed as u64);
    log_str(" smi_excl=");
    log_dec(excluded as u64);
    log_str(" unit=");
    log_dec(16u64 << (2 * scale));
    log_str("\n");
    row
}

#[inline(never)]
pub(super) fn run(
    rt: &mut KernelRuntime,
    publisher: &mut Option<PublisherV2>,
    slot: &mut Option<AttemptCapV2>,
    arena: &mut V1LArena,
    samples: &mut [u64; 31],
    timing: &Timing,
    budget: u64,
) -> [[u8; 14]; 2] {
    let a = arena.cells();
    load(rt, &ENGINE);
    series(
        rt,
        publisher,
        slot,
        a,
        samples,
        timing,
        budget,
        Work::Uniform,
    );
    let u = series(
        rt,
        publisher,
        slot,
        a,
        samples,
        timing,
        budget,
        Work::Sustained,
    );
    let mut passed = 1;
    let c = series(
        rt,
        publisher,
        slot,
        a,
        samples,
        timing,
        budget,
        Work::Clustered,
    );
    passed |= 2;
    series(rt, publisher, slot, a, samples, timing, budget, Work::Empty);
    load(rt, &INDEX);
    series(
        rt,
        publisher,
        slot,
        a,
        samples,
        timing,
        budget,
        Work::Hostile,
    );
    passed |= 4;
    load(rt, &TIMELINE);
    series(
        rt,
        publisher,
        slot,
        a,
        samples,
        timing,
        budget,
        Work::Timeline,
    );
    let f = series(
        rt,
        publisher,
        slot,
        a,
        samples,
        timing,
        budget,
        Work::Playback,
    );
    // The timeline returns only after the stale-base control and subsequent
    // successful publications have both passed.
    passed |= 8 | 16;
    let row_f = row(&[u, c, f], passed);
    let scale = row_f[12] >> 6;
    let (ticks, n) = rt.v1l_patrol_median();
    let truncated = rt.v1l_patrol_counts().1 as usize > n;
    log_str("V1L_PATROL_TIMING median=");
    log_dec(ticks);
    log_str(" n=");
    log_dec(n as u64);
    log_str(" truncated=");
    log_dec(truncated as u64);
    log_str("\n");
    let row_g = row_g::RowG {
        second: c.second >> (4 + 2*scale),
        max_index: c.max_index as u64,
        slot_checks: c.checks as u64,
        slow_audits: c.slow as u64,
        patrol_q: ticks >> 4,
        ratio_milli: c.ratio.unwrap_or(0),
        passed: passed as u64,
        aperf_avail: c.ratio.is_some() as u64,
        serial_dead: kernel_hal::cpu::serial_dead() as u64,
        max_patrol: c.max_patrol as u64,
        max_slow: c.max_slow as u64,
        patrol_n: n as u64,
        kept: timing.k as u64,
        scale: scale as u64,
        truncated: truncated as u64,
    };
    [row_f, row_g.encode()]
}
