//! Independent one-frame producer. No parity arena or V1L checkpoint reuse.
use super::soldier_bytes::{CHUNKS, TILES};
use super::soldier_data::{digest, input, length, offset, INPUT_WORDS, OUTPUTS, ROWS};
use super::*;
use kernel_hal::types::HugeData;

// Leave the prior published V1L ranges (including blocks 8 and 9)
// physically untouched. Use only the highest 28 of the 48 pool blocks.
const FIRST_INPUT: usize = V1L_BLOCKS - 28;

fn micros(t: u64, hz: u64) -> u64 {
    t.checked_mul(1_000_000)
        .and_then(|x| x.checked_div(hz))
        .unwrap()
}

#[inline(never)]
fn seed(rt: &mut KernelRuntime, p: &mut PublisherV2, src: &HugeData, first: usize, n: usize) {
    let mut d = ingress(rt.v1l_pool_geometry(), 0, FIRST_INPUT, 12, |c| length(c, n));
    for c in [6, 7] {
        let a = &mut d.grant.rw_out[c];
        a.elem = ElemType::U32;
        a.page_count = n.div_ceil(1024) as u16;
    }
    rt.huge_install_inputs(src, p, d, |c, i| {
        offset(c, if c < 8 { first + i } else { i })
    });
}

#[inline(never)]
fn prepare(
    rt: &KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    key: ProgramKey,
    n: usize,
) {
    let v = p.read_active();
    let mut d = ingress(
        rt.v1l_pool_geometry(),
        v.version,
        FIRST_INPUT + 12,
        16,
        |_| n,
    );
    d.program_ver = key.0;
    d.program_digest = key.1;
    d.beat_id = v.cursor + 1;
    d.ro_mask = 0xfff;
    d.rw_mask = 0xffff0000;
    d.grant.ro_in_count = 12;
    d.grant.declared_out_count = OUTPUTS;
    d.grant.expected_nrows = n;
    for c in 0..32 {
        d.grant.region_lens[c] = length(c, n) as u16;
    }
    for c in 0..12 {
        require(
            v.lens[c] as usize == length(c, n) && v.blocks[c] as usize == FIRST_INPUT + c,
            "FATAL: STEP12 ingress shape\n",
        );
        d.grant.ro_in[c] = v.out[c];
    }
    // Three i64 scratch columns and one u32 comparison mask.
    d.grant.rw_out[15].elem = ElemType::U32;
    d.grant.rw_out[15].page_count = n.div_ceil(1024) as u16;
    *slot = p.begin_attempt_v2(d).ok();
    require(slot.is_some(), "FATAL: STEP12 attempt\n");
}

#[inline(never)]
fn execute(rt: &mut KernelRuntime, cap: &AttemptCapV2, budget: u64) -> u64 {
    let mut compute = 0;
    let start = stamp();
    for (i, bytes) in CHUNKS.iter().enumerate() {
        require(
            rt.v1l_select_chunk(cap, i).is_ok(),
            "FATAL: STEP12 selection\n",
        );
        let elapsed = stamp().wrapping_sub(start);
        require(elapsed < budget, "FATAL: STEP12 attempt budget\n");
        let (trap, ticks) = rt.v1l_measure_chunk(cap, budget - elapsed);
        require(
            trap.vec == 6
                && trap.err == 0
                && trap.rip == USER_CODE_VA + bytes.len() as u64 - 2
                && trap.cs == 0x33
                && trap.rcx == V1_CTX_VA
                && trap.rdx == cap.grant().expected_nrows as u64
                && trap.user_rsp == USER_STACK_VA + 4088,
            "FATAL: STEP12 chunk exit\n",
        );
        compute += ticks;
    }
    require(
        stamp().wrapping_sub(start) <= budget,
        "FATAL: STEP12 attempt deadline\n",
    );
    compute
}

#[inline(never)]
fn finish(rt: &mut KernelRuntime, p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>, want: i64) {
    let receipt = rt.v1l_finish(slot.take().unwrap(), true);
    require(
        p.commit_attempt_v2(receipt) == Ok(PublishOutcomeV2::Published)
            && p.read_active().scalar == want,
        "FATAL: STEP12 commit or scalar\n",
    );
}

#[inline(never)]
fn tile(
    rt: &mut KernelRuntime,
    src: &HugeData,
    key: ProgramKey,
    index: usize,
    first: usize,
    budget: u64,
) -> (HugeData, u64) {
    let (n, scalar, _) = TILES[index];
    PUBLISHER.with(|owner| {
        new_empty(owner, rt.v1l_pool_geometry());
        let p = owner.as_mut().unwrap();
        seed(rt, p, src, first, n);
        ATTEMPT.with(|slot| {
            require(slot.is_none(), "FATAL: STEP12 previous attempt\n");
            prepare(rt, p, slot, key, n);
            rt.v1l_force_ibpb_next();
            rt.v1l_map_attempt(p, slot.as_mut().unwrap());
            let ticks = execute(rt, slot.as_ref().unwrap(), budget);
            finish(rt, p, slot, scalar);
            (rt.huge_copy_snapshot(p, n, OUTPUTS), ticks)
        })
    })
}

#[inline(never)]
fn initial(rt: &mut KernelRuntime) -> HugeData {
    if let Some(data) = rt.take_media_input() {
        // A self-consistent pack cannot change this benchmark's inputs.
        if rt.huge_read(&data, |src| {
            src.len() == INPUT_WORDS
                && (0..12).all(|c| (0..length(c, ROWS)).all(|i| src[offset(c, i)] == input(c, i)))
        }) {
            log_str("STEP12_INPUT: pack reference_match=1\n");
            return data;
        }
        rt.huge_release(data);
    }
    rt.huge_stage(INPUT_WORDS, |dst| {
        for c in 0..12 {
            for i in 0..length(c, ROWS) {
                dst[offset(c, i)] = input(c, i);
            }
        }
    })
}

#[inline(never)]
pub(crate) fn run_step12_soldiers_10k(rt: &mut KernelRuntime, ticks: u64) -> (u64, u64, u64, u16) {
    kstack_paint();
    let hz = rt.timer_report().tsc_hz;
    let budget = if rt.info().features.is_hypervisor {
        ticks.saturating_mul(8)
    } else {
        ticks
    };
    let setup = stamp();
    let src = initial(rt);
    let generate = stamp().wrapping_sub(setup);
    // Keep the complete output frame pinned through the final tile. The
    // producer interval includes binding, all ingress, execution, revocation,
    // publication, copy back and uninstall. Time fixture work separately.
    let mut frame = [None, None, None];
    let start = stamp();
    let key = apps::bind_chunks(rt, 22, CHUNKS);
    let mut total = stamp().wrapping_sub(start);
    let mut compute = 0;
    let mut verify = 0;
    let mut fold = 0u16;
    let mut first = 0;
    for (i, part) in frame.iter_mut().enumerate() {
        let before = stamp();
        let (out, elapsed) = tile(rt, &src, key, i, first, budget);
        let run_ticks = stamp().wrapping_sub(before);
        total += run_ticks;
        compute += elapsed;
        let (n, scalar, sha) = TILES[i];
        let check = stamp();
        let actual = rt.huge_read(&out, digest);
        verify += stamp().wrapping_sub(check);
        if actual != sha {
            log_str("STEP12_REJECT: tile=");
            log_dec(i as u64);
            log_str(" sha256_prefix=");
            log_hex(((actual[0] as u64) << 32) | actual[1] as u64);
            log_str("\n");
            halt_with_fatal("FATAL: STEP12 soldier digest mismatch\n");
        }
        for word in actual {
            fold ^= (word ^ (word >> 16)) as u16;
        }
        first += n;
        log_str("STEP12_TILE: PASS tile=");
        log_dec(i as u64);
        log_str(" rows=");
        log_dec(n as u64);
        log_str(" scalar=");
        log_dec(scalar as u64);
        log_str(" sha256_prefix=");
        log_hex(((actual[0] as u64) << 32) | actual[1] as u64);
        log_str(" compute_us=");
        log_dec(micros(elapsed, hz));
        log_str(" total_us=");
        log_dec(micros(run_ticks, hz));
        log_str(" ref_match=1\n");
        *part = Some(out);
    }
    require(first == ROWS, "FATAL: STEP12 coverage\n");
    let before = stamp();
    rt.v1l_uninstall_program();
    total += stamp().wrapping_sub(before);
    let teardown = stamp();
    for part in frame {
        rt.huge_release(part.unwrap());
    }
    rt.huge_release(src);
    let scrub = stamp().wrapping_sub(teardown);
    let depth = kstack_high_water();
    require(
        depth > 0 && depth <= 8600,
        "FATAL: STEP12 guarded stack watermark\n",
    );
    let us = micros(total, hz);
    let work = micros(compute, hz);
    log_str("STEP12_SOLDIERS: PASS rows_mode=full_10000 rows=");
    log_dec(first as u64);
    log_str(" tiles=3 compute_us=");
    log_dec(work);
    log_str(" overhead_us=");
    log_dec(us - work);
    log_str(" total_us=");
    log_dec(us);
    log_str(" out_bytes=");
    log_dec((first * OUTPUTS * 8) as u64);
    log_str(" ref_match=1 STEP12_KSTACK_HWM=");
    log_dec(depth);
    log_str(" verify_us=");
    log_dec(micros(verify, hz));
    log_str(" generate_us=");
    log_dec(micros(generate, hz));
    log_str(" scrub_us=");
    log_dec(micros(scrub, hz));
    log_str("\n");
    (work, us, depth, fold)
}
