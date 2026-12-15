//! One console program at a time. Only a pending attempt can be rejected
//! without a receipt. After mapping, every path goes through finish and commit.
use super::*;
use crate::blang_v3_front::Program;
use kernel_hal::types::CompilerSlab;

// The assembler's PC array is dead after packing. Reuse it for the compiled
// shape. Indices into the published view and physical block IDs are distinct.
const WIDTH: usize = 32;
const NEXT: usize = 64;
const CARRY: usize = 80;
const TABLE: usize = 96;
const NAME: usize = 112;
const TYPE: usize = 178;
pub(crate) const COUNT: usize = 0;
pub(crate) const RO: usize = 1;
pub(crate) const RW: usize = 2;
pub(crate) const OUT: usize = 3;
pub(crate) const WINDOW: usize = 4;
pub(crate) const SHA16: usize = 5;
const TABLES: usize = 6;
const CARRIES: usize = 7;
const FIXTURE: usize = 8;
pub(crate) const INSTALLS: usize = 9;
pub(crate) const ENTRIES: usize = 10;
#[cfg(any(plant_s14_bad_insn, plant_s14_ring3_fault))]
const EXECUTIONS: usize = 11;
const KEY: usize = 12; // 12..16, big endian
pub(crate) const EDITOR: usize = 16;

fn span(pc: &mut [usize], src: &[u8], i: usize, name: &[u8]) {
    let a = name.as_ptr() as usize;
    let b = src.as_ptr() as usize;
    if name.is_empty() || a < b || a - b >= src.len() {
        pc[NAME + 2 * i] = 0;
        pc[NAME + 2 * i + 1] = 0;
    } else {
        pc[NAME + 2 * i] = a - b;
        pc[NAME + 2 * i + 1] = a - b + name.len();
    }
}
pub(crate) fn name(c: &CompilerSlab, i: usize) -> &[u8] {
    let a = c.pc[NAME + 2 * i];
    let b = c.pc[NAME + 2 * i + 1];
    if a == b {
        return b"$tmp";
    }
    c.src.get(a..b).unwrap_or(b"?")
}
pub(crate) fn ty(c: &CompilerSlab, i: usize) -> &'static str {
    match c.pc[TYPE + i] {
        1 => "i64",
        2 => "q16",
        3 => "u32",
        _ => "u8",
    }
}
pub(crate) fn shape(pc: &mut [usize], s: &mut [u64], src: &[u8], p: &Program<'_>, case: &str) {
    s[RO] = p.ro() as u64;
    s[RW] = p.rw() as u64;
    s[OUT] = p.outputs as u64;
    s[TABLES] = p.n_tables as u64;
    s[CARRIES] = p.n_carry as u64;
    s[FIXTURE] = app_bytes::CASES
        .iter()
        .position(|g| g.name == case)
        .map_or(0, |i| i as u64 + 1);
    span(pc, src, 32, p.name.bytes(src));
    for i in 0..32 {
        pc[i] = p.layout.cap[i] as usize;
        pc[WIDTH + i] = p.widths[i] as usize;
        pc[TYPE + i] = p.types[i] as usize;
        span(pc, src, i, p.names[i].bytes(src));
    }
    pc[NEXT..CARRY].fill(0);
    for (i, &(r, d)) in p.tables[..p.n_tables].iter().enumerate() {
        pc[TABLE + i] = r as usize;
        if let Some(rw) = d {
            pc[NEXT + r as usize] = 1 + rw as usize - 16;
        }
    }
    for (j, &r) in p.carry[..p.n_carry].iter().enumerate() {
        pc[CARRY + j] = r as usize;
        pc[NEXT + r as usize] = 1 + p.outputs + j;
    }
}

pub(crate) fn sha(c: &mut CompilerSlab) -> [u8; 32] {
    let mut list = [0u8; 256];
    let n = c.state[COUNT] as usize;
    for k in 0..n {
        c.sha[k] = sha256::sha256_bytes(&c.chunks[k][..c.lens[k] as usize]).words;
        for j in 0..32 {
            list[k * 32 + j] = c.sha[k][j / 4].to_be_bytes()[j % 4];
        }
    }
    let sum = sha256::sha256_bytes(&list[..32 * n]).words;
    c.state[SHA16] = (sum[0] as u64) << 32 | sum[1] as u64;
    core::array::from_fn(|i| sum[i / 4].to_be_bytes()[i % 4])
}

fn fixture(c: &CompilerSlab) -> Option<usize> {
    (c.state[FIXTURE] as usize).checked_sub(1)
}
pub(crate) fn parity(c: &CompilerSlab) -> bool {
    let Some(g) = fixture(c).and_then(|i| app_bytes::CASES.get(i)) else {
        return false;
    };
    g.chunks.len() == c.state[COUNT] as usize
        && g.chunks.iter().enumerate().all(|(i, b)| {
            b.len() == c.lens[i] as usize && sha256::sha256_bytes(b).words == c.sha[i]
        })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum RunErr {
    Shape,
    Install(V1LCacheError),
    Fault,
    Timeout,
    Fuel,
    Stack,
}
use RunErr::*;
pub(crate) type Check = Result<(), RunErr>;
pub(crate) struct RunReport {
    pub scalar: i64,
    pub digest: u64,
    pub len: usize,
    pub smi: u64,
    pub vec: u64,
    pub rip: u64,
    pub err: u64,
    pub cr2: u64,
    pub withheld: bool,
    pub reference: &'static str,
}
impl RunReport {
    pub fn new() -> Self {
        Self {
            scalar: 0,
            digest: 0,
            len: 0,
            smi: 0,
            vec: 0,
            rip: 0,
            err: 0,
            cr2: 0,
            withheld: false,
            reference: "NONE",
        }
    }
}

fn preflight(c: &CompilerSlab, h: PoolGeom) -> Check {
    let s = &c.state;
    let (n, ro, rw, out) = (
        s[COUNT] as usize,
        s[RO] as usize,
        s[RW] as usize,
        s[OUT] as usize,
    );
    let (tables, carry) = (s[TABLES] as usize, s[CARRIES] as usize);
    if !(1..=8).contains(&n)
        || c.lens[..n].iter().any(|l| !(2..=4096).contains(l))
        || ro > 16
        || rw > 16
        || out > rw
        || tables > ro
        || carry > tables
        || out + carry > 16
        || h.blocks != V1L_BLOCKS
        || h.block_pages != V1L_BLOCK_PAGES
        || !(267..=(u32::MAX as u64 - 384)).contains(&h.base_pfn)
        || rw + 2 * ro.max(out + carry) > h.blocks
    {
        return Err(Shape);
    }
    for i in 0..32 {
        if i < ro || (16..16 + rw).contains(&i) {
            if !matches!(c.pc[WIDTH + i], 1 | 4 | 8) || c.pc[i] > MAX_V1L_ROWS {
                return Err(Shape);
            }
        } else if c.pc[i] != 0 || c.pc[WIDTH + i] != 0 {
            return Err(Shape);
        }
    }
    let mut mask = 0u32;
    for &r in &c.pc[TABLE..TABLE + tables] {
        if r >= ro || mask & (1 << r) != 0 || !(1..=out + carry).contains(&c.pc[NEXT + r]) {
            return Err(Shape);
        }
        mask |= 1 << r;
    }
    for r in 0..ro {
        if (c.pc[NEXT + r] != 0) != (mask & (1 << r) != 0) {
            return Err(Shape);
        }
    }
    for (j, &r) in c.pc[CARRY..CARRY + carry].iter().enumerate() {
        if r >= ro || c.pc[NEXT + r] != out + j + 1 {
            return Err(Shape);
        }
    }
    if let Some(i) = fixture(c) {
        let g = app_bytes::CASES.get(i).ok_or(Shape)?;
        if (ro, rw, out) != (g.ro, g.rw, g.outputs)
            || (0..32)
                .any(|r| c.pc[r] != g.lens[r] as usize || c.pc[WIDTH + r] != g.widths[r] as usize)
        {
            return Err(Shape);
        }
    }
    Ok(())
}

fn input(c: &CompilerSlab, r: usize, i: usize) -> i64 {
    if let Some(g) = fixture(c) {
        return apps::value(g, r, i);
    }
    let v = (i + 1000 * r) as i64;
    match c.pc[WIDTH + r] {
        1 => v & 255,
        4 => v & 0xffff_ffff,
        _ => v,
    }
}
fn typed(c: &CompilerSlab, r: usize, a: &mut PageRange) {
    a.elem = match c.pc[WIDTH + r] {
        1 => ElemType::U8,
        4 => ElemType::U32,
        _ => ElemType::I64,
    };
    a.page_count = (a.elem.bytes() * c.pc[r]).div_ceil(4096).max(1) as u16;
}

// Fresh inputs precede retained tables. For a constant program a single
// empty input establishes the publisher generation, without mapping an RO.
#[inline(never)]
fn seed(rt: &mut KernelRuntime, p: &mut PublisherV2, c: &CompilerSlab) -> Check {
    let h = rt.v1l_pool_geometry();
    let ro = c.state[RO] as usize;
    let mut d = ingress(h, 0, 0, ro.max(1), |i| c.pc[i]);
    for i in 0..ro {
        typed(c, i, &mut d.grant.rw_out[i]);
    }
    if p.attempt_id() != 0
        || p.nblocks() != 0
        || p.version() != 0
        || validate_grant_v2(h, &d).is_err()
    {
        return Err(Shape);
    }
    rt.v1l_install_inputs(p, d, |r, i| input(c, r, i));
    Ok(())
}

fn available(p: &PublisherV2, h: PoolGeom, ranges: &mut [PageRange]) -> Check {
    let mut free = (0..h.blocks).filter(|&m| p.block_owner(m) == Some(0));
    for a in ranges {
        a.base_pfn = (h.base_pfn + free.next().ok_or(Shape)? as u64 * h.block_pages) as u32;
    }
    Ok(())
}
#[inline(never)]
fn refresh(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    c: &CompilerSlab,
    slots: &mut [u8; 16],
) -> Check {
    let h = rt.v1l_pool_geometry();
    let nt = c.state[TABLES] as usize;
    let n = c.state[RO] as usize - nt;
    let mut fresh = [0; 16];
    let mut at = 0;
    for r in 0..c.state[RO] as usize {
        if c.pc[NEXT + r] == 0 {
            fresh[at] = r;
            slots[r] = at as u8;
            at += 1;
        }
    }
    let version = p.version();
    let mut d = ingress(h, version, 0, n, |i| c.pc[fresh[i]]);
    available(p, h, &mut d.grant.rw_out[..n])?;
    for j in 0..n {
        typed(c, fresh[j], &mut d.grant.rw_out[j]);
    }
    d.carry.count = nt as u8;
    for (i, &r) in c.pc[TABLE..TABLE + nt].iter().enumerate() {
        let prev = c.pc[NEXT + r] - 1;
        if prev >= p.nblocks() as usize {
            return Err(Shape);
        }
        d.carry.entries[i].src_out_idx = prev as u8;
        slots[r] = (n + i) as u8;
    }
    if n == 0 {
        for &r in &c.pc[TABLE..TABLE + nt] {
            slots[r] = (c.pc[NEXT + r] - 1) as u8;
        }
        return Ok(());
    }
    let cap = p.begin_ingress_v2(d).map_err(|_| Shape)?;
    rt.v1l_commit_ingress(p, cap, |j, i| input(c, fresh[j], i));
    if p.version() != version + 1 {
        return Err(Shape);
    }
    Ok(())
}

// Check the publisher's current view before reservation, and the exact
// authority the HAL will consume after reservation. The owner starts at this
// publisher's ingress and cannot change between here and map on this BSP.
fn pending(rt: &KernelRuntime, p: &PublisherV2, cap: &AttemptCapV2, last: u64) -> bool {
    let v = p.read_active();
    let d = cap.desc();
    let g = cap.grant();
    let h = rt.v1l_pool_geometry();
    cap.phase() == AttemptPhaseV2::Pending
        && cap.geom() == h
        && p.version() == d.base_version
        && [cap.auth_gen(), cap.pub_id(), cap.attempt_id()]
            == [p.auth_gen(), p.pub_id(), p.attempt_id()]
        && cap.attempt_id() > last
        && g.ro_in_count <= v.nblocks as usize
        && validate_grant_v2(h, d).is_ok()
        && (0..g.ro_in_count).all(|i| {
            let r = region_of(d.ro_mask, i);
            r < 32
                && (0..v.nblocks as usize).any(|j| {
                    g.ro_in[i] == v.out[j]
                        && g.ro_in[i].elem == v.out[j].elem
                        && g.region_lens[r] as u32 <= v.lens[j]
                })
        })
        && g.rw_out[..g.rw_out_count]
            .iter()
            .all(|&a| block_id(h, a).is_some_and(|m| p.block_owner(m as usize) == Some(BIT_CAND)))
}

// Keep ownership of the large, rejected capability out of the normal path.
#[cold]
#[inline(never)]
fn reject_pending(p: &mut PublisherV2, slot: &mut Option<AttemptCapV2>) -> Check {
    if let Some(cap) = slot.take() {
        let _ = p.abort_attempt(cap);
    }
    Err(Shape)
}

#[inline(never)]
fn prepare(
    rt: &KernelRuntime,
    p: &mut PublisherV2,
    c: &CompilerSlab,
    slots: &[u8; 16],
    slot: &mut Option<AttemptCapV2>,
) -> Check {
    let h = rt.v1l_pool_geometry();
    let v = p.read_active();
    let (ro, rw) = (c.state[RO] as usize, c.state[RW] as usize);
    let mut d = ingress(h, v.version, 0, rw, |_| 0);
    d.program_ver = 23;
    for j in 0..4 {
        d.program_digest[j * 8..j * 8 + 8].copy_from_slice(&c.state[KEY + j].to_be_bytes());
    }
    d.beat_id = v.cursor + 1;
    d.ro_mask = (1u32 << ro) - 1;
    d.rw_mask = ((1u32 << rw) - 1) << 16;
    d.grant.ro_in_count = ro;
    d.grant.declared_out_count = c.state[OUT] as usize;
    for r in 0..32 {
        d.grant.region_lens[r] = c.pc[r] as u16;
    }
    for i in 0..ro {
        let j = slots[i] as usize;
        if j >= v.nblocks as usize
            || v.out[j].elem.bytes() != c.pc[WIDTH + i]
            || (v.lens[j] as usize) < c.pc[i]
        {
            return Err(Shape);
        }
        d.grant.ro_in[i] = v.out[j];
    }
    available(p, h, &mut d.grant.rw_out[..rw])?;
    for j in 0..rw {
        typed(c, 16 + j, &mut d.grant.rw_out[j]);
    }
    d.carry.count = c.state[CARRIES] as u8;
    for j in 0..d.carry.count as usize {
        d.carry.entries[j].src_out_idx = slots[c.pc[CARRY + j]];
    }
    *slot = p.begin_attempt_v2(d).ok();
    slot.as_ref().map(|_| ()).ok_or(Shape)
}

#[inline(never)]
fn execute(
    rt: &mut KernelRuntime,
    cap: &AttemptCapV2,
    c: &mut CompilerSlab,
    r: &mut RunReport,
) -> Check {
    let hv = rt.info().features.is_hypervisor;
    let t = rt.timer_report();
    let budget = t
        .beat_ticks
        .min(t.tsc_hz / 100)
        .saturating_mul(if hv { 8 } else { 1 });
    let start = stamp();
    for k in 0..c.state[COUNT] as usize {
        if stamp().wrapping_sub(start) >= budget {
            return Err(Timeout);
        }
        rt.v1l_select_chunk(cap, k).map_err(|_| Fault)?;
        let before = read_smi_count(hv);
        let elapsed = stamp().wrapping_sub(start);
        if elapsed >= budget {
            return Err(Timeout);
        }
        let (trap, _) = rt.v1l_measure_chunk(cap, budget - elapsed);
        r.smi = r
            .smi
            .saturating_add(read_smi_count(hv).wrapping_sub(before));
        c.state[ENTRIES] += 1;
        if trap.vec != 6
            || trap.err != 0
            || trap.rip != USER_CODE_VA + c.lens[k] as u64 - 2
            || trap.cs != 0x33
            || trap.rcx != V1_CTX_VA
            || trap.rdx != cap.grant().expected_nrows as u64
            || trap.user_rsp != USER_STACK_VA + 4088
        {
            r.vec = trap.vec;
            r.rip = trap.rip;
            r.err = trap.err;
            r.cr2 = trap.cr2;
            return Err(
                if trap.vec == 0x20 || trap.vec == u64::from(boot_guards::VEC_BEAT_TIMER) {
                    Timeout
                } else {
                    Fault
                },
            );
        }
    }
    if stamp().wrapping_sub(start) >= budget {
        Err(Timeout)
    } else {
        Ok(())
    }
}

#[inline(never)]
fn finish(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    clean: Check,
    r: &mut RunReport,
    free: usize,
) -> Check {
    let version = p.version();
    let cap = slot.take().ok_or(Shape)?;
    let receipt = rt.v1l_finish(cap, clean.is_ok());
    let fuel = receipt.fuel_exhausted();
    match p.commit_attempt_v2(receipt) {
        Ok(PublishOutcomeV2::Published) if clean.is_ok() && !fuel && p.version() == version + 1 => {
            Ok(())
        }
        Ok(PublishOutcomeV2::Withheld(why))
            if p.version() == version && p.free_blocks() == free =>
        {
            r.withheld = true;
            if fuel && why == WithholdReasonV2::FuelExhausted {
                Err(Fuel)
            } else if why == WithholdReasonV2::Interrupted && clean.is_err() {
                clean
            } else {
                Err(Fault)
            }
        }
        _ => Err(Shape),
    }
}
#[inline(never)]
fn attempt(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    c: &mut CompilerSlab,
    r: &mut RunReport,
    beat: u8,
) -> Check {
    let mut slots = core::array::from_fn(|i| i as u8);
    if beat == 1 {
        seed(rt, p, c)?;
    } else {
        refresh(rt, p, c, &mut slots)?;
    }
    let last = p.attempt_id();
    let free = p.free_blocks();
    ATTEMPT.with(|slot| {
        if slot.is_some() {
            return Err(Shape);
        }
        prepare(rt, p, c, &slots, slot)?;
        let cap = slot.as_mut().ok_or(Shape)?;
        if !pending(rt, p, cap, last) {
            return reject_pending(p, slot);
        }
        rt.v1l_force_ibpb_next();
        rt.v1l_map_attempt(p, cap);
        let clean = execute(rt, cap, c, r);
        finish(rt, p, slot, clean, r, free)
    })?;
    let v = p.read_active();
    let outputs = c.state[OUT] as usize;
    if v.nblocks as usize != outputs + c.state[CARRIES] as usize
        || p.free_blocks() + v.nblocks as usize != V1L_BLOCKS
    {
        return Err(Shape);
    }
    r.scalar = v.scalar;
    r.len = if outputs > 0 { v.lens[0] as usize } else { 0 };
    published(rt, p, c, r)?;
    if let Some(i) = fixture(c) {
        let g = &app_bytes::CASES[i];
        r.reference = if g.scalar == r.scalar && g.digest == r.digest {
            "MATCH"
        } else {
            "MISMATCH"
        };
    }
    Ok(())
}

#[inline(never)]
pub(crate) fn beat(
    rt: &mut KernelRuntime,
    c: &mut CompilerSlab,
    r: &mut RunReport,
    n: u8,
) -> Check {
    PUBLISHER.with(|owner| {
        if n == 1 {
            new_empty(owner, rt.v1l_pool_geometry());
        }
        let p = owner.as_mut().ok_or(Shape)?;
        attempt(rt, p, c, r, n)
    })?;
    if kstack_high_water() > 8600 {
        Err(Stack)
    } else {
        Ok(())
    }
}

// A variant affects only the first interactive attempt. Save the original
// prefix and digest so the next run uses the same compiled program.
#[cfg(any(plant_s14_bad_insn, plant_s14_ring3_fault))]
fn plant(c: &mut CompilerSlab) -> Option<([u8; 16], u16)> {
    if c.state[EXECUTIONS] != 1 || c.state[RO] == 0 {
        return None;
    }
    let mut old = [0; 16];
    old.copy_from_slice(&c.chunks[0][..16]);
    let len = c.lens[0];
    #[cfg(plant_s14_bad_insn)]
    c.chunks[0][..2].copy_from_slice(&[0x0f, 0x05]);
    #[cfg(plant_s14_ring3_fault)]
    {
        // Same hand-assembled RO store fixture used by the Step 10 test.
        c.chunks[0][..WRITE_RO.len()].copy_from_slice(WRITE_RO);
        c.lens[0] = WRITE_RO.len() as u16;
    }
    Some((old, len))
}

#[inline(never)]
pub(crate) fn install(rt: &mut KernelRuntime, c: &mut CompilerSlab) -> Check {
    preflight(c, rt.v1l_pool_geometry())?;
    if ATTEMPT.with(|slot| slot.is_some()) {
        return Err(Shape);
    }
    rt.v1l_uninstall_program();
    #[cfg(any(plant_s14_bad_insn, plant_s14_ring3_fault))]
    let saved = {
        let saved = plant(c);
        c.state[EXECUTIONS] += 1;
        saved
    };
    let n = c.state[COUNT] as usize;
    let key = sha(c);
    for i in 0..4 {
        c.state[KEY + i] = u64::from_be_bytes(core::array::from_fn(|j| key[8 * i + j]));
    }
    let mut slices: [&[u8]; 8] = [&[]; 8];
    for k in 0..n {
        slices[k] = &c.chunks[k][..c.lens[k] as usize];
    }
    c.state[INSTALLS] += 1;
    let res = rt
        .v1l_install_program(23, key, &slices[..n], &c.sha[..n])
        .map_err(Install);
    #[cfg(any(plant_s14_bad_insn, plant_s14_ring3_fault))]
    if let Some((old, len)) = saved {
        c.chunks[0][..16].copy_from_slice(&old);
        c.lens[0] = len;
        sha(c);
    }
    res
}
#[inline(never)]
pub(crate) fn detach(rt: &mut KernelRuntime) -> Check {
    rt.v1l_uninstall_program();
    rt.v1l_audit_resident();
    if ATTEMPT.with(|slot| slot.is_some()) {
        return Err(Shape);
    }
    // The only legitimate owners at rest are current snapshot blocks.
    // Inspect the old publisher before replacing it, including failed runs.
    let accounted = PUBLISHER.with(|owner| {
        owner.as_ref().is_some_and(|p| {
            let v = p.read_active();
            p.free_blocks() + v.nblocks as usize == V1L_BLOCKS
                && v.out[..v.nblocks as usize].iter().all(|&a| {
                    block_id(rt.v1l_pool_geometry(), a).is_some_and(|b| {
                        matches!(p.block_owner(b as usize), Some(BIT_SNAP0) | Some(BIT_SNAP1))
                    })
                })
        })
    });
    if reset(rt) != V1L_BLOCKS || !accounted {
        return Err(Shape);
    }
    Ok(())
}

// The copy API takes a complete logical column. This boot-only cell is
// emitted in BSS, outside the two pinned console chunks. It holds no
// authority. Only published rows are exposed and the scratch is cleared.
static COLUMN: KCell<[i64; MAX_V1L_ROWS]> = KCell::new();

#[inline(never)]
fn reader(
    rt: &KernelRuntime,
    p: &mut PublisherV2,
    c: &CompilerSlab,
    slot: &mut Option<AttemptCapV2>,
) -> Check {
    let v = p.read_active();
    let n = c.state[OUT] as usize;
    let mut d = ingress(rt.v1l_pool_geometry(), v.version, 0, 0, |_| 0);
    d.program_ver = 23;
    for j in 0..4 {
        d.program_digest[j * 8..j * 8 + 8].copy_from_slice(&c.state[KEY + j].to_be_bytes());
    }
    d.beat_id = v.cursor + 1;
    d.ro_mask = (1u32 << n) - 1;
    d.grant.ro_in_count = n;
    for j in 0..n {
        if v.lens[j] as usize > c.pc[16 + j] || v.out[j].elem.bytes() != c.pc[WIDTH + 16 + j] {
            return Err(Shape);
        }
        d.grant.ro_in[j] = v.out[j];
        d.grant.region_lens[j] = v.lens[j] as u16;
    }
    *slot = p.begin_attempt_v2(d).ok();
    slot.as_ref().map(|_| ()).ok_or(Shape)
}

#[inline(never)]
fn published(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    c: &mut CompilerSlab,
    r: &mut RunReport,
) -> Check {
    r.digest = 14695981039346656037;
    if c.state[OUT] == 0 {
        return Ok(());
    }
    // Read via an RO-only grant. No selection, entry, RW range, or second
    // publication. Withhold the empty candidate and check the original view.
    let (last, version, free) = (p.attempt_id(), p.version(), p.free_blocks());
    ATTEMPT.with(|slot| {
        if slot.is_some() {
            return Err(Shape);
        }
        reader(rt, p, c, slot)?;
        let cap = slot.as_mut().ok_or(Shape)?;
        if !pending(rt, p, cap, last) {
            return reject_pending(p, slot);
        }
        rt.v1l_map_attempt(p, cap);
        COLUMN.with(|cell| {
            let a = cell.get_or_insert_with(|| [0; MAX_V1L_ROWS]);
            for j in 0..cap.grant().ro_in_count {
                let n = cap.grant().region_lens[j] as usize;
                rt.v1l_copy_region(cap, j, &mut a[..n]);
                if j == 0 {
                    let count = n.min(c.preview.len());
                    for i in 0..count {
                        c.preview[i] = a[i];
                    }
                }
                for &x in &a[..n] {
                    r.digest = (r.digest ^ x as u64).wrapping_mul(1099511628211);
                }
                a[..n].fill(0);
            }
        });
        retire_reader(rt, p, slot, version, free)
    })
}
#[inline(never)]
fn retire_reader(
    rt: &mut KernelRuntime,
    p: &mut PublisherV2,
    slot: &mut Option<AttemptCapV2>,
    version: u64,
    free: usize,
) -> Check {
    let receipt = rt.v1l_finish(slot.take().ok_or(Shape)?, false);
    if p.commit_attempt_v2(receipt) == Ok(PublishOutcomeV2::Withheld(WithholdReasonV2::Interrupted))
        && p.version() == version
        && p.free_blocks() == free
    {
        Ok(())
    } else {
        Err(Shape)
    }
}

pub(crate) fn free() -> usize {
    PUBLISHER.with(|owner| owner.as_ref().map_or(0, |p| p.free_blocks()))
}
#[inline(never)]
pub(crate) fn reset(rt: &KernelRuntime) -> usize {
    PUBLISHER.with(|owner| new_empty(owner, rt.v1l_pool_geometry()));
    free()
}
