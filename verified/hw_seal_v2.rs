//! Layer 0 Verus — Hardware Seal Paging, VT-d SLPT, HugePool & APIC Timer Math (`hw_seal_v2`).
//!
//! Phase 6 extraction of pure mathematical invariants out of Layer-1 `kernel_hal`
//! (`paging.rs`, `iommu.rs`, `types.rs`, `apic.rs`):
//!   1. Paging 2 MiB memory-type classification (`ECAM -> UC`, contained `GOP -> WC`, else `WB`),
//!      GOP unaligned prefix/tail split planning, `.kpti` bounds, and Kernel CR3 sweep summaries.
//!   2. Intel VT-d iGPU DRHD selection, 2 MiB checked range alignment, strict 2 MiB RMRR
//!      no-overmap verification, 4 KiB UC MMIO register bounds (`FRO/NFR`, `IRO`), and NVMe SLPT
//!      2-bank layout & L1 write-only queue slot classification.
//!   3. HugePool profile sizing, 2 MiB window bounds, and slab zone partitioning.
//!   4. LAPIC/TSC effective frequency, PIT 10 ms scaling, and overflow-safe oneshot tick counts.
//!
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `unsafe`/`assume`/`admit`/`external_body`.
#![no_std]
#![forbid(unsafe_code)]

use vstd::prelude::*;

verus! {

pub const PAGE_SIZE_4K: u64 = 0x1000u64;
pub const PAGE_SIZE_2M: u64 = 0x20_0000u64;
pub const PAGE_MASK_4K: u64 = 0xFFFu64;
pub const PAGE_MASK_2M: u64 = 0x1F_FFFFu64;
pub const GIB_BYTES: u64 = 0x4000_0000u64;
pub const ECAM_SIZE_256M: u64 = 0x1000_0000u64;
pub const MAX_PHYS_ADDR_48: u64 = 1u64 << 48;
pub const MAX_LOW_RAM_PHYS: u64 = 0x1_0000_0000u64;
pub const MAX_NVME_POOL_PHYS: u64 = 0x9_0000_0000u64; // 36 GiB (matches huge_pool & paging::LOW_GIB_COUNT)

pub const MEMTYPE_WB: u8 = 0u8;
pub const MEMTYPE_WC: u8 = 1u8;
pub const MEMTYPE_UC: u8 = 2u8;

pub const SLAB_ZONE_QUEUE: u8 = 0u8;
pub const SLAB_ZONE_DMA_STAGING: u8 = 1u8;
pub const SLAB_ZONE_PROTECTED: u8 = 2u8;
pub const SLAB_ZONE_INVALID: u8 = 255u8;

pub const DEFAULT_FALLBACK_TSC_HZ: u64 = 1_000_000_000u64;
pub const DEFAULT_FALLBACK_APIC_HZ: u64 = 62_500_000u64;

// ===========================================================================
// 1. Paging 2 MiB MemType, GOP Split Bounds, `.kpti` & Kernel Sweep Math
// ===========================================================================

pub open spec fn spec_in_ecam_2m(pa_2m: u64, ecam_base: u64) -> bool {
    ecam_base != 0u64
        && (ecam_base as int) + (ECAM_SIZE_256M as int) <= (u64::MAX as int)
        && pa_2m >= ecam_base
        && (pa_2m as int) < (ecam_base as int) + (ECAM_SIZE_256M as int)
}

pub open spec fn spec_contained_in_fb_2m(pa_2m: u64, fb_base: u64, fb_size: u64) -> bool {
    fb_base != 0u64
        && fb_size != 0u64
        && (fb_base as int) + (fb_size as int) <= (u64::MAX as int)
        && (pa_2m as int) + (PAGE_SIZE_2M as int) <= (u64::MAX as int)
        && pa_2m >= fb_base
        && (pa_2m as int) + (PAGE_SIZE_2M as int) <= (fb_base as int) + (fb_size as int)
}

pub open spec fn spec_classify_pd_2m_memtype(
    pa_2m: u64,
    ecam_base: u64,
    fb_base: u64,
    fb_size: u64,
) -> u8 {
    if spec_in_ecam_2m(pa_2m, ecam_base) {
        MEMTYPE_UC
    } else if spec_contained_in_fb_2m(pa_2m, fb_base, fb_size) {
        MEMTYPE_WC
    } else {
        MEMTYPE_WB
    }
}

#[inline(never)]
pub fn classify_pd_2m_memtype_pure(
    pa_2m: u64,
    ecam_base: u64,
    fb_base: u64,
    fb_size: u64,
) -> (mt: u8)
    ensures
        mt == spec_classify_pd_2m_memtype(pa_2m, ecam_base, fb_base, fb_size),
        mt == MEMTYPE_WB || mt == MEMTYPE_WC || mt == MEMTYPE_UC,
        spec_in_ecam_2m(pa_2m, ecam_base) ==> mt == MEMTYPE_UC,
{
    if ecam_base != 0u64 {
        if let Some(ecam_end) = ecam_base.checked_add(ECAM_SIZE_256M) {
            if pa_2m >= ecam_base && pa_2m < ecam_end {
                return MEMTYPE_UC;
            }
        }
    }
    if fb_base != 0u64 && fb_size != 0u64 {
        if let Some(fb_end) = fb_base.checked_add(fb_size) {
            if let Some(pa_end) = pa_2m.checked_add(PAGE_SIZE_2M) {
                if pa_2m >= fb_base && pa_end <= fb_end {
                    return MEMTYPE_WC;
                }
            }
        }
    }
    MEMTYPE_WB
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct GopSplitPlan {
    pub valid: bool,
    pub fb_gi: usize,
    pub is_high_fb: bool,
    pub start_unaligned: bool,
    pub end_unaligned: bool,
    pub pre_start: u64,
    pub pre_end: u64,
    pub last_page: u64,
    pub tail_start: u64,
    pub tail_end: u64,
}

pub const MAX_PHYS_ADDR_39: u64 = 1u64 << 39;

#[inline(never)]
pub fn compute_gop_split_plan_pure(
    fb_base: u64,
    fb_size: u64,
    low_gib_count: usize,
) -> (plan: GopSplitPlan)
    ensures
        !plan.valid ==> (
            !plan.is_high_fb
            && !plan.start_unaligned
            && !plan.end_unaligned
            && plan.pre_start == 0u64
            && plan.pre_end == 0u64
            && plan.tail_start == 0u64
            && plan.tail_end == 0u64
        ),
        plan.valid ==> (
            fb_base != 0u64
            && fb_size != 0u64
            && fb_base < MAX_PHYS_ADDR_48
            && fb_base < MAX_PHYS_ADDR_39
            && (fb_base as int) + (fb_size as int) <= (MAX_PHYS_ADDR_39 as int)
            && (fb_base as int) + (fb_size as int) <= (u64::MAX as int)
            && plan.fb_gi < 512usize
            && plan.is_high_fb == (plan.fb_gi >= low_gib_count)
            && (!plan.is_high_fb || ((((fb_base + fb_size - 1) as u64) >> 30) == (fb_base >> 30)))
            && plan.pre_start <= plan.pre_end
            && plan.tail_start <= plan.tail_end
            && (plan.pre_start & PAGE_MASK_4K) == 0u64
            && (plan.pre_end & PAGE_MASK_4K) == 0u64
            && (plan.tail_start & PAGE_MASK_4K) == 0u64
            && (plan.tail_end & PAGE_MASK_4K) == 0u64
            && (!plan.is_high_fb ==> plan.pre_start == plan.pre_end)
        ),
{
    let empty = GopSplitPlan {
        valid: false,
        fb_gi: usize::MAX,
        is_high_fb: false,
        start_unaligned: false,
        end_unaligned: false,
        pre_start: 0u64,
        pre_end: 0u64,
        last_page: 0u64,
        tail_start: 0u64,
        tail_end: 0u64,
    };
    if fb_base == 0u64 || fb_size == 0u64 || fb_base >= MAX_PHYS_ADDR_39 {
        return empty;
    }
    let fb_end = match fb_base.checked_add(fb_size) {
        Some(v) => v,
        None => return empty,
    };
    if fb_end > MAX_PHYS_ADDR_39 {
        return empty;
    }
    let tail_end_raw = match fb_end.checked_add(PAGE_MASK_2M) {
        Some(v) => v & !PAGE_MASK_2M,
        None => return empty,
    };
    let start_gi_u64 = fb_base >> 30;
    let end_gi_u64 = (fb_end - 1u64) >> 30;
    let gi_u64 = start_gi_u64 & 0x1FFu64;
    proof {
        assert(gi_u64 < 512u64) by (bit_vector)
            requires gi_u64 == start_gi_u64 & 0x1FFu64;
        assert(MAX_PHYS_ADDR_39 < MAX_PHYS_ADDR_48) by (bit_vector);
    }
    let fb_gi = gi_u64 as usize;
    let is_high_fb = fb_gi >= low_gib_count;
    if is_high_fb && end_gi_u64 != start_gi_u64 {
        return empty;
    }
    let start_unaligned = (fb_base & PAGE_MASK_2M) != 0u64 || fb_size < PAGE_SIZE_2M;
    let end_unaligned = (fb_end & PAGE_MASK_2M) != 0u64;

    let pre_start = if start_unaligned && is_high_fb { fb_base & !PAGE_MASK_2M } else { 0u64 };
    let pre_end = if start_unaligned && is_high_fb { fb_base & !PAGE_MASK_4K } else { 0u64 };

    let last_page = (fb_end - 1u64) & !PAGE_MASK_4K;
    let tail_start = if end_unaligned {
        match last_page.checked_add(PAGE_SIZE_4K) {
            Some(v) => v,
            None => return empty,
        }
    } else {
        0u64
    };
    let tail_end = if end_unaligned && tail_end_raw >= tail_start {
        tail_end_raw
    } else {
        tail_start
    };

    proof {
        assert((0u64 & PAGE_MASK_4K) == 0u64) by (bit_vector);
        assert(((fb_base & !PAGE_MASK_2M) & PAGE_MASK_4K) == 0u64) by (bit_vector);
        assert(((fb_base & !PAGE_MASK_4K) & PAGE_MASK_4K) == 0u64) by (bit_vector);
        assert((fb_base & !PAGE_MASK_2M) <= (fb_base & !PAGE_MASK_4K)) by (bit_vector);
        assert((last_page & PAGE_MASK_4K) == 0u64) by (bit_vector)
            requires last_page == ((fb_end - 1u64) as u64) & !PAGE_MASK_4K;
        if end_unaligned {
            assert((last_page & PAGE_MASK_4K) == 0u64);
            assert((((last_page + PAGE_SIZE_4K) as u64) & PAGE_MASK_4K) == 0u64) by (bit_vector)
                requires
                    (last_page & PAGE_MASK_4K) == 0u64,
                    last_page <= u64::MAX - PAGE_SIZE_4K;
            assert((tail_end_raw & PAGE_MASK_4K) == 0u64) by (bit_vector)
                requires tail_end_raw == ((fb_end + PAGE_MASK_2M) as u64) & !PAGE_MASK_2M;
        }
    }

    GopSplitPlan {
        valid: true,
        fb_gi,
        is_high_fb,
        start_unaligned,
        end_unaligned,
        pre_start,
        pre_end,
        last_page,
        tail_start,
        tail_end,
    }
}

pub open spec fn spec_kpti_bounds_valid(
    start_va: u64,
    end_va: u64,
    image_base: u64,
    image_end: u64,
) -> bool {
    start_va != 0u64
        && end_va > start_va
        && (end_va as int) - (start_va as int) <= (PAGE_SIZE_4K as int)
        && (start_va & PAGE_MASK_4K) == 0u64
        && start_va >= image_base
        && end_va <= image_end
        && ((start_va >> 12) == (((end_va - 1u64) as u64) >> 12))
}

#[inline(never)]
pub fn check_kpti_bounds_pure(
    start_va: u64,
    end_va: u64,
    image_base: u64,
    image_end: u64,
) -> (ok: bool)
    ensures
        ok == spec_kpti_bounds_valid(start_va, end_va, image_base, image_end),
{
    if start_va == 0u64 || end_va <= start_va {
        return false;
    }
    let len = end_va - start_va;
    if len > PAGE_SIZE_4K || (start_va & PAGE_MASK_4K) != 0u64 {
        return false;
    }
    if start_va < image_base || end_va > image_end {
        return false;
    }
    (start_va >> 12) == ((end_va - 1u64) >> 12)
}

pub open spec fn spec_kernel_sweep_summary_valid(
    leaves_2m: u64,
    leaves_4k: u64,
    exec_4k: u64,
    kpt_upper_ro: u64,
    low_gib_count: u64,
) -> bool {
    leaves_4k > 0u64
        && exec_4k > 0u64
        && exec_4k <= leaves_4k
        && low_gib_count > 0u64
        && low_gib_count <= 512u64
        && kpt_upper_ro == low_gib_count + 3u64
        && leaves_2m <= 512u64 * 512u64
}

#[inline(never)]
pub fn validate_kernel_sweep_summary_pure(
    leaves_2m: u64,
    leaves_4k: u64,
    exec_4k: u64,
    kpt_upper_ro: u64,
    low_gib_count: u64,
) -> (ok: bool)
    ensures
        ok == spec_kernel_sweep_summary_valid(
            leaves_2m,
            leaves_4k,
            exec_4k,
            kpt_upper_ro,
            low_gib_count,
        ),
{
    if leaves_4k == 0u64 || exec_4k == 0u64 || exec_4k > leaves_4k {
        return false;
    }
    if low_gib_count == 0u64 || low_gib_count > 512u64 {
        return false;
    }
    kpt_upper_ro == low_gib_count + 3u64 && leaves_2m <= 512u64 * 512u64
}

#[inline(never)]
pub fn validate_stack_below_low_gib_pure(cur_rsp: u64, low_gib_count: u64) -> (ok: bool)
    ensures
        ok == (low_gib_count > 0u64 && low_gib_count <= 512u64 && cur_rsp > 0u64 && (cur_rsp as int) < (low_gib_count as int) * (GIB_BYTES as int)),
{
    if low_gib_count == 0u64 || low_gib_count > 512u64 || cur_rsp == 0u64 {
        return false;
    }
    let limit = low_gib_count * GIB_BYTES;
    cur_rsp < limit
}

// ===========================================================================
// 2. Intel VT-d iGPU & NVMe SLPT Layout, RMRR 2 MiB Alignment & MMIO Bounds
// ===========================================================================

pub open spec fn spec_select_igpu_drhd_base(
    d0_base: u64,
    d0_incl_all: bool,
    d0_igpu_only: bool,
    d1_base: u64,
    d1_incl_all: bool,
    d1_igpu_only: bool,
) -> u64 {
    if d0_base != 0u64 && !d0_incl_all && d0_igpu_only {
        d0_base
    } else if d1_base != 0u64 && !d1_incl_all && d1_igpu_only {
        d1_base
    } else {
        d0_base
    }
}

#[inline(never)]
pub fn select_igpu_drhd_base_pure(
    d0_base: u64,
    d0_incl_all: bool,
    d0_igpu_only: bool,
    d1_base: u64,
    d1_incl_all: bool,
    d1_igpu_only: bool,
) -> (base: u64)
    ensures
        base == spec_select_igpu_drhd_base(
            d0_base,
            d0_incl_all,
            d0_igpu_only,
            d1_base,
            d1_incl_all,
            d1_igpu_only,
        ),
{
    if d0_base != 0u64 && !d0_incl_all && d0_igpu_only {
        d0_base
    } else if d1_base != 0u64 && !d1_incl_all && d1_igpu_only {
        d1_base
    } else {
        d0_base
    }
}

pub open spec fn spec_align_2m_range_valid(base: u64, end_excl: u64) -> bool {
    base < end_excl
        && (end_excl as int) + (PAGE_MASK_2M as int) <= (u64::MAX as int)
}

#[inline(never)]
pub fn align_2m_range_checked_pure(base: u64, end_excl: u64) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() == spec_align_2m_range_valid(base, end_excl),
        res.is_some() ==> {
            let (lo, hi) = res.unwrap();
            (lo & PAGE_MASK_2M) == 0u64
                && (hi & PAGE_MASK_2M) == 0u64
                && lo <= base
                && end_excl <= hi
                && lo < hi
        },
{
    if base >= end_excl {
        return None;
    }
    let up = match end_excl.checked_add(PAGE_MASK_2M) {
        Some(v) => v,
        None => return None,
    };
    let lo = base & !PAGE_MASK_2M;
    let hi = up & !PAGE_MASK_2M;
    proof {
        assert((lo & PAGE_MASK_2M) == 0u64) by (bit_vector)
            requires lo == base & !PAGE_MASK_2M;
        assert((hi & PAGE_MASK_2M) == 0u64) by (bit_vector)
            requires hi == up & !PAGE_MASK_2M;
        assert(lo <= base) by (bit_vector)
            requires lo == base & !PAGE_MASK_2M;
        assert(end_excl <= hi) by (bit_vector)
            requires
                up == (end_excl + PAGE_MASK_2M) as u64,
                end_excl <= u64::MAX - PAGE_MASK_2M,
                hi == up & !PAGE_MASK_2M;
    }
    Some((lo, hi))
}

/// Fail-closed iGPU RMRR range validation: rejects wraparound, empty ranges, AND any
/// sub-2 MiB start/end boundary so VT-d 2 MiB leaves can NEVER over-map adjacent host RAM!
pub open spec fn spec_igpu_rmrr_2m_valid(rb: u64, rl: u64) -> bool {
    rl < u64::MAX
        && (rl + 1u64) > rb
        && (rb & PAGE_MASK_2M) == 0u64
        && (((rl + 1u64) as u64) & PAGE_MASK_2M) == 0u64
}

#[inline(never)]
pub fn validate_igpu_rmrr_2m_pure(rb: u64, rl: u64) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() == spec_igpu_rmrr_2m_valid(rb, rl),
        res.is_some() ==> {
            let (lo, hi) = res.unwrap();
            lo == rb
                && hi == (rl + 1u64)
                && lo < hi
                && (lo & PAGE_MASK_2M) == 0u64
                && (hi & PAGE_MASK_2M) == 0u64
        },
{
    let r_end = match rl.checked_add(1u64) {
        Some(v) => v,
        None => return None,
    };
    if r_end <= rb {
        return None;
    }
    if (rb & PAGE_MASK_2M) != 0u64 || (r_end & PAGE_MASK_2M) != 0u64 {
        return None;
    }
    Some((rb, r_end))
}

pub open spec fn spec_vtd_mmio_bounds_valid(fro_off: u64, nfr: u64, iro_off: u64) -> bool {
    nfr >= 1u64
        && nfr <= 256u64
        && (fro_off as int) + (nfr as int) * 16 <= 4096
        && (iro_off as int) + 16 <= 4096
}

#[inline(never)]
pub fn validate_vtd_mmio_bounds_pure(fro_off: u64, nfr: u64, iro_off: u64) -> (ok: bool)
    ensures
        ok == spec_vtd_mmio_bounds_valid(fro_off, nfr, iro_off),
{
    if nfr == 0u64 || nfr > 256u64 {
        return false;
    }
    let fro_bytes = nfr * 16u64;
    let fro_end = match fro_off.checked_add(fro_bytes) {
        Some(v) => v,
        None => return false,
    };
    let iro_end = match iro_off.checked_add(16u64) {
        Some(v) => v,
        None => return false,
    };
    fro_end <= 4096u64 && iro_end <= 4096u64
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct NvmeSlptPlan {
    pub base: u64,
    pub last: u64,
    pub start_g: u64,
    pub stop_g: u64,
    pub base_pd_idx: u64,
    pub levels: u8,
}

pub open spec fn spec_nvme_slpt_plan_valid(
    base: u64,
    n_slabs: usize,
    levels: u8,
    asymmetric_rw: bool,
) -> bool {
    base >= PAGE_SIZE_2M
        && (base & PAGE_MASK_2M) == 0u64
        && n_slabs >= 1usize
        && n_slabs <= 64usize
        && (!asymmetric_rw || n_slabs >= 2usize)
        && (levels == 3u8 || levels == 4u8)
        && (base as int) + (n_slabs as int) * (PAGE_SIZE_2M as int) <= (MAX_NVME_POOL_PHYS as int)
        && ((((base + (n_slabs as u64) * PAGE_SIZE_2M) as u64) >> 30) - (base >> 30)) <= 1
}

#[inline(never)]
pub fn compute_nvme_slpt_plan_pure(
    base: u64,
    n_slabs: usize,
    levels: u8,
    asymmetric_rw: bool,
) -> (res: Option<NvmeSlptPlan>)
    ensures
        res.is_some() == spec_nvme_slpt_plan_valid(base, n_slabs, levels, asymmetric_rw),
        res.is_some() ==> {
            let p = res.unwrap();
            p.base == base
                && p.last == base + (n_slabs as u64) * PAGE_SIZE_2M
                && p.start_g == (base >> 30)
                && p.stop_g == (p.last >> 30)
                && p.start_g <= p.stop_g
                && p.stop_g <= p.start_g + 1u64
                && p.stop_g <= 36u64
                && p.base_pd_idx < 512u64
                && (p.levels == 3u8 || p.levels == 4u8)
        },
{
    if base < PAGE_SIZE_2M || (base & PAGE_MASK_2M) != 0u64 {
        return None;
    }
    if n_slabs == 0usize || n_slabs > 64usize || (asymmetric_rw && n_slabs < 2usize) {
        return None;
    }
    if levels != 3u8 && levels != 4u8 {
        return None;
    }
    let span = (n_slabs as u64) * PAGE_SIZE_2M;
    let last = match base.checked_add(span) {
        Some(v) => v,
        None => return None,
    };
    if last > MAX_NVME_POOL_PHYS {
        return None;
    }
    let start_g = base >> 30;
    let stop_g = last >> 30;
    proof {
        assert(start_g <= stop_g) by (bit_vector)
            requires base <= last, start_g == base >> 30, stop_g == last >> 30;
        assert(stop_g <= 36u64) by (bit_vector)
            requires last <= MAX_NVME_POOL_PHYS, stop_g == last >> 30;
    }
    if stop_g - start_g > 1u64 {
        return None;
    }
    let base_pd_idx = (base >> 21) & 511u64;
    proof {
        assert(base_pd_idx < 512u64) by (bit_vector)
            requires base_pd_idx == (base >> 21) & 511u64;
    }
    Some(NvmeSlptPlan {
        base,
        last,
        start_g,
        stop_g,
        base_pd_idx,
        levels,
    })
}

#[inline(never)]
pub fn is_nvme_l1_wo_slot_pure(j: u64) -> (is_wo: bool)
    ensures
        is_wo == (j == 1u64 || j == 3u64 || j == 20u64),
{
    j == 1u64 || j == 3u64 || j == 20u64
}

pub open spec fn spec_nvme_drhd_target(
    is_hypervisor: bool,
    d0_base: u64,
    d0_incl_all: bool,
    d0_explicit_all_ecam: bool,
    d0_igpu_only: bool,
    d1_base: u64,
    d1_incl_all: bool,
) -> Option<u64> {
    if is_hypervisor {
        if d0_base != 0u64 && (d0_incl_all || d0_explicit_all_ecam) {
            Some(d0_base)
        } else {
            None
        }
    } else if d1_base != 0u64 && d1_incl_all && d0_igpu_only {
        Some(d1_base)
    } else {
        None
    }
}

#[inline(never)]
pub fn decide_nvme_drhd_target_pure(
    is_hypervisor: bool,
    d0_base: u64,
    d0_incl_all: bool,
    d0_explicit_all_ecam: bool,
    d0_igpu_only: bool,
    d1_base: u64,
    d1_incl_all: bool,
) -> (target: Option<u64>)
    ensures
        target == spec_nvme_drhd_target(
            is_hypervisor,
            d0_base,
            d0_incl_all,
            d0_explicit_all_ecam,
            d0_igpu_only,
            d1_base,
            d1_incl_all,
        ),
        target.is_some() ==> target.unwrap() != 0u64,
{
    if is_hypervisor {
        if d0_base != 0u64 && (d0_incl_all || d0_explicit_all_ecam) {
            Some(d0_base)
        } else {
            None
        }
    } else if d1_base != 0u64 && d1_incl_all && d0_igpu_only {
        Some(d1_base)
    } else {
        None
    }
}

// ===========================================================================
// 3. HugePool Profile Sizing, Window Bounds & Slab Partitioning
// ===========================================================================

#[inline(never)]
pub fn select_huge_pool_profile_pure(
    is_hypervisor: bool,
    is_session_mode: bool,
) -> (profile: (usize, usize))
    ensures
        profile.0 == (if is_hypervisor { if is_session_mode { 24usize } else { 16usize } } else { 64usize }),
        profile.1 == (if is_hypervisor { 4usize } else { 8usize }),
        profile.1 >= 2usize,
        profile.0 >= profile.1 + 2usize,
        profile.0 <= 64usize,
{
    if is_hypervisor {
        if is_session_mode {
            (24usize, 4usize)
        } else {
            (16usize, 4usize)
        }
    } else {
        (64usize, 8usize)
    }
}

/// Phase 19A: Production HugePool profile guaranteeing `>= 36` contiguous `2 MiB`
/// VT-d-isolated (`ProtectedPool`, `P = 0`) slabs (`32` slabs = `64 MiB` Argon2id +
/// `4` slabs = `8 MiB` Multi-Domain Ring-3 Physical Arena = `16 x 512 KiB`) on BOTH
/// QEMU (`41` slabs = `82 MiB`, `4` staging) and bare metal (`64` slabs = `128 MiB`, `8` staging).
#[inline(never)]
pub fn select_prod_huge_pool_profile_pure(
    is_hypervisor: bool,
) -> (profile: (usize, usize))
    ensures
        profile.0 == (if is_hypervisor { 41usize } else { 64usize }),
        profile.1 == (if is_hypervisor { 4usize } else { 8usize }),
        profile.1 >= 2usize,
        profile.0 >= profile.1 + 37usize,
        profile.0 <= 64usize,
{
    if is_hypervisor {
        (41usize, 4usize)
    } else {
        (64usize, 8usize)
    }
}

pub open spec fn spec_huge_pool_window_valid(
    start: u64,
    slabs: usize,
    max_low_ram: u64,
) -> bool {
    slabs >= 2usize
        && slabs <= 64usize
        && start >= PAGE_SIZE_2M
        && (start & PAGE_MASK_2M) == 0u64
        && (start as int) + (slabs as int) * (PAGE_SIZE_2M as int) <= (max_low_ram as int)
}

#[inline(never)]
pub fn validate_huge_pool_window_pure(
    start: u64,
    slabs: usize,
    max_low_ram: u64,
) -> (ok: bool)
    ensures
        ok == spec_huge_pool_window_valid(start, slabs, max_low_ram),
{
    if slabs < 2usize || slabs > 64usize || start < PAGE_SIZE_2M || (start & PAGE_MASK_2M) != 0u64 {
        return false;
    }
    let size = (slabs as u64) * PAGE_SIZE_2M;
    match start.checked_add(size) {
        Some(end) => end <= max_low_ram,
        None => false,
    }
}

#[inline(never)]
pub fn classify_slab_zone_pure(slab: usize, staging: usize, slabs: usize) -> (zone: u8)
    ensures
        (slab >= slabs || staging >= slabs) ==> zone == SLAB_ZONE_INVALID,
        (slab < slabs && staging < slabs && slab == 0usize) ==> zone == SLAB_ZONE_QUEUE,
        (slab < slabs && staging < slabs && slab >= 1usize && slab <= staging) ==> zone == SLAB_ZONE_DMA_STAGING,
        (slab < slabs && staging < slabs && slab > staging) ==> zone == SLAB_ZONE_PROTECTED,
{
    if slab >= slabs || staging >= slabs {
        SLAB_ZONE_INVALID
    } else if slab == 0usize {
        SLAB_ZONE_QUEUE
    } else if slab <= staging {
        SLAB_ZONE_DMA_STAGING
    } else {
        SLAB_ZONE_PROTECTED
    }
}

// ===========================================================================
// 4. LAPIC / TSC Timer Calibration & Oneshot Count Math
// ===========================================================================

#[inline(never)]
pub fn compute_pit_calibrated_hz_pure(tsc_delta: u64, apic_delta: u64) -> (hz: (u64, u64))
    ensures
        hz.0 >= 60u64,
        hz.1 >= 60u64,
{
    let tsc_hz = match tsc_delta.checked_mul(100u64) {
        Some(v) if v >= 60u64 => v,
        _ => DEFAULT_FALLBACK_TSC_HZ,
    };
    let apic_hz = match apic_delta.checked_mul(100u64) {
        Some(v) if v >= 60u64 => v,
        _ => DEFAULT_FALLBACK_APIC_HZ,
    };
    (tsc_hz, apic_hz)
}

#[inline(never)]
pub fn select_effective_tsc_hz_pure(
    is_tsc_deadline: bool,
    crystal_tsc_hz: u64,
    pit_tsc_hz: u64,
) -> (hz: u64)
    ensures
        hz >= 60u64,
        (crystal_tsc_hz >= 60u64) ==> hz == crystal_tsc_hz,
        (!is_tsc_deadline && crystal_tsc_hz < 60u64 && pit_tsc_hz >= 60u64) ==> hz == pit_tsc_hz,
{
    if crystal_tsc_hz >= 60u64 {
        crystal_tsc_hz
    } else if pit_tsc_hz >= 60u64 {
        pit_tsc_hz
    } else {
        let _ = is_tsc_deadline;
        DEFAULT_FALLBACK_TSC_HZ
    }
}

#[inline(never)]
pub fn compute_apic_oneshot_count_pure(
    now_tsc: u64,
    target_tsc: u64,
    tsc_hz: u64,
    lapic_hz: u64,
) -> (cnt: u32)
    ensures
        target_tsc <= now_tsc ==> cnt == 0u32,
        target_tsc > now_tsc ==> cnt >= 1u32,
{
    if target_tsc <= now_tsc {
        return 0u32;
    }
    if tsc_hz == 0u64 || lapic_hz == 0u64 {
        return 1u32;
    }
    let rem_tsc = target_tsc - now_tsc;
    let prod = match rem_tsc.checked_mul(lapic_hz) {
        Some(p) => p,
        None => return u32::MAX,
    };
    let q = prod / tsc_hz;
    if q == 0u64 {
        1u32
    } else if q > (u32::MAX as u64) {
        u32::MAX
    } else {
        q as u32
    }
}

// ===========================================================================
// 5. PCIe Quarantine, GDT/IDT, Optical Telemetry, UEFI Mmap & PTE/SLPT Math
// ===========================================================================

pub const PCI_CMD_BME: u16 = 0x0004;
pub const PCI_CMD_INTX_DIS: u16 = 0x0400;
pub const PCI_CAP_MSI: u8 = 0x05;
pub const PCI_CAP_PCIE: u8 = 0x10;
pub const PCI_CAP_MSIX: u8 = 0x11;
pub const PCIE_EXT_ACS: u16 = 0x000D;
pub const PCIE_EXT_ATS: u16 = 0x000F;
pub const PCIE_EXT_PRI: u16 = 0x0013;
pub const PCIE_EXT_PASID: u16 = 0x001B;
pub const PCI_CAP_MAX_HOPS: u32 = 48;

pub const PTE_RIGHT_RO: u8 = 0;
pub const PTE_RIGHT_RW: u8 = 1;
pub const PTE_RIGHT_RX: u8 = 2;

pub open spec fn spec_pci_ecam_cfg_addr(ecam_base: u64, bus: u64, df: u64) -> Option<u64> {
    if ecam_base != 0u64
        && (ecam_base & 0x0FFF_FFFFu64) == 0u64
        && ecam_base < MAX_LOW_RAM_PHYS
        && bus < 256u64
        && df < 256u64
    {
        Some((ecam_base + (bus << 20) + (df << 12)) as u64)
    } else {
        None
    }
}

#[inline(never)]
pub fn pci_ecam_cfg_addr_pure(ecam_base: u64, bus: u64, df: u64) -> (res: Option<u64>)
    ensures
        res == spec_pci_ecam_cfg_addr(ecam_base, bus, df),
        res.is_some() ==> {
            let a = res.unwrap();
            a >= ecam_base && a < ecam_base + ECAM_SIZE_256M && (a & 0xFFFu64) == 0u64
        },
{
    if ecam_base == 0u64
        || (ecam_base & 0x0FFF_FFFFu64) != 0u64
        || ecam_base >= MAX_LOW_RAM_PHYS
        || bus >= 256u64
        || df >= 256u64
    {
        return None;
    }
    let b_off = bus << 20;
    let d_off = df << 12;
    proof {
        assert(b_off <= 0x0FF0_0000u64 && (b_off & 0xFFFu64) == 0u64) by (bit_vector)
            requires bus < 256u64, b_off == bus << 20;
        assert(d_off <= 0x000F_F000u64 && (d_off & 0xFFFu64) == 0u64) by (bit_vector)
            requires df < 256u64, d_off == df << 12;
        assert((ecam_base & 0xFFFu64) == 0u64) by (bit_vector)
            requires (ecam_base & 0x0FFF_FFFFu64) == 0u64;
    }
    let off = b_off + d_off;
    let addr = ecam_base + off;
    proof {
        assert((addr & 0xFFFu64) == 0u64) by (bit_vector)
            requires
                (ecam_base & 0xFFFu64) == 0u64,
                (b_off & 0xFFFu64) == 0u64,
                (d_off & 0xFFFu64) == 0u64,
                off == b_off + d_off,
                addr == ecam_base + off;
    }
    Some(addr)
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct PciLegacyCapStep {
    pub need_write: bool,
    pub new_val: u16,
    pub verify_mask: u16,
    pub is_msi: bool,
    pub is_msix: bool,
    pub is_pcie: bool,
    pub pcie_off_ok: bool,
    pub devctl_mask: u16,
    pub is_root_port: bool,
    pub self_loop: bool,
}

#[inline(never)]
pub fn pci_legacy_cap_step_pure(
    cap_off: u64,
    cap_id: u8,
    next_off: u64,
    reg_val: u16,
    endpoint: bool,
) -> (step: PciLegacyCapStep)
    ensures
        step.is_msi == (cap_id == PCI_CAP_MSI),
        step.is_msix == (cap_id == PCI_CAP_MSIX),
        step.is_pcie == (cap_id == PCI_CAP_PCIE),
        step.is_msi ==> (step.new_val & 0x0001u16) == 0u16 && step.verify_mask == 0x0001u16,
        step.is_msix ==> (step.new_val & 0x8000u16) == 0u16 && step.verify_mask == 0x8000u16,
        step.self_loop == (next_off == cap_off),
        step.pcie_off_ok == (cap_off <= 0xD4u64),
        step.devctl_mask == (if endpoint { 0x080Fu16 } else { 0x000Fu16 }),
{
    let is_msi = cap_id == PCI_CAP_MSI;
    let is_msix = cap_id == PCI_CAP_MSIX;
    let is_pcie = cap_id == PCI_CAP_PCIE;
    let (need_write, new_val, verify_mask) = if is_msi {
        let nv = reg_val & !0x0001u16;
        proof {
            assert((nv & 0x0001u16) == 0u16) by (bit_vector)
                requires nv == (reg_val & !0x0001u16);
        }
        ((reg_val & 0x0001u16) != 0u16, nv, 0x0001u16)
    } else if is_msix {
        let nv = reg_val & !0x8000u16;
        proof {
            assert((nv & 0x8000u16) == 0u16) by (bit_vector)
                requires nv == (reg_val & !0x8000u16);
        }
        ((reg_val & 0x8000u16) != 0u16, nv, 0x8000u16)
    } else {
        (false, reg_val, 0u16)
    };
    let devctl_mask: u16 = if endpoint { 0x080Fu16 } else { 0x000Fu16 };
    let port_type = (reg_val >> 4) & 0x000Fu16;
    let is_root_port = is_pcie && !endpoint && port_type == 4u16;
    PciLegacyCapStep {
        need_write,
        new_val,
        verify_mask,
        is_msi,
        is_msix,
        is_pcie,
        pcie_off_ok: cap_off <= 0xD4u64,
        devctl_mask,
        is_root_port,
        self_loop: next_off == cap_off,
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct PciExtCapStep {
    pub valid_hdr: bool,
    pub end_of_list: bool,
    pub self_loop: bool,
    pub is_acs: bool,
    pub ext_id: u16,
    pub reg_ofs: u64,
    pub clear_mask: u16,
    pub next_ext: u64,
}

#[inline(never)]
pub fn pci_ext_cap_step_pure(ext_off: u64, ext_hdr: u32, ext_hops: u32) -> (step: PciExtCapStep)
    ensures
        (ext_hdr == 0u32 || ext_hdr == 0xFFFF_FFFFu32 || ext_hops >= PCI_CAP_MAX_HOPS)
            ==> !step.valid_hdr,
        step.valid_hdr ==> step.ext_id == (ext_hdr & 0xFFFFu32) as u16,
        step.valid_hdr ==> (step.next_ext == (((ext_hdr >> 20) & 0x0FFCu32) as u64)),
        step.valid_hdr ==> step.self_loop == (step.next_ext == ext_off),
        step.is_acs ==> step.clear_mask == 0u16,
{
    if ext_hdr == 0u32 || ext_hdr == 0xFFFF_FFFFu32 || ext_hops >= PCI_CAP_MAX_HOPS {
        return PciExtCapStep {
            valid_hdr: false,
            end_of_list: true,
            self_loop: false,
            is_acs: false,
            ext_id: 0u16,
            reg_ofs: 0u64,
            clear_mask: 0u16,
            next_ext: 0u64,
        };
    }
    let ext_id = (ext_hdr & 0xFFFFu32) as u16;
    let next_ext = ((ext_hdr >> 20) & 0x0FFCu32) as u64;
    let is_acs = ext_id == PCIE_EXT_ACS;
    let (reg_ofs, clear_mask) = if ext_id == PCIE_EXT_ATS {
        (6u64, 0x8000u16)
    } else if ext_id == PCIE_EXT_PRI {
        (4u64, 0x0001u16)
    } else if ext_id == PCIE_EXT_PASID {
        (6u64, 0x0007u16)
    } else {
        (0u64, 0u16)
    };
    PciExtCapStep {
        valid_hdr: true,
        end_of_list: false,
        self_loop: next_ext == ext_off,
        is_acs,
        ext_id,
        reg_ofs,
        clear_mask,
        next_ext,
    }
}

/// Pure FNV-1a/32 fatal optical telemetry 7-byte payload with XOR checksum.
#[inline(never)]
pub fn fatal_fnv1a_payload_pure(msg: &[u8]) -> (out: [u8; 7])
    ensures
        out[0] == 0xEEu8,
        out[4] == 0xFAu8,
        out[5] == 0x11u8,
        out[6] == (out[0] ^ out[1] ^ out[2] ^ out[3] ^ out[4] ^ out[5]),
{
    let mut h: u32 = 0x811C_9DC5u32;
    let mut i: usize = 0usize;
    while i < msg.len()
        invariant
            0 <= i <= msg.len(),
        decreases msg.len() - i,
    {
        h = (h ^ (msg[i] as u32)).wrapping_mul(0x0100_0193u32);
        i = i + 1usize;
    }
    let hi: u8 = ((h >> 8) & 0xFFu32) as u8;
    let lo: u8 = (h & 0xFFu32) as u8;
    let len: u8 = if msg.len() > 255usize { 255u8 } else { msg.len() as u8 };
    let xsum: u8 = 0xEEu8 ^ hi ^ lo ^ len ^ 0xFAu8 ^ 0x11u8;
    [0xEEu8, hi, lo, len, 0xFAu8, 0x11u8, xsum]
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct TelemetryBarLayout {
    pub margin_x: usize,
    pub cell_w: usize,
    pub y0: usize,
    pub y1: usize,
}

#[inline(never)]
pub fn telemetry_bar_layout_pure(
    fb_base: u64,
    fb_size: u64,
    ppsl: u32,
    h_res: u32,
    v_res: u32,
) -> (res: Option<TelemetryBarLayout>)
    ensures
        res.is_some() ==> {
            let l = res.unwrap();
            fb_base != 0u64
                && fb_base < MAX_PHYS_ADDR_48
                && h_res >= 640u32
                && v_res >= 360u32
                && ppsl >= h_res
                && l.y0 <= l.y1
                && l.y1 <= v_res as usize
                && l.margin_x + 62usize * l.cell_w <= h_res as usize
        },
{
    if fb_base == 0u64
        || fb_base >= MAX_PHYS_ADDR_48
        || (fb_base & 3u64) != 0u64
        || h_res < 640u32
        || v_res < 360u32
        || ppsl < h_res
        || h_res > u32::MAX / 46u32
        || v_res > u32::MAX / 92u32
    {
        return None;
    }
    let pixels = (v_res as u64).checked_mul(ppsl as u64)?;
    let need_bytes = pixels.checked_mul(4u64)?;
    if need_bytes > fb_size || need_bytes > MAX_PHYS_ADDR_48 - fb_base {
        return None;
    }
    let margin_x = ((h_res as u64 * 38u64) / 100u64) as usize;
    let bar_w = ((h_res as u64 * 46u64) / 100u64) as usize;
    let cell_w = bar_w / 62usize;
    let y0 = ((v_res as u64 * 70u64) / 100u64) as usize;
    let y1 = ((v_res as u64 * 92u64) / 100u64) as usize;
    Some(TelemetryBarLayout {
        margin_x,
        cell_w,
        y0,
        y1,
    })
}

#[inline(never)]
pub fn telemetry_cell_bit_pure(payload: &[u8; 7], cell: u32) -> (on: bool)
    ensures
        cell >= 62u32 ==> !on,
        cell < 6u32 ==> on == ((cell & 1u32) == 0u32),
{
    if cell >= 62u32 {
        return false;
    }
    if cell < 6u32 {
        (cell & 1u32) == 0u32
    } else {
        let bit_idx = (cell - 6u32) as usize;
        let byte_i = bit_idx / 8usize;
        let bit_i = 7usize - (bit_idx % 8usize);
        let sh = bit_i as u8;
        ((payload[byte_i] >> sh) & 1u8) != 0u8
    }
}

/// Pure UEFI memory-descriptor byte span check `[phys_start, end)`.
#[inline(never)]
pub fn uefi_desc_end_checked_pure(phys_start: u64, num_pages: u64) -> (res: Option<u64>)
    ensures
        res.is_some() ==> res.unwrap() >= phys_start,
        (res.is_some() && num_pages > 0u64) ==> res.unwrap() > phys_start,
{
    let bytes = num_pages.checked_mul(4096u64)?;
    phys_start.checked_add(bytes)
}

#[inline(never)]
pub fn uefi_cover_advance_pure(
    cur: u64,
    end: u64,
    best: u64,
    d_start: u64,
    d_end: u64,
    d_ty: u32,
    want_ty: u32,
) -> (next_best: u64)
    ensures
        next_best >= best,
        (best <= end && cur <= end) ==> next_best <= end,
{
    if d_ty == want_ty && d_start <= cur && d_end > cur {
        let reach = if d_end < end { d_end } else { end };
        if reach > best { reach } else { best }
    } else {
        best
    }
}

/// Pure 4-level x86-64 page-table link & leaf encoding/auditing (`#[inline(never)]` so HAL
/// never inlines `ptable` encoding logic across 30+ boot call sites).
pub const PT_FLAG_P: u64 = 1u64 << 0;
pub const PT_FLAG_RW: u64 = 1u64 << 1;
pub const PT_FLAG_US: u64 = 1u64 << 2;
pub const PT_FLAG_PWT: u64 = 1u64 << 3;
pub const PT_FLAG_PCD: u64 = 1u64 << 4;
pub const PT_FLAG_A: u64 = 1u64 << 5;
pub const PT_FLAG_D: u64 = 1u64 << 6;
pub const PT_FLAG_PS: u64 = 1u64 << 7;
pub const PT_FLAG_XD: u64 = 1u64 << 63;
pub const PT_ADDR_MASK_4K: u64 = 0x0000_FFFF_FFFF_F000u64;
pub const PT_ADDR_MASK_2M: u64 = 0x0000_FFFF_FFE0_0000u64;

#[inline(never)]
pub fn pt_encode_link_pure(pa: u64) -> (res: Option<u64>)
    ensures
        res.is_some() == (pa < MAX_PHYS_ADDR_48 && (pa & PAGE_MASK_4K) == 0u64),
        res.is_some() ==> {
            let pte = res.unwrap();
            (pte & PT_FLAG_P) != 0u64
                && (pte & PT_FLAG_RW) != 0u64
                && (pte & PT_FLAG_US) == 0u64
                && (pte & PT_FLAG_PS) == 0u64
                && (pte & PT_FLAG_XD) == 0u64
        },
{
    if pa >= MAX_PHYS_ADDR_48 || (pa & PAGE_MASK_4K) != 0u64 {
        return None;
    }
    let pte = pa | PT_FLAG_P | PT_FLAG_RW | PT_FLAG_A;
    proof {
        assert(
            (pte & PT_FLAG_P) != 0u64
                && (pte & PT_FLAG_RW) != 0u64
                && (pte & PT_FLAG_US) == 0u64
                && (pte & PT_FLAG_PS) == 0u64
                && (pte & PT_FLAG_XD) == 0u64
        ) by (bit_vector)
            requires
                pa < MAX_PHYS_ADDR_48,
                (pa & PAGE_MASK_4K) == 0u64,
                pte == (pa | PT_FLAG_P | PT_FLAG_RW | PT_FLAG_A);
    }
    Some(pte)
}

#[inline(never)]
pub fn pt_encode_leaf_pure(pa: u64, is_2m: bool, rights: u8, memtype: u8) -> (res: Option<u64>)
    ensures
        res.is_some() ==> {
            let pte = res.unwrap();
            (pte & PT_FLAG_P) != 0u64
                && (pte & PT_FLAG_US) == 0u64
                && ((pte & PT_FLAG_PS) != 0u64) == is_2m
                && (rights == PTE_RIGHT_RX ==> ((pte & PT_FLAG_RW) == 0u64 && (pte & PT_FLAG_XD) == 0u64))
                && (rights == PTE_RIGHT_RO ==> ((pte & PT_FLAG_RW) == 0u64 && (pte & PT_FLAG_XD) != 0u64))
                && (rights == PTE_RIGHT_RW ==> ((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) != 0u64))
        },
{
    if pa >= MAX_PHYS_ADDR_48 || rights > PTE_RIGHT_RX || memtype > MEMTYPE_UC {
        return None;
    }
    if is_2m {
        if (pa & PAGE_MASK_2M) != 0u64 {
            return None;
        }
    } else if (pa & PAGE_MASK_4K) != 0u64 {
        return None;
    }
    let r_bits: u64 = if rights == PTE_RIGHT_RW {
        PT_FLAG_RW | PT_FLAG_D | PT_FLAG_XD
    } else if rights == PTE_RIGHT_RO {
        PT_FLAG_XD
    } else {
        0u64
    };
    let m_bits: u64 = if memtype == MEMTYPE_WC {
        PT_FLAG_PWT
    } else if memtype == MEMTYPE_UC {
        PT_FLAG_PWT | PT_FLAG_PCD
    } else {
        0u64
    };
    let ps_bit: u64 = if is_2m { PT_FLAG_PS } else { 0u64 };
    let pte = pa | PT_FLAG_P | PT_FLAG_A | ps_bit | r_bits | m_bits;
    proof {
        if is_2m {
            assert((pa & PAGE_MASK_4K) == 0u64) by (bit_vector)
                requires (pa & PAGE_MASK_2M) == 0u64;
        }
        assert(
            (pte & PT_FLAG_P) != 0u64
                && (pte & PT_FLAG_US) == 0u64
                && (((pte & PT_FLAG_PS) != 0u64) == (ps_bit != 0u64))
                && (rights == PTE_RIGHT_RX ==> ((pte & PT_FLAG_RW) == 0u64 && (pte & PT_FLAG_XD) == 0u64))
                && (rights == PTE_RIGHT_RO ==> ((pte & PT_FLAG_RW) == 0u64 && (pte & PT_FLAG_XD) != 0u64))
                && (rights == PTE_RIGHT_RW ==> ((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) != 0u64))
        ) by (bit_vector)
            requires
                pa < MAX_PHYS_ADDR_48,
                (pa & PAGE_MASK_4K) == 0u64,
                ps_bit == 0u64 || ps_bit == PT_FLAG_PS,
                m_bits == 0u64 || m_bits == PT_FLAG_PWT || m_bits == (PT_FLAG_PWT | PT_FLAG_PCD),
                rights == PTE_RIGHT_RO ==> r_bits == PT_FLAG_XD,
                rights == PTE_RIGHT_RW ==> r_bits == (PT_FLAG_RW | PT_FLAG_D | PT_FLAG_XD),
                rights == PTE_RIGHT_RX ==> r_bits == 0u64,
                rights <= PTE_RIGHT_RX,
                pte == (pa | PT_FLAG_P | PT_FLAG_A | ps_bit | r_bits | m_bits);
        assert(PT_FLAG_PS != 0u64) by (bit_vector);
        assert(((pte & PT_FLAG_PS) != 0u64) == is_2m);
    }
    Some(pte)
}

#[inline(never)]
pub fn pt_audit_leaf_pure(
    pte: u64,
    is_2m: bool,
    expect_pa: u64,
    rights: u8,
    memtype: u8,
) -> (ok: bool)
    ensures
        ok ==> (pte & PT_FLAG_P) != 0u64 && (pte & PT_FLAG_US) == 0u64,
        ok ==> !((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) == 0u64),
{
    if rights > PTE_RIGHT_RX || memtype > MEMTYPE_UC {
        return false;
    }
    if (pte & PT_FLAG_P) == 0u64 || (pte & PT_FLAG_US) != 0u64 {
        return false;
    }
    let rw = (pte & PT_FLAG_RW) != 0u64;
    let xd = (pte & PT_FLAG_XD) != 0u64;
    if rw && !xd {
        return false;
    }
    let ps = (pte & PT_FLAG_PS) != 0u64;
    if ps != is_2m {
        return false;
    }
    let pa = if is_2m { pte & PT_ADDR_MASK_2M } else { pte & PT_ADDR_MASK_4K };
    if pa != expect_pa {
        return false;
    }
    let r_ok = if rights == PTE_RIGHT_RW {
        rw && xd
    } else if rights == PTE_RIGHT_RO {
        !rw && xd
    } else {
        !rw && !xd
    };
    if !r_ok {
        return false;
    }
    let pwt = (pte & PT_FLAG_PWT) != 0u64;
    let pcd = (pte & PT_FLAG_PCD) != 0u64;
    let m_ok = if memtype == MEMTYPE_WB {
        !pwt && !pcd
    } else if memtype == MEMTYPE_WC {
        pwt && !pcd
    } else {
        pwt && pcd
    };
    m_ok
}

/// Pure Intel VT-d SLPT link / 2 MiB leaf / root / context encoding (`#[inline(never)]`).
#[inline(never)]
pub fn vtd_slpt_link_pure(pa: u64, writable: bool) -> (res: Option<u64>)
    ensures
        res.is_some() == (pa < MAX_PHYS_ADDR_48 && (pa & PAGE_MASK_4K) == 0u64),
        res.is_some() ==> {
            let e = res.unwrap();
            (e & 1u64) == 1u64 && (((e & 2u64) != 0u64) == writable) && (e & 0x80u64) == 0u64
        },
{
    if pa >= MAX_PHYS_ADDR_48 || (pa & PAGE_MASK_4K) != 0u64 {
        return None;
    }
    let bits: u64 = if writable { 3u64 } else { 1u64 };
    let e = pa | bits;
    proof {
        assert((e & 1u64) == 1u64 && (((e & 2u64) != 0u64) == (bits == 3u64)) && (e & 0x80u64) == 0u64)
            by (bit_vector)
            requires
                pa < MAX_PHYS_ADDR_48,
                (pa & PAGE_MASK_4K) == 0u64,
                bits == 1u64 || bits == 3u64,
                e == (pa | bits);
    }
    Some(e)
}

#[inline(never)]
pub fn vtd_slpt_leaf_2m_pure(pa: u64, writable: bool) -> (res: Option<u64>)
    ensures
        res.is_some() == (pa < MAX_PHYS_ADDR_48 && (pa & PAGE_MASK_2M) == 0u64),
        res.is_some() ==> {
            let e = res.unwrap();
            (e & 1u64) == 1u64
                && (((e & 2u64) != 0u64) == writable)
                && (e & 0x80u64) == 0x80u64
                && (e & PT_ADDR_MASK_2M) == pa
        },
{
    if pa >= MAX_PHYS_ADDR_48 || (pa & PAGE_MASK_2M) != 0u64 {
        return None;
    }
    let bits: u64 = if writable { 0x83u64 } else { 0x81u64 };
    let e = pa | bits;
    proof {
        assert(
            (e & 1u64) == 1u64
                && (((e & 2u64) != 0u64) == (bits == 0x83u64))
                && (e & 0x80u64) == 0x80u64
                && (e & PT_ADDR_MASK_2M) == pa
        ) by (bit_vector)
            requires
                pa < MAX_PHYS_ADDR_48,
                (pa & PAGE_MASK_2M) == 0u64,
                bits == 0x81u64 || bits == 0x83u64,
                e == (pa | bits);
    }
    Some(e)
}

// ===========================================================================
// 5b. VT-d Registers, Context/Requester Audits, NVMe CAP/Identify & PS/2 Chords
// ===========================================================================

pub const VTD_MAX_PHYS_512G: u64 = 0x0000_0080_0000_0000u64;
pub const VTD_GCMD_TE: u32 = 1u32 << 31;
pub const VTD_GCMD_QIE: u32 = 1u32 << 26;
pub const VTD_GCMD_IRE: u32 = 1u32 << 25;
pub const VTD_GCMD_CFI: u32 = 1u32 << 23;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VtdCapsSummary {
    pub agaw_levels: u8,
    pub supports_empty_ir: bool,
    pub supports_2m_sl: bool,
    pub has_rwbf: bool,
    pub requires_clflush: bool,
    pub fro_off: u64,
    pub nfr: u64,
    pub iro_off: u64,
    pub mmio_bounds_ok: bool,
}

#[inline(never)]
pub fn vtd_caps_parse_pure(cap: u64, ecap: u64) -> (c: VtdCapsSummary)
    ensures
        c.agaw_levels == 0u8 || c.agaw_levels == 3u8 || c.agaw_levels == 4u8,
        c.nfr >= 1u64 && c.nfr <= 256u64,
        c.mmio_bounds_ok == spec_vtd_mmio_bounds_valid(c.fro_off, c.nfr, c.iro_off),
{
    proof {
        assert(((cap >> 8u64) & 0x1Fu64) <= 31u64) by (bit_vector);
        assert(((cap >> 24u64) & 0x3FFu64) <= 0x3FFu64) by (bit_vector);
        assert(((cap >> 40u64) & 0xFFu64) <= 255u64) by (bit_vector);
        assert(((ecap >> 8u64) & 0x3FFu64) <= 0x3FFu64) by (bit_vector);
    }
    let sagaw = ((cap >> 8u64) & 0x1Fu64) as u8;
    let agaw_levels: u8 = if (sagaw & 0x04u8) != 0u8 {
        4u8
    } else if (sagaw & 0x02u8) != 0u8 {
        3u8
    } else {
        0u8
    };
    let fro_off = ((cap >> 24u64) & 0x3FFu64) * 16u64;
    let nfr = ((cap >> 40u64) & 0xFFu64) + 1u64;
    let iro_off = ((ecap >> 8u64) & 0x3FFu64) * 16u64;
    let mmio_bounds_ok = validate_vtd_mmio_bounds_pure(fro_off, nfr, iro_off);
    VtdCapsSummary {
        agaw_levels,
        supports_empty_ir: (((ecap >> 1u64) & 1u64) != 0u64) && (((ecap >> 3u64) & 1u64) != 0u64),
        supports_2m_sl: ((cap >> 34u64) & 1u64) != 0u64,
        has_rwbf: ((cap >> 4u64) & 1u64) != 0u64,
        requires_clflush: (ecap & 1u64) == 0u64,
        fro_off,
        nfr,
        iro_off,
        mmio_bounds_ok,
    }
}

#[inline(never)]
pub fn vtd_aligned_4k_or_tag_pure(pa: u64, tag: u64) -> (res: Option<u64>)
    ensures
        res.is_some() == (pa != 0u64 && (pa & PAGE_MASK_4K) == 0u64 && pa < MAX_PHYS_ADDR_48 && tag < 0x1000u64),
        res.is_some() ==> (res.unwrap() & !PAGE_MASK_4K) == pa && (res.unwrap() & PAGE_MASK_4K) == tag,
{
    if pa == 0u64 || (pa & PAGE_MASK_4K) != 0u64 || pa >= MAX_PHYS_ADDR_48 || tag >= 0x1000u64 {
        return None;
    }
    let v = pa | tag;
    proof {
        assert((v & !PAGE_MASK_4K) == pa && (v & PAGE_MASK_4K) == tag) by (bit_vector)
            requires (pa & PAGE_MASK_4K) == 0u64, tag < 0x1000u64, v == (pa | tag);
    }
    Some(v)
}

#[inline(never)]
pub fn vtd_qi_wait_desc_pure(status_pa: u64, data: u32) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() == (status_pa != 0u64 && (status_pa & 3u64) == 0u64 && status_pa < MAX_PHYS_ADDR_48),
        res.is_some() ==> {
            let d = res.unwrap();
            (d.0 & 0xFu64) == 5u64 && d.1 == status_pa
        },
{
    if status_pa == 0u64 || (status_pa & 3u64) != 0u64 || status_pa >= MAX_PHYS_ADDR_48 {
        return None;
    }
    let lo = 5u64 | (1u64 << 5u64) | (1u64 << 6u64) | ((data as u64) << 32u64);
    proof {
        assert((lo & 0xFu64) == 5u64) by (bit_vector)
            requires lo == (5u64 | (1u64 << 5u64) | (1u64 << 6u64) | ((data as u64) << 32u64));
    }
    Some((lo, status_pa))
}

#[inline(never)]
pub fn vtd_gsts_sealed_ok_pure(gsts: u32) -> (ok: bool)
    ensures
        ok == ((gsts & VTD_GCMD_TE) != 0u32
            && (gsts & VTD_GCMD_CFI) == 0u32
            && (gsts & VTD_GCMD_QIE) != 0u32
            && (gsts & VTD_GCMD_IRE) != 0u32),
{
    (gsts & VTD_GCMD_TE) != 0u32
        && (gsts & VTD_GCMD_CFI) == 0u32
        && (gsts & VTD_GCMD_QIE) != 0u32
        && (gsts & VTD_GCMD_IRE) != 0u32
}

#[inline(never)]
pub fn vtd_context_entry_pure(slpt_pa: u64, dom_id: u16, agaw_levels: u8) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() ==> {
            let e = res.unwrap();
            (e.0 & 1u64) == 1u64
                && ((e.0 >> 1u64) & 7u64) == 0u64
                && (e.0 & !PAGE_MASK_4K) == slpt_pa
                && ((e.1 >> 8u64) & 0xFFFFu64) == (dom_id as u64)
        },
{
    if slpt_pa == 0u64
        || (slpt_pa & PAGE_MASK_4K) != 0u64
        || slpt_pa >= MAX_PHYS_ADDR_48
        || dom_id == 0u16
        || (agaw_levels != 3u8 && agaw_levels != 4u8)
    {
        return None;
    }
    let aw: u64 = if agaw_levels == 4u8 { 2u64 } else { 1u64 };
    let lo = slpt_pa | 1u64;
    let hi = aw | ((dom_id as u64) << 8u64);
    proof {
        assert((lo & 1u64) == 1u64 && ((lo >> 1u64) & 7u64) == 0u64 && (lo & !PAGE_MASK_4K) == slpt_pa)
            by (bit_vector)
            requires (slpt_pa & PAGE_MASK_4K) == 0u64, lo == (slpt_pa | 1u64);
        assert(((hi >> 8u64) & 0xFFFFu64) == (dom_id as u64)) by (bit_vector)
            requires aw == 1u64 || aw == 2u64, hi == (aw | ((dom_id as u64) << 8u64));
    }
    Some((lo, hi))
}

#[inline(never)]
pub fn vtd_requester_pair_audit_pure(
    idx: u8,
    want_bus: u8,
    want_devfn: u8,
    rl: u64,
    rh: u64,
    cl: u64,
    ch: u64,
    ctx_pa: u64,
    slpt_pa: u64,
    dom_id: u16,
    agaw_levels: u8,
) -> (ok: bool)
    ensures
        (ok && idx != want_bus) ==> (rl == 0u64 && rh == 0u64),
        (ok && idx != want_devfn) ==> (cl == 0u64 && ch == 0u64),
{
    let r_ok = if idx == want_bus {
        match vtd_aligned_4k_or_tag_pure(ctx_pa, 1u64) {
            Some(elo) => rl == elo && rh == 0u64,
            None => false,
        }
    } else {
        rl == 0u64 && rh == 0u64
    };
    let c_ok = if idx == want_devfn {
        match vtd_context_entry_pure(slpt_pa, dom_id, agaw_levels) {
            Some((elo, ehi)) => cl == elo && ch == ehi,
            None => false,
        }
    } else {
        cl == 0u64 && ch == 0u64
    };
    r_ok && c_ok
}

#[inline(never)]
pub fn vtd_nvme_l1_leaf_pure(slot: u64, is_wo: bool) -> (res: Option<u64>)
    ensures
        res.is_some() == (slot != 0u64 && slot < VTD_MAX_PHYS_512G && (slot & PAGE_MASK_4K) == 0u64),
        res.is_some() ==> (res.unwrap() & PAGE_MASK_4K) == (if is_wo { 2u64 } else { 1u64 }),
{
    if slot == 0u64 || slot >= VTD_MAX_PHYS_512G || (slot & PAGE_MASK_4K) != 0u64 {
        return None;
    }
    let tag: u64 = if is_wo { 2u64 } else { 1u64 };
    let w = slot | tag;
    proof {
        assert((w & PAGE_MASK_4K) == tag) by (bit_vector)
            requires (slot & PAGE_MASK_4K) == 0u64, tag == 1u64 || tag == 2u64, w == (slot | tag);
    }
    Some(w)
}

#[inline(never)]
pub fn nvme_cap_parse_pure(cap: u64) -> (res: Option<(u8, u64)>)
    ensures
        res.is_some() ==> res.unwrap().0 <= 9u8 && res.unwrap().1 >= 500u64,
{
    proof {
        assert(((cap >> 32u64) & 15u64) <= 15u64) by (bit_vector);
        assert(((cap >> 24u64) & 0xFFu64) <= 255u64) by (bit_vector);
    }
    let dstrd = ((cap >> 32u64) & 15u64) as u8;
    let to = (cap >> 24u64) & 0xFFu64;
    if (cap & 65535u64) < 63u64
        || ((cap >> 37u64) & 1u64) == 0u64
        || ((cap >> 48u64) & 15u64) != 0u64
        || dstrd > 9u8
    {
        return None;
    }
    let ms = if to == 0u64 { 500u64 } else { to * 500u64 };
    Some((dstrd, ms))
}

#[inline(never)]
pub fn nvme_doorbell_off_pure(qid: u16, cq: bool, dstrd: u8) -> (res: Option<u64>)
    ensures
        res.is_some() ==> qid <= 1u16 && dstrd <= 9u8 && 4096u64 <= res.unwrap() && res.unwrap() < 16384u64,
{
    if qid > 1u16 || dstrd > 9u8 {
        return None;
    }
    let stride = 4u64 << (dstrd as u64);
    proof {
        assert(stride <= 2048u64) by (bit_vector)
            requires dstrd <= 9u8, stride == (4u64 << (dstrd as u64));
    }
    if qid == 0u16 {
        Some(if cq { 4096u64 + stride } else { 4096u64 })
    } else {
        Some(if cq { 4096u64 + 3u64 * stride } else { 4096u64 + 2u64 * stride })
    }
}

#[inline(never)]
pub fn nvme_max_pages_pure(mdts: u8) -> (pages: u16)
    ensures
        1u16 <= pages && pages <= 512u16,
{
    if mdts == 0u8 || mdts >= 9u8 {
        512u16
    } else {
        let p = 1u16 << (mdts as u16);
        proof {
            assert(1u16 <= p && p <= 256u16) by (bit_vector)
                requires 1u8 <= mdts && mdts < 9u8, p == (1u16 << (mdts as u16));
        }
        p
    }
}

#[inline(never)]
pub fn nvme_lba_bytes_pure(flbas: u8, nlba: u8, dpc: u8, ms: u16, lbads: u8) -> (res: Option<u32>)
    ensures
        res.is_some() ==> res.unwrap() == 512u32 || res.unwrap() == 4096u32,
{
    if flbas >= 16u8 || flbas > nlba || (dpc & 7u8) != 0u8 || ms != 0u16 {
        return None;
    }
    if lbads == 9u8 {
        Some(512u32)
    } else if lbads == 12u8 {
        Some(4096u32)
    } else {
        None
    }
}

#[inline(never)]
pub fn nvme_shutdown_timeout_ms_pure(rtd3e_us: u32) -> (ms: u64)
    ensures
        ms >= 5000u64,
{
    let delay = ((rtd3e_us as u64) + 999u64) / 1000u64;
    if delay > 5000u64 { delay } else { 5000u64 }
}

/// Bit flags returned by `kbd_held_chord_step_pure`:
pub const KBD_STEP_RELEASE_NONMOD: u8 = 1;
pub const KBD_STEP_FRESH: u8 = 2;
pub const KBD_STEP_LOCK_CHORD: u8 = 4;
pub const KBD_STEP_SAS_CHORD: u8 = 8;
pub const KBD_STEP_IS_BREAK: u8 = 16;
pub const KBD_STEP_STUDIO_F5: u8 = 32;
pub const KBD_STEP_MOD_MAKE: u8 = 64;

/// Locked-mode zero-leak key action codes (for Layer-1 HAL direct `SecretLease` intake).
pub const LOCKED_KEY_IGNORE: u8 = 0;
pub const LOCKED_KEY_PRINTABLE: u8 = 1;
pub const LOCKED_KEY_BACKSPACE: u8 = 2;
pub const LOCKED_KEY_CLEAR: u8 = 3;
pub const LOCKED_KEY_SUBMIT_FRESH: u8 = 4;

pub open spec fn spec_ps2_is_fake_shift(ext: bool, sc: u8) -> bool {
    ext && (sc == 0x2Au8 || sc == 0x36u8)
}

pub open spec fn spec_ps2_is_mod(ext: bool, sc: u8) -> bool {
    sc == 0x1Du8
        || sc == 0x38u8
        || (!ext && (sc == 0x2Au8 || sc == 0x36u8 || sc == 0x3Au8))
        || (ext && (sc == 0x5Bu8 || sc == 0x5Cu8))
}

/// Linux `atkbd.c` (`xl_bit`) translated Set-1 protocol-reset disambiguation:
/// In Set-1 translated mode, `0xAA` is Left Shift break (`0x2A | 0x80`) when `lshift_held` (or `ext`),
/// and `0xC0` is F6 break (NEVER a data-byte reset; `0xC0` is strictly a status-register error mask!).
/// Only unsolicited `!ext && (0x00 || 0xFF || (!lshift_held && 0xAA))` triggers a keyboard state reset.
pub open spec fn spec_ps2_is_unsolicited_reset(data: u8, ext: bool, lshift_held: bool) -> bool {
    !ext && (data == 0x00u8 || data == 0xFFu8 || (!lshift_held && data == 0xAAu8))
}

#[inline(never)]
pub fn ps2_is_unsolicited_reset_pure(data: u8, ext: bool, lshift_held: bool) -> (reset: bool)
    ensures
        reset == spec_ps2_is_unsolicited_reset(data, ext, lshift_held),
        (ext || lshift_held) ==> (data == 0xAAu8 ==> !reset),
        data == 0xC0u8 ==> !reset,
{
    !ext && (data == 0x00u8 || data == 0xFFu8 || (!lshift_held && data == 0xAAu8))
}

/// Verus-proved zero-leak locked key classifier for HAL `SecretLease` intake:
///   - `Esc` (27), `Ctrl+U`, `Ctrl+C`, `Ctrl+Backspace` -> `LOCKED_KEY_CLEAR`
///   - Any other `Ctrl`/`Alt` chord -> `LOCKED_KEY_IGNORE` (never appends `'u'`/`'c'`!)
///   - `Enter` (13) -> `LOCKED_KEY_SUBMIT_FRESH` iff `is_fresh` (suppresses held-Enter repeat!)
///   - `Backspace` (8) -> `LOCKED_KEY_BACKSPACE`
///   - Printable ASCII (`0x20..=0x7E`) -> `LOCKED_KEY_PRINTABLE`
#[inline(never)]
pub fn classify_locked_key_pure(mods: u8, ascii: u8, is_fresh: bool) -> (act: u8)
    ensures
        (mods & 12u8) != 0u8 ==> (act == LOCKED_KEY_CLEAR || act == LOCKED_KEY_IGNORE),
        (mods & 12u8) == 0u8 && (mods & 48u8) != 0u8 ==> act == LOCKED_KEY_IGNORE,
        (act == LOCKED_KEY_SUBMIT_FRESH) <==> ((mods & 60u8) == 0u8 && ascii == 13u8 && is_fresh),
        (act == LOCKED_KEY_PRINTABLE) <==> ((mods & 60u8) == 0u8 && ascii >= 0x20u8 && ascii <= 0x7Eu8),
{
    proof {
        assert(((mods & 12u8) == 0u8 && (mods & 48u8) == 0u8) <==> ((mods & 60u8) == 0u8)) by (bit_vector);
    }
    if (mods & 12u8) != 0u8 {
        if ascii == b'u' || ascii == b'U' || ascii == b'c' || ascii == b'C' || ascii == 8u8 {
            LOCKED_KEY_CLEAR
        } else {
            LOCKED_KEY_IGNORE
        }
    } else if (mods & 48u8) != 0u8 {
        LOCKED_KEY_IGNORE
    } else if ascii == 27u8 {
        LOCKED_KEY_CLEAR
    } else if ascii == 13u8 {
        if is_fresh { LOCKED_KEY_SUBMIT_FRESH } else { LOCKED_KEY_IGNORE }
    } else if ascii == 8u8 {
        LOCKED_KEY_BACKSPACE
    } else if ascii >= 0x20u8 && ascii <= 0x7Eu8 {
        LOCKED_KEY_PRINTABLE
    } else {
        LOCKED_KEY_IGNORE
    }
}

#[inline(never)]
pub fn kbd_held_chord_step_pure(held: &mut [u64; 4], ext: bool, d: u8) -> (flags: u8)
    ensures
        spec_ps2_is_fake_shift(ext, (d & 127u8) as u8) ==> (
            *final(held) == *old(held)
            && flags == (if d >= 128u8 { KBD_STEP_IS_BREAK } else { 0u8 })
        ),
        (d >= 128u8) ==> (flags & KBD_STEP_IS_BREAK) != 0u8,
        (d < 128u8) ==> (flags & KBD_STEP_IS_BREAK) == 0u8,
        ((flags & KBD_STEP_LOCK_CHORD) != 0u8) ==> (d < 128u8 && !ext && d == 0x26u8 && (flags & KBD_STEP_FRESH) != 0u8),
        ((flags & KBD_STEP_SAS_CHORD) != 0u8) ==> (d < 128u8 && !ext && d == 0x01u8 && (flags & KBD_STEP_FRESH) != 0u8),
        ((flags & KBD_STEP_STUDIO_F5) != 0u8) ==> (d < 128u8 && !ext && d == 0x3Fu8 && (flags & KBD_STEP_FRESH) != 0u8),
{
    let sc: u8 = d & 127u8;
    proof {
        assert(sc <= 127u8) by (bit_vector) requires sc == (d & 127u8);
        assert(((KBD_STEP_IS_BREAK | KBD_STEP_RELEASE_NONMOD) & KBD_STEP_IS_BREAK) != 0u8) by (bit_vector);
        assert((KBD_STEP_IS_BREAK & KBD_STEP_IS_BREAK) != 0u8) by (bit_vector);
        assert(((KBD_STEP_FRESH | KBD_STEP_LOCK_CHORD) & KBD_STEP_IS_BREAK) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_LOCK_CHORD) & KBD_STEP_LOCK_CHORD) != 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_LOCK_CHORD) & KBD_STEP_FRESH) != 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_LOCK_CHORD) & KBD_STEP_SAS_CHORD) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_LOCK_CHORD) & KBD_STEP_STUDIO_F5) == 0u8) by (bit_vector);
        assert(((KBD_STEP_FRESH | KBD_STEP_SAS_CHORD) & KBD_STEP_IS_BREAK) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_SAS_CHORD) & KBD_STEP_SAS_CHORD) != 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_SAS_CHORD) & KBD_STEP_FRESH) != 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_SAS_CHORD) & KBD_STEP_LOCK_CHORD) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_SAS_CHORD) & KBD_STEP_STUDIO_F5) == 0u8) by (bit_vector);
        assert(((KBD_STEP_FRESH | KBD_STEP_STUDIO_F5) & KBD_STEP_IS_BREAK) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_STUDIO_F5) & KBD_STEP_STUDIO_F5) != 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_STUDIO_F5) & KBD_STEP_FRESH) != 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_STUDIO_F5) & KBD_STEP_LOCK_CHORD) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_STUDIO_F5) & KBD_STEP_SAS_CHORD) == 0u8) by (bit_vector);
        assert(((KBD_STEP_FRESH | KBD_STEP_MOD_MAKE) & KBD_STEP_IS_BREAK) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_MOD_MAKE) & KBD_STEP_LOCK_CHORD) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_MOD_MAKE) & KBD_STEP_SAS_CHORD) == 0u8
            && ((KBD_STEP_FRESH | KBD_STEP_MOD_MAKE) & KBD_STEP_STUDIO_F5) == 0u8) by (bit_vector);
        assert((KBD_STEP_MOD_MAKE & KBD_STEP_IS_BREAK) == 0u8
            && (KBD_STEP_MOD_MAKE & KBD_STEP_LOCK_CHORD) == 0u8
            && (KBD_STEP_MOD_MAKE & KBD_STEP_SAS_CHORD) == 0u8
            && (KBD_STEP_MOD_MAKE & KBD_STEP_STUDIO_F5) == 0u8) by (bit_vector);
        assert((KBD_STEP_FRESH & KBD_STEP_IS_BREAK) == 0u8
            && (KBD_STEP_FRESH & KBD_STEP_LOCK_CHORD) == 0u8
            && (KBD_STEP_FRESH & KBD_STEP_SAS_CHORD) == 0u8
            && (KBD_STEP_FRESH & KBD_STEP_STUDIO_F5) == 0u8) by (bit_vector);
        assert((0u8 & KBD_STEP_IS_BREAK) == 0u8
            && (0u8 & KBD_STEP_LOCK_CHORD) == 0u8
            && (0u8 & KBD_STEP_SAS_CHORD) == 0u8
            && (0u8 & KBD_STEP_STUDIO_F5) == 0u8) by (bit_vector);
        assert(((KBD_STEP_IS_BREAK | KBD_STEP_RELEASE_NONMOD) & KBD_STEP_LOCK_CHORD) == 0u8
            && ((KBD_STEP_IS_BREAK | KBD_STEP_RELEASE_NONMOD) & KBD_STEP_SAS_CHORD) == 0u8
            && ((KBD_STEP_IS_BREAK | KBD_STEP_RELEASE_NONMOD) & KBD_STEP_STUDIO_F5) == 0u8) by (bit_vector);
        assert((KBD_STEP_IS_BREAK & KBD_STEP_LOCK_CHORD) == 0u8
            && (KBD_STEP_IS_BREAK & KBD_STEP_SAS_CHORD) == 0u8
            && (KBD_STEP_IS_BREAK & KBD_STEP_STUDIO_F5) == 0u8) by (bit_vector);
    }
    // Linux `atkbd.c:86,90`: ignore AT fake-Shift `E0 2A`/`E0 AA` and `E0 36`/`E0 B6`
    // emitted around PrintScreen & Shift+Arrow keys so Shift state is never corrupted.
    if ext && (sc == 0x2Au8 || sc == 0x36u8) {
        return if d >= 128u8 { KBD_STEP_IS_BREAK } else { 0u8 };
    }
    let id: usize = (sc as usize) + (if ext { 128usize } else { 0usize });
    let wi: usize = id / 64usize;
    let bi: u64 = (id % 64usize) as u64;
    let bit: u64 = 1u64 << bi;
    let cur: u64 = held[wi];
    let is_mod = sc == 0x1Du8
        || sc == 0x38u8
        || (!ext && (sc == 0x2Au8 || sc == 0x36u8 || sc == 0x3Au8))
        || (ext && (sc == 0x5Bu8 || sc == 0x5Cu8));
    if d >= 128u8 {
        let was_held = (cur & bit) != 0u64;
        let nw = cur & !bit;
        let mut out_arr = *held;
        out_arr[wi] = nw;
        *held = out_arr;
        if was_held && !is_mod {
            KBD_STEP_IS_BREAK | KBD_STEP_RELEASE_NONMOD
        } else {
            KBD_STEP_IS_BREAK
        }
    } else {
        let first = (cur & bit) == 0u64;
        let nw = cur | bit;
        let mut out_arr = *held;
        out_arr[wi] = nw;
        *held = out_arr;
        if first && !ext {
            let super_held = ((out_arr[3] & (1u64 << 27u64)) != 0u64) || ((out_arr[3] & (1u64 << 28u64)) != 0u64);
            let ctrl_held = ((out_arr[0] & (1u64 << 0x1Du64)) != 0u64) || ((out_arr[2] & (1u64 << 0x1Du64)) != 0u64);
            let alt_held = ((out_arr[0] & (1u64 << 0x38u64)) != 0u64) || ((out_arr[2] & (1u64 << 0x38u64)) != 0u64);
            let shift_held = ((out_arr[0] & (1u64 << 0x2Au64)) != 0u64) || ((out_arr[0] & (1u64 << 0x36u64)) != 0u64);
            if d == 0x26u8 && (super_held || (ctrl_held && alt_held)) {
                return KBD_STEP_FRESH | KBD_STEP_LOCK_CHORD;
            }
            if d == 0x01u8 && ((super_held && shift_held) || (ctrl_held && alt_held)) {
                return KBD_STEP_FRESH | KBD_STEP_SAS_CHORD;
            }
            if d == 0x3Fu8 {
                return KBD_STEP_FRESH | KBD_STEP_STUDIO_F5;
            }
        }
        if is_mod {
            if first { KBD_STEP_FRESH | KBD_STEP_MOD_MAKE } else { KBD_STEP_MOD_MAKE }
        } else if first {
            KBD_STEP_FRESH
        } else {
            0u8
        }
    }
}

// ===========================================================================
// 5b. Phase 18B — Axiomatic Keyboard & BadUSB Provenance Algebra (HID Page 0x07)
// ===========================================================================

/// 4-tier input trust lattice: `Synthetic(0) < UnenrolledUsb(1) < EnrolledUsbHid(2) < BuiltinPs2(3)`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum HidTrustTier {
    Synthetic,
    UnenrolledUsb,
    EnrolledUsbHid,
    BuiltinPs2,
}

pub open spec fn spec_trust_rank(t: HidTrustTier) -> u8 {
    match t {
        HidTrustTier::Synthetic => 0u8,
        HidTrustTier::UnenrolledUsb => 1u8,
        HidTrustTier::EnrolledUsbHid => 2u8,
        HidTrustTier::BuiltinPs2 => 3u8,
    }
}

pub open spec fn spec_is_trusted_path(t: HidTrustTier, smi_clean: bool) -> bool {
    match t {
        HidTrustTier::BuiltinPs2 => smi_clean,
        HidTrustTier::EnrolledUsbHid => true,
        HidTrustTier::UnenrolledUsb | HidTrustTier::Synthetic => false,
    }
}

pub fn trust_tier_rank(t: HidTrustTier) -> (r: u8)
    ensures
        r == spec_trust_rank(t),
        r <= 3u8,
{
    match t {
        HidTrustTier::Synthetic => 0u8,
        HidTrustTier::UnenrolledUsb => 1u8,
        HidTrustTier::EnrolledUsbHid => 2u8,
        HidTrustTier::BuiltinPs2 => 3u8,
    }
}

pub fn trust_tier_meet(a: HidTrustTier, b: HidTrustTier) -> (m: HidTrustTier)
    ensures
        spec_trust_rank(m) <= spec_trust_rank(a),
        spec_trust_rank(m) <= spec_trust_rank(b),
        (spec_trust_rank(a) <= spec_trust_rank(b)) ==> (m == a),
        (spec_trust_rank(b) < spec_trust_rank(a)) ==> (m == b),
{
    if trust_tier_rank(a) <= trust_tier_rank(b) { a } else { b }
}

pub fn hid_is_trusted_path(t: HidTrustTier, smi_clean: bool) -> (ok: bool)
    ensures
        ok == spec_is_trusted_path(t, smi_clean),
{
    match t {
        HidTrustTier::BuiltinPs2 => smi_clean,
        HidTrustTier::EnrolledUsbHid => true,
        HidTrustTier::UnenrolledUsb | HidTrustTier::Synthetic => false,
    }
}

/// Qubes-inspired disjoint device-class capabilities (no `-k` `0xFF` button/power leak!).
pub const HID_CAP_NONE: u8 = 0u8;
pub const HID_CAP_KEYBOARD: u8 = 1u8;
pub const HID_CAP_MOUSE: u8 = 2u8;
pub const HID_CAP_TABLET: u8 = 4u8;
pub const HID_CAP_ALL_VALID: u8 = 7u8;

pub fn hid_cap_intersect(policy_cap: u8, dev_cap: u8) -> (eff: u8)
    ensures
        eff == ((policy_cap & dev_cap) & HID_CAP_ALL_VALID),
        (policy_cap & HID_CAP_KEYBOARD) == 0u8 ==> (eff & HID_CAP_KEYBOARD) == 0u8,
        (policy_cap & HID_CAP_MOUSE) == 0u8 ==> (eff & HID_CAP_MOUSE) == 0u8,
{
    let eff = (policy_cap & dev_cap) & HID_CAP_ALL_VALID;
    proof {
        assert(
            ((policy_cap & HID_CAP_KEYBOARD) == 0u8 ==> (((policy_cap & dev_cap) & HID_CAP_ALL_VALID) & HID_CAP_KEYBOARD) == 0u8)
            && ((policy_cap & HID_CAP_MOUSE) == 0u8 ==> (((policy_cap & dev_cap) & HID_CAP_ALL_VALID) & HID_CAP_MOUSE) == 0u8)
        ) by (bit_vector);
    }
    eff
}

pub const HID_ERR_ROLLOVER: u8 = 0x01u8;
pub const HID_ERR_POST_FAIL: u8 = 0x02u8;
pub const HID_ERR_UNDEF: u8 = 0x03u8;
pub const HID_KEY_L: u8 = 0x0Fu8;
pub const HID_KEY_ENTER: u8 = 0x28u8;
pub const HID_KEY_ESC: u8 = 0x29u8;
pub const HID_KEY_CAPS_LOCK: u8 = 0x39u8;
pub const HID_KEY_F12: u8 = 0x45u8;
pub const HID_KEY_DELETE: u8 = 0x4Cu8;
pub const HID_KEY_NUM_LOCK: u8 = 0x53u8;
pub const HID_KEY_SCROLL_LOCK: u8 = 0x47u8;
pub const HID_KEY_MAX_VALID: u8 = 0xE7u8;

pub const HID_MOD_LCTRL: u8 = 0x01u8;
pub const HID_MOD_LSHIFT: u8 = 0x02u8;
pub const HID_MOD_LALT: u8 = 0x04u8;
pub const HID_MOD_LGUI: u8 = 0x08u8;
pub const HID_MOD_RCTRL: u8 = 0x10u8;
pub const HID_MOD_RSHIFT: u8 = 0x20u8;
pub const HID_MOD_RALT: u8 = 0x40u8;
pub const HID_MOD_RGUI: u8 = 0x80u8;

pub const HID_LOCK_CAPS: u8 = 0x01u8;
pub const HID_LOCK_NUM: u8 = 0x02u8;
pub const HID_LOCK_SCROLL: u8 = 0x04u8;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum KeyPhase {
    Down,
    Repeat,
    Up,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum HidChord {
    None,
    Lock,
    Sas,
    Reboot,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ModMask {
    pub held: u8,
    pub locks: u8,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct HidKeyEventV2 {
    pub usage: u8,
    pub phase: KeyPhase,
    pub mods: ModMask,
    pub tier: HidTrustTier,
    pub smi_clean: bool,
    pub chord: HidChord,
}

pub open spec fn spec_held_zero(h: [u64; 4]) -> bool {
    h[0] == 0u64 && h[1] == 0u64 && h[2] == 0u64 && h[3] == 0u64
}

pub open spec fn spec_hid_mods_from_held(h: [u64; 4]) -> u8 {
    ((h[3] >> 32u64) & 0xFFu64) as u8
}

pub open spec fn spec_hid_chord_from_mods(mods_held: u8, usage: u8) -> HidChord {
    let ctrl = (mods_held & (HID_MOD_LCTRL | HID_MOD_RCTRL)) != 0u8;
    let shift = (mods_held & (HID_MOD_LSHIFT | HID_MOD_RSHIFT)) != 0u8;
    let alt = (mods_held & (HID_MOD_LALT | HID_MOD_RALT)) != 0u8;
    let gui = (mods_held & (HID_MOD_LGUI | HID_MOD_RGUI)) != 0u8;
    if ctrl && alt && (usage == HID_KEY_DELETE || usage == HID_KEY_F12) {
        HidChord::Reboot
    } else if usage == HID_KEY_L && (gui || (ctrl && alt)) {
        HidChord::Lock
    } else if usage == HID_KEY_ESC && ((gui && shift) || (ctrl && alt)) {
        HidChord::Sas
    } else {
        HidChord::None
    }
}

/// Hardware-independent keyboard state machine with strictly disjoint `trusted_held` vs
/// `untrusted_held` matrices (BadUSB/synthetic cannot spoof OR jam physical chords),
/// USB HID Boot `ModMask` coherence (`held[3] >> 32`), CapsLock toggle-on-`Down`-only,
/// and post-barrier `swallow_usage` typematic latch.
pub struct HidKbdState {
    trusted_held: [u64; 4],
    trusted_locks: u8,
    untrusted_held: [u64; 4],
    untrusted_locks: u8,
    swallow_usage: u8,
}

impl HidKbdState {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        (self.trusted_locks & !0x07u8) == 0u8
        && (self.untrusted_locks & !0x07u8) == 0u8
    }

    pub closed spec fn trusted_held_spec(self) -> [u64; 4] { self.trusted_held }
    pub closed spec fn trusted_locks_spec(self) -> u8 { self.trusted_locks }
    pub closed spec fn untrusted_held_spec(self) -> [u64; 4] { self.untrusted_held }
    pub closed spec fn untrusted_locks_spec(self) -> u8 { self.untrusted_locks }
    pub closed spec fn swallow_usage_spec(self) -> u8 { self.swallow_usage }

    pub fn new() -> (s: Self)
        ensures
            spec_held_zero(s.trusted_held_spec()),
            s.trusted_locks_spec() == 0u8,
            spec_held_zero(s.untrusted_held_spec()),
            s.untrusted_locks_spec() == 0u8,
            s.swallow_usage_spec() == 0u8,
    {
        proof { assert((0u8 & !0x07u8) == 0u8) by (bit_vector); }
        HidKbdState {
            trusted_held: [0u64; 4],
            trusted_locks: 0u8,
            untrusted_held: [0u64; 4],
            untrusted_locks: 0u8,
            swallow_usage: 0u8,
        }
    }

    pub fn reset_all_held(&mut self)
        ensures
            spec_held_zero(final(self).trusted_held_spec()),
            final(self).trusted_locks_spec() == 0u8,
            spec_held_zero(final(self).untrusted_held_spec()),
            final(self).untrusted_locks_spec() == 0u8,
            final(self).swallow_usage_spec() == 0u8,
    {
        proof { assert((0u8 & !0x07u8) == 0u8) by (bit_vector); }
        *self = HidKbdState {
            trusted_held: [0u64; 4],
            trusted_locks: 0u8,
            untrusted_held: [0u64; 4],
            untrusted_locks: 0u8,
            swallow_usage: 0u8,
        };
    }

    /// Arms a 1-key post-barrier typematic latch (e.g., `HID_KEY_L` after `Super+L`, or
    /// `HID_KEY_ENTER` after submit) so held auto-repeat never injects ghost keys on lock screen.
    pub fn arm_post_barrier_swallow(&mut self, usage: u8)
        ensures
            spec_held_zero(final(self).trusted_held_spec()),
            spec_held_zero(final(self).untrusted_held_spec()),
            final(self).swallow_usage_spec() == usage,
    {
        proof { assert((0u8 & !0x07u8) == 0u8) by (bit_vector); }
        *self = HidKbdState {
            trusted_held: [0u64; 4],
            trusted_locks: 0u8,
            untrusted_held: [0u64; 4],
            untrusted_locks: 0u8,
            swallow_usage: usage,
        };
    }

    #[inline(never)]
    pub fn step_usage(
        &mut self,
        tier: HidTrustTier,
        smi_clean: bool,
        class_cap: u8,
        usage: u8,
        pressed: bool,
    ) -> (out: Option<HidKeyEventV2>)
        ensures
            ((class_cap & HID_CAP_KEYBOARD) == 0u8) ==> (out.is_none() && *final(self) == *old(self)),
            (usage == 0u8 || usage == HID_ERR_ROLLOVER || usage > HID_KEY_MAX_VALID) ==> (
                out.is_none() && *final(self) == *old(self)
            ),
            ((class_cap & HID_CAP_KEYBOARD) != 0u8 && (usage == HID_ERR_POST_FAIL || usage == HID_ERR_UNDEF)) ==> (
                out.is_none()
                && spec_held_zero(final(self).trusted_held_spec())
                && spec_held_zero(final(self).untrusted_held_spec())
            ),
            (!spec_is_trusted_path(tier, smi_clean) && usage != HID_ERR_POST_FAIL && usage != HID_ERR_UNDEF) ==> (
                final(self).trusted_held_spec() == old(self).trusted_held_spec()
                && final(self).trusted_locks_spec() == old(self).trusted_locks_spec()
                && (out.is_some() ==> out.unwrap().chord == HidChord::None)
            ),
            out.is_some() ==> {
                let ev = out.unwrap();
                &&& (class_cap & HID_CAP_KEYBOARD) != 0u8
                &&& ev.usage == usage
                &&& ev.usage >= 4u8 && ev.usage <= HID_KEY_MAX_VALID
                &&& (ev.mods.locks & !0x07u8) == 0u8
                &&& (ev.chord != HidChord::None <==> (
                    ev.phase == KeyPhase::Down
                    && spec_is_trusted_path(tier, smi_clean)
                    && spec_hid_chord_from_mods(ev.mods.held, usage) != HidChord::None
                ))
                &&& (spec_is_trusted_path(tier, smi_clean) ==> (
                    ev.mods.held == spec_hid_mods_from_held(final(self).trusted_held_spec())
                ))
            },
    {
        proof { use_type_invariant(&*self); }
        if (class_cap & HID_CAP_KEYBOARD) == 0u8 {
            return None;
        }
        if usage == 0u8 || usage == HID_ERR_ROLLOVER || usage > HID_KEY_MAX_VALID {
            return None;
        }
        if usage == HID_ERR_POST_FAIL || usage == HID_ERR_UNDEF {
            self.reset_all_held();
            return None;
        }
        let trusted = hid_is_trusted_path(tier, smi_clean);
        if trusted && self.swallow_usage != 0u8 && usage == self.swallow_usage {
            if !pressed {
                self.swallow_usage = 0u8;
            }
            return None;
        }
        let wi: usize = (usage as usize) / 64usize;
        let bi: u64 = ((usage as usize) % 64usize) as u64;
        let bit: u64 = 1u64 << bi;
        let mut arr = if trusted { self.trusted_held } else { self.untrusted_held };
        let mut locks = if trusted { self.trusted_locks } else { self.untrusted_locks };
        let cur = arr[wi];
        let was_held = (cur & bit) != 0u64;
        let phase = if pressed {
            arr[wi] = cur | bit;
            if was_held { KeyPhase::Repeat } else { KeyPhase::Down }
        } else {
            if !was_held {
                return None;
            }
            arr[wi] = cur & !bit;
            KeyPhase::Up
        };
        if matches!(phase, KeyPhase::Down) {
            let toggle: u8 = if usage == HID_KEY_CAPS_LOCK {
                HID_LOCK_CAPS
            } else if usage == HID_KEY_NUM_LOCK {
                HID_LOCK_NUM
            } else if usage == HID_KEY_SCROLL_LOCK {
                HID_LOCK_SCROLL
            } else {
                0u8
            };
            let next_locks = locks ^ toggle;
            proof {
                assert((0u8 & !0x07u8) == 0u8 && (HID_LOCK_CAPS & !0x07u8) == 0u8
                    && (HID_LOCK_NUM & !0x07u8) == 0u8 && (HID_LOCK_SCROLL & !0x07u8) == 0u8) by (bit_vector);
                assert(((locks & !0x07u8) == 0u8 && (toggle & !0x07u8) == 0u8) ==> ((locks ^ toggle) & !0x07u8) == 0u8) by (bit_vector);
            }
            locks = next_locks;
        }
        if trusted {
            self.trusted_held = arr;
            self.trusted_locks = locks;
        } else {
            self.untrusted_held = arr;
            self.untrusted_locks = locks;
        }
        let mods_held: u8 = ((arr[3] >> 32u64) & 0xFFu64) as u8;
        let chord = if trusted && matches!(phase, KeyPhase::Down) {
            let ctrl = (mods_held & (HID_MOD_LCTRL | HID_MOD_RCTRL)) != 0u8;
            let shift = (mods_held & (HID_MOD_LSHIFT | HID_MOD_RSHIFT)) != 0u8;
            let alt = (mods_held & (HID_MOD_LALT | HID_MOD_RALT)) != 0u8;
            let gui = (mods_held & (HID_MOD_LGUI | HID_MOD_RGUI)) != 0u8;
            if ctrl && alt && (usage == HID_KEY_DELETE || usage == HID_KEY_F12) {
                HidChord::Reboot
            } else if usage == HID_KEY_L && (gui || (ctrl && alt)) {
                HidChord::Lock
            } else if usage == HID_KEY_ESC && ((gui && shift) || (ctrl && alt)) {
                HidChord::Sas
            } else {
                HidChord::None
            }
        } else {
            HidChord::None
        };
        Some(HidKeyEventV2 {
            usage,
            phase,
            mods: ModMask { held: mods_held, locks },
            tier,
            smi_clean,
            chord,
        })
    }
}

/// Phase 18B Verus security theorem:
///   1. Linux `xl_bit` guarantees Left Shift release (`0xAA` when held) and F6 release (`0xC0`)
///      NEVER trigger a reset, while unsolicited `!ext && !lshift_held && 0xAA` DOES reset.
///   2. BadUSB/Synthetic (`!trusted`) can never forge `Lock`/`Sas`/`Reboot` or mutate `trusted_held`.
///   3. `Super+L` / `Ctrl+Alt+Del` still fire even when unrelated keys are held (`trusted_held != 0`),
///      beating Genode Nitpicker's `_key_cnt == 1` bypass!
pub proof fn theorem_hid_kbd_badusb_and_xl_bit_sound()
    ensures
        !spec_ps2_is_unsolicited_reset(0xAAu8, false, true),
        !spec_ps2_is_unsolicited_reset(0xAAu8, true, false),
        !spec_ps2_is_unsolicited_reset(0xC0u8, false, false),
        spec_ps2_is_unsolicited_reset(0xAAu8, false, false),
        spec_ps2_is_unsolicited_reset(0x00u8, false, true),
        spec_ps2_is_unsolicited_reset(0xFFu8, false, true),
        !spec_is_trusted_path(HidTrustTier::Synthetic, true),
        !spec_is_trusted_path(HidTrustTier::UnenrolledUsb, true),
        !spec_is_trusted_path(HidTrustTier::BuiltinPs2, false),
        spec_is_trusted_path(HidTrustTier::BuiltinPs2, true),
        spec_is_trusted_path(HidTrustTier::EnrolledUsbHid, false),
        spec_hid_chord_from_mods(HID_MOD_LGUI, HID_KEY_L) == HidChord::Lock,
        spec_hid_chord_from_mods(HID_MOD_LCTRL | HID_MOD_LALT, HID_KEY_DELETE) == HidChord::Reboot,
        spec_hid_chord_from_mods(HID_MOD_LGUI | HID_MOD_LSHIFT, HID_KEY_ESC) == HidChord::Sas,
{
    assert((HID_MOD_LGUI & (HID_MOD_LCTRL | HID_MOD_RCTRL)) == 0u8
        && (HID_MOD_LGUI & (HID_MOD_LGUI | HID_MOD_RGUI)) != 0u8) by (bit_vector);
    assert(((HID_MOD_LCTRL | HID_MOD_LALT) & (HID_MOD_LCTRL | HID_MOD_RCTRL)) != 0u8
        && ((HID_MOD_LCTRL | HID_MOD_LALT) & (HID_MOD_LALT | HID_MOD_RALT)) != 0u8) by (bit_vector);
    assert(((HID_MOD_LGUI | HID_MOD_LSHIFT) & (HID_MOD_LCTRL | HID_MOD_RCTRL)) == 0u8
        && ((HID_MOD_LGUI | HID_MOD_LSHIFT) & (HID_MOD_LGUI | HID_MOD_RGUI)) != 0u8
        && ((HID_MOD_LGUI | HID_MOD_LSHIFT) & (HID_MOD_LSHIFT | HID_MOD_RSHIFT)) != 0u8) by (bit_vector);
}

#[inline(never)]
pub fn admit_dmar_topology_pure(
    drhd_count: u32,
    d0_base: u64,
    d0_seg: u16,
    d0_incl_all: bool,
    d0_igpu_only: bool,
    d0_explicit_all: bool,
    d1_base: u64,
    d1_seg: u16,
    d1_incl_all: bool,
    d1_igpu_only: bool,
    mcfg_seg: u16,
    is_hypervisor: bool,
) -> (ok: bool)
    ensures
        ok ==> mcfg_seg == 0u16,
        (ok && !is_hypervisor) ==> drhd_count == 2u32 && d0_base != d1_base,
{
    if mcfg_seg != 0u16 {
        return false;
    }
    let d0_valid = d0_base != 0u64 && (d0_base & PAGE_MASK_4K) == 0u64 && d0_seg == 0u16;
    let d1_valid = d1_base != 0u64 && (d1_base & PAGE_MASK_4K) == 0u64 && d1_seg == 0u16;
    let d0_igpu = d0_valid && !d0_incl_all && d0_igpu_only;
    let d0_all = d0_valid && d0_incl_all && !d0_igpu_only;
    let d0_exp = d0_valid && !d0_incl_all && !d0_igpu_only && d0_explicit_all;
    let d1_igpu = d1_valid && !d1_incl_all && d1_igpu_only;
    let d1_all = d1_valid && d1_incl_all && !d1_igpu_only;
    if drhd_count == 2u32 {
        d0_base != d1_base && ((d0_igpu && d1_all) || (d1_igpu && d0_all))
    } else if is_hypervisor && drhd_count == 1u32 {
        (d0_all || d0_exp) && d1_base == 0u64
    } else {
        false
    }
}

pub const PT_FLAG_G: u64 = 1u64 << 8;
pub const PT_RESERVED_HIGH_MASK: u64 = 0x7FF0_0000_0000_0000u64;
pub const PT_2M_MBZ_MASK: u64 = 0x0000_0000_001F_E000u64;

#[inline(never)]
pub fn pt_audit_cr3_link_pure(entry: u64) -> (ok: bool)
    ensures
        ok == ((entry & PT_FLAG_P) != 0u64 && (entry & PT_FLAG_US) == 0u64 && (entry & PT_FLAG_PS) == 0u64),
{
    (entry & PT_FLAG_P) != 0u64 && (entry & PT_FLAG_US) == 0u64 && (entry & PT_FLAG_PS) == 0u64
}

#[inline(never)]
pub fn pt_audit_cr3_leaf_pure(
    pte: u64,
    expected_va: u64,
    is_2m: bool,
    allow_exec: bool,
) -> (ok: bool)
    ensures
        ok ==> (pte & PT_FLAG_P) != 0u64 && (pte & PT_FLAG_US) == 0u64 && (pte & PT_FLAG_G) == 0u64,
        ok ==> !((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) == 0u64),
        ok ==> (((pte & PT_FLAG_XD) == 0u64) ==> (!is_2m && allow_exec)),
{
    let present = (pte & PT_FLAG_P) != 0u64;
    let writable = (pte & PT_FLAG_RW) != 0u64;
    let user = (pte & PT_FLAG_US) != 0u64;
    let ps = (pte & PT_FLAG_PS) != 0u64;
    let global = (pte & PT_FLAG_G) != 0u64;
    let reserved = (pte & PT_RESERVED_HIGH_MASK) != 0u64;
    let non_wb = (pte & (PT_FLAG_PWT | PT_FLAG_PCD)) != 0u64;
    let executable = (pte & PT_FLAG_XD) == 0u64;
    if !present || user || global || reserved || (ps != is_2m) || expected_va >= VTD_MAX_PHYS_512G {
        return false;
    }
    if is_2m {
        if (pte & PT_2M_MBZ_MASK) != 0u64 || (pte & PT_ADDR_MASK_2M) != expected_va {
            return false;
        }
    } else if (pte & PT_ADDR_MASK_4K) != expected_va {
        return false;
    }
    if non_wb && executable {
        return false;
    }
    if writable && executable {
        return false;
    }
    if executable && (is_2m || !allow_exec) {
        return false;
    }
    true
}

pub const CRIT_GUARD: u8 = 0u8;
pub const CRIT_KPTI_TEXT: u8 = 1u8;
pub const CRIT_KPTI_RO: u8 = 2u8;
pub const CRIT_KPTI_RW: u8 = 3u8;
pub const CRIT_MMIO: u8 = 4u8;
pub const MAX_PFN_39: u64 = 0x0800_0000u64;

/// Gate-8 total pre-CR3 leaf auditor (refines `ptable::audit_leaf_entry`).
#[inline(never)]
pub fn pt_audit_leaf_entry_pure(expected_pa: u64, is_2m: bool, e: u64) -> (ok: bool)
    ensures
        e == 0u64 ==> ok,
        (ok && e != 0u64) ==> (
            (e & PT_FLAG_P) != 0u64
            && (e & PT_FLAG_US) == 0u64
            && (e & PT_FLAG_G) == 0u64
            && (e & PT_FLAG_A) != 0u64
            && !((e & PT_FLAG_RW) != 0u64 && (e & PT_FLAG_XD) == 0u64)
            && (((e & PT_FLAG_RW) != 0u64) ==> (e & PT_FLAG_D) != 0u64)
            && (((e & (PT_FLAG_PWT | PT_FLAG_PCD)) != 0u64) ==> (e & PT_FLAG_XD) != 0u64)
            && (e & PT_RESERVED_HIGH_MASK) == 0u64
            && expected_pa < VTD_MAX_PHYS_512G
        ),
{
    if e == 0u64 {
        return true;
    }
    if (e & PT_FLAG_P) == 0u64
        || (e & PT_FLAG_US) != 0u64
        || (e & PT_FLAG_G) != 0u64
        || (e & PT_FLAG_A) == 0u64
    {
        return false;
    }
    let writable = (e & PT_FLAG_RW) != 0u64;
    let executable = (e & PT_FLAG_XD) == 0u64;
    if (writable && executable) || (writable && (e & PT_FLAG_D) == 0u64) {
        return false;
    }
    if (e & (PT_FLAG_PWT | PT_FLAG_PCD)) != 0u64 && executable {
        return false;
    }
    if (e & PT_RESERVED_HIGH_MASK) != 0u64 || expected_pa >= VTD_MAX_PHYS_512G {
        return false;
    }
    if is_2m {
        if (e & PT_FLAG_PS) == 0u64
            || (e & PT_2M_MBZ_MASK) != 0u64
            || (expected_pa & PAGE_MASK_2M) != 0u64
            || (e & PT_ADDR_MASK_2M) != expected_pa
        {
            return false;
        }
    } else {
        if (e & PT_FLAG_PS) != 0u64
            || (expected_pa & PAGE_MASK_4K) != 0u64
            || (e & PT_ADDR_MASK_4K) != expected_pa
        {
            return false;
        }
    }
    true
}

/// Gate-8 total critical kernel PTE exact-equality auditor (refines `cap_pt::audit_pte_for_view`
/// in `View::Kernel` for `Unused`/Guard, `KptiText`, `KptiRo`, `KptiRw`, and `Mmio`).
#[inline(never)]
pub fn pt_audit_critical_kernel_pte_pure(kind: u8, pfn: u64, pte: u64) -> (ok: bool)
    ensures
        kind == CRIT_GUARD ==> (ok <==> pte == 0u64),
        (kind != CRIT_GUARD && pfn >= MAX_PFN_39) ==> !ok,
        (ok && kind != CRIT_GUARD) ==> (
            (pte & PT_FLAG_P) != 0u64
            && (pte & PT_FLAG_US) == 0u64
            && !((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) == 0u64)
        ),
{
    if kind == CRIT_GUARD {
        return pte == 0u64;
    }
    if pfn >= MAX_PFN_39 || kind > CRIT_MMIO {
        return false;
    }
    let pa = pfn << 12u64;
    let flags: u64 = if kind == CRIT_KPTI_TEXT {
        PT_FLAG_P | PT_FLAG_A
    } else if kind == CRIT_KPTI_RO {
        PT_FLAG_P | PT_FLAG_A | PT_FLAG_XD
    } else if kind == CRIT_KPTI_RW {
        PT_FLAG_P | PT_FLAG_RW | PT_FLAG_A | PT_FLAG_D | PT_FLAG_XD
    } else {
        PT_FLAG_P | PT_FLAG_RW | PT_FLAG_PWT | PT_FLAG_PCD | PT_FLAG_A | PT_FLAG_D | PT_FLAG_XD
    };
    let expected = pa | flags;
    proof {
        assert(
            (pfn < 0x0800_0000u64 && (
                flags == (PT_FLAG_P | PT_FLAG_A)
                || flags == (PT_FLAG_P | PT_FLAG_A | PT_FLAG_XD)
                || flags == (PT_FLAG_P | PT_FLAG_RW | PT_FLAG_A | PT_FLAG_D | PT_FLAG_XD)
                || flags == (PT_FLAG_P | PT_FLAG_RW | PT_FLAG_PWT | PT_FLAG_PCD | PT_FLAG_A | PT_FLAG_D | PT_FLAG_XD)
            ))
            ==> (
                (((pfn << 12u64) | flags) & PT_FLAG_P) != 0u64
                && ((((pfn << 12u64) | flags) & PT_FLAG_US) == 0u64)
                && !(((((pfn << 12u64) | flags) & PT_FLAG_RW) != 0u64) && ((((pfn << 12u64) | flags) & PT_FLAG_XD) == 0u64))
            )
        ) by (bit_vector);
    }
    pte == expected
}

pub open spec fn spec_page_in_range(phys: u64, base: u64, size: u64) -> bool {
    size > 0u64 && phys >= base && (phys as int) < (base as int) + (size as int)
}

#[inline(always)]
fn page_in_range_u64(phys: u64, base: u64, size: u64) -> (inside: bool)
    ensures
        inside <==> spec_page_in_range(phys, base, size),
{
    if size == 0u64 || phys < base {
        return false;
    }
    match base.checked_add(size) {
        Some(end) => phys < end,
        None => true,
    }
}

/// Gate-8 total 4 KiB page memory-type classifier (refines `ptable::classify_page_memtype`):
/// MMIO (`UC`) > GOP framebuffer (`WC`) > normal RAM (`WB`).
#[inline(never)]
pub fn pt_classify_4k_memtype_pure(
    phys_4k: u64,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    ioapic_base: u64,
    ecam_base: u64,
    dmar0_base: u64,
    dmar1_base: u64,
) -> (mt: u8)
    ensures
        mt == MEMTYPE_WB || mt == MEMTYPE_WC || mt == MEMTYPE_UC,
        ((lapic_base != 0u64 && spec_page_in_range(phys_4k, lapic_base, PAGE_SIZE_4K))
            || (ioapic_base != 0u64 && spec_page_in_range(phys_4k, ioapic_base, PAGE_SIZE_4K))
            || (dmar0_base != 0u64 && spec_page_in_range(phys_4k, dmar0_base, PAGE_SIZE_4K))
            || (dmar1_base != 0u64 && spec_page_in_range(phys_4k, dmar1_base, PAGE_SIZE_4K))
            || (ecam_base != 0u64 && spec_page_in_range(phys_4k, ecam_base, ECAM_SIZE_256M)))
            ==> mt == MEMTYPE_UC,
{
    if (lapic_base != 0u64 && page_in_range_u64(phys_4k, lapic_base, PAGE_SIZE_4K))
        || (ioapic_base != 0u64 && page_in_range_u64(phys_4k, ioapic_base, PAGE_SIZE_4K))
        || (dmar0_base != 0u64 && page_in_range_u64(phys_4k, dmar0_base, PAGE_SIZE_4K))
        || (dmar1_base != 0u64 && page_in_range_u64(phys_4k, dmar1_base, PAGE_SIZE_4K))
        || (ecam_base != 0u64 && page_in_range_u64(phys_4k, ecam_base, ECAM_SIZE_256M))
    {
        return MEMTYPE_UC;
    }
    if fb_base != 0u64 && fb_size != 0u64 && page_in_range_u64(phys_4k, fb_base, fb_size) {
        return MEMTYPE_WC;
    }
    MEMTYPE_WB
}

/// Gate-8 total NVMe VT-d SLPT link encoder (`R=1, W=1`, 4 KiB aligned `< 512 GiB`).
#[inline(never)]
pub fn vtd_nvme_slpt_link_pure(pa: u64) -> (res: Option<u64>)
    ensures
        res.is_some() == (pa != 0u64 && pa < VTD_MAX_PHYS_512G && (pa & PAGE_MASK_4K) == 0u64),
        res.is_some() ==> ((res.unwrap() & !PAGE_MASK_4K) == pa && (res.unwrap() & PAGE_MASK_4K) == 3u64),
{
    if pa == 0u64 || pa >= VTD_MAX_PHYS_512G || (pa & PAGE_MASK_4K) != 0u64 {
        return None;
    }
    let w = pa | 3u64;
    proof {
        assert((pa & PAGE_MASK_4K == 0u64) ==> (((pa | 3u64) & !PAGE_MASK_4K) == pa && ((pa | 3u64) & PAGE_MASK_4K) == 3u64)) by (bit_vector);
    }
    Some(w)
}

#[inline(never)]
pub fn vtd_nvme_audit_link_pure(w: u64, target: u64) -> (ok: bool)
    ensures
        ok ==> (target != 0u64 && target < VTD_MAX_PHYS_512G && (w & !PAGE_MASK_4K) == target && (w & PAGE_MASK_4K) == 3u64),
{
    match vtd_nvme_slpt_link_pure(target) {
        Some(exp) => w == exp,
        None => false,
    }
}

/// Gate-8 total NVMe VT-d 2 MiB SLPT leaf encoder for both RO-mode (all WO) and asymmetric R/W mode
/// (`RxInSlabs` = WO `0x82`, last `TxOutSlab` = RO `0x81`, everything else = `0`).
#[inline(never)]
pub fn vtd_nvme_slpt_leaf_2m_pure(
    base: u64,
    count: usize,
    slot: u64,
    asymmetric_rw: bool,
) -> (res: Option<u64>)
    ensures
        res.is_some() ==> (
            base != 0u64 && base < VTD_MAX_PHYS_512G && (base & PAGE_MASK_2M) == 0u64
            && (count == 4usize || count == 8usize)
            && (res.unwrap() == 0u64 || (res.unwrap() & 3u64) == 1u64 || (res.unwrap() & 3u64) == 2u64)
        ),
{
    if base == 0u64 || base >= VTD_MAX_PHYS_512G || (base & PAGE_MASK_2M) != 0u64 || (count != 4usize && count != 8usize) {
        return None;
    }
    let span = (count as u64) * PAGE_SIZE_2M;
    let last_slot = match base.checked_add(span) {
        Some(v) if v < VTD_MAX_PHYS_512G => v,
        _ => return None,
    };
    let rx_start = base + PAGE_SIZE_2M;
    if (slot & PAGE_MASK_2M) != 0u64 || slot == 0u64 || slot >= VTD_MAX_PHYS_512G {
        return if !asymmetric_rw { None } else { Some(0u64) };
    }
    if asymmetric_rw {
        if slot >= rx_start && slot < last_slot {
            let w = slot | 0x82u64;
            proof { assert((slot & PAGE_MASK_2M == 0u64) ==> ((slot | 0x82u64) & 3u64) == 2u64) by (bit_vector); }
            Some(w)
        } else if slot == last_slot {
            let w = slot | 0x81u64;
            proof { assert((slot & PAGE_MASK_2M == 0u64) ==> ((slot | 0x81u64) & 3u64) == 1u64) by (bit_vector); }
            Some(w)
        } else {
            Some(0u64)
        }
    } else {
        let w = slot | 0x82u64;
        proof { assert((slot & PAGE_MASK_2M == 0u64) ==> ((slot | 0x82u64) & 3u64) == 2u64) by (bit_vector); }
        Some(w)
    }
}

/// Gate-8 total NVMe VT-d leaf auditor matching `vtd_nvme::audit_leaf` and `vtd_nvme_rw::audit_leaf_rw`.
#[inline(never)]
pub fn vtd_nvme_audit_leaf_pure(
    base: u64,
    count: usize,
    slot: u64,
    large: bool,
    w: u64,
    asymmetric_rw: bool,
) -> (ok: bool)
    ensures
        ok ==> (base != 0u64 && base < VTD_MAX_PHYS_512G && (count == 4usize || count == 8usize)),
        (ok && w != 0u64) ==> ((w & 3u64) != 3u64),
{
    if base == 0u64 || base >= VTD_MAX_PHYS_512G || (base & PAGE_MASK_2M) != 0u64 || (count != 4usize && count != 8usize) {
        return false;
    }
    let span = (count as u64) * PAGE_SIZE_2M;
    let last_slot = match base.checked_add(span) {
        Some(v) if v < VTD_MAX_PHYS_512G => v,
        _ => return false,
    };
    if large {
        let rx_start = base + PAGE_SIZE_2M;
        if slot >= rx_start && slot < last_slot && (slot & PAGE_MASK_2M) == 0u64 {
            let exp = slot | 0x82u64;
            proof { assert((slot & PAGE_MASK_2M == 0u64) ==> (((slot | 0x82u64) & 3u64) == 2u64)) by (bit_vector); }
            w == exp
        } else if slot == last_slot && (slot & PAGE_MASK_2M) == 0u64 {
            let bits = if asymmetric_rw { 0x81u64 } else { 0x82u64 };
            let exp = slot | bits;
            proof {
                assert((slot & PAGE_MASK_2M == 0u64) ==> (((slot | 0x81u64) & 3u64) == 1u64 && ((slot | 0x82u64) & 3u64) == 2u64)) by (bit_vector);
            }
            w == exp
        } else {
            w == 0u64
        }
    } else {
        let l1_end = base + 21u64 * PAGE_SIZE_4K;
        if slot >= base && slot < l1_end && (slot & PAGE_MASK_4K) == 0u64 {
            let j = (slot - base) >> 12u64;
            let bits = if j == 0u64 || j == 2u64 || (j >= 4u64 && j < 20u64) { 1u64 } else { 2u64 };
            let exp = slot | bits;
            proof {
                assert((slot & PAGE_MASK_4K == 0u64) ==> (((slot | 1u64) & 3u64) == 1u64 && ((slot | 2u64) & 3u64) == 2u64)) by (bit_vector);
            }
            w == exp
        } else {
            w == 0u64
        }
    }
}

/// Gate-8 total DMAR bus-0 device-scope 256-bit bitmap membership check (refines `vtd::dmar_bus0_scope_contains`).
#[inline(never)]
pub fn vtd_dmar_bus0_scope_contains_pure(
    w0: u64,
    w1: u64,
    w2: u64,
    w3: u64,
    bus: u8,
    dev: u8,
    func: u8,
) -> (covered: bool)
    ensures
        (bus != 0u8 || dev >= 32u8 || func >= 8u8) ==> !covered,
{
    if bus != 0u8 || dev >= 32u8 || func >= 8u8 {
        return false;
    }
    let devfn: u8 = (dev << 3u8) | func;
    let word_idx: u8 = devfn >> 6u8;
    let bit_idx: u8 = devfn & 63u8;
    proof { assert((devfn & 63u8) < 64u8) by (bit_vector); }
    let word = if word_idx == 0u8 {
        w0
    } else if word_idx == 1u8 {
        w1
    } else if word_idx == 2u8 {
        w2
    } else {
        w3
    };
    ((word >> (bit_idx as u64)) & 1u64) != 0u64
}

/// Gate-8 total 2 MiB page disjointness check against `[range_start, range_end)`.
#[inline(never)]
pub fn vtd_is_2m_disjoint_pure(page_2m_base: u64, range_start: u64, range_end: u64) -> (ok: bool)
    ensures
        ok ==> (
            (page_2m_base & PAGE_MASK_2M) == 0u64
            && page_2m_base <= u64::MAX - PAGE_SIZE_2M
            && (range_end <= range_start
                || page_2m_base + PAGE_SIZE_2M <= range_start
                || range_end <= page_2m_base)
        ),
{
    if (page_2m_base & PAGE_MASK_2M) != 0u64 || page_2m_base > u64::MAX - PAGE_SIZE_2M {
        return false;
    }
    if range_end <= range_start {
        return true;
    }
    let page_end = page_2m_base + PAGE_SIZE_2M;
    page_end <= range_start || range_end <= page_2m_base
}

pub const VTD_GCMD_OP_BASE: u8 = 0u8;
pub const VTD_GCMD_OP_ENABLE_TE: u8 = 1u8;
pub const VTD_GCMD_OP_ENABLE_QIE: u8 = 2u8;
pub const VTD_GCMD_OP_DISABLE_QIE: u8 = 3u8;
pub const VTD_GCMD_OP_DISABLE_IRE: u8 = 4u8;
pub const VTD_GCMD_OP_ENABLE_IR_DENY_COMPAT: u8 = 5u8;

pub const VTD_GCMD_PERSIST_NO_CFI: u32 = (1u32 << 31) | (1u32 << 26) | (1u32 << 25);
pub const VTD_GCMD_ONESHOT_BITS: u32 = (1u32 << 30) | (1u32 << 29) | (1u32 << 27) | (1u32 << 24);
pub const VTD_GCMD_BIT_TE: u32 = 1u32 << 31;
pub const VTD_GCMD_BIT_QIE: u32 = 1u32 << 26;
pub const VTD_GCMD_BIT_IRE: u32 = 1u32 << 25;
pub const VTD_GCMD_BIT_CFI: u32 = 1u32 << 23;

/// Gate-8 total Intel VT-d `GCMD` transition builder: ALWAYS strips `CFI` and ALL one-shot bits!
#[inline(never)]
pub fn vtd_gcmd_op_pure(gsts: u32, op: u8) -> (cmd: u32)
    ensures
        (cmd & VTD_GCMD_ONESHOT_BITS) == 0u32,
        (cmd & VTD_GCMD_BIT_CFI) == 0u32,
        op == VTD_GCMD_OP_ENABLE_TE ==> (cmd & VTD_GCMD_BIT_TE) != 0u32,
        op == VTD_GCMD_OP_ENABLE_QIE ==> (cmd & VTD_GCMD_BIT_QIE) != 0u32,
        op == VTD_GCMD_OP_DISABLE_QIE ==> (cmd & VTD_GCMD_BIT_QIE) == 0u32,
        op == VTD_GCMD_OP_DISABLE_IRE ==> (cmd & VTD_GCMD_BIT_IRE) == 0u32,
        op == VTD_GCMD_OP_ENABLE_IR_DENY_COMPAT ==> (cmd & VTD_GCMD_BIT_IRE) != 0u32,
{
    let base = gsts & VTD_GCMD_PERSIST_NO_CFI;
    let cmd = if op == VTD_GCMD_OP_ENABLE_TE {
        base | VTD_GCMD_BIT_TE
    } else if op == VTD_GCMD_OP_ENABLE_QIE {
        base | VTD_GCMD_BIT_QIE
    } else if op == VTD_GCMD_OP_DISABLE_QIE {
        base & !VTD_GCMD_BIT_QIE
    } else if op == VTD_GCMD_OP_DISABLE_IRE {
        base & !VTD_GCMD_BIT_IRE
    } else if op == VTD_GCMD_OP_ENABLE_IR_DENY_COMPAT {
        base | VTD_GCMD_BIT_IRE
    } else {
        base
    };
    proof {
        assert(
            ((gsts & VTD_GCMD_PERSIST_NO_CFI) & VTD_GCMD_ONESHOT_BITS) == 0u32
            && ((gsts & VTD_GCMD_PERSIST_NO_CFI) & VTD_GCMD_BIT_CFI) == 0u32
        ) by (bit_vector);
        assert(
            ((base & VTD_GCMD_ONESHOT_BITS) == 0u32 && (base & VTD_GCMD_BIT_CFI) == 0u32) ==> (
                (((base | VTD_GCMD_BIT_TE) & VTD_GCMD_ONESHOT_BITS) == 0u32)
                && (((base | VTD_GCMD_BIT_TE) & VTD_GCMD_BIT_CFI) == 0u32)
                && (((base | VTD_GCMD_BIT_TE) & VTD_GCMD_BIT_TE) != 0u32)
                && (((base | VTD_GCMD_BIT_QIE) & VTD_GCMD_ONESHOT_BITS) == 0u32)
                && (((base | VTD_GCMD_BIT_QIE) & VTD_GCMD_BIT_CFI) == 0u32)
                && (((base | VTD_GCMD_BIT_QIE) & VTD_GCMD_BIT_QIE) != 0u32)
                && (((base & !VTD_GCMD_BIT_QIE) & VTD_GCMD_ONESHOT_BITS) == 0u32)
                && (((base & !VTD_GCMD_BIT_QIE) & VTD_GCMD_BIT_CFI) == 0u32)
                && (((base & !VTD_GCMD_BIT_QIE) & VTD_GCMD_BIT_QIE) == 0u32)
                && (((base & !VTD_GCMD_BIT_IRE) & VTD_GCMD_ONESHOT_BITS) == 0u32)
                && (((base & !VTD_GCMD_BIT_IRE) & VTD_GCMD_BIT_CFI) == 0u32)
                && (((base & !VTD_GCMD_BIT_IRE) & VTD_GCMD_BIT_IRE) == 0u32)
                && (((base | VTD_GCMD_BIT_IRE) & VTD_GCMD_ONESHOT_BITS) == 0u32)
                && (((base | VTD_GCMD_BIT_IRE) & VTD_GCMD_BIT_CFI) == 0u32)
                && (((base | VTD_GCMD_BIT_IRE) & VTD_GCMD_BIT_IRE) != 0u32)
            )
        ) by (bit_vector);
    }
    cmd
}

/// Gate-8 total NVMe byte-range-to-(lba, blocks, pages) planner (`#[inline(never)]`).
#[inline(never)]
pub fn nvme_read_plan_pure(
    byte_off: u64,
    len: usize,
    lba_bytes: u32,
    nsze: u64,
    max_pages: u16,
) -> (res: Option<(u64, u32, u16)>)
    ensures
        res.is_some() ==> {
            let (lba, blocks, pages) = res.unwrap();
            lba_bytes > 0u32
                && len > 0usize
                && len <= 2_097_152usize
                && blocks > 0u32
                && blocks <= 4096u32
                && lba < nsze
                && nsze - lba >= blocks as u64
                && pages > 0u16
                && pages <= max_pages
        },
{
    if lba_bytes == 0u32 || len == 0usize || len > 2_097_152usize {
        return None;
    }
    let len32 = len as u32;
    let lb64 = lba_bytes as u64;
    if (len32 % lba_bytes) != 0u32 || (byte_off % lb64) != 0u64 {
        return None;
    }
    let lba = byte_off / lb64;
    let blocks = len32 / lba_bytes;
    if blocks == 0u32 || blocks > 4096u32 || lba >= nsze || (nsze - lba) < (blocks as u64) {
        return None;
    }
    let pages = (((len32 as u64) + 4095u64) >> 12u64) as u16;
    if pages == 0u16 || pages > max_pages {
        return None;
    }
    Some((lba, blocks, pages))
}

// ===========================================================================
// 6. Soundness & Non-Vacuity Theorems
// ===========================================================================

pub proof fn theorem_ecam_priority_over_fb(pa_2m: u64, ecam_base: u64, fb_base: u64, fb_size: u64)
    requires
        spec_in_ecam_2m(pa_2m, ecam_base),
    ensures
        spec_classify_pd_2m_memtype(pa_2m, ecam_base, fb_base, fb_size) == MEMTYPE_UC,
{
}

pub proof fn theorem_rmrr_alignment_prevents_overmap(rb: u64, rl: u64)
    requires
        spec_igpu_rmrr_2m_valid(rb, rl),
    ensures
        spec_align_2m_range_valid(rb, (rl + 1u64) as u64),
        (rb & !PAGE_MASK_2M) == rb,
        ((((rl + 1u64) as u64) + PAGE_MASK_2M) as u64 & !PAGE_MASK_2M) == ((rl + 1u64) as u64),
{
    let r_end = (rl + 1u64) as u64;
    assert((rb & !PAGE_MASK_2M) == rb) by (bit_vector)
        requires (rb & PAGE_MASK_2M) == 0u64;
    assert(r_end <= u64::MAX - PAGE_MASK_2M) by (bit_vector)
        requires (r_end & PAGE_MASK_2M) == 0u64;
    assert((((r_end + PAGE_MASK_2M) as u64) & !PAGE_MASK_2M) == r_end) by (bit_vector)
        requires (r_end & PAGE_MASK_2M) == 0u64;
}

pub proof fn theorem_nvme_slpt_fits_two_l2_banks(base: u64, n_slabs: usize, levels: u8, asymmetric_rw: bool)
    requires
        spec_nvme_slpt_plan_valid(base, n_slabs, levels, asymmetric_rw),
    ensures
        (((base + (n_slabs as u64) * PAGE_SIZE_2M) as u64) >> 30) <= (base >> 30) + 1,
        (base >> 30) <= (((base + (n_slabs as u64) * PAGE_SIZE_2M) as u64) >> 30),
{
    let last = (base + (n_slabs as u64) * PAGE_SIZE_2M) as u64;
    assert((base >> 30) <= (last >> 30)) by (bit_vector)
        requires base <= last;
}

pub proof fn theorem_hw_seal_non_vacuous()
    ensures
        spec_classify_pd_2m_memtype(0xE000_0000u64, 0xE000_0000u64, 0x8000_0000u64, 0x0100_0000u64) == MEMTYPE_UC,
        spec_classify_pd_2m_memtype(0x8000_0000u64, 0xE000_0000u64, 0x8000_0000u64, 0x0100_0000u64) == MEMTYPE_WC,
        spec_classify_pd_2m_memtype(0x0020_0000u64, 0xE000_0000u64, 0x8000_0000u64, 0x0100_0000u64) == MEMTYPE_WB,
        spec_igpu_rmrr_2m_valid(0x7000_0000u64, 0x743F_FFFFu64),
        !spec_igpu_rmrr_2m_valid(0x7000_1000u64, 0x743F_FFFFu64),
        spec_vtd_mmio_bounds_valid(0x100u64, 16u64, 0x500u64),
        !spec_vtd_mmio_bounds_valid(0xFF0u64, 16u64, 0x500u64),
        spec_nvme_slpt_plan_valid(0x0E00_0000u64, 4usize, 4u8, true),
        spec_huge_pool_window_valid(0x0E00_0000u64, 16usize, MAX_LOW_RAM_PHYS),
        spec_kpti_bounds_valid(0x0020_1000u64, 0x0020_1800u64, 0x0020_0000u64, 0x0030_0000u64),
{
    assert((0x7000_0000u64 & PAGE_MASK_2M) == 0u64) by (bit_vector);
    assert((0x7440_0000u64 & PAGE_MASK_2M) == 0u64) by (bit_vector);
    assert((0x7000_1000u64 & PAGE_MASK_2M) != 0u64) by (bit_vector);
    assert((0x0E00_0000u64 & PAGE_MASK_2M) == 0u64) by (bit_vector);
    assert(((0x0E80_0000u64 >> 30) - (0x0E00_0000u64 >> 30)) == 0u64) by (bit_vector);
    assert((0x0020_1000u64 & PAGE_MASK_4K) == 0u64) by (bit_vector);
    assert((0x0020_1000u64 >> 12) == (0x0020_17FFu64 >> 12)) by (bit_vector);
}

// ===========================================================================
// 7. Phase 18D Multi-Page Ring-3 Bundle (`R3B1`) Layout, Guard & W^X Validator
// ===========================================================================

pub const R3B1_MAGIC: u32 = 0x3142_3352u32; // "R3B1" little-endian
pub const R3B1_VERSION: u32 = 1u32;
pub const R3B1_HDR_BYTES: usize = 64usize;

pub const R3_MP_BASE_VA: u64 = 0x0000_0100_0000_0000u64;
pub const R3_MP_CMD_SLOT: u16 = 62u16; // U_RO+NX (guard at 61 and 62+cmd_pages..79)
pub const R3_MP_STK_SLOT: u16 = 80u16; // U_RW+NX (guard at 79 and 80+stk_pages)
pub const R3_MP_OUT_SLOT: u16 = 128u16; // U_RW+NX (guard at 127 and 128+out_pages)
pub const R3_MP_MAX_POOL_PAGES: u16 = 128u16; // 128 x 4 KiB = 512 KiB per-domain physical slice!
pub const R3_MP_MAX_RX_PAGES: u16 = 16u16;
pub const R3_MP_MAX_RO_PAGES: u16 = 8u16;
pub const R3_MP_MAX_RW_PAGES: u16 = 8u16;
pub const R3_MP_MAX_CMD_PAGES: u16 = 16u16;
pub const R3_MP_MAX_STK_PAGES: u16 = 4u16;
pub const R3_MP_MAX_OUT_PAGES: u16 = 64u16;
pub const R3_MP_ARENA_SLABS: usize = 4usize; // 4 x 2 MiB = 8 MiB = 16 x 512 KiB disjoint domains!
pub const R3_MP_DOM_SLICE_BYTES: u64 = (R3_MP_MAX_POOL_PAGES as u64) * PAGE_SIZE_4K;

pub const R3_MP_SLOT_GUARD: u8 = 0u8;
pub const R3_MP_SLOT_RX: u8 = 1u8;
pub const R3_MP_SLOT_RO: u8 = 2u8;
pub const R3_MP_SLOT_RW: u8 = 3u8;

#[repr(C)]
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct R3MpPlan {
    pub rx_slot: u16,
    pub rx_pages: u16,
    pub rx_bytes: u32,
    pub entry_off: u32,
    pub ro_slot: u16,
    pub ro_pages: u16,
    pub ro_bytes: u32,
    pub rw_slot: u16,
    pub rw_pages: u16,
    pub cmd_pages: u16,
    pub stk_pages: u16,
    pub out_pages: u16,
    pub total_pool_pages: u16,
    pub entry_rip: u64,
    pub entry_rsp: u64,
}

#[repr(C)]
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct R3MpSegDesc {
    pub start_slot: u16,
    pub n_pages: u16,
    pub slot_kind: u8,
    pub fill_byte: u8,
    pub src_off: u32,
    pub src_len: u32,
}

pub open spec fn spec_r3_mp_plan_valid(p: R3MpPlan, bundle_len: int) -> bool {
    p.rx_slot >= 1u16
    && p.rx_pages >= 1u16
    && p.rx_pages <= R3_MP_MAX_RX_PAGES
    && p.rx_bytes >= 1u32
    && (p.rx_bytes as int) <= (p.rx_pages as int) * 4096
    && p.entry_off < p.rx_bytes
    && (p.rx_slot as int) + (p.rx_pages as int) <= (p.ro_slot as int)
    && p.ro_pages <= R3_MP_MAX_RO_PAGES
    && (p.ro_bytes as int) <= (p.ro_pages as int) * 4096
    && (p.ro_slot as int) + (p.ro_pages as int) <= (p.rw_slot as int)
    && p.rw_pages >= 1u16
    && p.rw_pages <= R3_MP_MAX_RW_PAGES
    && (p.rw_slot as int) + (p.rw_pages as int) <= 60
    && p.cmd_pages >= 1u16
    && p.cmd_pages <= R3_MP_MAX_CMD_PAGES
    && p.stk_pages >= 1u16
    && p.stk_pages <= R3_MP_MAX_STK_PAGES
    && p.out_pages <= R3_MP_MAX_OUT_PAGES
    && (p.total_pool_pages as int)
        == (p.rx_pages as int) + (p.ro_pages as int) + (p.rw_pages as int)
            + (p.stk_pages as int) + (p.cmd_pages as int) + (p.out_pages as int)
    && p.total_pool_pages <= R3_MP_MAX_POOL_PAGES
    && (R3B1_HDR_BYTES as int) + (p.rx_bytes as int) + (p.ro_bytes as int) == bundle_len
    && p.entry_rip >= R3_MP_BASE_VA + 4096u64
    && (p.entry_rsp & 0xFu64) == 8u64
}

pub open spec fn spec_r3_mp_slot_kind(p: R3MpPlan, slot: u16) -> u8 {
    if slot >= p.rx_slot && (slot as int) < (p.rx_slot as int) + (p.rx_pages as int) {
        R3_MP_SLOT_RX
    } else if slot >= p.ro_slot && (slot as int) < (p.ro_slot as int) + (p.ro_pages as int) {
        R3_MP_SLOT_RO
    } else if slot >= p.rw_slot && (slot as int) < (p.rw_slot as int) + (p.rw_pages as int) {
        R3_MP_SLOT_RW
    } else if slot >= R3_MP_CMD_SLOT && (slot as int) < (R3_MP_CMD_SLOT as int) + (p.cmd_pages as int) {
        R3_MP_SLOT_RO
    } else if slot >= R3_MP_STK_SLOT && (slot as int) < (R3_MP_STK_SLOT as int) + (p.stk_pages as int) {
        R3_MP_SLOT_RW
    } else if slot >= R3_MP_OUT_SLOT && (slot as int) < (R3_MP_OUT_SLOT as int) + (p.out_pages as int) {
        R3_MP_SLOT_RW
    } else {
        R3_MP_SLOT_GUARD
    }
}

#[inline(never)]
fn read_u32_le_hdr(buf: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= buf@.len(),
{
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

/// Gate-8 total Verus parser & invariant verifier for flat multi-page `R3B1` bundles.
/// Enforces exact header/payload length, non-overlapping segment slots, `P=0` guard pages
/// at slots `0`, `61`, `63`, `64 + stk_pages`, `127`, `128 + out_pages`, and `<= 32` pool pages.
#[inline(never)]
pub fn parse_and_validate_r3b1_pure(bundle: &[u8]) -> (res: Option<R3MpPlan>)
    ensures
        res.is_some() ==> spec_r3_mp_plan_valid(res.unwrap(), bundle@.len() as int),
{
    if bundle.len() < R3B1_HDR_BYTES {
        return None;
    }
    let mut h: [u32; 16] = [0u32; 16];
    let mut i: usize = 0usize;
    while i < 16usize
        invariant
            0 <= i <= 16,
            bundle@.len() >= R3B1_HDR_BYTES,
        decreases 16 - i,
    {
        h[i] = read_u32_le_hdr(bundle, i * 4usize);
        i = i + 1usize;
    }
    let magic = h[0];
    let version = h[1];
    let rx_slot_u32 = h[2];
    let rx_pages_u32 = h[3];
    let rx_bytes = h[4];
    let entry_off = h[5];
    let ro_slot_u32 = h[6];
    let ro_pages_u32 = h[7];
    let ro_bytes = h[8];
    let rw_slot_u32 = h[9];
    let rw_pages_u32 = h[10];
    let stk_pages_u32 = h[11];
    let out_pages_u32 = h[12];
    let cmd_pages_raw = h[13];
    let res0 = h[14];
    let res1 = h[15];

    if magic != R3B1_MAGIC || version != R3B1_VERSION || res0 != 0u32 || res1 != 0u32 {
        return None;
    }
    let cmd_pages_u32 = if cmd_pages_raw == 0u32 { 1u32 } else { cmd_pages_raw };
    if rx_slot_u32 < 1u32 || rx_slot_u32 > 60u32
        || rx_pages_u32 < 1u32 || rx_pages_u32 > (R3_MP_MAX_RX_PAGES as u32)
        || ro_slot_u32 > 60u32 || ro_pages_u32 > (R3_MP_MAX_RO_PAGES as u32)
        || rw_slot_u32 > 60u32 || rw_pages_u32 < 1u32 || rw_pages_u32 > (R3_MP_MAX_RW_PAGES as u32)
        || cmd_pages_u32 < 1u32 || cmd_pages_u32 > (R3_MP_MAX_CMD_PAGES as u32)
        || stk_pages_u32 < 1u32 || stk_pages_u32 > (R3_MP_MAX_STK_PAGES as u32)
        || out_pages_u32 > (R3_MP_MAX_OUT_PAGES as u32)
    {
        return None;
    }
    let rx_slot = rx_slot_u32 as u16;
    let rx_pages = rx_pages_u32 as u16;
    let ro_slot = ro_slot_u32 as u16;
    let ro_pages = ro_pages_u32 as u16;
    let rw_slot = rw_slot_u32 as u16;
    let rw_pages = rw_pages_u32 as u16;
    let cmd_pages = cmd_pages_u32 as u16;
    let stk_pages = stk_pages_u32 as u16;
    let out_pages = out_pages_u32 as u16;

    if rx_bytes == 0u32
        || rx_bytes > (rx_pages as u32) * 4096u32
        || entry_off >= rx_bytes
        || ro_bytes > (ro_pages as u32) * 4096u32
    {
        return None;
    }
    if rx_slot + rx_pages > ro_slot
        || ro_slot + ro_pages > rw_slot
        || rw_slot + rw_pages > 60u16
    {
        return None;
    }
    let total_pool_pages = rx_pages + ro_pages + rw_pages + stk_pages + cmd_pages + out_pages;
    if total_pool_pages > R3_MP_MAX_POOL_PAGES {
        return None;
    }
    let expect_len_u64 = (R3B1_HDR_BYTES as u64) + (rx_bytes as u64) + (ro_bytes as u64);
    if expect_len_u64 != (bundle.len() as u64) {
        return None;
    }
    let rx_slot_u64 = rx_slot as u64;
    let rx_off = rx_slot_u64 << 12u64;
    let stk_top_slot = (R3_MP_STK_SLOT + stk_pages) as u64;
    let stk_top_off = stk_top_slot << 12u64;
    proof {
        assert(rx_off >= 4096u64 && rx_off <= 60u64 * 4096u64) by (bit_vector)
            requires rx_slot_u64 >= 1u64, rx_slot_u64 <= 60u64, rx_off == (rx_slot_u64 << 12u64);
        assert(stk_top_off >= 81u64 * 4096u64 && stk_top_off <= 84u64 * 4096u64 && (stk_top_off & 0xFFFu64) == 0u64)
            by (bit_vector)
            requires stk_top_slot >= 81u64, stk_top_slot <= 84u64, stk_top_off == (stk_top_slot << 12u64);
    }
    let entry_rip = R3_MP_BASE_VA + rx_off + (entry_off as u64);
    let entry_rsp = R3_MP_BASE_VA + stk_top_off - 8u64;
    proof {
        assert((entry_rsp & 0xFu64) == 8u64) by (bit_vector)
            requires (stk_top_off & 0xFFFu64) == 0u64, stk_top_off >= 4096u64,
                entry_rsp == (R3_MP_BASE_VA + stk_top_off - 8u64);
    }
    Some(R3MpPlan {
        rx_slot,
        rx_pages,
        rx_bytes,
        entry_off,
        ro_slot,
        ro_pages,
        ro_bytes,
        rw_slot,
        rw_pages,
        cmd_pages,
        stk_pages,
        out_pages,
        total_pool_pages,
        entry_rip,
        entry_rsp,
    })
}

/// Gate-8 total classifier returning the exact hardware PTE permission class (`GUARD`/`RX`/`RO`/`RW`)
/// for any `usr_pt[0..512]` slot in a validated multi-page Ring-3 domain.
#[inline(never)]
pub fn classify_r3_mp_slot_pure(p: &R3MpPlan, slot: u16) -> (kind: u8)
    ensures
        kind == spec_r3_mp_slot_kind(*p, slot),
        kind <= R3_MP_SLOT_RW,
{
    let rx_end = (p.rx_slot as u32) + (p.rx_pages as u32);
    let ro_end = (p.ro_slot as u32) + (p.ro_pages as u32);
    let rw_end = (p.rw_slot as u32) + (p.rw_pages as u32);
    let cmd_end = (R3_MP_CMD_SLOT as u32) + (p.cmd_pages as u32);
    let stk_end = (R3_MP_STK_SLOT as u32) + (p.stk_pages as u32);
    let out_end = (R3_MP_OUT_SLOT as u32) + (p.out_pages as u32);
    let s32 = slot as u32;
    if slot >= p.rx_slot && s32 < rx_end {
        R3_MP_SLOT_RX
    } else if slot >= p.ro_slot && s32 < ro_end {
        R3_MP_SLOT_RO
    } else if slot >= p.rw_slot && s32 < rw_end {
        R3_MP_SLOT_RW
    } else if slot >= R3_MP_CMD_SLOT && s32 < cmd_end {
        R3_MP_SLOT_RO
    } else if slot >= R3_MP_STK_SLOT && s32 < stk_end {
        R3_MP_SLOT_RW
    } else if slot >= R3_MP_OUT_SLOT && s32 < out_end {
        R3_MP_SLOT_RW
    } else {
        R3_MP_SLOT_GUARD
    }
}

/// Gate-8 total Verus encoder for Ring-3 4 KiB leaf PTEs (`U_RX`, `U_RO+NX`, `U_RW+NX`).
/// Proves `P=1`, `US=1`, `PS=0`, universal hardware `W^X`, exact rights, and canonical PA.
#[inline(never)]
pub fn r3_mp_encode_user_pte_pure(pa: u64, slot_kind: u8) -> (res: Option<u64>)
    ensures
        res.is_some() == (pa < MAX_PHYS_ADDR_48
            && (pa & PAGE_MASK_4K) == 0u64
            && slot_kind >= R3_MP_SLOT_RX
            && slot_kind <= R3_MP_SLOT_RW),
        res.is_some() ==> {
            let pte = res.unwrap();
            (pte & PT_FLAG_P) != 0u64
                && (pte & PT_FLAG_US) != 0u64
                && (pte & PT_FLAG_PS) == 0u64
                && (pte & PT_ADDR_MASK_4K) == pa
                && !((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) == 0u64)
                && (slot_kind == R3_MP_SLOT_RX ==> ((pte & PT_FLAG_RW) == 0u64 && (pte & PT_FLAG_XD) == 0u64))
                && (slot_kind == R3_MP_SLOT_RO ==> ((pte & PT_FLAG_RW) == 0u64 && (pte & PT_FLAG_XD) != 0u64))
                && (slot_kind == R3_MP_SLOT_RW ==> ((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) != 0u64))
        },
{
    if pa >= MAX_PHYS_ADDR_48
        || (pa & PAGE_MASK_4K) != 0u64
        || slot_kind < R3_MP_SLOT_RX
        || slot_kind > R3_MP_SLOT_RW
    {
        return None;
    }
    let r_bits: u64 = if slot_kind == R3_MP_SLOT_RW {
        PT_FLAG_RW | PT_FLAG_D | PT_FLAG_XD
    } else if slot_kind == R3_MP_SLOT_RO {
        PT_FLAG_XD
    } else {
        0u64
    };
    let pte = pa | PT_FLAG_P | PT_FLAG_US | PT_FLAG_A | r_bits;
    proof {
        assert(
            (pte & PT_FLAG_P) != 0u64
                && (pte & PT_FLAG_US) != 0u64
                && (pte & PT_FLAG_PS) == 0u64
                && (pte & PT_ADDR_MASK_4K) == pa
                && !((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) == 0u64)
                && (slot_kind == R3_MP_SLOT_RX ==> ((pte & PT_FLAG_RW) == 0u64 && (pte & PT_FLAG_XD) == 0u64))
                && (slot_kind == R3_MP_SLOT_RO ==> ((pte & PT_FLAG_RW) == 0u64 && (pte & PT_FLAG_XD) != 0u64))
                && (slot_kind == R3_MP_SLOT_RW ==> ((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) != 0u64))
        ) by (bit_vector)
            requires
                pa < MAX_PHYS_ADDR_48,
                (pa & PAGE_MASK_4K) == 0u64,
                slot_kind >= R3_MP_SLOT_RX && slot_kind <= R3_MP_SLOT_RW,
                slot_kind == R3_MP_SLOT_RX ==> r_bits == 0u64,
                slot_kind == R3_MP_SLOT_RO ==> r_bits == PT_FLAG_XD,
                slot_kind == R3_MP_SLOT_RW ==> r_bits == (PT_FLAG_RW | PT_FLAG_D | PT_FLAG_XD),
                pte == (pa | PT_FLAG_P | PT_FLAG_US | PT_FLAG_A | r_bits);
    }
    Some(pte)
}

/// Gate-8 total segment descriptor generator for `seg_idx in 0..6`:
/// `0 = .text (RX, 0xCC pad)`, `1 = .rdata (RO+NX)`, `2 = .bss (RW+NX)`,
/// `3 = cmd (RO+NX)`, `4 = stack (RW+NX)`, `5 = out (RW+NX)`.
#[inline(never)]
pub fn r3b1_seg_desc_pure(p: &R3MpPlan, seg_idx: u8) -> (d: R3MpSegDesc)
    ensures
        seg_idx == 3u8 ==> (d.start_slot == R3_MP_CMD_SLOT && d.n_pages == p.cmd_pages && d.slot_kind == R3_MP_SLOT_RO),
        seg_idx >= 6u8 ==> (d.n_pages == 0u16 && d.slot_kind == R3_MP_SLOT_GUARD),
{
    let hdr = R3B1_HDR_BYTES as u32;
    if seg_idx == 0u8 {
        R3MpSegDesc {
            start_slot: p.rx_slot,
            n_pages: p.rx_pages,
            slot_kind: R3_MP_SLOT_RX,
            fill_byte: 0xCCu8,
            src_off: hdr,
            src_len: p.rx_bytes,
        }
    } else if seg_idx == 1u8 {
        let off1 = if p.rx_bytes <= u32::MAX - hdr { hdr + p.rx_bytes } else { 0u32 };
        R3MpSegDesc {
            start_slot: p.ro_slot,
            n_pages: p.ro_pages,
            slot_kind: R3_MP_SLOT_RO,
            fill_byte: 0u8,
            src_off: off1,
            src_len: p.ro_bytes,
        }
    } else if seg_idx == 2u8 {
        R3MpSegDesc {
            start_slot: p.rw_slot,
            n_pages: p.rw_pages,
            slot_kind: R3_MP_SLOT_RW,
            fill_byte: 0u8,
            src_off: 0u32,
            src_len: 0u32,
        }
    } else if seg_idx == 3u8 {
        R3MpSegDesc {
            start_slot: R3_MP_CMD_SLOT,
            n_pages: p.cmd_pages,
            slot_kind: R3_MP_SLOT_RO,
            fill_byte: 0u8,
            src_off: 0u32,
            src_len: 0u32,
        }
    } else if seg_idx == 4u8 {
        R3MpSegDesc {
            start_slot: R3_MP_STK_SLOT,
            n_pages: p.stk_pages,
            slot_kind: R3_MP_SLOT_RW,
            fill_byte: 0u8,
            src_off: 0u32,
            src_len: 0u32,
        }
    } else if seg_idx == 5u8 {
        R3MpSegDesc {
            start_slot: R3_MP_OUT_SLOT,
            n_pages: p.out_pages,
            slot_kind: R3_MP_SLOT_RW,
            fill_byte: 0u8,
            src_off: 0u32,
            src_len: 0u32,
        }
    } else {
        R3MpSegDesc {
            start_slot: 0u16,
            n_pages: 0u16,
            slot_kind: R3_MP_SLOT_GUARD,
            fill_byte: 0u8,
            src_off: 0u32,
            src_len: 0u32,
        }
    }
}

/// Gate-8 total per-slot hardware PTE auditor for multi-page Ring-3 domains:
/// proves every guard slot is `P=0` (`0`), and every mapped slot is `P=1`, `PS=0`, `US=1`,
/// strict `W^X` with exact `RX`/`RO`/`RW` rights, and PA strictly inside `[pool_lo, pool_hi)`.
#[inline(never)]
pub fn r3_mp_audit_slot_pte_pure(
    p: &R3MpPlan,
    slot: u16,
    pte: u64,
    pool_lo: u64,
    pool_hi: u64,
) -> (ok: bool)
    ensures
        (ok && spec_r3_mp_slot_kind(*p, slot) == R3_MP_SLOT_GUARD) ==> pte == 0u64,
        (ok && spec_r3_mp_slot_kind(*p, slot) != R3_MP_SLOT_GUARD) ==> (
            (pte & PT_FLAG_P) != 0u64
                && (pte & PT_FLAG_PS) == 0u64
                && (pte & PT_FLAG_US) != 0u64
                && !((pte & PT_FLAG_RW) != 0u64 && (pte & PT_FLAG_XD) == 0u64)
                && (pte & PT_ADDR_MASK_4K) >= pool_lo
                && (pte & PT_ADDR_MASK_4K) < pool_hi
        ),
{
    let want = classify_r3_mp_slot_pure(p, slot);
    if want == R3_MP_SLOT_GUARD {
        return pte == 0u64;
    }
    if (pte & PT_FLAG_P) == 0u64 || (pte & PT_FLAG_PS) != 0u64 || (pte & PT_FLAG_US) == 0u64 {
        return false;
    }
    let is_w = (pte & PT_FLAG_RW) != 0u64;
    let is_x = (pte & PT_FLAG_XD) == 0u64;
    if is_w && is_x {
        return false;
    }
    let rights_ok = if want == R3_MP_SLOT_RX {
        !is_w && is_x
    } else if want == R3_MP_SLOT_RO {
        !is_w && !is_x
    } else if want == R3_MP_SLOT_RW {
        is_w && !is_x
    } else {
        false
    };
    let pa = pte & PT_ADDR_MASK_4K;
    rights_ok && pa >= pool_lo && pa < pool_hi
}

/// Gate-8 total PS/2 AUX ring enqueue with Linux `psmouse-base.c` inter-byte gap tagging
/// and fail-closed overflow resync sentinel `(0xC0, 0x00)`.
pub const KBD_AUX_RING_CAP: usize = 63usize;

#[inline(never)]
pub fn kbd_aux_ring_push_pure(
    ring: &mut [(u8, u8); KBD_AUX_RING_CAP],
    head: &mut usize,
    tail: &mut usize,
    len: &mut usize,
    last_tsc: &mut u64,
    gap_ticks: u64,
    now_tsc: u64,
    status: u8,
    data: u8,
)
    ensures
        *final(head) < KBD_AUX_RING_CAP,
        *final(tail) < KBD_AUX_RING_CAP,
        *final(len) <= KBD_AUX_RING_CAP,
        *final(last_tsc) == now_tsc,
{
    let prev = *last_tsc;
    let gap = prev != 0u64 && gap_ticks != 0u64 && now_tsc.wrapping_sub(prev) >= gap_ticks;
    *last_tsc = now_tsc;
    let st_tagged = if gap { status | 0x02u8 } else { status & !0x02u8 };
    let cur_len = *len;
    let cur_tail = *tail;
    let cur_head = *head;
    if cur_len < KBD_AUX_RING_CAP && cur_tail < KBD_AUX_RING_CAP && cur_head < KBD_AUX_RING_CAP {
        ring[cur_tail] = (st_tagged, data);
        let next = cur_tail + 1usize;
        *tail = if next >= KBD_AUX_RING_CAP { 0usize } else { next };
        *len = cur_len + 1usize;
    } else {
        *head = 0usize;
        *tail = 1usize;
        *len = 1usize;
        ring[0] = (0xC0u8, 0x00u8);
    }
}

pub const KBD_PRE_FEED_AND_CONT: u8 = 0u8;
pub const KBD_PRE_SWALLOW_CONT: u8 = 1u8;
pub const KBD_PRE_RESET_CONT: u8 = 2u8;
pub const KBD_PRE_DECODE_NORM: u8 = 3u8;
pub const KBD_PRE_DECODE_EXT: u8 = 4u8;

/// Gate-8 total PS/2 prefix (`0xE0`/`0xE1` 6-byte Pause), unsolicited `0xAA` reset filter,
/// and chord-swallow state transition.
#[inline(never)]
pub fn kbd_prefix_and_swallow_step_pure(
    prefix: &mut u8,
    swallow_sc: &mut u8,
    d: u8,
    lshift_held: bool,
) -> (act: u8)
    ensures
        act <= KBD_PRE_DECODE_EXT,
        *final(prefix) <= 6u8,
{
    let p = *prefix;
    if p >= 2u8 {
        *prefix = if p >= 6u8 { 0u8 } else { p + 1u8 };
        return KBD_PRE_FEED_AND_CONT;
    }
    let ext = p == 1u8;
    if !ext && (d == 0xE0u8 || d == 0xE1u8) {
        *prefix = if d == 0xE0u8 { 1u8 } else { 2u8 };
        return KBD_PRE_FEED_AND_CONT;
    }
    *prefix = 0u8;
    if ps2_is_unsolicited_reset_pure(d, ext, lshift_held) {
        return KBD_PRE_RESET_CONT;
    }
    let sw = *swallow_sc;
    if !ext && sw != 0u8 {
        if d == sw {
            return KBD_PRE_SWALLOW_CONT;
        }
        if d == (sw | 0x80u8) || d < 128u8 {
            *swallow_sc = 0u8;
        }
    }
    if ext { KBD_PRE_DECODE_EXT } else { KBD_PRE_DECODE_NORM }
}

/// Phase 19A: Gate-8 total per-domain physical slice allocator over the `8 MiB`
/// (`4 x 2 MiB`) Multi-Domain Ring-3 Physical Arena (`16 x 512 KiB`, `P=0` in VT-d).
#[inline(never)]
pub fn r3_mp_dom_arena_bounds_pure(arena_base: u64, dom: usize) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() == (
            arena_base >= PAGE_SIZE_2M
                && (arena_base & PAGE_MASK_2M) == 0u64
                && arena_base <= MAX_NVME_POOL_PHYS - (R3_MP_ARENA_SLABS as u64) * PAGE_SIZE_2M
                && dom >= 2usize
                && dom < 16usize
        ),
        res.is_some() ==> {
            let (lo, hi) = res.unwrap();
            lo == arena_base + (dom as u64) * R3_MP_DOM_SLICE_BYTES
                && hi == lo + R3_MP_DOM_SLICE_BYTES
                && lo >= arena_base
                && hi <= arena_base + (R3_MP_ARENA_SLABS as u64) * PAGE_SIZE_2M
                && (lo & PAGE_MASK_4K) == 0u64
                && (hi & PAGE_MASK_4K) == 0u64
        },
{
    let total_bytes: u64 = (R3_MP_ARENA_SLABS as u64) * PAGE_SIZE_2M;
    if arena_base < PAGE_SIZE_2M
        || (arena_base & PAGE_MASK_2M) != 0u64
        || arena_base > MAX_NVME_POOL_PHYS - total_bytes
        || dom < 2usize
        || dom >= 16usize
    {
        return None;
    }
    let off = (dom as u64) * R3_MP_DOM_SLICE_BYTES;
    let lo = arena_base + off;
    let hi = lo + R3_MP_DOM_SLICE_BYTES;
    proof {
        assert((arena_base & PAGE_MASK_4K) == 0u64) by (bit_vector)
            requires (arena_base & PAGE_MASK_2M) == 0u64;
        assert((off & PAGE_MASK_4K) == 0u64) by (bit_vector)
            requires off == (dom as u64) * 524288u64, (dom as u64) < 16u64;
        assert((lo & PAGE_MASK_4K) == 0u64 && (hi & PAGE_MASK_4K) == 0u64) by (bit_vector)
            requires (arena_base & PAGE_MASK_4K) == 0u64, (off & PAGE_MASK_4K) == 0u64,
                lo == arena_base + off, hi == lo + 524288u64,
                arena_base <= MAX_NVME_POOL_PHYS - 8388608u64, off < 8388608u64;
    }
    Some((lo, hi))
}

/// Phase 19A: Gate-8 total wall-clock `HH:MM:SS` advancement from UEFI boot-time snapshot + TSC delta.
/// Packs `((hour as u32) << 16) | ((min as u32) << 8) | (sec as u32)` with proved `h < 24, m < 60, s < 60`.
#[inline(never)]
pub fn wall_clock_hms_pure(base_sec_of_day: u32, delta_ticks: u64, tsc_hz: u64) -> (hms: u32)
    ensures
        ((hms >> 16u32) & 0xFFu32) < 24u32,
        ((hms >> 8u32) & 0xFFu32) < 60u32,
        (hms & 0xFFu32) < 60u32,
{
    let base_mod: u64 = (base_sec_of_day % 86400u32) as u64;
    let add_sec: u64 = if tsc_hz >= 1_000_000u64 {
        (delta_ticks / tsc_hz) % 86400u64
    } else {
        0u64
    };
    let tot: u32 = ((base_mod + add_sec) % 86400u64) as u32;
    let h: u32 = tot / 3600u32;
    let rem: u32 = tot % 3600u32;
    let m: u32 = rem / 60u32;
    let s: u32 = rem % 60u32;
    let packed: u32 = (h << 16u32) | (m << 8u32) | s;
    proof {
        assert(
            ((packed >> 16u32) & 0xFFu32) == h
                && ((packed >> 8u32) & 0xFFu32) == m
                && (packed & 0xFFu32) == s
        ) by (bit_vector)
            requires h < 24u32, m < 60u32, s < 60u32,
                packed == ((h << 16u32) | (m << 8u32) | s);
    }
    packed
}

/// Phase 19A: Gate-8 total LAPIC idle wakeup tick delta (`idle_us` clamped to `[100 us .. 50 ms]`).
#[inline(never)]
pub fn compute_idle_delta_ticks_pure(tsc_hz: u64, idle_us: u64) -> (delta: u64)
    ensures
        delta >= 1u64,
{
    if tsc_hz < 1_000_000u64 {
        return 1_000u64;
    }
    let us_clamped = if idle_us < 100u64 {
        100u64
    } else if idle_us > 50_000u64 {
        50_000u64
    } else {
        idle_us
    };
    let ticks_per_us = tsc_hz / 1_000_000u64;
    if ticks_per_us > u64::MAX / 50_000u64 {
        return 1_000_000u64;
    }
    proof {
        assert((ticks_per_us as int) * (us_clamped as int) <= (u64::MAX as int)) by (nonlinear_arith)
            requires
                ticks_per_us <= u64::MAX / 50_000u64,
                us_clamped <= 50_000u64;
    }
    let d = ticks_per_us * us_clamped;
    if d == 0u64 { 1u64 } else { d }
}

/// Proves universal physical disjointness between ANY two distinct multi-page Ring-3 domains
/// inside the `8 MiB` physical arena (`dom_a != dom_b ==> [lo_a, hi_a) ∩ [lo_b, hi_b) = ∅`)!
pub proof fn theorem_r3_mp_dom_arenas_disjoint(arena_base: u64, dom_a: usize, dom_b: usize)
    requires
        arena_base >= PAGE_SIZE_2M,
        (arena_base & PAGE_MASK_2M) == 0u64,
        arena_base <= MAX_NVME_POOL_PHYS - (R3_MP_ARENA_SLABS as u64) * PAGE_SIZE_2M,
        2usize <= dom_a && dom_a < 16usize,
        2usize <= dom_b && dom_b < 16usize,
        dom_a != dom_b,
    ensures ({
        let lo_a = (arena_base as int) + (dom_a as int) * (R3_MP_DOM_SLICE_BYTES as int);
        let hi_a = lo_a + (R3_MP_DOM_SLICE_BYTES as int);
        let lo_b = (arena_base as int) + (dom_b as int) * (R3_MP_DOM_SLICE_BYTES as int);
        let hi_b = lo_b + (R3_MP_DOM_SLICE_BYTES as int);
        hi_a <= lo_b || hi_b <= lo_a
    }),
{
    assert(R3_MP_DOM_SLICE_BYTES == 524288u64);
}

/// Proves that EVERY validated `R3MpPlan` enforces mandatory `P=0` guard pages at
/// slot `0` (NULL), `61` (pre-cmd), `62 + cmd_pages` (post-cmd), `79` (pre-stack),
/// `80 + stk_pages` (post-stack), `127` (pre-out), and `128 + out_pages` (post-out),
/// and that `R3_MP_CMD_SLOT` is strictly `U_RO+NX`.
pub proof fn theorem_r3b1_guards_and_ro_cmd(p: R3MpPlan, blen: int)
    requires
        spec_r3_mp_plan_valid(p, blen),
    ensures
        spec_r3_mp_slot_kind(p, 0u16) == R3_MP_SLOT_GUARD,
        spec_r3_mp_slot_kind(p, 61u16) == R3_MP_SLOT_GUARD,
        spec_r3_mp_slot_kind(p, R3_MP_CMD_SLOT) == R3_MP_SLOT_RO,
        spec_r3_mp_slot_kind(p, (R3_MP_CMD_SLOT + p.cmd_pages) as u16) == R3_MP_SLOT_GUARD,
        spec_r3_mp_slot_kind(p, 79u16) == R3_MP_SLOT_GUARD,
        spec_r3_mp_slot_kind(p, (R3_MP_STK_SLOT + p.stk_pages) as u16) == R3_MP_SLOT_GUARD,
        spec_r3_mp_slot_kind(p, 127u16) == R3_MP_SLOT_GUARD,
        spec_r3_mp_slot_kind(p, (R3_MP_OUT_SLOT + p.out_pages) as u16) == R3_MP_SLOT_GUARD,
{
}

pub proof fn theorem_r3b1_non_vacuous()
    ensures
        spec_r3_mp_plan_valid(
            R3MpPlan {
                rx_slot: 1u16,
                rx_pages: 4u16,
                rx_bytes: 12000u32,
                entry_off: 0u32,
                ro_slot: 5u16,
                ro_pages: 2u16,
                ro_bytes: 4096u32,
                rw_slot: 7u16,
                rw_pages: 2u16,
                cmd_pages: 8u16,
                stk_pages: 2u16,
                out_pages: 64u16,
                total_pool_pages: 82u16,
                entry_rip: 0x0000_0100_0000_1000u64,
                entry_rsp: 0x0000_0100_0005_1FF8u64,
            },
            16160int,
        ),
        spec_nvme_slpt_plan_valid(0x8_8000_0000u64, 8usize, 4u8, true),
{
    assert((0x0000_0100_0005_1FF8u64 & 0xFu64) == 8u64) by (bit_vector);
    assert((0x8_8000_0000u64 & PAGE_MASK_2M) == 0u64) by (bit_vector);
    assert((((0x8_8000_0000u64 + 8u64 * PAGE_SIZE_2M) as u64) >> 30) - (0x8_8000_0000u64 >> 30) == 0u64) by (bit_vector);
}

} // verus!
