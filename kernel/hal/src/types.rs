//! Layer 1 HAL — Zero-cost hardware newtypes and unforgeable affine boot typestates.
//!
//! Structural AI-mistake-proofing (Tock + Theseus + Rule E8):
//! - Distinct newtypes (`PhysAddr`, `VirtAddr`, `DomainCr3`, `TscTicks`) have NO `Default`
//!   zero value so raw integers cannot be silently swapped across address spaces.
//! - Linear boot typestates (`UefiBoot -> ExitedBoot -> CpuSealed -> PagingSealed ->
//!   KStackSealed -> VtdLocked -> PciSealed -> TimerReady -> KptiDomainsBuilt -> KernelRuntime`)
//!   are non-`Copy`, non-`Clone`,
//!   and have private `_sealed: ()` fields. Safe code in `kernel_core` physically cannot
//!   forge a token or enter Ring 3 before paging, PCI, and VT-d are sealed.
//! - `ValidatedDom1Slot` can ONLY be minted after Verus `LiveSwapSlot` + post-seal
//!   `validate_block` pass on the sealed `U_RX` page (`ud2`-only, `ret` banned).

use core::ffi::c_void;
use core::ptr;
use core::sync::atomic::{AtomicBool, Ordering};

use boot_guards::{
    check_boot_cpu_guards, parse_apic_base, Rate, TimerMode,
};
use cap_pt::PtPool;
use beat_pub::{AttemptCap, AttemptPhase};
use beat_pub_v2::{region_of, AttemptCapV2, AttemptPhaseV2, AttemptReceiptV2, PoolGeom,
    PublisherV2, ReaderPinV2, BIT_CAND, MAX_V1L_ROWS, V1L_BLOCKS};
use crate::paging;
pub use crate::patrol::V1L_PATROL_STRIDE;

// Keep samples off the guarded stack. Only the first 64 scheduled checks
// (including scrub checks) enter the diagnostic. Counts continue afterwards.
const PATROL_SAMPLES: usize = 64;
static PATROL_TICKS: crate::KCell<[u64; PATROL_SAMPLES]> = crate::KCell::new();
pub use sys_gov::GovErr;
use validator::{LiveSwapSlot, ValidateErr, BlockReport};

use crate::apic::{
    init_lapic_and_timers, read_beat_irq_count, read_spurious_irq_count, wait_until_beat_target,
    APIC_IS_X2, APIC_PHYS_BASE,
};
use crate::cpu::{
    apply_pre_cr3_minimal_bits, apply_t8_and_spec_ctrl, clear_debug_regs, enable_avx2_xcr0,
    fatal_halt, rdmsr, read_cr0, read_cr4, read_cs,
};
use crate::faults;
use crate::kpti::{
    build_and_seal_clean_xsave_page, jump_to_guarded_kstack, setup_gdt_tss_idt,
    verify_kpti_section_bounds, KPTI_ENTRY_STACK, KPTI_GDT_PAGE,
};
use crate::paging::{
    build_and_audit_kpti_domains, init_dom1_column_sentinels, isolate_col_a_and_unmap_col_b,
    map_dom2_ro_col_to_dom1_col_a_and_audit, remap_dom1_col_clean, remap_dom2_col_clean,
    remap_dom2_ro_col_to_dom1_col_a_fast, restore_col_b_ro_and_read, seal_upper_kernel_pts_ro,
    setup_m2b_paging_and_pat, sweep_kernel_cr3_exhaustive, unmap_dom1_col_torn,
    unmap_dom2_col_torn, unmap_dom2_ro_col_on_producer_torn, verify_kstack_active_and_guarded,
    KernelPtSweepReport, COL_A_PAGE, KERNEL_SECRET_PAGE, PT_POOL_COUNT,
};
use crate::pci::{seal_pci_and_unmap_ecam, PciSealStats};
use crate::ring3::{
    paint_gop_heartbeat, paint_optical_telemetry_bar, read_dom1_col_u32_at, read_dom1_col_u64_at,
    read_dom2_col_u32_at, read_dom2_col_u64_at, run_dom1_once_raw, run_dom2_once_raw,
    run_dom2_ud2_raw, scrub_dom2_code_and_seal_ro, stage_dom1_code_sealed, stage_dom2_code,
    stage_dom2_code_sealed, write_dom1_col_u32_at, write_dom1_col_u64_at, write_dom2_col_u32_at,
    write_dom2_col_u64_at, write_dom2_ro_col_u64, zero_dom1_col_prefix, zero_dom2_col,
};
use crate::uefi::{collect_and_exit_boot, AcpiInfo, PeLayout};

static mut BOOT_ACPI_STORAGE: AcpiInfo = AcpiInfo::empty();
static mut BOOT_PE_STORAGE: PeLayout = PeLayout::empty();
static mut BOOT_INFO_STORAGE: core::mem::MaybeUninit<BootInfo> = core::mem::MaybeUninit::uninit();
static mut BOOT_SPEC_STORAGE: Option<SpecCtrlReport> = None;
static mut BOOT_VTD_STORAGE: Option<VtdSealReport> = None;
static mut BOOT_PCI_STORAGE: Option<PciSealStats> = None;
static mut BOOT_TIMER_STORAGE: Option<TimerInitReport> = None;
static KSTACK_ENTERED: AtomicBool = AtomicBool::new(false);
static mut KSTACK_HANDOFF: Option<KStackSealed> = None;
static mut KSTACK_CONT: Option<fn(KStackSealed, KStackReport) -> !> = None;

pub(crate) unsafe fn init_boot_acpi_slot() -> &'static mut AcpiInfo {
    &mut *ptr::addr_of_mut!(BOOT_ACPI_STORAGE)
}

pub(crate) unsafe fn init_boot_pe_slot() -> &'static mut PeLayout {
    &mut *ptr::addr_of_mut!(BOOT_PE_STORAGE)
}

extern "efiapi" fn kstack_entry_trampoline() -> ! {
    unsafe {
        let (rsp, stack_base, stack_top, guard_va) = verify_kstack_active_and_guarded();
        let sealed = match (*ptr::addr_of_mut!(KSTACK_HANDOFF)).take() {
            Some(s) => s,
            None => fatal_halt("FATAL: KSTACK_HANDOFF empty in trampoline\n"),
        };
        let cont = match (*ptr::addr_of_mut!(KSTACK_CONT)).take() {
            Some(c) => c,
            None => fatal_halt("FATAL: KSTACK_CONT empty in trampoline\n"),
        };
        let rep = KStackReport {
            rsp,
            stack_base,
            stack_top,
            guard_va,
            guard_unmapped: true,
        };
        cont(sealed, rep)
    }
}

#[inline(always)]
pub(crate) unsafe fn boot_acpi() -> &'static AcpiInfo {
    &*core::ptr::addr_of!(BOOT_ACPI_STORAGE)
}

#[inline(always)]
pub(crate) unsafe fn boot_pe() -> &'static PeLayout {
    &*core::ptr::addr_of!(BOOT_PE_STORAGE)
}

pub(crate) unsafe fn init_boot_info_slot() -> *mut BootInfo {
    let p = (*ptr::addr_of_mut!(BOOT_INFO_STORAGE)).as_mut_ptr();
    crate::memset(p as *mut u8, 0, core::mem::size_of::<BootInfo>());
    p
}

#[inline(always)]
pub(crate) unsafe fn boot_info() -> &'static BootInfo {
    (*core::ptr::addr_of!(BOOT_INFO_STORAGE)).assume_init_ref()
}

#[inline(always)]
unsafe fn boot_spec() -> &'static SpecCtrlReport {
    (*core::ptr::addr_of!(BOOT_SPEC_STORAGE)).as_ref().unwrap_unchecked()
}

#[inline(always)]
unsafe fn boot_vtd() -> &'static VtdSealReport {
    (*core::ptr::addr_of!(BOOT_VTD_STORAGE)).as_ref().unwrap_unchecked()
}

#[inline(always)]
unsafe fn boot_pci() -> &'static PciSealStats {
    (*core::ptr::addr_of!(BOOT_PCI_STORAGE)).as_ref().unwrap_unchecked()
}

#[inline(always)]
unsafe fn boot_timer() -> &'static TimerInitReport {
    (*core::ptr::addr_of!(BOOT_TIMER_STORAGE)).as_ref().unwrap_unchecked()
}
use crate::iommu::{
    seal_intel_vtd_and_unmap_dmar_into, IgpuSlptReport,
};

/// Distinct physical address newtype (no `Default`).
#[derive(Copy, Clone, Eq, PartialEq)]
pub struct PhysAddr(u64);

impl PhysAddr {
    #[inline(always)]
    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    #[inline(always)]
    pub const fn raw(self) -> u64 {
        self.0
    }
}

/// Distinct virtual address newtype (no `Default`).
#[derive(Copy, Clone, Eq, PartialEq)]
pub struct VirtAddr(u64);

impl VirtAddr {
    #[inline(always)]
    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    #[inline(always)]
    pub const fn raw(self) -> u64 {
        self.0
    }
}

/// Distinct KPTI domain CR3 physical address (no `Default`).
#[derive(Copy, Clone, Eq, PartialEq)]
pub struct DomainCr3(u64);

impl DomainCr3 {
    #[inline(always)]
    pub(crate) const fn new(raw: u64) -> Self {
        Self(raw)
    }

    #[inline(always)]
    pub const fn raw(self) -> u64 {
        self.0
    }
}

/// Distinct TSC timestamp counter value (no `Default`).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd)]
pub struct TscTicks(u64);

impl TscTicks {
    #[inline(always)]
    pub const fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    #[inline(always)]
    pub const fn raw(self) -> u64 {
        self.0
    }
}

/// Safe read-only snapshot of a Ring-3 trap frame returned to `kernel_core`.
#[derive(Copy, Clone)]
pub struct TrapInfo {
    pub vec: u64,
    pub err: u64,
    pub rip: u64,
    pub cs: u64,
    pub user_rflags: u64,
    pub user_rsp: u64,
    pub user_ss: u64,
    pub cr2: u64,
    pub ring0_rflags: u64,
    pub rax: u64,
    pub rcx: u64,
    pub rdx: u64,
}

#[derive(Copy, Clone)]
pub struct GopInfo {
    pub fb_base: PhysAddr,
    pub fb_size: u64,
    pub h_res: u32,
    pub v_res: u32,
    pub ppsl: u32,
    pub pixel_format: u32,
}

#[derive(Copy, Clone)]
pub struct CpuFeatures {
    pub has_smep: bool,
    pub has_smap: bool,
    pub has_umip: bool,
    pub has_md_clear: bool,
    pub has_ibrs_ibpb: bool,
    pub is_hypervisor: bool,
    pub has_tsc_deadline: bool,
    pub has_inv_tsc: bool,
    pub crystal_tsc_hz: u64,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum BootMode {
    Session,
    Verify,
}

#[derive(Copy, Clone)]
pub struct BootInfo {
    pub image_base: PhysAddr,
    pub image_size: u64,
    pub gop: GopInfo,
    pub ecam_base: PhysAddr,
    pub dmar0_base: PhysAddr,
    pub dmar1_base: PhysAddr,
    pub pe_sections: u64,
    pub features: CpuFeatures,
    pub boot_mode: BootMode,
    pub exit_boot_tsc: u64,
    pub tpm2_present: bool,
    pub tpm2_start_method: u32,
    pub tpm2_ctrl_area: u64,
    pub boot_wall_sec: u32,
    pub boot_wall_valid: bool,
}

#[derive(Copy, Clone)]
pub struct GdtSealReport {
    pub old_cs: u16,
    pub alias_slot: usize,
    pub new_cs: u16,
}

#[derive(Copy, Clone)]
pub struct PagingReport {
    pub pat_msr: u64,
    pub cr0_wp: u64,
    pub audited_leaves: u64,
    pub split_pts: u64,
    pub cap_audited: u64,
}

#[derive(Copy, Clone)]
pub struct T8SealReport {
    pub cr0: u64,
    pub cr4: u64,
    pub efer: u64,
}

#[derive(Copy, Clone)]
pub struct SpecCtrlReport {
    pub spec_ctrl_val: u64,
    pub has_ibrs_ibpb: bool,
    pub has_ibrs_all: bool,
    pub has_pbrsb_no: bool,
    pub bsp_core_type: u32,
    pub is_hybrid: bool,
    pub bsp_is_pcore: bool,
    pub cpu_sig: u32,
    pub ucode_rev: u32,
    pub ucode_bpi_ok: bool,
    pub rfds_no: bool,
    pub rfds_clear: bool,
    pub rfds_ecore_ok: bool,
    pub ssbd_on: bool,
    pub rrsba_dis_s_on: bool,
    pub bhi_dis_s_on: bool,
    pub feature_ctrl_locked: bool,
    pub smrr_valid: bool,
    pub gate9_mandatory_ok: bool,
}

#[derive(Copy, Clone)]
pub struct KStackReport {
    pub rsp: u64,
    pub stack_base: u64,
    pub stack_top: u64,
    pub guard_va: u64,
    pub guard_unmapped: bool,
}

#[derive(Copy, Clone)]
pub struct VtdSealReport {
    pub units: u32,
    pub tes_mask: u32,
    pub deny_all_mask: u32,
    pub nvme_slpt_units: u32,
    pub vtd_ro_pages: usize,
    pub ires_mask: u32,
    pub igpu_bios_te: u32,
    pub clflush: bool,
    pub igpu_slpt: IgpuSlptReport,
}

#[derive(Copy, Clone)]
pub struct TimerInitReport {
    pub apic_phys_base: u64,
    pub ioapic_masked: u32,
    pub beat_ticks: u64,
    pub beat_rem: u64,
    pub tsc_hz: u64,
    pub lapic_hz: u64,
}

#[derive(Copy, Clone)]
pub struct KptiDomainsReport {
    pub dom1_cr3: DomainCr3,
    pub dom2_cr3: DomainCr3,
    pub audited_entries: u64,
    pub do_verw: u64,
}

#[derive(Copy, Clone)]
pub struct HostileTargetAddrs {
    pub kernel_secret: PhysAddr,
    pub kpti_gdt: PhysAddr,
    pub kpti_entry_stack: PhysAddr,
    pub dom1_col_a: PhysAddr,
}

#[derive(Copy, Clone)]
pub struct Avx2SealReport {
    pub xcr0: u64,
    pub xsave_sz: u32,
    pub mxcsr: u32,
    pub xstate_bv: u64,
}

// ===========================================================================
// Linear Affine Boot Typestates (non-Copy, non-Clone, private constructors)
// ===========================================================================

/// Phase 0: Raw UEFI handoff token. Consumed once by `exit_boot_services()`.
pub struct UefiBoot {
    image_handle: *mut c_void,
    st_raw: *mut c_void,
    _sealed: (),
}

impl UefiBoot {
    pub(crate) unsafe fn from_raw(image_handle: *mut c_void, st_raw: *mut c_void) -> Self {
        Self {
            image_handle,
            st_raw,
            _sealed: (),
        }
    }

    pub fn collect_and_exit(self) -> ExitedBoot {
        unsafe { collect_and_exit_boot(self.image_handle, self.st_raw) }
    }
}

/// Phase 1: UEFI BootServices exited (`IF=0`), ACPI + GOP + PE W^X layout parsed.
pub struct ExitedBoot {
    _sealed: (),
}

impl ExitedBoot {
    #[inline(always)]
    pub(crate) fn from_initialized_slot() -> Self {
        Self { _sealed: () }
    }

    pub fn info(&self) -> &BootInfo {
        unsafe { boot_info() }
    }

    /// Consumes `ExitedBoot`, verifies Verus `boot_guards`, enforces SMEP/SMAP/UMIP + `.kpti`
    /// bounds, clears debug registers, and seals the two-step GDT + TSS + 256-vector IDT.
    pub fn seal_cpu_and_gdt(self) -> (CpuSealed, GdtSealReport) {
        unsafe {
            let info = boot_info();
            let cr0 = read_cr0();
            let cr4 = read_cr4();
            let efer = rdmsr(0xC000_0080);
            let timer_mode = match check_boot_cpu_guards(
                cr0,
                cr4,
                efer,
                info.features.has_inv_tsc,
                info.features.has_tsc_deadline,
                info.features.is_hypervisor,
            ) {
                Ok(m) => m,
                Err(_) => fatal_halt("FATAL: Verus boot_guards rejected CPU state\n"),
            };

            apply_pre_cr3_minimal_bits();
            if !info.features.has_smep
                || !info.features.has_smap
                || !info.features.has_umip
            {
                fatal_halt("FATAL: CPU missing mandatory SMEP/SMAP/UMIP hardware isolation\n");
            }
            verify_kpti_section_bounds();
            clear_debug_regs();

            let (old_cs, alias_slot) = setup_gdt_tss_idt();
            let report = GdtSealReport {
                old_cs,
                alias_slot,
                new_cs: read_cs(),
            };
            (
                CpuSealed {
                    timer_mode,
                    _sealed: (),
                },
                report,
            )
        }
    }
}

/// Phase 2: CPU guards checked + GDT/TSS/IDT sealed.
pub struct CpuSealed {
    timer_mode: TimerMode,
    _sealed: (),
}

impl CpuSealed {
    pub fn info(&self) -> &BootInfo {
        unsafe { boot_info() }
    }

    /// Consumes `CpuSealed`, builds 4-level kernel page tables + PAT1=WC + `cap_pt` audit,
    /// loads CR3, pins T8 control regs, zeroes SYSCALL/SYSENTER MSRs, and locks `IA32_SPEC_CTRL`.
    pub fn seal_paging_and_t8(self) -> (PagingSealed, PagingReport, T8SealReport, SpecCtrlReport) {
        unsafe {
            let info = boot_info();
            let apic_info = parse_apic_base(rdmsr(0x1B));
            if !apic_info.is_enabled {
                fatal_halt("FATAL: LAPIC not enabled\n");
            }
            ptr::write_volatile(ptr::addr_of_mut!(APIC_PHYS_BASE), apic_info.phys_base);
            ptr::write_volatile(ptr::addr_of_mut!(APIC_IS_X2), apic_info.is_x2apic as u32);

            let mut pt_pool = PtPool::new(PT_POOL_COUNT);
            let (audited_leaves, split_pts, cap_audited) = setup_m2b_paging_and_pat(
                apic_info.phys_base,
                &mut pt_pool,
            );
            let pg_rep = PagingReport {
                pat_msr: rdmsr(0x277),
                cr0_wp: ((read_cr0() >> 16) & 1) as u64,
                audited_leaves,
                split_pts,
                cap_audited,
            };
            let (t8_rep, spec_rep) = apply_t8_and_spec_ctrl(&info.features);
            *ptr::addr_of_mut!(BOOT_SPEC_STORAGE) = Some(spec_rep);

            (
                PagingSealed {
                    timer_mode: self.timer_mode,
                    apic_phys_base: apic_info.phys_base,
                    is_x2apic: apic_info.is_x2apic,
                    pt_pool,
                    _sealed: (),
                },
                pg_rep,
                t8_rep,
                spec_rep,
            )
        }
    }
}

/// Phase 3: Kernel page tables, CR0.WP, T8, and `IA32_SPEC_CTRL` sealed (still on UEFI stack).
pub struct PagingSealed {
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    pt_pool: PtPool,
    _sealed: (),
}

impl PagingSealed {
    /// One-shot linear transition: switches `RSP` permanently off the UEFI firmware stack onto
    /// `KSTACK_GUARDED.stack` (directly above the unmapped `P=0` guard page) and invokes `cont`.
    pub fn enter_guarded_kstack(self, cont: fn(KStackSealed, KStackReport) -> !) -> ! {
        unsafe {
            if KSTACK_ENTERED.swap(true, Ordering::AcqRel) {
                fatal_halt("FATAL: enter_guarded_kstack called more than once\n");
            }
            *ptr::addr_of_mut!(KSTACK_HANDOFF) = Some(KStackSealed {
                timer_mode: self.timer_mode,
                apic_phys_base: self.apic_phys_base,
                is_x2apic: self.is_x2apic,
                pt_pool: self.pt_pool,
                _sealed: (),
            });
            *ptr::addr_of_mut!(KSTACK_CONT) = Some(cont);
            jump_to_guarded_kstack(kstack_entry_trampoline)
        }
    }
}

/// Phase 3b: Executing on `KSTACK_GUARDED.stack` above unmapped `P=0` guard page.
pub struct KStackSealed {
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    pt_pool: PtPool,
    _sealed: (),
}


// The metadata is part of the static image. No HugePool value ever crosses
// a runtime call boundary. All physical references stay under the cell lock.
use huge_pool::{
    ChunkState, ExclusionTable, HugePool, PhysRange, PoolPin, PoolZone, HUGE_PAGE_BYTES, MAX_LOW_RAM_PHYS,
    MAX_POOL_CHUNKS,
};
static HUGE_POOL: crate::KCell<HugePool> = crate::KCell::populated(HugePool::EMPTY);
static HUGE_ZERO: crate::KCell<(u64, u64, usize, usize)> = crate::KCell::new();

#[inline(never)]
fn exclude(table: &mut ExclusionTable, base: u64, len: u64) {
    if !table.add_exclusion(PhysRange { base, len }) {
        crate::cpu::halt_with_fatal("FATAL: pool exclusion range or capacity\n");
    }
}

#[inline(never)]
fn exclude_slice(table: &mut ExclusionTable, ranges: &[(u64, u64)]) {
    let mut i = 0usize;
    let n = ranges.len();
    while i < n {
        let (b, l) = unsafe { *ranges.as_ptr().add(i) };
        if (i == 0 || b != 0) && l != 0 {
            exclude(table, b, l);
        }
        i = core::hint::black_box(i.wrapping_add(1));
    }
}

#[inline(never)]
unsafe fn carve_huge_pool_range(
    info: &BootInfo,
    acpi: &AcpiInfo,
    lapic: u64,
    slabs: usize,
    staging: usize,
    ex: &mut ExclusionTable,
) -> (u64, usize, usize, u64) {
    let size = (slabs as u64) << 21;
    let (smrr_b, smrr_e) = crate::cpu::smrr_range().unwrap_or((0, 0));
    let base_ex: [(u64, u64); 10] = [
        (0, HUGE_PAGE_BYTES),
        (info.image_base.raw(), info.image_size),
        (info.gop.fb_base.raw(), info.gop.fb_size),
        (lapic, 4096),
        (acpi.ioapic_base, 4096),
        (acpi.dmar0_base, 4096),
        (acpi.dmar1_base, 4096),
        (0xfee0_0000, 0x10_0000),
        (acpi.ecam_base, ptable::ECAM_SIZE_256M),
        (smrr_b, smrr_e.wrapping_sub(smrr_b)),
    ];
    exclude_slice(ex, &base_ex);
    let mut ri = 0usize;
    let rcnt = acpi.rmrr_count;
    while ri < rcnt {
        let rr = *acpi.rmrr.as_ptr().add(ri);
        exclude(ex, rr.base, rr.len);
        ri = core::hint::black_box(ri.wrapping_add(1));
    }

    let mut end = crate::uefi::conventional_ceiling(MAX_LOW_RAM_PHYS) & !huge_pool::HUGE_PAGE_MASK;
    let base = loop {
        if end < size.wrapping_add(HUGE_PAGE_BYTES) {
            fatal_halt("FATAL: conventional huge run\n");
        }
        let start = end.wrapping_sub(size);
        if hw_seal_v2::validate_huge_pool_window_pure(start, slabs, MAX_LOW_RAM_PHYS)
            && ex.allows(start, size)
            && crate::uefi::is_uefi_conventional_range(start, end)
            && paging::huge_leaves_ok(start, end)
        {
            break start;
        }
        end = end.wrapping_sub(HUGE_PAGE_BYTES);
    };
    exclude(ex, base, HUGE_PAGE_BYTES);
    let before = crate::cpu::rdtsc_serialized().raw();
    let mut slab = 0usize;
    while slab < slabs {
        let addr = base.wrapping_add((slab as u64) << 21);
        crate::memset(addr as *mut u8, 0, HUGE_PAGE_BYTES as usize);
        if ptr::read_volatile(addr as *const u64) != 0
            || ptr::read_volatile(addr.wrapping_add(HUGE_PAGE_BYTES - 8) as *const u64) != 0
        {
            fatal_halt("FATAL: huge zero readback\n");
        }
        slab = slab.wrapping_add(1);
    }
    let elapsed = crate::cpu::rdtsc_serialized().raw().wrapping_sub(before);
    HUGE_ZERO.with_outlined(|cell| *cell = Some((base, elapsed, slabs, staging)));
    if slabs.saturating_sub(staging) > 36 {
        // Top 32 slabs (`64 MiB`): Argon2id KDF slab; next 4 slabs (`8 MiB`):
        // Multi-Domain Ring-3 Physical Arena (`16 x 512 KiB`, zero overlap & `P=0` in VT-d!).
        let argon_start = slabs.wrapping_sub(32);
        let mp_start = argon_start.wrapping_sub(hw_seal_v2::R3_MP_ARENA_SLABS);
        crate::secret::register_argon2_64m_slab(
            base.wrapping_add((argon_start as u64) << 21),
            32 << 21,
        );
        crate::prod_kpti::register_prod_mp_arena(
            base.wrapping_add((mp_start as u64) << 21),
        );
    }
    (base, slabs, staging, end)
}

#[inline(never)]
unsafe fn register_huge_pool(
    base: u64,
    slabs: usize,
    staging: usize,
    end: u64,
    ex: ExclusionTable,
) {
    HUGE_POOL.with_outlined(|cell| {
        let Some(p) = cell.as_mut() else {
            fatal_halt("FATAL: huge pool cell empty\n");
        };
        if !p.init_in_place(end, ex) {
            fatal_halt("FATAL: huge pool init\n");
        }
        let pool_slabs = if slabs > staging + 36 { slabs - 36 } else { slabs };
        let mut s = 1usize;
        while s < pool_slabs {
            let zone = match hw_seal_v2::classify_slab_zone_pure(s, staging, pool_slabs) {
                hw_seal_v2::SLAB_ZONE_DMA_STAGING => PoolZone::DmaStaging,
                hw_seal_v2::SLAB_ZONE_PROTECTED => PoolZone::ProtectedPool,
                _ => fatal_halt("FATAL: huge slab zone invalid\n"),
            };
            if !p.register(base.wrapping_add((s as u64) << 21), zone) {
                fatal_halt("FATAL: huge registration\n");
            }
            s = s.wrapping_add(1);
        }
    });
}

pub(crate) fn nvme_layout() -> (u64,usize) {
    HUGE_ZERO.with(|cell| {
        let (base,_,_,staging) = (*cell).unwrap();
        (base,staging)
    })
}

#[inline(never)]
pub(crate) fn nvme_layout_outlined() -> (u64,usize) {
    HUGE_ZERO.with_outlined(|cell| {
        let (base,_,_,staging) = (*cell).unwrap();
        (base,staging)
    })
}

// Single owner through the last DMA and the physical scrub of private scratch.
pub(crate) fn with_media<R>(f: impl FnOnce(&mut HugePool) -> Option<R>) -> Option<R> {
    HUGE_POOL.with(|cell| f(cell.as_mut()?))
}
pub(crate) fn pool_metrics(hz: u64) -> (u64, u64, u64) {
    HUGE_ZERO.with(|cell| {
        let (base, ticks, slabs, _) = (*cell).unwrap();
        (
            base,
            slabs as u64 * 2,
            ticks.saturating_mul(1_000_000) / hz.max(1),
        )
    })
}

static MEDIA_INPUT: crate::KCell<HugeData> = crate::KCell::new();
pub(crate) fn save_input(index: usize, pin: PoolPin) {
    MEDIA_INPUT.with(|slot| *slot = Some(HugeData { index, pin }));
}

#[inline(never)]
pub(crate) fn log_kv(label: &str, val: u64) {
    crate::cpu::log_str(label);
    crate::cpu::log_dec(val);
}

// The TSC is calibrated in Phase 6, after the Phase 3b zero.
#[inline(never)]
fn log_huge_pool(hz: u64) {
    use crate::cpu::{log_hex, log_str};
    HUGE_ZERO.with_outlined(|cell| {
        if let Some((base, ticks, slabs, staging)) = *cell {
            log_str("HUGE_POOL: OK base=");
            log_hex(base);
            log_kv(" size_mib=", (slabs as u64) << 1);
            log_kv(" staging=", staging as u64);
            log_kv(" protected=", slabs.wrapping_sub(staging).wrapping_sub(1) as u64);
            log_kv(" zero_us=", ticks.saturating_mul(1_000_000) / hz.max(1));
            log_str(" queue=1 splits=0\n");
        }
    });
}

pub struct HugeData {
    pin: PoolPin,
    index: usize,
}
const _: () = assert!(core::mem::size_of::<HugeData>() < 1024);

impl KernelRuntime {
    // A fresh ProtectedPool chunk only. The callback cannot retain the slice.
    // This API is for kernel producers. No media is authenticated by it.
    #[inline(never)]
    pub fn huge_stage(&self, words: usize, fill: impl FnOnce(&mut [i64])) -> HugeData {
        if words == 0 || words > HUGE_PAGE_BYTES as usize / 8 {
            crate::cpu::halt_with_fatal("FATAL: huge staging length\n");
        }
        HUGE_POOL.with(|cell| {
            let p = cell.as_mut().unwrap();
            let index = (0..MAX_POOL_CHUNKS).find(|&i| p.begin_check(i)).unwrap();
            let (base, PoolZone::ProtectedPool, ChunkState::AirlockChecking { done_bytes: 0 }) =
                p.inspect(index).unwrap()
            else {
                crate::cpu::halt_with_fatal("FATAL: huge write\n");
            };
            fill(unsafe { core::slice::from_raw_parts_mut(base as *mut i64, words) });
            if !p.advance_check(index, (words * 8) as u32) || !p.publish_builtin(index) {
                crate::cpu::halt_with_fatal("FATAL: huge publish\n");
            }
            HugeData {
                pin: p.pin(index).unwrap(),
                index,
            }
        })
    }

    pub fn huge_read<R>(&self, data: &HugeData, read: impl FnOnce(&[i64]) -> R) -> R {
        HUGE_POOL.with(|cell| {
            let r = cell.as_ref().unwrap().pinned_range(&data.pin).unwrap();
            read(unsafe { core::slice::from_raw_parts(r.base as *const i64, r.len as usize / 8) })
        })
    }

    #[inline(never)]
    pub fn huge_install_inputs(
        &mut self,
        data: &HugeData,
        p: &mut PublisherV2,
        d: beat_pub_v2::AttemptDescriptorV2,
        offset: impl Fn(usize, usize) -> usize,
    ) {
        HUGE_POOL.with(|cell| {
            let r = cell.as_ref().unwrap().pinned_range(&data.pin).unwrap();
            let src = unsafe { core::slice::from_raw_parts(r.base as *const i64, r.len as usize / 8) };
            self.v1l_install_inputs(p, d, |c, i| src[offset(c, i)]);
        });
    }

    // Only a committed, detached, current publisher can source an output.
    #[inline(never)]
    pub fn huge_copy_snapshot(&self, p: &PublisherV2, rows: usize, columns: usize) -> HugeData {
        let s = p.read_active();
        if self.v1l_mapped
            || self.v1l_owner != [p.auth_gen(), p.pub_id(), p.attempt_id()]
            || rows > MAX_V1L_ROWS
            || columns != s.nblocks as usize
        {
            crate::cpu::halt_with_fatal("FATAL: huge output authority\n");
        }
        let geom = self.v1l_pool_geometry();
        self.huge_stage(rows * columns, |dst| {
            for j in 0..columns {
                let a = s.out[j];
                if beat_pub_v2::block_id(geom, a) != Some(s.blocks[j])
                    || s.lens[j] as usize != rows
                    || a.elem.bytes() != 8
                    || a.page_count as usize != rows.div_ceil(512)
                {
                    crate::cpu::halt_with_fatal("FATAL: huge output shape\n");
                }
                for i in 0..rows {
                    dst[j * rows + i] = unsafe { paging::read_element(a, i) };
                }
            }
        })
    }

    pub fn huge_release(&mut self, data: HugeData) {
        HUGE_POOL.with(|cell| {
            let p = cell.as_mut().unwrap();
            if p.unpin(data.pin).is_err() || !p.begin_reclaim(data.index) {
                crate::cpu::halt_with_fatal("FATAL: huge reclaim\n");
            }
            // Hold exclusive ownership through every physical scrub, including
            // the last step that marks the metadata free.
            while let Some((base, n)) = p.step_scrub(data.index, huge_pool::MAX_SCRUB_4K_PER_STEP) {
                crate::secret::hal_explicit_zero(base as *mut u8, n as usize * 4096);
            }
        });
    }
}

pub use crate::nvme::ProdNvmeSession;

impl KStackSealed {
    pub fn boot_mode(&self) -> BootMode {
        unsafe { boot_info().boot_mode }
    }

    #[inline(never)]
    fn seal_vtd_common(mut self, prod_rw: bool) -> (VtdLocked, VtdSealReport) {
        unsafe {
            let info = boot_info();
            let allow_nvme = if prod_rw {
                info.features.is_hypervisor
            } else {
                info.boot_mode != BootMode::Session
            };
            let mut rep = VtdSealReport {
                units: 0,
                tes_mask: 0,
                deny_all_mask: 0,
                nvme_slpt_units: 0,
                vtd_ro_pages: 0,
                ires_mask: 0,
                igpu_bios_te: 0,
                clflush: false,
                igpu_slpt: IgpuSlptReport {
                    agaw_levels: 0,
                    fb_2m_pages: 0,
                    rmrr_ranges: 0,
                    installed_on_hw: false,
                    fsts_clean: false,
                    fsts_raw: 0,
                },
            };
            seal_intel_vtd_and_unmap_dmar_into(
                self.apic_phys_base,
                &mut self.pt_pool,
                allow_nvme,
                prod_rw,
                &mut rep,
            );
            *ptr::addr_of_mut!(BOOT_VTD_STORAGE) = Some(rep);
            (
                VtdLocked {
                    timer_mode: self.timer_mode,
                    apic_phys_base: self.apic_phys_base,
                    is_x2apic: self.is_x2apic,
                    _sealed: (),
                },
                rep,
            )
        }
    }

    #[inline(never)]
    pub fn seal_vtd_and_unmap_dmar(self) -> (VtdLocked, VtdSealReport) {
        unsafe {
            let info = boot_info();
            let (slabs, staging) = hw_seal_v2::select_huge_pool_profile_pure(
                info.features.is_hypervisor,
                info.boot_mode == BootMode::Session,
            );
            let mut ex = ExclusionTable::new();
            let (base, slabs, staging, end) =
                carve_huge_pool_range(info, boot_acpi(), self.apic_phys_base, slabs, staging, &mut ex);
            register_huge_pool(base, slabs, staging, end, ex);
        }
        self.seal_vtd_common(false)
    }

    #[inline(never)]
    pub fn seal_vtd_and_unmap_dmar_prod_rw(self) -> (VtdLocked, VtdSealReport) {
        unsafe {
            let info = boot_info();
            let (slabs, staging) =
                hw_seal_v2::select_prod_huge_pool_profile_pure(info.features.is_hypervisor);
            let mut ex = ExclusionTable::new();
            let _ = carve_huge_pool_range(info, boot_acpi(), self.apic_phys_base, slabs, staging, &mut ex);
        }
        self.seal_vtd_common(true)
    }
}

/// Phase 4: Intel VT-d DMA & Interrupt Remapping locked and DMAR MMIO unmapped (prior to PCIe sweep).
pub struct VtdLocked {
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    _sealed: (),
}

impl VtdLocked {
    pub fn seal_pci_and_unmap_ecam(self) -> (PciSealed, PciSealStats, u64, KernelPtSweepReport) {
        unsafe {
            let stats = seal_pci_and_unmap_ecam(self.apic_phys_base);
            *ptr::addr_of_mut!(BOOT_PCI_STORAGE) = Some(stats);
            let upper_ro = seal_upper_kernel_pts_ro();
            if upper_ro != 39 {
                fatal_halt("FATAL: upper Kernel PT S_RO seal count != 39\n");
            }
            let sweep_rep = paging::sweep_kernel_cr3_common(boot_pe(), boot_acpi());
            faults::maybe_trigger_gdt_ro_fault();
            faults::maybe_trigger_dmar_fault(boot_acpi().dmar0_base);
            faults::maybe_trigger_ecam_fault(boot_acpi().ecam_base);
            (
                PciSealed {
                    timer_mode: self.timer_mode,
                    apic_phys_base: self.apic_phys_base,
                    is_x2apic: self.is_x2apic,
                    _sealed: (),
                },
                stats,
                upper_ro,
                sweep_rep,
            )
        }
    }
}

/// Phase 5: PCIe bus masters/interrupts quiesced, ECAM unmapped, 39 upper Kernel PT pages `S_RO`,
/// and exhaustive Kernel CR3 sweep verified (with VT-d already locked in Phase 4).
pub struct PciSealed {
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    _sealed: (),
}

impl PciSealed {
    #[inline(never)]
    pub fn init_apic_and_timer_prod(self) -> (TimerReady, TimerInitReport, Rate) {
        unsafe {
            let info = boot_info();
            let (rep, rate) = init_lapic_and_timers(
                boot_acpi(),
                self.apic_phys_base,
                self.is_x2apic,
                self.timer_mode,
                info.features.crystal_tsc_hz,
            );
            *ptr::addr_of_mut!(BOOT_TIMER_STORAGE) = Some(rep);
            crate::cpu::arm_fatal_display(info.gop, rep.tsc_hz, info.features.is_hypervisor);
            (
                TimerReady {
                    timer_mode: self.timer_mode,
                    apic_phys_base: self.apic_phys_base,
                    is_x2apic: self.is_x2apic,
                    _sealed: (),
                },
                rep,
                rate,
            )
        }
    }

    pub fn init_apic_and_timer(self) -> (TimerReady, TimerInitReport, Rate) {
        let (ready, rep, rate) = self.init_apic_and_timer_prod();
        log_huge_pool(rep.tsc_hz);
        (ready, rep, rate)
    }
}

/// Phase 6: Timers calibrated, ready to construct audited KPTI Ring-3 domains.
pub struct TimerReady {
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    _sealed: (),
}

/// Phase 8 linear typestate: KPTI domain page tables built & audited, awaiting the
/// one-shot initial `ud2`-validated DOM1 block admission (`admit_initial_dom1`).
pub struct KptiDomainsBuilt {
    timer_mode: TimerMode,
    is_x2apic: bool,
    dom1_cr3: DomainCr3,
    dom2_cr3: DomainCr3,
    v1_cr3: DomainCr3,
    v1l_cr3: DomainCr3,
    do_verw: u64,
    _sealed: (),
}

/// Linear non-Clone/non-Copy capability token authorizing boot-time DOM2 hostile hardware
/// self-test probes and target physical-address inspection.
///
/// Steady-state runtime (`beat.rs`) NEVER receives this token; `boot.rs` permanently revokes
/// it via `revoke(self)` as soon as self-tests complete (scrubbing & sealing `DOM2_CODE_PAGE` `S_RO`).
pub struct Dom2SelfTestCap {
    _sealed: (),
}

impl Dom2SelfTestCap {
    /// Permanently revokes DOM2 hostile probe and physical target inspection authority,
    /// scrubbing `DOM2_CODE_PAGE` with `0xCC` and sealing its Kernel CR3 PTE `S_RO`.
    pub fn revoke(self) {
        unsafe {
            scrub_dom2_code_and_seal_ro();
        }
    }
}

impl TimerReady {
    pub fn build_kpti_domains(self) -> (KptiDomainsBuilt, KptiDomainsReport) {
        unsafe {
            let info = boot_info();
            let (d1, d2, v1, v1l, audited_entries) =
                build_and_audit_kpti_domains(self.apic_phys_base, info.gop.fb_base.raw());
            if !info.features.is_hypervisor && !info.features.has_md_clear {
                fatal_halt("FATAL: bare-metal CPU lacks MD_CLEAR for mandatory VERW scrub\n");
            }
            let do_verw = if info.features.has_md_clear { 1 } else { 0 };
            let rep = KptiDomainsReport {
                dom1_cr3: DomainCr3::new(d1),
                dom2_cr3: DomainCr3::new(d2),
                audited_entries,
                do_verw,
            };
            (
                KptiDomainsBuilt {
                    timer_mode: self.timer_mode,
                    is_x2apic: self.is_x2apic,
                    dom1_cr3: rep.dom1_cr3,
                    dom2_cr3: rep.dom2_cr3,
                    v1_cr3: DomainCr3::new(v1),
                    v1l_cr3: DomainCr3::new(v1l),
                    do_verw,
                    _sealed: (),
                },
                rep,
            )
        }
    }

    #[inline(never)]
    pub fn enter_prod_nucleus(self) -> (ProdRuntime, Avx2SealReport) {
        unsafe {
            let info = boot_info();
            if !info.features.is_hypervisor && !info.features.has_md_clear {
                fatal_halt("FATAL: bare-metal CPU lacks MD_CLEAR for mandatory VERW scrub\n");
            }
            let (xcr0, xsave_sz) = enable_avx2_xcr0(&info.features);
            let (mxcsr, xstate_bv) = build_and_seal_clean_xsave_page();
            let avx = Avx2SealReport { xcr0, xsave_sz, mxcsr, xstate_bv };
            (
                ProdRuntime {
                    timer_mode: self.timer_mode,
                    is_x2apic: self.is_x2apic,
                    _sealed: (),
                },
                avx,
            )
        }
    }
}

/// Production Microkernel v2 Runtime (`createos-prod.efi`).
pub struct ProdRuntime {
    timer_mode: TimerMode,
    is_x2apic: bool,
    _sealed: (),
}

impl ProdRuntime {
    #[inline(always)]
    pub fn info(&self) -> &BootInfo {
        unsafe { boot_info() }
    }

    #[inline(always)]
    pub fn vtd_report(&self) -> &VtdSealReport {
        unsafe { boot_vtd() }
    }

    #[inline(always)]
    pub fn timer_report(&self) -> &TimerInitReport {
        unsafe { boot_timer() }
    }

    #[inline(always)]
    pub fn spec_rep(&self) -> &SpecCtrlReport {
        unsafe { boot_spec() }
    }

    #[inline(always)]
    pub fn verify_tpm2_mmio_uc(&self) -> bool {
        unsafe { paging::verify_tpm2_mmio_uc() }
    }

    pub fn vtd_seal_summary(&self) -> pci_seal_v2::VtdSealSummary {
        let acpi = unsafe { boot_acpi() };
        let info = self.info();
        let vtd_r = self.vtd_report();
        let hv = info.features.is_hypervisor;
        let nvme_units = vtd_r.nvme_slpt_units;
        let nvme_mask = nvme_units << (if hv { 0 } else { 1 });
        pci_seal_v2::VtdSealSummary {
            is_hypervisor: hv,
            dmar0_present: acpi.dmar0_base != 0,
            dmar0_incl_all: acpi.dmar0_incl_all,
            dmar1_present: acpi.dmar1_base != 0,
            dmar1_incl_all: acpi.dmar1_incl_all,
            dmar_total_drhds: acpi.dmar_total_drhds,
            units: vtd_r.units,
            tes_mask: vtd_r.tes_mask,
            deny_all_mask: vtd_r.deny_all_mask,
            nvme_mask,
            igpu_kernel_slpt_units: u32::from(vtd_r.igpu_slpt.installed_on_hw),
            nvme_slpt_units: nvme_units,
        }
    }

    #[inline(always)]
    pub fn gdt_sro_pte_and_va(&self) -> (u64, u64) {
        unsafe { paging::gdt_sro_pte_and_va() }
    }

    #[inline(always)]
    pub fn argon2_slab_info(&self) -> (u64, usize) {
        crate::secret::argon2_64m_slab_info()
    }

    #[inline(always)]
    pub fn start_prod_session_keyboard(&self) {
        let hz = self.timer_report().tsc_hz;
        let hv = self.info().features.is_hypervisor;
        PROD_SESSION_KBD.start_in_place(hz, hv);
    }

    /// Phase 18B Zero-Leak Locked Poll: pushes passphrase bytes strictly inside HAL `SecretLease`
    /// with ZERO plaintext bytes returned on Layer-2 stack!
    #[inline(never)]
    pub fn poll_prod_locked_into_lease(
        &self,
        lease: &mut crate::secret::SecretLease,
        accept_pass_keys: bool,
    ) -> ProdLockedKbdPoll {
        let mut out = ProdLockedKbdPoll {
            lock_origin: None,
            reboot_origin: None,
            origin: None,
            outcome: 0,
        };
        let p = PROD_SESSION_KBD.acquire_ready();
        if !p.is_null() {
            let (lk, rb, _, outcome) = unsafe { (*p).poll_locked_into_lease(lease, accept_pass_keys) };
            PROD_SESSION_KBD.release();
            let phys = Some(auth_fsm::InputOrigin::physical_ps2());
            if lk { out.lock_origin = phys; }
            if rb { out.reboot_origin = phys; }
            if outcome != 0 {
                out.origin = phys;
                out.outcome = outcome;
            }
        }
        out
    }

    /// Unlocked interactive session poll: when `lock_origin` or `reboot_origin` fires, NEVER pops
    /// pre-barrier `key` or `aux` bytes (closes cross-lock-barrier TOCTOU race!).
    #[inline(never)]
    pub fn poll_prod_session_keyboard(&self, aux_out: &mut [(u8, u8)]) -> ProdSessionKbdPoll {
        let mut res = ProdSessionKbdPoll {
            lock_origin: None,
            reboot_origin: None,
            key: None,
            aux_len: 0,
        };
        let p = PROD_SESSION_KBD.acquire_ready();
        if !p.is_null() {
            let kbd = unsafe { &mut *p };
            kbd.poll();
            res.lock_origin = kbd.take_physical_lock();
            if kbd.reboot {
                kbd.reboot = false;
                res.reboot_origin = Some(auth_fsm::InputOrigin::physical_ps2());
            }
            if res.lock_origin.is_none() && res.reboot_origin.is_none() {
                if let Some((ev, _, _)) = kbd.pop() {
                    res.key = Some((auth_fsm::InputOrigin::physical_ps2(), ev));
                }
                let mut n = 0usize;
                let cap = aux_out.len();
                while n < cap {
                    let Some(pair) = kbd.pop_aux() else { break; };
                    unsafe { *aux_out.as_mut_ptr().add(n) = pair; }
                    n = core::hint::black_box(n.wrapping_add(1));
                }
                res.aux_len = n;
            }
            PROD_SESSION_KBD.release();
        }
        res
    }

    #[inline(never)]
    fn set_prod_session_aux_mode(&self, mode: u8) {
        let hz = self.timer_report().tsc_hz;
        let p = PROD_SESSION_KBD.acquire_ready();
        if !p.is_null() {
            let kbd = unsafe { &mut *p };
            if mode == 0 {
                kbd.disarm_aux_software();
            } else {
                kbd.set_aux_studio(mode == 2, hz);
            }
            PROD_SESSION_KBD.release();
        }
    }

    /// Instant RAM-only disarm of AUX capture (`0` port I/O, invoked BEFORE lock-barrier wipe!).
    #[inline(always)]
    pub fn disarm_prod_session_aux_sw(&self) {
        self.set_prod_session_aux_mode(0);
    }

    /// Enables or disables polled PS/2 AUX mouse capture (`aux_capture`, `aux_dis`).
    /// Strictly disabled while `Locked` and on `Super+L` / `Ctrl+Alt+Del`.
    #[inline(always)]
    pub fn set_prod_session_aux(&self, enable: bool) {
        self.set_prod_session_aux_mode(if enable { 2 } else { 1 });
    }

    #[inline(never)]
    fn prod_kbd_drain_impl(&self, restore: bool) -> bool {
        let hz = self.timer_report().tsc_hz;
        let mut drained = true;
        let p = PROD_SESSION_KBD.acquire_ready();
        if !p.is_null() {
            let kbd = unsafe { &mut *p };
            if restore {
                kbd.disable_aux_studio(hz);
            }
            drained = kbd.drain_queues(hz);
            if restore {
                kbd.restore();
            }
            PROD_SESSION_KBD.release();
        }
        unsafe {
            crate::prod_kpti::invalidate_prod_last_user_cr3();
        }
        drained
    }

    #[inline(always)]
    pub fn scrub_prod_session_kbd(&self) -> bool {
        self.prod_kbd_drain_impl(false)
    }

    #[inline(always)]
    pub fn drain_and_restore_prod_keyboard(&self) {
        let _ = self.prod_kbd_drain_impl(true);
    }

    #[inline(always)]
    pub fn init_prod_domains(&self) {
        unsafe { crate::prod_kpti::init_prod_kpti_domains() }
    }

    #[inline(always)]
    pub fn stage_prod_domain(
        &self,
        dom: usize,
        code: &[u8],
        map_priv: bool,
    ) -> Option<crate::prod_kpti::ProdDomainRegs> {
        unsafe { crate::prod_kpti::stage_prod_domain(dom, code, map_priv) }
    }

    #[inline(always)]
    pub fn run_prod_domain(&self, regs: &mut crate::prod_kpti::ProdDomainRegs) {
        let tr = self.timer_report();
        let default_budget = (tr.tsc_hz / 20).max(1_000_000);
        self.run_prod_domain_budget(regs, default_budget);
    }

    #[inline(always)]
    pub fn run_prod_domain_budget(&self, regs: &mut crate::prod_kpti::ProdDomainRegs, budget_ticks: u64) {
        let f = self.info().features;
        let tr = self.timer_report();
        unsafe {
            crate::prod_kpti::run_prod_domain_with_deadline(
                regs,
                f.has_md_clear,
                f.has_ibrs_ibpb,
                self.timer_mode,
                self.is_x2apic,
                tr.tsc_hz,
                tr.lapic_hz,
                budget_ticks,
            );
        }
    }

    #[inline(always)]
    pub fn audit_prod_domain_pml4(&self, dom: usize, expect_revoked: bool) -> bool {
        unsafe { crate::prod_kpti::audit_prod_domain_pml4(dom, expect_revoked) }
    }

    #[inline(always)]
    pub fn write_prod_frame_u64(&self, dom: usize, frame_slot: usize, byte_off: usize, val: u64) -> bool {
        unsafe { crate::prod_kpti::write_prod_frame_u64(dom, frame_slot, byte_off, val) }
    }

    #[inline(always)]
    pub fn read_prod_frame_u64(&self, dom: usize, frame_slot: usize, byte_off: usize) -> Option<u64> {
        unsafe { crate::prod_kpti::read_prod_frame_u64(dom, frame_slot, byte_off) }
    }

    #[inline(always)]
    pub fn execute_prod_revoke_barrier(
        &self,
        target_dom: usize,
        fill_pixel: u32,
    ) -> Option<nuc_policy_v2::VerifiedBarrierBundle> {
        let info = self.info();
        let hw_px = prod_display_v2::rgb_to_hw_pixel(fill_pixel, info.gop.pixel_format);
        unsafe {
            crate::prod_kpti::execute_prod_revoke_barrier(
                target_dom,
                info.gop,
                info.features.has_md_clear,
                info.features.has_ibrs_ibpb,
                hw_px,
            )
        }
    }

    #[inline(always)]
    pub fn flip_prod_surface_ro(&self, src_dom: usize, dst_dom: usize) -> bool {
        unsafe { crate::prod_kpti::flip_prod_surface_ro(src_dom, dst_dom) }
    }

    #[inline(always)]
    pub fn map_prod_surface_ring_d3(&self) -> bool {
        unsafe { crate::prod_kpti::map_prod_surface_ring_d3() }
    }

    #[inline(always)]
    pub fn flip_prod_surface_ring_ro(&self, src_dom: usize, dst_dom: usize) -> bool {
        unsafe { crate::prod_kpti::flip_prod_surface_ring_ro(src_dom, dst_dom) }
    }

    #[inline(always)]
    pub fn finish_and_unmap_prod_surface_ring(&self, dst_words: &mut [u64], copy_out: bool) -> bool {
        unsafe { crate::prod_kpti::finish_and_unmap_prod_surface_ring(dst_words, copy_out) }
    }

    #[inline(always)]
    pub fn verify_prod_dom_zero_pixel_mappings(&self, dom: usize) -> bool {
        unsafe { crate::prod_kpti::verify_prod_dom_zero_pixel_mappings(dom) }
    }

    #[inline(always)]
    pub fn stage_prod_domain_mp(
        &self,
        dom: usize,
        bundle: &[u8],
        out: &mut crate::prod_kpti::ProdDomainRegs,
    ) -> bool {
        unsafe { crate::prod_kpti::stage_prod_domain_mp(dom, bundle, out) }
    }

    #[inline(always)]
    pub fn write_prod_mp_cmd(&self, dom: usize, off: usize, data: &[u8]) -> bool {
        unsafe { crate::prod_kpti::write_prod_mp_cmd(dom, off, data) }
    }

    #[inline(always)]
    pub fn copy_prod_mp_out_words(&self, dom: usize, dst: &mut [u64]) -> usize {
        unsafe {
            crate::prod_kpti::copy_prod_mp_out_raw(
                dom,
                0,
                dst.as_mut_ptr() as *mut u8,
                dst.len().wrapping_mul(8),
            ) >> 3
        }
    }

    #[inline(always)]
    pub fn copy_prod_mp_out_u32(&self, dom: usize, u32_off: usize, dst: &mut [u32]) -> usize {
        let Some(byte_off) = u32_off.checked_mul(4) else {
            return 0;
        };
        unsafe {
            crate::prod_kpti::copy_prod_mp_out_raw(
                dom,
                byte_off,
                dst.as_mut_ptr() as *mut u8,
                dst.len().wrapping_mul(4),
            ) >> 2
        }
    }

    #[inline(always)]
    pub fn scrub_prod_mp_domain(&self, dom: usize) -> bool {
        unsafe { crate::prod_kpti::scrub_prod_mp_domain(dom) }
    }

    #[inline(always)]
    pub fn mp_arena_base(&self) -> u64 {
        unsafe { crate::prod_kpti::prod_mp_arena_base() }
    }

    #[inline(always)]
    pub fn flush_prod_surface_ring_cache(&self) {
        unsafe { crate::prod_kpti::flush_prod_surface_ring_cache() }
    }

    /// Phase 19A quiet-laptop LAPIC `sti; hlt; cli` idle wait (`+0` asm — reuses `apic::wait_until_beat_target`).
    #[inline(never)]
    pub fn sleep_idle_us(&self, idle_us: u64) {
        let tr = self.timer_report();
        let now = crate::cpu::rdtsc_serialized().raw();
        let delta = hw_seal_v2::compute_idle_delta_ticks_pure(tr.tsc_hz, idle_us);
        let mut clk = boot_guards::MonotonicClock::new(now);
        unsafe {
            wait_until_beat_target(
                &mut clk,
                now.wrapping_add(delta),
                self.timer_mode,
                self.is_x2apic,
                tr.tsc_hz,
                tr.lapic_hz,
            );
        }
    }

    #[inline(always)]
    pub fn beat_irq_count(&self) -> u64 {
        unsafe { read_beat_irq_count() }
    }

    #[inline(always)]
    pub fn probe_prod_tpm2_aem(&self, disk_epoch: u64) -> crate::tpm2::Tpm2AemReport {
        unsafe { crate::tpm2::probe_and_attest_tpm2_aem(self.info(), disk_epoch) }
    }

    #[inline(always)]
    pub fn tpm2_crb_transact(&self, cmd: &[u8], resp_out: &mut [u8]) -> Result<usize, u8> {
        unsafe { crate::tpm2::tpm2_crb_transact_checked(self.info(), cmd, resp_out) }
    }

    #[inline(always)]
    pub fn with_prod_nvme_session<R>(
        &self,
        f: impl FnOnce(&mut crate::nvme::ProdNvmeSession) -> R,
    ) -> Option<(Option<R>, bool)> {
        unsafe {
            crate::nvme::with_prod_nvme_session(
                self.timer_report().tsc_hz,
                self.info().features.is_hypervisor,
                f,
            )
        }
    }

    #[inline(always)]
    pub fn present_prod_workspace_span(&self, x: u32, y: u32, pixels: &[u32]) -> bool {
        unsafe { crate::prod_kpti::present_prod_workspace_span(self.info().gop, x, y, pixels) }
    }

    #[inline(always)]
    pub fn present_prod_bar_span(&self, x: u32, y: u32, pixels: &[u32]) -> bool {
        unsafe { crate::prod_kpti::present_prod_bar_span(self.info().gop, x, y, pixels) }
    }

    #[inline(always)]
    pub fn flush_prod_fb(&self) {
        unsafe { crate::prod_kpti::flush_prod_fb() }
    }

    #[inline(always)]
    pub fn present_prod_rect_clipped(
        &self,
        src_dom: usize,
        rect: prod_display_v2::DisplayRect,
    ) -> bool {
        unsafe { crate::prod_kpti::present_prod_rect_clipped(src_dom, rect, self.info().gop) }
    }

    #[inline(always)]
    pub fn execute_prod_super_l_lock_barrier(
        &self,
        session_gen: u64,
        fill_pixel: u32,
    ) -> Option<prod_display_v2::DisplayLockReceipt> {
        let info = self.info();
        let hw_px = prod_display_v2::rgb_to_hw_pixel(fill_pixel, info.gop.pixel_format);
        unsafe {
            crate::prod_kpti::execute_prod_super_l_lock_barrier(
                session_gen,
                info.gop,
                info.features.has_md_clear,
                info.features.has_ibrs_ibpb,
                hw_px,
            )
        }
    }

    #[inline(always)]
    pub fn audit_final_kernel_cr3(&self) -> KernelPtSweepReport {
        unsafe { paging::sweep_kernel_cr3_prod(boot_pe(), boot_acpi()) }
    }
}

impl KptiDomainsBuilt {
    pub fn admit_initial_dom1(
        self,
        bytes: &[u8],
        max_insns: usize,
    ) -> Result<(KernelRuntime, ValidatedDom1Slot, Dom2SelfTestCap, BlockReport), ValidateErr> {
        let mut slot = LiveSwapSlot::new();
        let rep = slot.try_admit_and_swap(bytes, max_insns, false)?;
        unsafe {
            stage_dom1_code_sealed(bytes, &slot);
            faults::maybe_trigger_wp_fault();
        }
        let rt = unsafe {
            KernelRuntime {
                info: *boot_info(),
                timer_mode: self.timer_mode,
                is_x2apic: self.is_x2apic,
                pci_stats: *boot_pci(),
                vtd_report: *boot_vtd(),
                timer_report: *boot_timer(),
                spec_rep: *boot_spec(),
                dom1_cr3: self.dom1_cr3,
                dom2_cr3: self.dom2_cr3,
                v1_cr3: self.v1_cr3,
                v1l_cr3: self.v1l_cr3,
                v1l_owner: [0; 3],
                v1l_patrol: 0,
                v1l_slow_audits: 0,
                v1l_patrol_slot_checks: 0,
                v1l_patrol_sweeps: 0,
                v1l_mapped: false,
                v1l_staged: false,
                v1l_first_map: false,
                v1_owner: None,
                v1_inputs: 0,
                v1_mapped: false,
                v1_staged: false,
                do_verw: self.do_verw,
                avx2_enabled: false,
                _sealed: (),
            }
        };
        Ok((
            rt,
            ValidatedDom1Slot { slot, _sealed: () },
            Dom2SelfTestCap { _sealed: () },
            rep,
        ))
    }
}

/// Unforgeable token proving DOM1's `U_RX` code page was admitted by Verus `LiveSwapSlot`
/// (closed-CFG `ud2`-terminated, `ret` banned) AND re-validated post-seal directly on `U_RX` RAM.
pub struct ValidatedDom1Slot {
    slot: LiveSwapSlot,
    _sealed: (),
}

impl ValidatedDom1Slot {
    pub fn active_len(&self) -> usize {
        self.slot.active_len()
    }

    pub fn active_version(&self) -> u64 {
        self.slot.active_version()
    }

    pub fn active_hash(&self) -> u64 {
        self.slot.active_hash()
    }

    pub fn active_sha256(&self) -> sha256::Sha256Digest {
        self.slot.active_sha256()
    }

    pub fn active_insns(&self) -> usize {
        self.slot.active_insns()
    }

    pub fn active_uses_avx2(&self) -> bool {
        self.slot.active_uses_avx2()
    }

    pub fn expected_ud2_rip(&self) -> u64 {
        crate::paging::USER_CODE_VA
            .wrapping_add(self.slot.active_len() as u64)
            .wrapping_sub(2)
    }

    /// RT4-04: Opaque identity snapshot (never leaks raw `LiveSwapSlot` to safe `kernel_core`).
    pub fn identity(&self) -> SlotIdentity {
        SlotIdentity {
            version: self.slot.active_version(),
            hash: self.slot.active_hash(),
            sha256: self.slot.active_sha256(),
        }
    }
}

/// RT4-04: Opaque immutable slot identity for equality checks in safe `kernel_core`
/// (prevents safe `kernel_core` from ever receiving or re-submitting raw `LiveSwapSlot` tokens).
#[derive(Copy, Clone)]
pub struct SlotIdentity {
    version: u64,
    hash: u64,
    sha256: sha256::Sha256Digest,
}

impl PartialEq for SlotIdentity {
    fn eq(&self, other: &Self) -> bool {
        self.version == other.version
            && self.hash == other.hash
            && self.sha256.eq_digest(&other.sha256)
    }
}
impl Eq for SlotIdentity {}

/// Error returned by atomic governor-first live swap (`KernelRuntime::try_live_swap_dom1_governed`).
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum GovernedSwapErr {
    Validate(ValidateErr),
    GovernorRejected,
}

/// RT4-04: Sealed Ring-0 HAL capability wrapping `sys_gov::KernelSystemGovernor`.
/// Safe `kernel_core` does NOT link `sys_gov` and CANNOT construct or submit detached `LiveSwapSlot`
/// instances: domain registration and live-swaps are accepted ONLY via HAL-staged unforgeable tokens
/// (`ValidatedDom1Slot` / `ValidatedDom2Slot`) and atomic `try_live_swap_dom1_governed`!
pub struct SealedSystemGovernor {
    gov: sys_gov::KernelSystemGovernor,
}

impl SealedSystemGovernor {
    #[inline(never)]
    pub fn new(beat_budget: u64) -> Self {
        Self {
            gov: sys_gov::KernelSystemGovernor::new(beat_budget),
        }
    }

    pub fn is_armed(&self) -> bool {
        self.gov.is_armed()
    }

    pub fn domain_count(&self) -> usize {
        self.gov.domain_count()
    }

    pub fn current_beat(&self) -> u64 {
        self.gov.current_beat()
    }

    pub fn can_dispatch(&self, slot: usize) -> bool {
        self.gov.can_dispatch(slot)
    }

    pub fn entry_at(&self, slot: usize) -> Option<sched::DomainEntry> {
        self.gov.entry_at(slot)
    }

    #[inline(never)]
    pub fn register_dom1(
        &mut self,
        slot: &ValidatedDom1Slot,
        budget_ticks: u64,
        readers_mask: u64,
        read_mask: u8,
    ) -> Result<usize, GovErr> {
        self.gov.register_hw_domain(budget_ticks, readers_mask, read_mask, &slot.slot)
    }

    #[inline(never)]
    pub fn register_dom2(
        &mut self,
        slot: &ValidatedDom2Slot,
        budget_ticks: u64,
        readers_mask: u64,
        read_mask: u8,
    ) -> Result<usize, GovErr> {
        self.gov.register_hw_domain(budget_ticks, readers_mask, read_mask, &slot.slot)
    }

    #[inline(never)]
    pub fn begin_beat(&mut self) -> Option<u64> {
        self.gov.begin_beat()
    }

    #[inline(never)]
    pub fn start_hw_slot(&mut self, slot: usize) -> Result<u64, GovErr> {
        self.gov.start_hw_slot(slot)
    }

    #[inline(never)]
    pub fn finish_hw_slot(
        &mut self,
        slot: usize,
        elapsed_ticks: u64,
        smi_delta: u64,
        exit_kind: sched::SlotExitKind,
    ) -> Result<sched::SlotVerdict, GovErr> {
        self.gov.finish_hw_slot(slot, elapsed_ticks, smi_delta, exit_kind)
    }

    #[inline(never)]
    pub fn reset_torn_hw_slot(&mut self, slot: usize) -> bool {
        self.gov.reset_torn_hw_slot(slot)
    }

    /// RT4-03: Cryptographically verify that hardware-staged `dom1` matches `gov`'s admitted entry
    /// (version + FNV-1a + 256-bit SHA-256) before every Ring-3 dispatch!
    pub fn verify_dom1_bound(&self, slot_idx: usize, dom1: &ValidatedDom1Slot) -> bool {
        match self.gov.entry_at(slot_idx) {
            Some(e) => {
                e.admitted_version == dom1.active_version()
                    && e.admitted_hash == dom1.active_hash()
                    && e.admitted_sha256.eq_digest(&dom1.active_sha256())
            }
            None => false,
        }
    }

    /// RT4-03: Cryptographically verify that hardware-staged `dom2` matches `gov`'s admitted entry
    /// (version + 256-bit SHA-256) before every Ring-3 dispatch!
    pub fn verify_dom2_bound(&self, slot_idx: usize, dom2: &ValidatedDom2Slot) -> bool {
        match self.gov.entry_at(slot_idx) {
            Some(e) => {
                e.admitted_version == dom2.active_version()
                    && e.admitted_sha256.eq_digest(&dom2.active_sha256())
            }
            None => false,
        }
    }
}

/// Unforgeable token proving DOM2's `U_RX` code page was admitted by Verus `LiveSwapSlot`
/// (closed-CFG `ud2`-terminated, `ret` banned), re-validated post-seal on `S_RO` memory,
/// and wired to read DOM1's `COL_A_PAGE` strictly via `cap_pt`-audited `U_RO` (`USER_RO_COL_VA`).
pub struct ValidatedDom2Slot {
    slot: LiveSwapSlot,
    _sealed: (),
}

impl ValidatedDom2Slot {
    pub fn active_len(&self) -> usize {
        self.slot.active_len()
    }

    pub fn active_version(&self) -> u64 {
        self.slot.active_version()
    }

    pub fn active_insns(&self) -> usize {
        self.slot.active_insns()
    }

    pub fn active_sha256(&self) -> sha256::Sha256Digest {
        self.slot.active_sha256()
    }


    pub fn expected_ud2_rip(&self) -> u64 {
        crate::paging::USER_CODE_VA
            .wrapping_add(self.slot.active_len() as u64)
            .wrapping_sub(2)
    }
}

pub struct V1GrantPfns {
    pub code: u64,
    pub stack: u64,
    pub ctx: u64,
    pub scalar: u64,
    pub ro: [u64; 8],
    pub rw: [u64; 12],
}

static mut V1L_PARITY: [i64; beat_pub_v2::MAX_LOGICAL_REGIONS * 4096] = [0; beat_pub_v2::MAX_LOGICAL_REGIONS * 4096];
fn rw_candidate(owner: Option<u8>) -> bool {
    matches!(owner, Some(mask) if mask == BIT_CAND)
}

static V1L_TAKEN: AtomicBool = AtomicBool::new(false);

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum V1LCacheError { Linked, Busy, Invalid, WrongSha, Empty, OutOfRange, Identity }

pub struct V1LArena(&'static mut [i64; beat_pub_v2::MAX_LOGICAL_REGIONS * 4096]);
impl V1LArena {
    pub fn cells(&mut self) -> &mut [i64] { self.0 }
}

impl KernelRuntime {
    pub fn take_v1l_arena(&mut self) -> Option<V1LArena> {
        if V1L_TAKEN.swap(true, Ordering::AcqRel) { return None; }
        // No other reference escapes. The kernel never returns this allocation.
        Some(V1LArena(unsafe { &mut *ptr::addr_of_mut!(V1L_PARITY) }))
    }

    pub fn v1l_pool_geometry(&self) -> PoolGeom { unsafe { paging::v1l_pool_geometry() } }

    // Ingress zero is the sole installer of the initial inputs. The caller
    // supplies only rows, never an address to write or a pre-populated view.
    #[inline(never)]
    pub fn v1l_install_inputs(&mut self, p: &mut PublisherV2, d: beat_pub_v2::AttemptDescriptorV2,
                              init: impl Fn(usize, usize) -> i64) {
        if self.v1l_mapped || p.auth_gen() <= self.v1l_owner[0] || p.attempt_id() != 0
            || p.version() != 0 || p.nblocks() != 0 || d.grant.declared_out_count == 0 {
            crate::cpu::halt_with_fatal("FATAL: V1L publisher generation\n");
        }
        let Ok(cap) = p.begin_ingress_v2(d) else { crate::cpu::halt_with_fatal("FATAL: V1L ingress zero\n"); };
        self.v1l_owner = [p.auth_gen(), p.pub_id(), 0];
        self.v1l_first_map = true;
        self.write_ingress(p, &cap, init);
        if !p.commit_initial_ingress_v2(cap) { crate::cpu::halt_with_fatal("FATAL: V1L initial commit\n"); }
    }

    #[inline(never)]
    fn write_ingress(&mut self, p: &PublisherV2, cap: &beat_pub_v2::IngressCapV2,
                     init: impl Fn(usize, usize) -> i64) {
        let h = self.v1l_pool_geometry();
        let d = cap.desc();
        if self.v1l_mapped || self.v1l_staged || !cap.bound_to(p)
            || self.v1l_owner[..2] != [p.auth_gen(),p.pub_id()] || self.v1l_owner[2] >= p.attempt_id()
            || d.base_version != p.version() || d.ro_mask != 0 || d.grant.rw_out_count != d.grant.declared_out_count
            || beat_pub_v2::validate_grant_v2(h,d).is_err() {
            crate::cpu::halt_with_fatal("FATAL: V1L ingress authority\n");
        }
        for a in d.grant.rw_out.get(..d.grant.rw_out_count).unwrap() {
            let Some(m) = beat_pub_v2::block_id(h,*a) else { crate::cpu::halt_with_fatal("FATAL: V1L ingress range\n"); };
            if !rw_candidate(p.block_owner(m as usize)) { crate::cpu::halt_with_fatal("FATAL: V1L ingress owner\n"); }
        }
        self.v1l_owner[2] = p.attempt_id();
        unsafe { paging::v1l_ingress(cap,init,self.timer_report.apic_phys_base,self.info.gop.fb_base.raw()); }
    }

    #[inline(never)]
    pub fn v1l_commit_ingress(&mut self, p: &mut PublisherV2, cap: beat_pub_v2::IngressCapV2,
                              init: impl Fn(usize,usize) -> i64) {
        self.write_ingress(p,&cap,init);
        if !p.commit_ingress_v2(cap) { crate::cpu::halt_with_fatal("FATAL: V1L ingress commit\n"); }
    }

    #[cfg(plant_v1l_freeze_mixed)]
    pub fn v1l_checkpoint(&self, phase: u8) {
        // COM2 only synchronizes QMP stop/resume on the mixed freeze image.
        // No frame, length, digest or verdict is supplied by this handshake.
        unsafe {
            crate::cpu::outb(0x2fb,3);
            for byte in [0x56,0x31,0x4c,0xa0+phase] {
                while crate::cpu::inb(0x2fd) & 0x20 == 0 { core::hint::spin_loop(); }
                crate::cpu::outb(0x2f8,byte);
            }
            while crate::cpu::inb(0x2fd) & 1 == 0 { core::hint::spin_loop(); }
            if crate::cpu::inb(0x2f8) != 0x50+phase { crate::cpu::halt_with_fatal("FATAL: V1L checkpoint\n"); }
        }
    }

    pub fn v1l_pin_matches(&self, p: &PublisherV2, pin: &ReaderPinV2, sample: fn(usize,usize)->i64) -> bool {
        let Some(v) = p.read_pinned(pin) else { return false; };
        if self.v1l_mapped || p.auth_gen() != self.v1l_owner[0] || v.version != 0
            || v.nblocks as usize != beat_pub_v2::MAX_SNAP_BLOCKS { return false; }
        for c in 0..v.nblocks as usize {
            let base = self.v1l_pool_geometry().base_pfn + c as u64 * 8;
            if v.out[c].elem != beat_pub_v2::ElemType::I64 || v.out[c].base_pfn as u64 != base || v.lens[c] as usize != MAX_V1L_ROWS { return false; }
            let ptr = (base << 12) as *const i64;
            for i in 0..MAX_V1L_ROWS {
                if unsafe { ptr::read_volatile(ptr.add(i)) } != sample(c,i) { return false; }
            }
        }
        true
    }

    pub fn v1l_initial_pin_matches(&self, p: &PublisherV2, pin: &ReaderPinV2,
                                    init: &[[i64; 8]; 8], n: usize) -> bool {
        let Some(v) = p.read_pinned(pin) else { return false; };
        if self.v1l_mapped || p.auth_gen() != self.v1l_owner[0] || v.version != 0
            || v.nblocks != 4 || n == 0 || n > 4096 { return false; }
        let h = self.v1l_pool_geometry();
        for i in 0..4 {
            let base = h.base_pfn + i as u64 * 8;
            if v.out[i].elem != beat_pub_v2::ElemType::I64 || v.out[i].base_pfn as u64 != base || v.lens[i] as usize != n { return false; }
            let src = (base << 12) as *const i64;
            for j in 0..n {
                let expected = init[i][j & 7].wrapping_add(16 * (j >> 3) as i64);
                if unsafe { ptr::read_volatile(src.add(j)) } != expected { return false; }
            }
        }
        true
    }

    pub fn v1l_patrol_counts(&self) -> (u32, u32, u32) {
        (self.v1l_patrol_sweeps, self.v1l_patrol_slot_checks, self.v1l_slow_audits)
    }

    // Upper median, as for the other V1L series. Sort after all timed beats.
    pub fn v1l_patrol_median(&self) -> (u64, usize) {
        let n = (self.v1l_patrol_slot_checks as usize).min(PATROL_SAMPLES);
        if n == 0 { return (0, 0); }
        PATROL_TICKS.with(|cell| {
            let v = cell.as_mut().unwrap();
            for i in 1..n {
                let mut j = i;
                while j > 0 && v[j-1] > v[j] {
                    v.swap(j-1, j);
                    j -= 1;
                }
            }
            (v[n/2], n)
        })
    }

    // Count maps across program changes and retries. Revocation uses the
    // same tick, including on interrupted beats. Always slow-audit a
    // publisher's actual first mapped attempt regardless of prior ingresses.
    fn v1l_differential(&self, revoke: bool) -> bool {
        crate::patrol::slow(self.v1l_patrol, self.info.features.is_hypervisor,
            self.v1l_first_map, revoke)
    }

    pub fn v1l_map_attempt(&mut self, p: &PublisherV2, cap: &mut AttemptCapV2) {
        let id = [cap.auth_gen(), cap.pub_id(), cap.attempt_id()];
        let g = cap.grant();
        if self.v1l_mapped || cap.phase() != AttemptPhaseV2::Pending
            || id != [p.auth_gen(), p.pub_id(), p.attempt_id()]
            || self.v1l_owner[..2] != id[..2] || self.v1l_owner[2] >= id[2]
            || cap.geom() != self.v1l_pool_geometry() || p.version() != cap.desc().base_version
            || g.ro_in_count > p.nblocks() as usize {
            crate::cpu::halt_with_fatal("FATAL: V1L pending cap\n");
        }
        for i in 0..g.ro_in_count {
            let r = region_of(cap.desc().ro_mask, i);
            let v = p.read_active();
            if r >= beat_pub_v2::MAX_LOGICAL_REGIONS || !(0..v.nblocks as usize).any(|k|
                g.ro_in[i] == v.out[k] && g.ro_in[i].elem == v.out[k].elem && (g.region_lens[r] as u32) <= v.lens[k]) {
                crate::cpu::halt_with_fatal("FATAL: V1L input not active\n");
            }
        }
        for a in g.rw_out.get(..g.rw_out_count).unwrap() {
            let m = (a.base_pfn as u64).wrapping_sub(cap.geom().base_pfn) / 8;
            if !rw_candidate(p.block_owner(m as usize)) {
                crate::cpu::halt_with_fatal("FATAL: V1L candidate ownership\n");
            }
        }
        // Close the abort window before any user mappings are linked.
        if cap.start_dispatch().is_err() { crate::cpu::halt_with_fatal("FATAL: V1L start\n"); }
        self.v1l_owner = id;
        self.v1l_patrol = self.v1l_patrol.wrapping_add(1);
        if let Some(c) = crate::patrol::slot(self.v1l_patrol) {
            let start = crate::cpu::rdtsc_serialized().raw();
            unsafe { paging::v1l_patrol_slot(c); }
            let delta = crate::cpu::rdtsc_serialized().raw().wrapping_sub(start);
            let i = self.v1l_patrol_slot_checks as usize;
            if i < PATROL_SAMPLES {
                PATROL_TICKS.with(|cell| cell.get_or_insert_with(|| [0; PATROL_SAMPLES])[i] = delta);
            }
            self.v1l_patrol_slot_checks = self.v1l_patrol_slot_checks.wrapping_add(1);
            if self.v1l_patrol == 0 {
                self.v1l_patrol_sweeps = self.v1l_patrol_sweeps.wrapping_add(1);
            }
        }
        let slow = self.v1l_differential(false);
        unsafe { paging::v1l_map(cap, self.timer_report.apic_phys_base,
            self.info.gop.fb_base.raw(), slow); }
        self.v1l_slow_audits = self.v1l_slow_audits.wrapping_add(slow as u32);
        self.v1l_mapped = true;
    }

    fn v1l_active(&self, cap: &AttemptCapV2) {
        if !self.v1l_mapped || cap.phase() != AttemptPhaseV2::Active
            || self.v1l_owner != [cap.auth_gen(), cap.pub_id(), cap.attempt_id()] {
            crate::cpu::halt_with_fatal("FATAL: V1L active cap\n");
        }
    }

    pub fn v1l_install_program(&mut self, version: u64, digest: [u8; 32],
        chunks: &[&[u8]], sha: &[[u32; 8]]) -> Result<(), V1LCacheError> {
        if self.v1l_mapped { return Err(V1LCacheError::Linked); }
        unsafe { paging::v1l_install_program(version, digest, chunks, sha,
            self.timer_report.apic_phys_base, self.info.gop.fb_base.raw()) }
    }

    // Explicit post-execution sweep while detached. Scheduled checks
    // still use the same patrol once every V1L_PATROL_STRIDE maps.
    pub fn v1l_audit_resident(&self) {
        if self.v1l_mapped { crate::cpu::halt_with_fatal("FATAL: linked audit\n"); }
        for c in 0..beat_pub_v2::V1L_CODE_SLOTS {
            unsafe { paging::v1l_patrol_slot(c); }
        }
    }

    pub fn v1l_uninstall_program(&mut self) {
        if self.v1l_mapped { crate::cpu::halt_with_fatal("FATAL: linked uninstall\n"); }
        unsafe { paging::v1l_uninstall(); }
    }

    pub fn v1l_select_chunk(&mut self, cap: &AttemptCapV2, c: usize) -> Result<(), V1LCacheError> {
        self.v1l_active(cap);
        if self.v1l_staged { return Err(V1LCacheError::Busy); }
        unsafe { paging::v1l_select_chunk(cap, c)?; }
        self.v1l_staged = true;
        #[cfg(plant_v1l_freeze_active)]
        if cap.desc().program_ver == 3 && cap.grant().expected_nrows == 4096 && cap.desc().beat_id == 1 {
            crate::cpu::log_str("V1L_FREEZE: active optimized Orbit n=4096 beat 1\n");
            crate::cpu::shutdown_or_halt();
        }
        Ok(())
    }

    pub fn v1l_run_chunk(&mut self, cap: &AttemptCapV2, nrows: u64, budget: u64) -> (TrapInfo, TscTicks) {
        self.dispatch_v1l(cap,nrows,budget,None)
    }

    pub fn v1l_measure_chunk(&mut self, cap: &AttemptCapV2, budget: u64) -> (TrapInfo, u64) {
        let mut ticks = 0;
        let (trap,_) = self.dispatch_v1l(cap,cap.grant().expected_nrows as u64,budget,Some(&mut ticks));
        (trap,ticks)
    }

    fn dispatch_v1l(&mut self, cap: &AttemptCapV2, nrows: u64, budget: u64,
        elapsed: Option<&mut u64>) -> (TrapInfo, TscTicks) {
        self.v1l_active(cap);
        if !self.v1l_staged || nrows != cap.grant().expected_nrows as u64 || budget == 0 {
            crate::cpu::halt_with_fatal("FATAL: V1L dispatch shape\n");
        }
        self.v1l_staged = false;
        unsafe {
            let (trap, ticks) = crate::ring3::run_v1l_chunk_raw(self.v1l_cr3.raw(), cap, self.do_verw,
                budget, self.timer_mode, self.is_x2apic, self.timer_report.tsc_hz, self.timer_report.lapic_hz,elapsed);
            (trap, TscTicks::from_raw(ticks))
        }
    }

    pub fn v1l_copy_region(&self, cap: &AttemptCapV2, r: usize, dst: &mut [i64]) {
        self.v1l_active(cap);
        unsafe { paging::v1l_copy_region(cap, r, dst); }
    }

    pub fn v1l_region_matches(&self, cap: &AttemptCapV2, r: usize, src: &[i64]) -> bool {
        self.v1l_active(cap);
        unsafe { paging::v1l_region_matches(cap, r, src) }
    }

    pub fn v1l_scalar(&self, cap: &AttemptCapV2) -> i64 {
        self.v1l_active(cap);
        unsafe { paging::v1l_scalar() }
    }

    pub fn v1l_scalar_state_matches(&self, cap: &AttemptCapV2, export: i64, regs: &[i64; 32]) -> bool {
        self.v1l_active(cap);
        unsafe { paging::v1l_scalar() == export && paging::v1l_regs_match(regs) }
    }

    // Revoke before minting a receipt. No code can be dispatched between
    // the one sample of untrusted lengths and the physical tail clear.
    #[inline(never)]
    pub fn v1l_finish(&mut self, cap: AttemptCapV2, clean: bool) -> AttemptReceiptV2 {
        self.v1l_active(&cap);
        let (exit, out_lens) = unsafe { paging::v1l_collect(&cap, clean && !self.v1l_staged) };
        #[cfg(plant_v1l_freeze_mixed)]
        if cap.desc().rw_mask == 0x8200 && matches!(exit, beat_pub_v2::ExitV2::Clean { .. }) {
            let depth = paging::kstack_high_water();
            crate::cpu::log_str("V1L_MIXED_HWM: ");
            crate::cpu::log_dec(depth);
            crate::cpu::log_str("\n");
            crate::cpu::log_str("V1L_FREEZE: mixed after tail clear before revoke\n");
            crate::cpu::shutdown_or_halt();
        }
        #[cfg(plant_v1l_freeze_flagship)]
        if cap.desc().program_ver == 11 && cap.desc().beat_id == 1
            && matches!(exit, beat_pub_v2::ExitV2::Clean { .. }) {
            crate::cpu::log_str("V1L_FREEZE: CreateEngine after C1 before revoke\n");
            crate::cpu::shutdown_or_halt();
        }
        let slow = self.v1l_differential(true);
        unsafe { paging::v1l_revoke(self.timer_report.apic_phys_base,
            self.info.gop.fb_base.raw(), slow); }
        self.v1l_slow_audits = self.v1l_slow_audits.wrapping_add(slow as u32);
        self.v1l_first_map = false;
        self.v1l_mapped = false;
        self.v1l_staged = false;
        cap.complete_and_revoke(exit, out_lens)
    }

    // Independent readback helpers, bounded by the mapped physical interval.
    // Post-exit observation only. The trusted grant bounds each read.
    pub fn v1l_prefix_digest(&self,cap:&AttemptCapV2,lens:&[u16;32])->Option<u64>{
        self.v1l_active(cap);
        let g=cap.grant();
        let mut h=14695981039346656037u64;
        for j in 0..g.declared_out_count {
            let r=region_of(cap.desc().rw_mask,j);
            if r>=32 || lens[r]>g.region_lens[r] {return None;}
            let a=g.rw_out[j];
            for i in 0..lens[r] as usize {
                let v=unsafe {paging::read_element(a,i)};
                h=(h^v as u64).wrapping_mul(1099511628211);
            }
        }
        Some(h)
    }

    pub fn v1l_reader_matches(&self,p:&PublisherV2,pin:&ReaderPinV2,sample:fn(usize,usize)->i64)->bool {
        let Some(s)=p.read_pinned(pin) else{return false;};
        if self.v1l_mapped || self.v1l_owner[..2]!=[p.auth_gen(),p.pub_id()] {return false;}
        let geom=self.v1l_pool_geometry();
        for c in 0..s.nblocks as usize{
            let a=s.out[c];
            let n=s.lens[c] as usize;
            if beat_pub_v2::block_id(geom,a)!=Some(s.blocks[c]) || n*a.elem.bytes()>a.page_count as usize*4096 {return false;}
            for i in 0..n {
                if unsafe {paging::read_element(a,i)}!=sample(c,i){return false;}
            }
        }
        true
    }

    pub fn v1l_candidate_filled(&self, cap: &AttemptCapV2, j: usize, value: i64) -> bool {
        self.v1l_active(cap);
        if j >= cap.grant().declared_out_count { return false; }
        let a = cap.grant().rw_out[j];
        (0..a.page_count as usize * 4096 / a.elem.bytes()).all(|i| unsafe {
            paging::read_element(a,i) == value
        })
    }

    pub fn v1l_published_matches(&self, p: &PublisherV2, j: usize, rows: &[i64], allocated_pages: u16) -> bool {
        let v = p.read_active();
        if self.v1l_mapped || self.v1l_owner != [p.auth_gen(), p.pub_id(), p.attempt_id()]
            || j >= v.nblocks as usize || rows.len() != v.lens[j] as usize { return false; }
        let a = v.out[j];
        let h = self.v1l_pool_geometry();
        if v.blocks[j] as usize >= V1L_BLOCKS || a.base_pfn as u64 != h.base_pfn + 8 * v.blocks[j] as u64
            || (rows.len()*a.elem.bytes()).div_ceil(4096).max(1) != a.page_count as usize
            || !(a.page_count..=8).contains(&allocated_pages) { return false; }
        // Publication shortens the exposed range only. Demand physical C1
        // parity on the original grant, bounded by the owned pool slot.
        (0..allocated_pages as usize * 4096 / a.elem.bytes()).all(|i| unsafe {
            paging::read_element(a,i) == rows.get(i).copied().unwrap_or(0)
        })
    }

    pub fn v1l_force_ibpb_next(&mut self) { unsafe { crate::ring3::v1l_force_ibpb_next(); } }
    pub fn verw_enabled(&self) -> bool { self.do_verw == 1 }
    pub fn deadline_enabled(&self) -> bool { self.timer_mode == TimerMode::TscDeadline }
}

impl KernelRuntime {
    pub fn v1_grant_pfns(&self) -> V1GrantPfns { unsafe { paging::v1_pfns() } }

    fn v1_claim(&mut self, cap: &AttemptCap) {
        let id = [cap.auth_gen(), cap.pub_id(), cap.attempt_id()];
        if cap.phase() != AttemptPhase::Pending || self.v1_mapped
            || self.v1_owner.get_or_insert(id) != &id {
            crate::cpu::halt_with_fatal("FATAL: V1 pending cap\n");
        }
        unsafe { paging::v1_check_grant(&cap.desc().grant); }
    }

    fn v1_active(&self, cap: &AttemptCap) {
        if cap.phase() != AttemptPhase::Active || !self.v1_mapped
            || self.v1_owner != Some([cap.auth_gen(), cap.pub_id(), cap.attempt_id()]) {
            crate::cpu::halt_with_fatal("FATAL: V1 active cap\n");
        }
    }

    pub fn v1_write_inputs(&mut self, cap: &AttemptCap, ro_idx: usize, vals: &[i64; 8]) {
        self.v1_claim(cap);
        if ro_idx >= cap.desc().grant.ro_in_count || self.v1_inputs & (1<<ro_idx) != 0 {
            crate::cpu::halt_with_fatal("FATAL: V1 duplicate or out-of-range input\n");
        }
        unsafe { paging::v1_input(ro_idx, vals); }
        self.v1_inputs |= 1<<ro_idx;
    }

    pub fn v1_map_attempt(&mut self, cap: &AttemptCap, region_map: &[u8; 16], ro_mask: u16, rw_mask: u16) {
        self.v1_claim(cap);
        if self.v1_inputs.count_ones() != ro_mask.count_ones() {
            crate::cpu::halt_with_fatal("FATAL: V1 missing input\n");
        }
        unsafe {
            paging::v1_map(cap, region_map, ro_mask, rw_mask, self.timer_report.apic_phys_base,
                self.info.gop.fb_base.raw());
        }
        self.v1_mapped = true;
        #[cfg(plant_v1_freeze_active)]
        if cap.desc().program_ver == 3 && cap.desc().beat_id == 1 {
            unsafe {
                crate::cpu::serial_str("V1_FREEZE: active optimized Orbit beat 1\n");
                crate::cpu::maybe_qemu_shutdown();
                crate::cpu::halt_forever();
            }
        }
    }

    pub fn v1_stage_chunk_sealed(&mut self, cap: &AttemptCap, bytes: &[u8], slot: &LiveSwapSlot) {
        self.v1_active(cap);
        if self.v1_staged || slot.active_uses_avx2() || bytes.is_empty() {
            crate::cpu::halt_with_fatal("FATAL: invalid V1 stage\n");
        }
        unsafe { crate::ring3::stage_code_sealed(paging::v1_code(), bytes, slot); }
        self.v1_staged = true;
    }

    pub fn v1_run_chunk(&mut self, cap: &AttemptCap, nrows: u64, budget_ticks: u64) -> (TrapInfo, TscTicks) {
        self.v1_active(cap);
        if !self.v1_staged || nrows != cap.desc().expected_nrows as u64 || budget_ticks == 0 {
            crate::cpu::halt_with_fatal("FATAL: V1 dispatch without stage or wrong shape\n");
        }
        self.v1_staged = false;
        unsafe {
            let (trap, ticks) = crate::ring3::run_v1_chunk_raw(self.v1_cr3.raw(), nrows, self.do_verw,
                budget_ticks, self.timer_mode, self.is_x2apic, self.timer_report.tsc_hz, self.timer_report.lapic_hz);
            (trap, TscTicks::from_raw(ticks))
        }
    }

    pub fn v1_read_cell(&self, cap: &AttemptCap, ro: bool, index: usize, row: usize) -> i64 {
        self.v1_active(cap);
        let g = cap.desc().grant;
        if row >= 8 || index >= if ro { g.ro_in_count } else { g.rw_out_count } {
            crate::cpu::halt_with_fatal("FATAL: V1 cell outside grant\n");
        }
        unsafe { paging::v1_read(ro, index, row) }
    }

    pub fn v1_collect(&self, cap: &AttemptCap, out_rw_indices: &[u8; 8], ncols: usize, nrows: usize)
        -> ([[i64; 8]; 8], i64) {
        self.v1_active(cap);
        let d = cap.desc();
        if ncols != d.grant.declared_out_count || nrows != d.expected_nrows || nrows > 8 || ncols > 8 {
            crate::cpu::halt_with_fatal("FATAL: V1 collection shape\n");
        }
        let mut out = [[0; 8]; 8];
        for col in 0..ncols {
            for row in 0..nrows {
                out[col][row] = self.v1_read_cell(cap, false, out_rw_indices[col] as usize, row);
            }
        }
        (out, unsafe { paging::v1_scalar() })
    }

    pub fn v1_require_scrubbed(&self, cap: &AttemptCap) {
        self.v1_active(cap);
        unsafe { paging::v1_check_scrubbed(); }
    }

    pub fn v1_unmap_and_scrub(&mut self, cap: &AttemptCap) {
        self.v1_active(cap);
        unsafe { paging::v1_revoke(self.timer_report.apic_phys_base, self.info.gop.fb_base.raw()); }
        self.v1_mapped = false;
        self.v1_staged = false;
        self.v1_inputs = 0;
        self.v1_owner = None;
    }
}

/// Phase 7: Fully sealed kernel runtime. Only methods on `KernelRuntime` can execute Ring-3!
pub struct KernelRuntime {
    info: BootInfo,
    timer_mode: TimerMode,
    is_x2apic: bool,
    pci_stats: PciSealStats,
    vtd_report: VtdSealReport,
    timer_report: TimerInitReport,
    spec_rep: SpecCtrlReport,
    dom1_cr3: DomainCr3,
    dom2_cr3: DomainCr3,
    v1_cr3: DomainCr3,
    v1l_cr3: DomainCr3,
    v1l_owner: [u64; 3],
    v1l_patrol: u8,
    v1l_slow_audits: u32,
    v1l_patrol_slot_checks: u32,
    v1l_patrol_sweeps: u32,
    v1l_mapped: bool,
    v1l_staged: bool,
    v1l_first_map: bool,
    v1_owner: Option<[u64; 3]>,
    v1_inputs: u16,
    v1_mapped: bool,
    v1_staged: bool,
    do_verw: u64,
    avx2_enabled: bool,
    _sealed: (),
}

impl KernelRuntime {
    pub fn info(&self) -> &BootInfo {
        &self.info
    }

    pub fn timer_report(&self) -> &TimerInitReport {
        &self.timer_report
    }

    pub fn vtd_report(&self) -> &VtdSealReport {
        &self.vtd_report
    }

    pub fn pci_stats(&self) -> &PciSealStats {
        &self.pci_stats
    }

    pub fn spec_report(&self) -> &SpecCtrlReport {
        &self.spec_rep
    }

    pub fn avx2_enabled(&self) -> bool {
        self.avx2_enabled
    }

    pub fn hostile_target_addrs(&self, _cap: &Dom2SelfTestCap) -> HostileTargetAddrs {
        HostileTargetAddrs {
            kernel_secret: PhysAddr::new(ptr::addr_of!(KERNEL_SECRET_PAGE) as u64),
            kpti_gdt: PhysAddr::new(ptr::addr_of!(KPTI_GDT_PAGE) as u64),
            kpti_entry_stack: PhysAddr::new(ptr::addr_of!(KPTI_ENTRY_STACK) as u64),
            dom1_col_a: PhysAddr::new(ptr::addr_of!(COL_A_PAGE) as u64),
        }
    }



    /// Atomic KEdit live swap on an existing `ValidatedDom1Slot` (pre-governor boot self-test): refusal changes nothing!
    pub fn try_live_swap_dom1(
        &mut self,
        active: &mut ValidatedDom1Slot,
        bytes: &[u8],
        max_insns: usize,
    ) -> Result<BlockReport, ValidateErr> {
        let rep = active.slot.try_admit_and_swap(bytes, max_insns, self.avx2_enabled)?;
        unsafe {
            stage_dom1_code_sealed(bytes, &active.slot);
        }
        Ok(rep)
    }

    /// RT4-03: Atomic governor-first live swap on `ValidatedDom1Slot`!
    /// 1. Validates `bytes` into a local candidate `LiveSwapSlot` (leaving `active` & physical RAM untouched).
    /// 2. Authorizes in `SealedSystemGovernor` FIRST (enforcing monotonic version, non-torn, and 256-bit SHA-256 distinctness!).
    /// 3. ONLY on governor commit stages/seals `BLOCK_CODE_PAGE` (with 256-bit SHA-256 post-seal check) and updates `active`.
    #[inline(never)]
    pub fn try_live_swap_dom1_governed(
        &mut self,
        gov: &mut SealedSystemGovernor,
        slot_idx: usize,
        active: &mut ValidatedDom1Slot,
        bytes: &[u8],
        max_insns: usize,
    ) -> Result<BlockReport, GovernedSwapErr> {
        let mut cand = active.slot;
        let rep = match cand.try_admit_and_swap(bytes, max_insns, self.avx2_enabled) {
            Ok(r) => r,
            Err(e) => return Err(GovernedSwapErr::Validate(e)),
        };
        if !gov.gov.live_swap_hw_slot(slot_idx, &cand) {
            return Err(GovernedSwapErr::GovernorRejected);
        }
        unsafe {
            stage_dom1_code_sealed(bytes, &cand);
        }
        active.slot = cand;
        Ok(rep)
    }

    /// Enable AVX2/XSAVE (`CR4.OSXSAVE=1`, `XCR0=0x7`) and build/audit/seal `S_RO` clean XSAVE page.
    pub fn enable_avx2_and_seal_xsave(&mut self) -> Avx2SealReport {
        unsafe {
            let (xcr0, xsave_sz) = enable_avx2_xcr0(&self.info.features);
            let (mxcsr, xstate_bv) = build_and_seal_clean_xsave_page();
            self.avx2_enabled = true;
            faults::maybe_trigger_xsave_ro_fault();
            Avx2SealReport {
                xcr0,
                xsave_sz,
                mxcsr,
                xstate_bv,
            }
        }
    }

    /// One-shot linear transition: permanently consumes `Dom2SelfTestCap` (revoking all
    /// hostile Ring-3 probe & secret-address authority forever), admits a verified `ud2`-only
    /// Consumer block into `DOM2_CODE_PAGE` via Verus `LiveSwapSlot` + post-seal `S_RO` check,
    /// and maps `DOM1`'s `COL_A_PAGE` strictly `U_RO` into `DOM2`'s `USER_RO_COL_VA` via `cap_pt`.
    pub fn transition_dom2_to_verified_consumer(
        &mut self,
        _cap: Dom2SelfTestCap,
        bytes: &[u8],
        max_insns: usize,
    ) -> Result<(ValidatedDom2Slot, BlockReport), ValidateErr> {
        let mut slot = LiveSwapSlot::new();
        let rep = match slot.try_admit_and_swap(bytes, max_insns, self.avx2_enabled) {
            Ok(r) => r,
            Err(e) => {
                unsafe { scrub_dom2_code_and_seal_ro(); }
                return Err(e);
            }
        };
        unsafe {
            stage_dom2_code_sealed(bytes, &slot);
            map_dom2_ro_col_to_dom1_col_a_and_audit(
                self.timer_report.apic_phys_base,
                self.info.gop.fb_base.raw(),
            );
            zero_dom2_col();
        }
        Ok((ValidatedDom2Slot { slot, _sealed: () }, rep))
    }

    /// Execute verified Consumer DOM2 in Ring 3 ONLY with a valid `ValidatedDom2Slot` token!
    pub fn run_dom2_ud2(
        &mut self,
        _slot: &ValidatedDom2Slot,
        arg_rcx: VirtAddr,
        arg_rdx: VirtAddr,
        preempt_ticks: u64,
    ) -> (TrapInfo, TscTicks) {
        unsafe {
            let (tr, dl) = run_dom2_ud2_raw(
                self.dom2_cr3.raw(),
                arg_rcx.raw(),
                arg_rdx.raw(),
                self.do_verw,
                preempt_ticks,
                self.timer_mode,
                self.is_x2apic,
                self.timer_report.tsc_hz,
                self.timer_report.lapic_hz,
            );
            (tr, TscTicks::from_raw(dl))
        }
    }

    /// Reads qword `index` from verified Consumer DOM2's private output column (`DOM2_COL_PAGE`).
    pub fn read_dom2_consumer_col_u64(&self, _slot: &ValidatedDom2Slot, index: usize) -> u64 {
        if index >= 512 {
            unsafe { fatal_halt("FATAL: DOM2 consumer col u64 read OOB\n"); }
        }
        unsafe { read_dom2_col_u64_at(index.wrapping_mul(8)) }
    }

    pub fn unmap_dom2_shared_ro_on_torn(&mut self, _slot: &ValidatedDom2Slot) {
        unsafe { unmap_dom2_ro_col_on_producer_torn(); }
    }

    pub fn remap_dom2_shared_ro_clean(&mut self, _slot: &ValidatedDom2Slot) {
        unsafe { remap_dom2_ro_col_to_dom1_col_a_fast(); }
    }

    pub fn unmap_dom2_consumer_col_on_torn(&mut self, _slot: &ValidatedDom2Slot) {
        unsafe { unmap_dom2_col_torn(); }
    }

    pub fn zero_dom2_consumer_col(&mut self, _slot: &ValidatedDom2Slot) {
        unsafe { zero_dom2_col(); }
    }

    pub fn remap_dom2_consumer_col_after_zero(&mut self, _slot: &ValidatedDom2Slot) {
        unsafe { remap_dom2_col_clean(); }
    }

    /// Execute DOM1 in Ring 3 ONLY with a valid `ValidatedDom1Slot` proof token!
    pub fn run_dom1_ud2(
        &mut self,
        _slot: &ValidatedDom1Slot,
        arg_rcx: VirtAddr,
        arg_rdx: u64,
        preempt_ticks: u64,
    ) -> (TrapInfo, TscTicks) {
        unsafe {
            let (tr, dl) = run_dom1_once_raw(
                self.dom1_cr3.raw(),
                arg_rcx.raw(),
                arg_rdx,
                self.do_verw,
                preempt_ticks,
                self.timer_mode,
                self.is_x2apic,
                self.timer_report.tsc_hz,
                self.timer_report.lapic_hz,
            );
            (tr, TscTicks::from_raw(dl))
        }
    }

    /// Stage & execute a hostile sandbox payload in isolated DOM2 (self-test only).
    pub fn run_dom2_hostile(
        &mut self,
        _cap: &mut Dom2SelfTestCap,
        code: &[u8],
        preempt_ticks: u64,
    ) -> (TrapInfo, TscTicks) {
        unsafe {
            stage_dom2_code(code);
            let (tr, dl) = run_dom2_once_raw(
                self.dom2_cr3.raw(),
                self.do_verw,
                preempt_ticks,
                self.timer_mode,
                self.is_x2apic,
                self.timer_report.tsc_hz,
                self.timer_report.lapic_hz,
            );
            (tr, TscTicks::from_raw(dl))
        }
    }

    pub fn init_dom1_sentinels(&mut self, sentinel: u64, ro_magic: u64) {
        unsafe { init_dom1_column_sentinels(sentinel, ro_magic); }
    }

    pub fn isolate_dom1_columns_for_beat(&mut self) {
        unsafe {
            isolate_col_a_and_unmap_col_b();
            faults::maybe_trigger_col_isolation_fault();
        }
    }

    pub fn restore_col_b_ro_and_read(&mut self) -> u64 {
        unsafe { restore_col_b_ro_and_read() }
    }

    pub fn read_dom1_col_u64(&self, index: usize) -> u64 {
        unsafe { read_dom1_col_u64_at(index) }
    }

    pub fn read_dom1_col_u32(&self, byte_off: usize) -> u32 {
        unsafe { read_dom1_col_u32_at(byte_off) }
    }

    pub fn write_dom1_col_u64(&mut self, index: usize, val: u64) {
        unsafe { write_dom1_col_u64_at(index, val); }
    }

    pub fn write_dom1_col_u32(&mut self, byte_off: usize, val: u32) {
        unsafe { write_dom1_col_u32_at(byte_off, val); }
    }

    pub fn fill_dom1_col_prefix(&mut self, val: u8, len: usize) {
        unsafe { zero_dom1_col_prefix(val, len); }
    }

    pub fn unmap_dom1_col_on_torn(&mut self) {
        unsafe { unmap_dom1_col_torn(); }
    }

    pub fn remap_dom1_col_after_zero(&mut self) {
        unsafe { remap_dom1_col_clean(); }
    }

    /// Runs the final post-Step-12 exhaustive 4-level Kernel CR3 sweep with VA==PA identity
    /// verification and explicit unmap/S_RO checks on ECAM, DMAR, IOAPIC, GDT, IDT, VT-d & XSAVE.
    pub fn audit_final_kernel_cr3(&self) -> KernelPtSweepReport {
        unsafe { sweep_kernel_cr3_exhaustive(boot_pe(), boot_acpi(), true) }
    }

    pub fn zero_dom2_col(&mut self, _cap: &mut Dom2SelfTestCap) {
        unsafe { zero_dom2_col(); }
    }

    pub fn unmap_dom2_col_on_torn(&mut self, _cap: &mut Dom2SelfTestCap) {
        unsafe { unmap_dom2_col_torn(); }
    }

    pub fn remap_dom2_col_after_zero(&mut self, _cap: &mut Dom2SelfTestCap) {
        unsafe { remap_dom2_col_clean(); }
    }

    pub fn write_dom2_ro_sentinel(&mut self, _cap: &mut Dom2SelfTestCap, val: u64) {
        unsafe { write_dom2_ro_col_u64(val); }
    }

    pub fn write_dom2_col_u64(&mut self, _cap: &mut Dom2SelfTestCap, byte_off: usize, val: u64) {
        unsafe { write_dom2_col_u64_at(byte_off, val); }
    }

    pub fn write_dom2_col_u32(&mut self, _cap: &mut Dom2SelfTestCap, byte_off: usize, val: u32) {
        unsafe { write_dom2_col_u32_at(byte_off, val); }
    }

    pub fn read_dom2_col_u64(&self, _cap: &Dom2SelfTestCap, byte_off: usize) -> u64 {
        unsafe { read_dom2_col_u64_at(byte_off) }
    }

    pub fn read_dom2_col_u32(&self, _cap: &Dom2SelfTestCap, byte_off: usize) -> u32 {
        unsafe { read_dom2_col_u32_at(byte_off) }
    }

    pub fn wait_for_beat_target(&mut self, clock: &mut boot_guards::MonotonicClock, target: u64) {
        unsafe {
            wait_until_beat_target(
                clock,
                target,
                self.timer_mode,
                self.is_x2apic,
                self.timer_report.tsc_hz,
                self.timer_report.lapic_hz,
            );
        }
    }

    pub fn beat_irq_count(&self) -> u64 {
        unsafe { read_beat_irq_count() }
    }

    pub fn spurious_irq_count(&self) -> u64 {
        unsafe { read_spurious_irq_count() }
    }

    pub fn paint_heartbeat(&mut self, beat: u64) {
        unsafe {
            paint_gop_heartbeat(
                self.info.gop.fb_base.raw(),
                self.info.gop.fb_size,
                self.info.gop.ppsl,
                self.info.gop.h_res,
                self.info.gop.v_res,
                beat,
            );
        }
    }

    pub fn paint_optical_rows(&mut self, rows: &[[u8; 14]; 7]) {
        crate::nvme::require_inactive();
        let g = &self.info.gop;
        unsafe {
            crate::ring3::paint_optical_rows(g.fb_base.raw(), g.fb_size, g.ppsl, g.h_res, g.v_res, rows);
        }
    }

    pub fn paint_optical_bar(&mut self, payload: &[u8; 7]) {
        crate::nvme::require_inactive();
        unsafe {
            let _ = paint_optical_telemetry_bar(&self.info.gop, payload);
        }
    }
}

impl KernelRuntime {
    #[inline(never)]
    pub fn nvme_stage12(&mut self) {
        unsafe {
            crate::nvme::run(self.timer_report.tsc_hz, &self.info);
        }
        crate::nvme::require_inactive();
    }
    pub fn take_media_input(&mut self) -> Option<HugeData> {
        crate::nvme::require_inactive();
        MEDIA_INPUT.with(|slot| slot.take())
    }
    pub fn media_report(&self) -> MediaReport {
        crate::nvme::require_inactive();
        crate::nvme::report()
    }
}

#[derive(Copy, Clone, Default)]
pub struct MediaReport {
    pub base: u64,
    pub mib: u64,
    pub zero_us: u64,
    pub bdf: u16,
    pub lba: u32,
    pub mdts_kib: u32,
    pub unsafe_shdn: u64,
    pub pwr_cyc: u64,
    pub nvme_mbps: u64,
    pub sha_mbps: u64,
    pub frames: usize,
    pub rejected: usize,
    pub decode_us: u64,
    pub sha_us: u64,
    pub blit_us: u64,
    pub frame_max_us: u64,
    pub identified: bool,
    pub manifest_ok: bool,
    pub shutdown_ok: bool,
    pub kat: bool,
    pub complete: bool,
}

// The backing allocations are uniquely pinned for the lifetime of this call.
// Only byte/integer scratch is zero-initialized. Construct the opaque verified
// values in their own fields before forming the first typed reference.
#[repr(C, align(64))]
pub struct ConsoleMemory {
    pub band: [u32; 3840 * 40],
    pub meta: term_grid::GridMeta,
    pub tracker: term_dirty::DirtyTracker,
    pub spans: [term_dirty::DirtySpan; 256],
    pub plan: [term_dirty::DirtySpan; 256],
    pub sync: term_fb::FbSync,
    pub keys: crate::kbd::Keyboard,
    pub command: [u8; 192],
    pub lines: [[u8; 192]; 128],
    pub cc: CompilerSlab,
    pub history: [[u8; 128]; 8],
    pub history_len: usize,
    pub lengths: [u16; 128],
    pub previous: [u8; 192],
    pub samples: [u64; 256],
    pub sorted: [u64; 256],
    pub hud: [u8; 192],
    pub hud_prev_len: usize,
    pub body_ramps: [[u32; 256]; 8],
    pub hud_ramps: [[u32; 256]; 4],
    pub row_cells: [u8; 512],
    pub row_roles: [u8; 512],
    pub auth: auth_fsm::AuthFsm,
    pub mem: membrane_cap::MembraneTable,
    pub before: usize,
    pub after: usize,
}

pub struct CompilerSlab {
    pub src: [u8; 24_704],
    pub tok: [u32; 4096],
    pub expr: [[u32; 4]; 512],
    pub args: [u16; 512],
    pub vars: [[u64; 6]; 256],
    pub undo: [[u64; 7]; 256],
    pub stmt: [[u64; 5]; 512],
    pub ops: [block_ir_v3::OpV3; 1024],
    pub main: block_emit_v3_ops::Tape,
    pub tmp: block_emit_v3_ops::Tape,
    pub flat: [block_ir_v3::OpV3; 512],
    pub pc: [usize; 513],
    pub chunks: [[u8; 4096]; 8],
    pub lens: [u16; 8],
    pub insns: [u16; 8],
    pub cuts: [u16; 9],
    pub sha: [[u32; 8]; 8],
    pub state: [u64; 64],
    pub preview: [i64; 256],
}

const _: () = assert!(core::mem::size_of::<ConsoleMemory>() <= 1_048_576);
const _: () = assert!(core::mem::size_of::<ConsoleMemory>() <= HUGE_PAGE_BYTES as usize);
const _: () =
    assert!(core::mem::size_of::<term_grid::Cell>() * term_grid::GRID_CAP * 2 == HUGE_PAGE_BYTES as usize);

fn protected_free() -> usize {
    HUGE_POOL.with(|cell| {
        let p = cell.as_ref().unwrap();
        (0..MAX_POOL_CHUNKS)
            .filter(|&i| matches!(p.inspect(i), Some((_, PoolZone::ProtectedPool, ChunkState::Free))))
            .count()
    })
}

fn slab_base(data: &HugeData) -> u64 {
    HUGE_POOL.with(|cell| cell.as_ref().unwrap().pinned_range(&data.pin).unwrap().base)
}

impl KernelRuntime {
    pub fn protected_free(&self) -> usize { protected_free() }

    // Pins never escape and the pool cell is free during the entire callback.
    #[inline(never)]
    pub fn with_console(
        &mut self,
        session: fn(&mut Self, &mut ConsoleMemory, &mut [term_grid::Cell], &mut [term_grid::Cell]) -> bool,
    ) -> bool {
        crate::nvme::require_inactive();
        let before = protected_free();
        if before < 2 {
            crate::cpu::log_str("STEP13_CONSOLE_SKIP pool\n");
            return false;
        }
        let g = self.info().gop;
        if crate::fb::bytes(&g).is_none() || g.h_res < 400 || g.v_res < 300 || g.ppsl > 8192 {
            crate::cpu::log_str("STEP13_CONSOLE_SKIP dimensions\n");
            return false;
        }
        let words = HUGE_PAGE_BYTES as usize / 8;
        let a = self.huge_stage(words, |_| {});
        let b = self.huge_stage(words, |_| {});
        let after = protected_free();
        // SAFETY: fresh, zeroed, 2 MiB aligned ProtectedPool ranges. Neither
        // pin nor index is available to session. Cell contains integers only.
        let result = unsafe {
            let m = slab_base(&b) as *mut ConsoleMemory;
            if init_console(m, g, before, after) {
                let cells = core::slice::from_raw_parts_mut(
                    slab_base(&a) as *mut term_grid::Cell,
                    2 * term_grid::GRID_CAP,
                );
                let (live, committed) = cells.split_at_mut(term_grid::GRID_CAP);
                session(self, &mut *m, live, committed)
            } else {
                crate::cpu::log_str("STEP13_CONSOLE_SKIP fit\n");
                false
            }
        };
        self.shadow_fb_release();
        self.huge_release(b);
        self.huge_release(a);
        crate::cpu::log_str("STEP13_POOL_RETURN before=");
        crate::cpu::log_dec(before as u64);
        crate::cpu::log_str(" free=");
        crate::cpu::log_dec(protected_free() as u64);
        crate::cpu::log_str("\n");
        result
    }

    pub fn blit_hud_cell(&self, band: &[u32], x: usize, y: usize, cw: usize, ch: usize) {
        crate::fb::blit_hud_cell(&self.info().gop, band, x, y, cw, ch);
    }

    pub fn blit_band(&self, pixels: &[u32], y0: u32, y1: u32) -> bool {
        crate::fb::blit_band(&self.info().gop, pixels, y0, y1)
    }

    pub fn blit_rect(&self, pixels: &[u32], x0: u32, y0: u32, x1: u32, y1: u32) -> bool {
        crate::fb::blit_rect(&self.info().gop, pixels, x0, y0, x1, y1)
    }

    /// Acquire multi-slab WB `ProtectedPool` shadow back-buffer mapped via Verus `shadow_fb::ShadowGeom`.
    /// Returns the number of `2 MiB` slabs acquired (`0` if geometry exceeds currently free pool -> safe direct fallback).
    #[inline(never)]
    pub fn shadow_fb_acquire(&mut self) -> usize {
        self.shadow_fb_release();
        let g = self.info().gop;
        let Some(geom) = shadow_fb::ShadowGeom::new(g.h_res, g.v_res, g.ppsl) else {
            return 0;
        };
        let needed = geom.slabs_needed();
        if needed == 0 || needed > shadow_fb::MAX_SHADOW_SLABS || protected_free() < needed {
            return 0;
        }
        let words = HUGE_PAGE_BYTES as usize / 8;
        let mut slabs: [Option<HugeData>; shadow_fb::MAX_SHADOW_SLABS] = [const { None }; shadow_fb::MAX_SHADOW_SLABS];
        let mut bases = [0u64; shadow_fb::MAX_SHADOW_SLABS];
        for i in 0..needed {
            let s = self.huge_stage(words, |_| {});
            bases[i] = slab_base(&s);
            slabs[i] = Some(s);
        }
        SHADOW_FB.with(|cell| {
            *cell = Some(ShadowBackbuf {
                geom,
                slabs,
                bases,
                count: needed,
                frame_seq: 0,
            });
        });
        needed
    }

    /// Deterministically release & volatile-scrub (`hal_explicit_zero`) EVERY shadow slab back to `ProtectedPool`.
    #[inline(never)]
    pub fn shadow_fb_release(&mut self) {
        let taken = SHADOW_FB.with(|cell| cell.take());
        if let Some(mut s) = taken {
            for slot in s.slabs.iter_mut() {
                if let Some(h) = slot.take() {
                    self.huge_release(h);
                }
            }
        }
    }

    pub fn shadow_slabs_active(&self) -> usize {
        SHADOW_FB.with(|cell| cell.as_ref().map_or(0, |s| s.count))
    }

    /// Write a full-width rendered band into WB shadow slabs (or fall back directly if inactive).
    pub fn shadow_write_band(&self, pixels: &[u32], y0: u32, y1: u32) -> bool {
        let used = SHADOW_FB.with(|cell| {
            if let Some(s) = cell.as_ref() {
                Some(crate::fb::shadow_write_band(&s.geom, &s.bases[..s.count], pixels, y0, y1))
            } else {
                None
            }
        });
        match used {
            Some(ok) => ok,
            None => crate::fb::blit_band(&self.info().gop, pixels, y0, y1),
        }
    }

    /// Write a dirty rectangle into WB shadow slabs (or fall back directly if inactive).
    pub fn shadow_write_rect(&self, pixels: &[u32], x0: u32, y0: u32, x1: u32, y1: u32) -> bool {
        let used = SHADOW_FB.with(|cell| {
            if let Some(s) = cell.as_ref() {
                Some(crate::fb::shadow_write_rect(&s.geom, &s.bases[..s.count], pixels, x0, y0, x1, y1))
            } else {
                None
            }
        });
        match used {
            Some(ok) => ok,
            None => crate::fb::blit_rect(&self.info().gop, pixels, x0, y0, x1, y1),
        }
    }

    /// Present the entire viewport from WB shadow slabs to `PAT1=WC` in ONE burst + `sfence()`.
    pub fn shadow_present_full(&self) -> bool {
        let g = self.info().gop;
        let used = SHADOW_FB.with(|cell| {
            if let Some(s) = cell.as_mut() {
                s.frame_seq = s.frame_seq.wrapping_add(1);
                let b = s.geom.lock_overwrite_box(s.frame_seq);
                Some(crate::fb::shadow_present_box(&g, &s.geom, &s.bases[..s.count], b))
            } else {
                None
            }
        });
        match used {
            Some(ok) => ok,
            None => {
                crate::cpu::store_fence();
                true
            }
        }
    }

    /// Present a clipped dirty rectangle from WB shadow slabs to `PAT1=WC` in ONE burst + `sfence()`.
    pub fn shadow_present_rect(&self, x0: u32, y0: u32, x1: u32, y1: u32) -> bool {
        let g = self.info().gop;
        let used = SHADOW_FB.with(|cell| {
            if let Some(s) = cell.as_mut() {
                s.frame_seq = s.frame_seq.wrapping_add(1);
                if let Some(b) = s.geom.clip_dirty(x0, y0, x1, y1, s.frame_seq) {
                    Some(crate::fb::shadow_present_box(&g, &s.geom, &s.bases[..s.count], b))
                } else {
                    Some(true)
                }
            } else {
                None
            }
        });
        match used {
            Some(ok) => ok,
            None => {
                crate::cpu::store_fence();
                true
            }
        }
    }

    /// (Theorem R5) 100% full-viewport overwrite of both shadow slabs AND `PAT1=WC` GOP + `sfence()`.
    #[inline(never)]
    pub fn shadow_lock_overwrite(&self, fill_pixel: u32) -> bool {
        let g = self.info().gop;
        let used = SHADOW_FB.with(|cell| {
            if let Some(s) = cell.as_mut() {
                s.frame_seq = s.frame_seq.wrapping_add(1);
                let seq = s.frame_seq;
                Some(crate::fb::shadow_lock_overwrite(&g, &s.geom, &s.bases[..s.count], fill_pixel, seq))
            } else {
                None
            }
        });
        match used {
            Some(ok) => ok,
            None => {
                // Direct WC overwrite fallback if ShadowFb was not acquired.
                if crate::fb::bytes(&g).is_none() {
                    return false;
                }
                let h = g.v_res as usize;
                let pitch = g.ppsl as usize;
                unsafe {
                    let fb = g.fb_base.raw() as *mut u32;
                    for y in 0..h {
                        let row = fb.add(y * pitch);
                        for x in 0..pitch {
                            ptr::write_volatile(row.add(x), fill_pixel);
                        }
                    }
                    crate::cpu::sfence();
                }
                true
            }
        }
    }

    /// (Theorem R-Lock: R1–R6 Authoritative HAL Hardware Lock Barrier)
    /// The ONLY place in CreateOS permitted to construct `HardwareBarrierProof::from_verified_receipts`
    /// (Gate-2-banned in `kernel/core/src/`!). Executes every physical barrier synchronously:
    ///   1. Uninstalls Ring-3 V1L program (`v1l_revoke`)
    ///   2. Volatile-scrubs all `384` pages (`1.5 MiB`) of `V1L_PAGES.pool` + verifies `V1L_PT.pml4[2] == 0`
    ///      + synchronous `CR3` reload full TLB flush
    ///   3. Volatile-scrubs & drains ALL `1,280 B` keyboard rings, `RDTSC` timings, `ScancodeState`, and OBF
    ///   4. Verifies NVMe storage is genuinely inactive (`!live() && !is_ready()`)
    ///   5. Overwrites 100% of shadow slabs AND `[0..ppsl)` full-stride `PAT1=WC` GOP + `sfence()`
    ///   6. Executes synchronous immediate `IBPB` + `VERW` + `mfence()`!
    #[inline(never)]
    pub fn execute_hw_lock_barrier(
        &mut self,
        keys: &mut crate::kbd::Keyboard,
        fill_pixel: u32,
        hz: u64,
    ) -> (membrane_cap::HardwareBarrierProof, bool, bool) {
        self.v1l_uninstall_program();
        let (pte_unmapped, tlb_flushed) = unsafe { crate::paging::v1l_scrub_pool_and_flush_tlb() };
        let queues_drained = keys.drain_queues(hz);
        let nvme_inactive = !crate::nvme::live() && !crate::nvme::is_ready();
        let fb_overwritten = self.shadow_lock_overwrite(fill_pixel);
        let (ibpb_hw, verw_hw) = unsafe {
            crate::ring3::v1l_sync_ibpb_verw(self.info.features.has_md_clear)
        };
        let proof = membrane_cap::HardwareBarrierProof::from_verified_receipts(
            pte_unmapped,
            tlb_flushed,
            queues_drained,
            nvme_inactive,
            fb_overwritten,
            true,
        );
        (proof, ibpb_hw, verw_hw)
    }
}

struct ShadowBackbuf {
    geom: shadow_fb::ShadowGeom,
    slabs: [Option<HugeData>; shadow_fb::MAX_SHADOW_SLABS],
    bases: [u64; shadow_fb::MAX_SHADOW_SLABS],
    count: usize,
    frame_seq: u64,
}

/// In-place `.bss` cell for `PROD_SESSION_KBD`: eliminates the `1,600 B` stack temporary in
/// `start_prod_session_keyboard` without touching `KCell::with` (Z3 Proofs #28/#29/#31/#32).
pub(crate) struct ProdKbdCell {
    held: core::sync::atomic::AtomicBool,
    ready: core::sync::atomic::AtomicBool,
    slot: core::cell::UnsafeCell<core::mem::MaybeUninit<crate::kbd::Keyboard>>,
}

unsafe impl Sync for ProdKbdCell {}

impl ProdKbdCell {
    const fn new() -> Self {
        Self {
            held: core::sync::atomic::AtomicBool::new(false),
            ready: core::sync::atomic::AtomicBool::new(false),
            slot: core::cell::UnsafeCell::new(core::mem::MaybeUninit::zeroed()),
        }
    }

    #[inline(never)]
    fn start_in_place(&self, hz: u64, hv: bool) {
        crate::lock_cell(&self.held);
        unsafe {
            let p = (*self.slot.get()).as_mut_ptr();
            if !self.ready.load(core::sync::atomic::Ordering::Relaxed) {
                crate::kbd::Keyboard::init_in_place(p);
                self.ready.store(true, core::sync::atomic::Ordering::Release);
            }
            (*p).start(hz, hv);
        }
        self.held.store(false, core::sync::atomic::Ordering::Release);
    }

    #[inline(never)]
    fn acquire_ready(&self) -> *mut crate::kbd::Keyboard {
        crate::lock_cell(&self.held);
        if self.ready.load(core::sync::atomic::Ordering::Acquire) {
            unsafe { (*self.slot.get()).as_mut_ptr() }
        } else {
            self.held.store(false, core::sync::atomic::Ordering::Release);
            core::ptr::null_mut()
        }
    }

    #[inline(always)]
    fn release(&self) {
        self.held.store(false, core::sync::atomic::Ordering::Release);
    }

    #[inline(never)]
    pub(crate) fn fatal_zero_raw(&self) {
        let p = self.slot.get().cast::<u8>();
        crate::secret::hal_zero_and_clflush_raw(
            p,
            core::mem::size_of::<core::mem::MaybeUninit<crate::kbd::Keyboard>>(),
        );
        self.ready.store(false, core::sync::atomic::Ordering::Release);
    }
}

static SHADOW_FB: crate::KCell<ShadowBackbuf> = crate::KCell::new();
pub(crate) static PROD_SESSION_KBD: ProdKbdCell = ProdKbdCell::new();

#[derive(Copy, Clone)]
pub struct ProdLockedKbdPoll {
    pub lock_origin: Option<auth_fsm::InputOrigin>,
    pub reboot_origin: Option<auth_fsm::InputOrigin>,
    pub origin: Option<auth_fsm::InputOrigin>,
    pub outcome: u8,
}

#[derive(Copy, Clone)]
pub struct ProdSessionKbdPoll {
    pub lock_origin: Option<auth_fsm::InputOrigin>,
    pub reboot_origin: Option<auth_fsm::InputOrigin>,
    pub key: Option<(auth_fsm::InputOrigin, kbd_ps2::KeyEvent)>,
    pub aux_len: usize,
}

// Release constructor temporaries before calling the command loop.
#[inline(never)]
unsafe fn init_console(m: *mut ConsoleMemory, g: GopInfo, before: usize, after: usize) -> bool {
    ptr::addr_of_mut!((*m).meta).write(term_grid::GridMeta::new());
    ptr::addr_of_mut!((*m).tracker).write(term_dirty::DirtyTracker::new());
    ptr::addr_of_mut!((*m).keys).write(crate::kbd::Keyboard::empty());
    ptr::addr_of_mut!((*m).auth).write(auth_fsm::AuthFsm::new_locked());
    ptr::addr_of_mut!((*m).mem).write(membrane_cap::MembraneTable::new());
    // The backing bytes are zero. Initialize all typed slots in place before
    // taking a reference, including the two tapes' scalar fields.
    let zero = block_ir_v3::OpV3::Const { dst: 0, val: 0 };
    for i in 0..1024 {
        ptr::addr_of_mut!((*m).cc.ops[i]).write(zero);
    }
    for i in 0..512 {
        ptr::addr_of_mut!((*m).cc.flat[i]).write(zero);
        ptr::addr_of_mut!((*m).cc.main.ins[i]).write(block_emit_v3_isa::MachInst::Ud2);
        ptr::addr_of_mut!((*m).cc.tmp.ins[i]).write(block_emit_v3_isa::MachInst::Ud2);
    }
    ptr::addr_of_mut!((*m).cc.main.n).write(0);
    ptr::addr_of_mut!((*m).cc.tmp.n).write(0);
    ptr::addr_of_mut!((*m).cc.main.bad).write(false);
    ptr::addr_of_mut!((*m).cc.tmp.bad).write(false);
    ptr::addr_of_mut!((*m).before).write(before);
    ptr::addr_of_mut!((*m).after).write(after);
    if let Some(sync) = term_fb::FbSync::init(g.h_res, g.v_res, g.ppsl, 12, 26, 40, 58, 192) {
        ptr::addr_of_mut!((*m).sync).write(sync);
        true
    } else {
        false
    }
}
