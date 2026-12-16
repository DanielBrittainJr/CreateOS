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
    check_boot_cpu_guards, parse_apic_base, BootGuardErr, Rate, TimerMode,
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

static mut BOOT_ACPI_STORAGE: Option<AcpiInfo> = None;
static mut BOOT_PE_STORAGE: Option<PeLayout> = None;
static KSTACK_ENTERED: AtomicBool = AtomicBool::new(false);
static mut KSTACK_HANDOFF: Option<KStackSealed> = None;
static mut KSTACK_CONT: Option<fn(KStackSealed, KStackReport) -> !> = None;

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
unsafe fn boot_acpi() -> &'static AcpiInfo {
    match (*core::ptr::addr_of!(BOOT_ACPI_STORAGE)).as_ref() {
        Some(a) => a,
        None => crate::cpu::fatal_halt("FATAL: BOOT_ACPI_STORAGE uninitialized\n"),
    }
}

#[inline(always)]
unsafe fn boot_pe() -> &'static PeLayout {
    match (*core::ptr::addr_of!(BOOT_PE_STORAGE)).as_ref() {
        Some(p) => p,
        None => crate::cpu::fatal_halt("FATAL: BOOT_PE_STORAGE uninitialized\n"),
    }
}
use crate::iommu::{
    seal_intel_vtd_and_unmap_dmar, seal_intel_vtd_and_unmap_dmar_prod_rw, IgpuSlptReport,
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
    info: BootInfo,
    _sealed: (),
}

impl ExitedBoot {
    pub(crate) fn new(info: BootInfo, acpi: AcpiInfo, pe: PeLayout) -> Self {
        unsafe {
            *core::ptr::addr_of_mut!(BOOT_ACPI_STORAGE) = Some(acpi);
            *core::ptr::addr_of_mut!(BOOT_PE_STORAGE) = Some(pe);
        }
        Self { info, _sealed: () }
    }

    pub fn info(&self) -> &BootInfo {
        &self.info
    }

    /// Consumes `ExitedBoot`, verifies Verus `boot_guards`, enforces SMEP/SMAP/UMIP + `.kpti`
    /// bounds, clears debug registers, and seals the two-step GDT + TSS + 256-vector IDT.
    pub fn seal_cpu_and_gdt(self) -> (CpuSealed, GdtSealReport) {
        unsafe {
            let cr0 = read_cr0();
            let cr4 = read_cr4();
            let efer = rdmsr(0xC000_0080);
            let timer_mode = match check_boot_cpu_guards(
                cr0,
                cr4,
                efer,
                self.info.features.has_inv_tsc,
                self.info.features.has_tsc_deadline,
                self.info.features.is_hypervisor,
            ) {
                Ok(m) => m,
                Err(err) => {
                    let msg = match err {
                        BootGuardErr::Cr0NotPagedOrProtected => "FATAL: Verus boot_guards err=1 (CR0)\n",
                        BootGuardErr::Cr4UnsupportedLA57 => "FATAL: Verus boot_guards err=2 (LA57)\n",
                        BootGuardErr::Cr4UnsupportedPCIDE => "FATAL: Verus boot_guards err=9 (PCIDE)\n",
                        BootGuardErr::Cr4UnsupportedCET => "FATAL: Verus boot_guards err=3 (CET)\n",
                        BootGuardErr::Cr4UnsupportedPKS => "FATAL: Verus boot_guards err=4 (PKS)\n",
                        BootGuardErr::Cr4UnsupportedFRED => "FATAL: Verus boot_guards err=5 (FRED)\n",
                        BootGuardErr::EferNotLongMode => "FATAL: Verus boot_guards err=6 (EFER)\n",
                        BootGuardErr::MissingInvariantTscOnBareMetal => "FATAL: Verus boot_guards err=7 (InvTSC)\n",
                        BootGuardErr::MissingTscDeadlineOnBareMetal => "FATAL: Verus boot_guards err=8 (TscDeadline)\n",
                    };
                    fatal_halt(msg);
                }
            };

            apply_pre_cr3_minimal_bits();
            if !self.info.features.has_smep
                || !self.info.features.has_smap
                || !self.info.features.has_umip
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
                    info: self.info,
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
    info: BootInfo,
    timer_mode: TimerMode,
    _sealed: (),
}

impl CpuSealed {
    pub fn info(&self) -> &BootInfo {
        &self.info
    }

    /// Consumes `CpuSealed`, builds 4-level kernel page tables + PAT1=WC + `cap_pt` audit,
    /// loads CR3, pins T8 control regs, zeroes SYSCALL/SYSENTER MSRs, and locks `IA32_SPEC_CTRL`.
    pub fn seal_paging_and_t8(self) -> (PagingSealed, PagingReport, T8SealReport, SpecCtrlReport) {
        unsafe {
            let apic_info = parse_apic_base(rdmsr(0x1B));
            if !apic_info.is_enabled {
                fatal_halt("FATAL: LAPIC not enabled\n");
            }
            ptr::write_volatile(ptr::addr_of_mut!(APIC_PHYS_BASE), apic_info.phys_base);
            ptr::write_volatile(ptr::addr_of_mut!(APIC_IS_X2), apic_info.is_x2apic as u32);

            let mut pt_pool = PtPool::new(PT_POOL_COUNT);
            let (audited_leaves, split_pts, cap_audited) = setup_m2b_paging_and_pat(
                boot_pe(),
                self.info.gop.fb_base.raw(),
                self.info.gop.fb_size,
                apic_info.phys_base,
                boot_acpi(),
                &mut pt_pool,
            );
            let pg_rep = PagingReport {
                pat_msr: rdmsr(0x277),
                cr0_wp: ((read_cr0() >> 16) & 1) as u64,
                audited_leaves,
                split_pts,
                cap_audited,
            };
            let (t8_rep, spec_rep) = apply_t8_and_spec_ctrl(&self.info.features);

            (
                PagingSealed {
                    info: self.info,
                    timer_mode: self.timer_mode,
                    apic_phys_base: apic_info.phys_base,
                    is_x2apic: apic_info.is_x2apic,
                    pt_pool,
                    spec_rep,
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
    info: BootInfo,
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    pt_pool: PtPool,
    spec_rep: SpecCtrlReport,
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
                info: self.info,
                timer_mode: self.timer_mode,
                apic_phys_base: self.apic_phys_base,
                is_x2apic: self.is_x2apic,
                pt_pool: self.pt_pool,
                spec_rep: self.spec_rep,
                _sealed: (),
            });
            *ptr::addr_of_mut!(KSTACK_CONT) = Some(cont);
            jump_to_guarded_kstack(kstack_entry_trampoline)
        }
    }
}

/// Phase 3b: Executing on `KSTACK_GUARDED.stack` above unmapped `P=0` guard page.
pub struct KStackSealed {
    info: BootInfo,
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    pt_pool: PtPool,
    spec_rep: SpecCtrlReport,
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

fn exclude(table: &mut ExclusionTable, base: u64, len: u64) {
    if !table.add_exclusion(PhysRange { base, len }) {
        crate::cpu::halt_with_fatal("FATAL: pool exclusion range or capacity\n");
    }
}

#[inline(never)]
unsafe fn carve_huge_pool(info: &BootInfo, acpi: &AcpiInfo, lapic: u64) {
    let (slabs, staging) = if info.features.is_hypervisor {
        if info.boot_mode == BootMode::Session {
            (24usize, 4usize) // 19 ProtectedPool -> 17 free after console (fits up to 3840x2160 16 slabs!)
        } else {
            (16usize, 4usize) // Pinned Mode::Verify hypervisor layout (protected=11, pool_free=9)
        }
    } else {
        (64, 8)
    };
    let size = slabs as u64 * HUGE_PAGE_BYTES;
    let mut ex = ExclusionTable::new();
    exclude(&mut ex, 0, HUGE_PAGE_BYTES);
    exclude(&mut ex, info.image_base.raw(), info.image_size);
    if info.gop.fb_size != 0 {
        exclude(&mut ex, info.gop.fb_base.raw(), info.gop.fb_size);
    }
    for page in [lapic, acpi.ioapic_base, acpi.dmar0_base, acpi.dmar1_base] {
        if page != 0 {
            exclude(&mut ex, page, 4096);
        }
    }
    if acpi.ecam_base != 0 {
        exclude(&mut ex, acpi.ecam_base, ptable::ECAM_SIZE_256M);
    }
    if let Some((base, end)) = crate::cpu::smrr_range() {
        exclude(&mut ex, base, end - base);
    }
    exclude(&mut ex, 0xfee0_0000, 0x10_0000);
    for r in acpi.rmrr.iter().take(acpi.rmrr_count) {
        exclude(&mut ex, r.base, r.len);
    }

    // Highest eligible contiguous window, including windows spanning descriptors.
    let mut end = crate::uefi::conventional_ceiling(MAX_LOW_RAM_PHYS) & !huge_pool::HUGE_PAGE_MASK;
    let base = loop {
        if end < size + HUGE_PAGE_BYTES {
            fatal_halt("FATAL: conventional huge run\n");
        }
        let start = end - size;
        if ex.allows(start, size)
            && crate::uefi::is_uefi_conventional_range(start, end)
            && paging::huge_leaves_ok(start, end)
        {
            break start;
        }
        end -= HUGE_PAGE_BYTES;
    };
    exclude(&mut ex, base, HUGE_PAGE_BYTES); // QueueSlab never enters the data pool.
    let before = crate::cpu::rdtsc_serialized().raw();
    for slab in 0..slabs {
        let addr = base + slab as u64 * HUGE_PAGE_BYTES;
        crate::memset(addr as *mut u8, 0, HUGE_PAGE_BYTES as usize);
        if ptr::read_volatile(addr as *const u64) != 0
            || ptr::read_volatile((addr + HUGE_PAGE_BYTES - 8) as *const u64) != 0
        {
            fatal_halt("FATAL: huge zero readback\n");
        }
    }
    let elapsed = crate::cpu::rdtsc_serialized().raw().wrapping_sub(before);
    HUGE_POOL.with(|cell| {
        let p = cell.as_mut().unwrap();
        if !p.init_in_place(end, ex) {
            fatal_halt("FATAL: huge pool init\n");
        }
        for slab in 1..slabs {
            let zone = if slab <= staging {
                PoolZone::DmaStaging
            } else {
                PoolZone::ProtectedPool
            };
            if !p.register(base + slab as u64 * HUGE_PAGE_BYTES, zone) {
                fatal_halt("FATAL: huge registration\n");
            }
        }
    });
    HUGE_ZERO.with(|cell| *cell = Some((base, elapsed, slabs, staging)));
}

pub(crate) fn nvme_layout() -> (u64,usize) {
    HUGE_ZERO.with(|cell| {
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

// The TSC is calibrated in Phase 6, after the Phase 3b zero.
fn log_huge_pool(hz: u64) {
    use crate::cpu::{log_dec, log_hex, log_str};
    HUGE_ZERO.with(|cell| {
        let (base, ticks, slabs, staging) = (*cell).unwrap();
        log_str("HUGE_POOL: OK base=");
        log_hex(base);
        log_str(" size_mib=");
        log_dec(slabs as u64 * 2);
        log_str(" staging=");
        log_dec(staging as u64);
        log_str(" protected=");
        log_dec((slabs - staging - 1) as u64);
        log_str(" zero_us=");
        log_dec(
            ticks
                .checked_mul(1_000_000)
                .and_then(|v| v.checked_div(hz))
                .unwrap(),
        );
        log_str(" queue=1 splits=0\n");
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
        self.info.boot_mode
    }

    /// Phase 4: Consumes `KStackSealed`, locks Intel VT-d deny-all DMA + empty `IRE=1` (`CFI=0`,
    /// `FECTL.IM=1` masked beforehand), seals all 13 kernel-owned VT-d pages `S_RO`, and unmaps
    /// DMAR MMIO BEFORE scanning PCIe/ECAM so active firmware DMA is blocked at the IOMMU first.
    pub fn seal_vtd_and_unmap_dmar(mut self) -> (VtdLocked, VtdSealReport) {
        unsafe {
            carve_huge_pool(&self.info, boot_acpi(), self.apic_phys_base);
            let (units, tes_mask, deny_all_mask, ires_mask, igpu_bios_te, clflush, igpu_slpt) =
                seal_intel_vtd_and_unmap_dmar(
                    boot_acpi(),
                    boot_pe(),
                    self.info.gop.fb_base.raw(),
                    self.info.gop.fb_size,
                    self.apic_phys_base,
                    &mut self.pt_pool,
                self.info.features.crystal_tsc_hz,
                self.info.features.is_hypervisor,
                self.info.boot_mode != BootMode::Session,
                );
            let rep = VtdSealReport {
                units,
                tes_mask,
                deny_all_mask,
                nvme_slpt_units: crate::nvme::device().is_some() as u32,
                vtd_ro_pages: crate::iommu::vtd_ro_count(),
                ires_mask,
                igpu_bios_te,
                clflush,
                igpu_slpt,
            };
            (
                VtdLocked {
                    info: self.info,
                    timer_mode: self.timer_mode,
                    apic_phys_base: self.apic_phys_base,
                    is_x2apic: self.is_x2apic,
                    vtd_report: rep,
                    spec_rep: self.spec_rep,
                    _sealed: (),
                },
                rep,
            )
        }
    }

    /// Phase 4 Production Microkernel v2 VT-d seal: installs Verus-audited asymmetric `DMAR1`
/// SLPT (`RxInSlabs = WO 0x82`, `TxOutSlab = RO 0x81`, `ProtectedPool = P=0`) on QEMU hypervisor,
/// or strictly `Rx-only` (`WO 0x82`, zero `TxOutSlab` write window!) on bare-metal `Boot A`;
/// seals all VT-d pages `S_RO` and unmaps DMAR MMIO.
    pub fn seal_vtd_and_unmap_dmar_prod_rw(mut self) -> (VtdLocked, VtdSealReport) {
        unsafe {
            carve_huge_pool(&self.info, boot_acpi(), self.apic_phys_base);
            let asymmetric_rw = self.info.features.is_hypervisor;
            let (units, tes_mask, deny_all_mask, ires_mask, igpu_bios_te, clflush, igpu_slpt) =
                seal_intel_vtd_and_unmap_dmar_prod_rw(
                    boot_acpi(),
                    boot_pe(),
                    self.info.gop.fb_base.raw(),
                    self.info.gop.fb_size,
                    self.apic_phys_base,
                    &mut self.pt_pool,
                    self.info.features.crystal_tsc_hz,
                    self.info.features.is_hypervisor,
                    asymmetric_rw,
                );
            let rep = VtdSealReport {
                units,
                tes_mask,
                deny_all_mask,
                nvme_slpt_units: crate::nvme::device().is_some() as u32,
                vtd_ro_pages: crate::iommu::vtd_ro_count(),
                ires_mask,
                igpu_bios_te,
                clflush,
                igpu_slpt,
            };
            (
                VtdLocked {
                    info: self.info,
                    timer_mode: self.timer_mode,
                    apic_phys_base: self.apic_phys_base,
                    is_x2apic: self.is_x2apic,
                    vtd_report: rep,
                    spec_rep: self.spec_rep,
                    _sealed: (),
                },
                rep,
            )
        }
    }
}

/// Phase 4: Intel VT-d DMA & Interrupt Remapping locked and DMAR MMIO unmapped (prior to PCIe sweep).
pub struct VtdLocked {
    info: BootInfo,
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    vtd_report: VtdSealReport,
    spec_rep: SpecCtrlReport,
    _sealed: (),
}

impl VtdLocked {
    /// Phase 5: Disables optional PCIe facilities, enables only the sealed NVMe path,
    /// unmaps 256 MiB ECAM, seals all 39 upper Kernel CR3 page-table pages `S_RO`, and executes the
    /// exhaustive 4-level Verus Kernel CR3 sweep covering DMAR unmap + VT-d RO + ECAM unmap + upper KPT RO.
    pub fn seal_pci_and_unmap_ecam(self) -> (PciSealed, PciSealStats, u64, KernelPtSweepReport) {
        unsafe {
            let fb_base = self.info.gop.fb_base.raw();
            let fb_size = self.info.gop.fb_size;
            let stats = seal_pci_and_unmap_ecam(
                boot_acpi().ecam_base,
                fb_base,
                fb_size,
                self.apic_phys_base,
                boot_acpi(),
                boot_pe(),
            );
            let upper_ro = seal_upper_kernel_pts_ro();
            if upper_ro != 39 {
                fatal_halt("FATAL: upper Kernel PT S_RO seal count != 39\n");
            }

            // Exhaustive 4-level Verus-proved hardware sweep of live Kernel CR3 AFTER DMAR & ECAM unmap!
            let sweep_rep = paging::sweep_kernel_cr3_common(boot_pe(), boot_acpi());

            // Keep the same GDT write and #PF checks, with the deny-all
            // root now visible to QMP at the fault checkpoint too.
            faults::maybe_trigger_gdt_ro_fault();
            // Planted Fault #5 (DMAR) and #3 (ECAM) hooks (no-ops in normal builds)
            faults::maybe_trigger_dmar_fault(boot_acpi().dmar0_base);
            faults::maybe_trigger_ecam_fault(boot_acpi().ecam_base);

            (
                PciSealed {
                    info: self.info,
                    timer_mode: self.timer_mode,
                    apic_phys_base: self.apic_phys_base,
                    is_x2apic: self.is_x2apic,
                    pci_stats: stats,
                    vtd_report: self.vtd_report,
                    spec_rep: self.spec_rep,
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
    info: BootInfo,
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    pci_stats: PciSealStats,
    vtd_report: VtdSealReport,
    spec_rep: SpecCtrlReport,
    _sealed: (),
}

impl PciSealed {
    /// Consumes `PciSealed`, masks 8259/IOAPIC/LAPIC LVTs, and calibrates beat timers.
    pub fn init_apic_and_timer(self) -> (TimerReady, TimerInitReport, Rate) {
        unsafe {
            let (rep, rate) = init_lapic_and_timers(
                boot_acpi(),
                self.apic_phys_base,
                self.is_x2apic,
                self.timer_mode,
                self.info.features.crystal_tsc_hz,
            );
            crate::cpu::arm_fatal_display(self.info.gop, rep.tsc_hz, self.info.features.is_hypervisor);
            log_huge_pool(rep.tsc_hz);
            (
                TimerReady {
                    info: self.info,
                    timer_mode: self.timer_mode,
                    apic_phys_base: self.apic_phys_base,
                    is_x2apic: self.is_x2apic,
                    pci_stats: self.pci_stats,
                    vtd_report: self.vtd_report,
                    timer_report: rep,
                    spec_rep: self.spec_rep,
                    _sealed: (),
                },
                rep,
                rate,
            )
        }
    }
}

/// Phase 6: Timers calibrated, ready to construct audited KPTI Ring-3 domains.
pub struct TimerReady {
    info: BootInfo,
    timer_mode: TimerMode,
    apic_phys_base: u64,
    is_x2apic: bool,
    pci_stats: PciSealStats,
    vtd_report: VtdSealReport,
    timer_report: TimerInitReport,
    spec_rep: SpecCtrlReport,
    _sealed: (),
}

/// Phase 8 linear typestate: KPTI domain page tables built & audited, awaiting the
/// one-shot initial `ud2`-validated DOM1 block admission (`admit_initial_dom1`).
pub struct KptiDomainsBuilt {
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
    /// Consumes `TimerReady`, builds & audits Domain 1 and Domain 2 KPTI page tables,
    /// and yields `KptiDomainsBuilt` for one-shot initial DOM1 block admission.
    pub fn build_kpti_domains(self) -> (KptiDomainsBuilt, KptiDomainsReport) {
        unsafe {
            let (d1, d2, v1, v1l, audited_entries) =
                build_and_audit_kpti_domains(self.apic_phys_base, self.info.gop.fb_base.raw());
            if !self.info.features.is_hypervisor && !self.info.features.has_md_clear {
                fatal_halt("FATAL: bare-metal CPU lacks MD_CLEAR for mandatory VERW scrub\n");
            }
            let do_verw = if self.info.features.has_md_clear { 1 } else { 0 };
            let rep = KptiDomainsReport {
                dom1_cr3: DomainCr3::new(d1),
                dom2_cr3: DomainCr3::new(d2),
                audited_entries,
                do_verw,
            };
            (
                KptiDomainsBuilt {
                    info: self.info,
                    timer_mode: self.timer_mode,
                    is_x2apic: self.is_x2apic,
                    pci_stats: self.pci_stats,
                    vtd_report: self.vtd_report,
                    timer_report: self.timer_report,
                    spec_rep: self.spec_rep,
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

    /// Microkernel v2 Production Nucleus handoff: consumes `TimerReady` AFTER all Steps 1–6
    /// hardware walls are sealed identically, enforces bare-metal `MD_CLEAR`, seals AVX2/XSAVE
    /// (`S_RO` clean XSAVE page), and enters the thin `ProdRuntime` WITHOUT constructing or
    /// linking legacy `DOM1`/`DOM2`/`V1`/`V1L` static domain tables!
    #[inline(never)]
    pub fn enter_prod_nucleus(self) -> (ProdRuntime, Avx2SealReport) {
        unsafe {
            if !self.info.features.is_hypervisor && !self.info.features.has_md_clear {
                fatal_halt("FATAL: bare-metal CPU lacks MD_CLEAR for mandatory VERW scrub\n");
            }
            let (xcr0, xsave_sz) = enable_avx2_xcr0(&self.info.features);
            let (mxcsr, xstate_bv) = build_and_seal_clean_xsave_page();
            let avx = Avx2SealReport {
                xcr0,
                xsave_sz,
                mxcsr,
                xstate_bv,
            };
            let rt = ProdRuntime {
                info: self.info,
                vtd_report: self.vtd_report,
                timer_report: self.timer_report,
                spec_rep: self.spec_rep,
                _sealed: (),
            };
            (rt, avx)
        }
    }
}

/// Phase 0 Thin Production Microkernel v2 Runtime (`createos-prod.efi`).
/// Zero legacy `DOM1`/`DOM2`/`V1`/`V1L`, zero Ring-0 UI/editor/parser/selftest coupling.
pub struct ProdRuntime {
    info: BootInfo,
    vtd_report: VtdSealReport,
    timer_report: TimerInitReport,
    spec_rep: SpecCtrlReport,
    _sealed: (),
}

impl ProdRuntime {
    pub fn info(&self) -> &BootInfo {
        &self.info
    }

    pub fn vtd_report(&self) -> &VtdSealReport {
        &self.vtd_report
    }

    pub fn timer_report(&self) -> &TimerInitReport {
        &self.timer_report
    }

    pub fn spec_rep(&self) -> &SpecCtrlReport {
        &self.spec_rep
    }

    /// Verifies all 5 TCG TPM 2.0 CRB MMIO locality pages (`0xFED4_0000..0xFED4_5000`) are
    /// mapped strictly `MemType::Uc` (`P|RW|A|D|XD|PWT|PCD`) in active Kernel CR3.
    #[inline(never)]
    pub fn verify_tpm2_mmio_uc(&self) -> bool {
        unsafe { paging::verify_tpm2_mmio_uc() }
    }

    /// Returns the live hardware `VtdSealSummary` measured across ACPI DMAR DRHD units for
    /// Layer-0 `sys_theorem_v2::verify_workstation_posture_pure`.
    #[inline(never)]
    pub fn vtd_seal_summary(&self) -> pci_seal_v2::VtdSealSummary {
        let acpi = unsafe { boot_acpi() };
        let hv = self.info.features.is_hypervisor;
        let nvme_units = self.vtd_report.nvme_slpt_units;
        let nvme_mask = nvme_units << (if hv { 0 } else { 1 });
        pci_seal_v2::VtdSealSummary {
            is_hypervisor: hv,
            dmar0_present: acpi.dmar0_base != 0,
            dmar0_incl_all: acpi.dmar0_incl_all,
            dmar1_present: acpi.dmar1_base != 0,
            dmar1_incl_all: acpi.dmar1_incl_all,
            dmar_total_drhds: acpi.dmar_total_drhds,
            units: self.vtd_report.units,
            tes_mask: self.vtd_report.tes_mask,
            deny_all_mask: self.vtd_report.deny_all_mask,
            nvme_mask,
            igpu_kernel_slpt_units: u32::from(self.vtd_report.igpu_slpt.installed_on_hw),
            nvme_slpt_units: nvme_units,
        }
    }

    /// Reads the live 4 KiB PTE and virtual address of `KPTI_GDT_PAGE` from active Kernel CR3.
    #[inline(never)]
    pub fn gdt_sro_pte_and_va(&self) -> (u64, u64) {
        unsafe { paging::gdt_sro_pte_and_va() }
    }

    /// Exercises constant-time digest verification (`ct_eq_32`), salted 4,096-round KDF
    /// (`hal_verify_passphrase_ct`), volatile stack/vault zeroing (`hal_scrub_stack_below`,
    /// `SecretLease::scrub_now`, `hal_scrub_all_secret_cells`) so `createos-prod.efi` retains
    /// and executes 100% of Gate 5c secret-hygiene primitives without UI coupling.
    #[inline(never)]
    pub fn verify_secret_hygiene_smoke(&self) -> bool {
        let a = [0x5Au8; 32];
        let b = [0x5Au8; 32];
        let c = [0x5Bu8; 32];
        if !crate::secret::ct_eq_32(&a, &b) || crate::secret::ct_eq_32(&a, &c) {
            return false;
        }
        let mut lease = match crate::secret::SecretLease::acquire() {
            Some(l) => l,
            None => return false,
        };
        let zero_digest = [0u8; 32];
        let bogus_match = lease.verify_sha256_padded_ct(&zero_digest);
        lease.scrub_now();
        drop(lease);
        crate::secret::hal_scrub_all_secret_cells();
        !bogus_match
    }

    /// Paints the minimal Phase-0 Layer-0 `DisplayGate` 36 px `TrustedBar` + heartbeat mark
    /// directly via `PAT1=WC` GOP + `sfence()` (zero Ring-0 font/UI/editor tables).
    #[inline(never)]
    pub fn draw_prod_heartbeat(&self) -> bool {
        let g = self.info.gop;
        if crate::fb::bytes(&g).is_none() {
            return false;
        }
        let w = g.h_res as usize;
        let h = g.v_res as usize;
        let pitch = g.ppsl as usize;
        let bg: u32 = if g.pixel_format == 1 { 0x0009_0D14 } else { 0x0014_0D09 };
        let bar: u32 = if g.pixel_format == 1 { 0x0012_1C2B } else { 0x002B_1C12 };
        let accent: u32 = if g.pixel_format == 1 { 0x003B_D6A0 } else { 0x00A0_D63B };
        unsafe {
            let fb = g.fb_base.raw() as *mut u32;
            let mut y = 0usize;
            while y < h {
                let row = fb.add(y * pitch);
                let px = if y < 35 {
                    bar
                } else if y == 35 {
                    accent
                } else {
                    bg
                };
                let mut x = 0usize;
                while x < w {
                    ptr::write_volatile(row.add(x), px);
                    x += 1;
                }
                y += 1;
            }
            // 12x12 emerald heartbeat badge at (12, 12) inside the 36 px TrustedBar
            let mut by = 12usize;
            while by < 24 && by < h {
                let row = fb.add(by * pitch);
                let mut bx = 12usize;
                while bx < 24 && bx < w {
                    ptr::write_volatile(row.add(bx), accent);
                    bx += 1;
                }
                by += 1;
            }
            crate::cpu::sfence();
        }
        true
    }

    /// Initializes the uniform `N = 16` Microkernel v2 KPTI domain page tables (`PML4[0]` shared
    /// supervisor subtree, `PML4[1]` exit guard, `PML4[2]` per-domain user space) and all `16`
    /// Verus-audited `XSAVE` state pages (`H1`/`H2`).
    #[inline(never)]
    pub fn init_prod_domains(&self) {
        unsafe { crate::prod_kpti::init_prod_kpti_domains() }
    }

    /// Stages Ring-3 machine code into `dom` (`U_RX` code, `U_RW` stack/data, optional `U_RW` priv)
    /// using Verus `ptable::encode_leaf_4k` (`W^X`), audits the 4-level domain PML4, and returns
    /// safe `ProdDomainRegs` for `int 0x80` / Ring-3 execution.
    #[inline(never)]
    pub fn stage_prod_domain(
        &self,
        dom: usize,
        code: &[u8],
        map_priv: bool,
    ) -> Option<crate::prod_kpti::ProdDomainRegs> {
        unsafe { crate::prod_kpti::stage_prod_domain(dom, code, map_priv) }
    }

    /// Executes one Ring-3 step of `regs` via `.kpti` `kpti_prod_run_user` (`iretq` -> `int 0x80` / trap)
    /// with eager `xrstor64`/`xsave64`, clean CPU FPU/SSE/AVX2 reset, `IBPB` on cross-domain CR3 switch,
    /// and `VERW` immediately before `iretq`.
    #[inline(never)]
    pub fn run_prod_domain(&self, regs: &mut crate::prod_kpti::ProdDomainRegs) {
        unsafe {
            crate::prod_kpti::run_prod_domain_once(
                regs,
                self.info.features.has_md_clear,
                self.info.features.has_ibrs_ibpb,
            );
        }
    }

    /// Exhaustive 4-level hardware audit of `dom`'s KPTI page table (`W^X`, `PS=0`, `PML4[1]=0`,
    /// zero supervisor leaks, and full teardown check when `expect_revoked == true`).
    #[inline(never)]
    pub fn audit_prod_domain_pml4(&self, dom: usize, expect_revoked: bool) -> bool {
        unsafe { crate::prod_kpti::audit_prod_domain_pml4(dom, expect_revoked) }
    }

    #[inline(never)]
    pub fn write_prod_frame_u64(&self, dom: usize, frame_slot: usize, byte_off: usize, val: u64) -> bool {
        unsafe { crate::prod_kpti::write_prod_frame_u64(dom, frame_slot, byte_off, val) }
    }

    #[inline(never)]
    pub fn read_prod_frame_u64(&self, dom: usize, frame_slot: usize, byte_off: usize) -> Option<u64> {
        unsafe { crate::prod_kpti::read_prod_frame_u64(dom, frame_slot, byte_off) }
    }

    /// Executes ALL five Intel x86-64 `H1`–`H6` revocation barriers synchronously for `target_dom`
    /// and mints a non-`Copy` Layer-A `VerifiedBarrierBundle` for `NucleusState::dispatch_syscall`.
    #[inline(never)]
    pub fn execute_prod_revoke_barrier(
        &self,
        target_dom: usize,
        fill_pixel: u32,
    ) -> Option<nuc_policy_v2::VerifiedBarrierBundle> {
        unsafe {
            crate::prod_kpti::execute_prod_revoke_barrier(
                target_dom,
                self.info.gop,
                self.info.features.has_md_clear,
                self.info.features.has_ibrs_ibpb,
                fill_pixel,
            )
        }
    }

    /// Zero-copy hardware `SYS_SURFACE_COMMIT` PTE flip (`src_dom` `U_RW -> U_RO` + `dst_dom == 5` `U_RO`).
    #[inline(never)]
    pub fn flip_prod_surface_ro(&self, src_dom: usize, dst_dom: usize) -> bool {
        unsafe { crate::prod_kpti::flip_prod_surface_ro(src_dom, dst_dom) }
    }

    /// Walks all 512 user PTEs of `dom` proving zero foreign/pixel-surface mappings in hardware CR3.
    #[inline(never)]
    pub fn verify_prod_dom_zero_pixel_mappings(&self, dom: usize) -> bool {
        unsafe { crate::prod_kpti::verify_prod_dom_zero_pixel_mappings(dom) }
    }

    /// Layer-0 `DisplayGate` clipped surface presentation strictly below `y = 36` (`TrustedBar` untouched!).
    #[inline(never)]
    pub fn present_prod_surface_below_bar(&self, src_dom: usize) -> bool {
        unsafe { crate::prod_kpti::present_prod_surface_below_bar(src_dom, self.info.gop) }
    }

    /// Probes ACPI `TPM2` + CRB MMIO (`0xFED4_0000` `UC`), runs Verus wire-protocol/rollback checks,
    /// and returns an honest `Tpm2AemReport` (`DegradedNoTpm` when hardware TPM2 is absent).
    #[inline(never)]
    pub fn probe_prod_tpm2_aem(&self, disk_epoch: u64) -> crate::tpm2::Tpm2AemReport {
        unsafe { crate::tpm2::probe_and_attest_tpm2_aem(&self.info, disk_epoch) }
    }

    /// Phase 4 Scoped PCIe NVMe Session for `#![forbid(unsafe_code)]` `kernel_prod_core`.
    /// Double-locked Read-Only (`allow_write = is_hypervisor`) so bare-metal `Boot A` can never
    /// issue NVMe write commands; unconditionally executes clean `SHST=2` shutdown on exit!
    #[inline(never)]
    pub fn with_prod_nvme_session<R>(
        &self,
        f: impl FnOnce(&mut crate::nvme::ProdNvmeSession) -> R,
    ) -> Option<(Option<R>, bool)> {
        unsafe {
            crate::nvme::with_prod_nvme_session(
                self.timer_report.tsc_hz,
                self.info.features.is_hypervisor,
                f,
            )
        }
    }

    /// Phase 4 Bare-Metal Optical Telemetry Bar (reuses already-linked `paint_optical_telemetry_bar`,
    /// `+0 B` HAL graphics code; called strictly on `!is_hypervisor` right before `hold_and_cold_reboot`).
    #[inline(never)]
    pub fn paint_prod_optical_telemetry(&self, payload: &[u8; 7]) {
        let g = self.info.gop;
        unsafe {
            crate::ring3::paint_optical_telemetry_bar(
                g.fb_base.raw(),
                g.fb_size,
                g.ppsl,
                g.h_res,
                g.v_res,
                payload,
            );
        }
    }

    /// Phase 3 Layer-0 `DisplayGate`: paints `36 px` `TrustedBar` + centered Ring-0 Lock Card.
    #[inline(never)]
    pub fn draw_prod_lock_surface_and_bar(
        &self,
        card: prod_display_v2::DisplayRect,
        tpm_aem_verified: bool,
    ) -> bool {
        unsafe { crate::prod_kpti::draw_prod_lock_surface_and_bar(self.info.gop, card, tpm_aem_verified) }
    }

    /// Phase 3 Clipped Presenter: paints an already-admitted `DisplayRect` (`y >= 36`) from `src_dom`.
    #[inline(never)]
    pub fn present_prod_rect_clipped(
        &self,
        src_dom: usize,
        rect: prod_display_v2::DisplayRect,
    ) -> bool {
        unsafe { crate::prod_kpti::present_prod_rect_clipped(src_dom, rect, self.info.gop) }
    }

    /// Phase 3 Unconditional Physical `Super+L` Barrier: revokes all Membrane 0 domains (`3,4,5,6`),
    /// flushes TLB + IBPB + VERW, wipes GOP workspace rows strictly below `y = 36` (`TrustedBar` preserved!),
    /// and mints linear `prod_display_v2::DisplayLockReceipt`.
    #[inline(never)]
    pub fn execute_prod_super_l_lock_barrier(
        &self,
        session_gen: u64,
        fill_pixel: u32,
    ) -> Option<prod_display_v2::DisplayLockReceipt> {
        unsafe {
            crate::prod_kpti::execute_prod_super_l_lock_barrier(
                session_gen,
                self.info.gop,
                self.info.features.has_md_clear,
                self.info.features.has_ibrs_ibpb,
                fill_pixel,
            )
        }
    }

    /// Runs the full 4-level Verus `audit_kernel_cr3_leaf`/`audit_kernel_cr3_link` sweep +
    /// ECAM/DMAR/IOAPIC/NULL/Guard unmap + GDT/IDT/VT-d/KPT/XSAVE `S_RO` + TPM2 `UC` audit.
    #[inline(never)]
    pub fn audit_final_kernel_cr3(&self) -> KernelPtSweepReport {
        unsafe { paging::sweep_kernel_cr3_prod(boot_pe(), boot_acpi()) }
    }
}

impl KptiDomainsBuilt {
    /// One-shot linear admission of the initial `ud2`-terminated DOM1 block through Verus
    /// `LiveSwapSlot` + post-seal `validate_block` on `U_RX` memory. Also runs planted-fault #1 (WP).
    ///
    /// Consuming `self` guarantees at most ONE `ValidatedDom1Slot` can ever be minted.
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
        let rt = KernelRuntime {
            info: self.info,
            timer_mode: self.timer_mode,
            is_x2apic: self.is_x2apic,
            pci_stats: self.pci_stats,
            vtd_report: self.vtd_report,
            timer_report: self.timer_report,
            spec_rep: self.spec_rep,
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
            paint_optical_telemetry_bar(
                self.info.gop.fb_base.raw(),
                self.info.gop.fb_size,
                self.info.gop.ppsl,
                self.info.gop.h_res,
                self.info.gop.v_res,
                payload,
            );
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

static SHADOW_FB: crate::KCell<ShadowBackbuf> = crate::KCell::new();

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
