//! Layer 1 HAL — Static 4-level kernel & per-domain KPTI page tables + Verus `ptable`/`cap_pt` audits.
//!
//! Owns all page-table frames and dedicated domain memory pages privately inside `kernel_hal`.

use core::ptr;

use boot_guards::RING3_EXIT_GUARD_VA;
use cap_pt::{allowed_rights, audit_kernel_cr3_leaf, audit_kernel_cr3_link, audit_pte_for_view, encode_canonical_pte, FrameType, PtPool, RegionList, View, MAX_DOMAINS};
use ptable::{
    audit_leaf_entry, classify_page_memtype, encode_column_pte_for_caller, encode_leaf_2m,
    encode_leaf_4k, encode_table_link, pd_index, pdpt_index, pml4_index, pt_index, MemType,
    PageRights, ECAM_SIZE_256M, MAX_PHYS_ADDR, PAGE_SIZE_2M, PAGE_SIZE_4K, PAT_CREATEOS_V2,
    PTE_P, PTE_PS, PHYS_ADDR_MASK_4K,
};

use crate::cpu::{fatal_halt, halt_forever, invlpg, maybe_qemu_shutdown, rdmsr, read_cr0, read_cr3, read_cr4, read_rsp, serial_hex, serial_str, wbinvd, write_cr0, write_cr3, write_cr4, wrmsr};
use crate::iommu::vtd_ro_page_addrs;
use crate::kpti::{
    __kpti_end, __kpti_start, IST1_GUARDED, IST2_GUARDED, IST3_GUARDED, KPTI_CLEAN_XSAVE_PAGE,
    KPTI_ENTRY_STACK, KPTI_GDT_PAGE, KPTI_IDT_PAGE, KSTACK_GUARDED, Page4K, PageTable,
};
use crate::uefi::{pe_page_rights, AcpiInfo, PeLayout};

// Phase 3b only. Exact encoding also checks identity,
// supervisor access, PS, WB, RW, XD and the pre-set A/D bits.
pub(crate) unsafe fn huge_leaves_ok(base: u64, end: u64) -> bool {
    if end <= base || end > (LOW_GIB_COUNT as u64) << 30 || (base | end) & (PAGE_SIZE_2M - 1) != 0 {
        return false;
    }
    let mut pa = base;
    while pa < end {
        let pd = (pa >> 30) as usize;
        let entry = ((pa >> 21) & 511) as usize;
        let ptr = ptr::addr_of!(PD_LOW[pd].0[entry]);
        if Some(ptr::read_volatile(ptr)) != encode_leaf_2m(pa, PageRights::ReadWrite, MemType::Wb) {
            return false;
        }
        pa += PAGE_SIZE_2M;
    }
    true
}

/// Static KPTI page-table bundle for one Ring-3 domain (11 pages = 44 KiB).
#[repr(C, align(4096))]
#[repr(C)]
struct DomainPtSet {
    pml4: PageTable,
    sup_pdpt: PageTable,
    sup_pds: [PageTable; 2],
    sup_pts: [PageTable; 4],
    usr_pdpt: PageTable,
    usr_pd: PageTable,
    usr_pt: PageTable,
    sup_pd_keys: [u64; 2],
    sup_pt_keys: [u64; 4],
    sup_pd_used: usize,
    sup_pt_used: usize,
}

impl DomainPtSet {
    const fn new() -> Self {
        Self {
            pml4: PageTable([0u64; 512]),
            sup_pdpt: PageTable([0u64; 512]),
            sup_pds: [const { PageTable([0u64; 512]) }; 2],
            sup_pts: [const { PageTable([0u64; 512]) }; 4],
            usr_pdpt: PageTable([0u64; 512]),
            usr_pd: PageTable([0u64; 512]),
            usr_pt: PageTable([0u64; 512]),
            sup_pd_keys: [u64::MAX; 2],
            sup_pt_keys: [u64::MAX; 4],
            sup_pd_used: 0,
            sup_pt_used: 0,
        }
    }
}

pub(crate) const LOW_GIB_COUNT: usize = 36; // Covers 0..36 GiB (QEMU 256M + Laptop 34.2 GiB RAM + low MMIO)
pub(crate) const PT_POOL_COUNT: usize = 32; // Split 2 MiB -> 4 KiB tables (kernel, MMIO, GOP boundaries)

// Uniform Ring-3 Domain Virtual Address Layout (PML4[1] = EXIT_VA P=0; PML4[2] = User Window)
pub const USER_CODE_VA: u64   = 0x0000_0100_0000_0000; // PT[0] U_RX
pub const USER_STACK_VA: u64  = 0x0000_0100_0000_2000; // PT[2] U_RW (PT[1] P=0 guard)
pub const USER_COL_VA: u64    = 0x0000_0100_0000_4000; // PT[4] U_RW (PT[3] P=0 guard)
pub const USER_RO_COL_VA: u64 = 0x0000_0100_0000_6000; // PT[6] U_RO (PT[5] P=0 guard)
const PTE_US_LINK: u64    = (1u64 << 0) | (1u64 << 1) | (1u64 << 2); // P | RW | US
const PTE_SUP_LINK: u64   = (1u64 << 0) | (1u64 << 1);               // P | RW (U/S=0!)


// Static 4-level kernel page tables (identity-mapped VA == PA < 512 GiB)
pub(crate) static mut PML4: PageTable = PageTable([0u64; 512]);
pub(crate) static mut PDPT: PageTable = PageTable([0u64; 512]);
pub(crate) static mut PD_LOW: [PageTable; LOW_GIB_COUNT] = [const { PageTable([0u64; 512]) }; LOW_GIB_COUNT];
pub(crate) static mut PD_FB: PageTable = PageTable([0u64; 512]);
pub(crate) static mut PT_POOL: [PageTable; PT_POOL_COUNT] = [const { PageTable([0u64; 512]) }; PT_POOL_COUNT];
pub(crate) static mut PT_POOL_USED: usize = 0;

// Per-domain KPTI page tables (Domain 1 = Healthy slots.rs; Domain 2 = 25 Hostile Attack Sandbox)
pub(crate) static mut DOM1_PT: DomainPtSet = DomainPtSet::new();
pub(crate) static mut DOM2_PT: DomainPtSet = DomainPtSet::new();
static mut V1_PT: DomainPtSet = DomainPtSet::new();

#[repr(C, align(4096))]
struct V1Pages {
    code: Page4K,
    stack: Page4K,
    ctx: Page4K,
    ro: [Page4K; 8],
    scalar: Page4K,
    rw: [Page4K; 12],
}

static mut V1: V1Pages = V1Pages {
    code: Page4K([0; 4096]),
    stack: Page4K([0; 4096]),
    ctx: Page4K([0; 4096]),
    ro: [const { Page4K([0; 4096]) }; 8],
    scalar: Page4K([0; 4096]),
    rw: [const { Page4K([0; 4096]) }; 12],
};
pub const V1_CTX_VA: u64 = USER_CODE_VA + 0x4000;
const V1_VIEW: View = View::Domain { dom: 4 };

#[repr(C)]
struct AttemptCtxV1 {
    region_ptrs: [u64; 16],
    scalar_out_ptr: u64,
}

// Dedicated 4 KiB pages for Kernel Secret + Domain 1 + Domain 2 + Isolated COL_B
pub(crate) static mut KERNEL_SECRET_PAGE: Page4K = Page4K([0xA5u8; 4096]);
pub(crate) static mut BLOCK_CODE_PAGE: Page4K = Page4K([0u8; 4096]);
pub(crate) static mut DOM1_STACK_PAGE: Page4K = Page4K([0u8; 4096]);
pub(crate) static mut COL_A_PAGE: Page4K = Page4K([0u8; 4096]);
pub(crate) static mut DOM1_RO_COL_PAGE: Page4K = Page4K([0u8; 4096]);
pub(crate) static mut DOM2_CODE_PAGE: Page4K = Page4K([0u8; 4096]);
pub(crate) static mut DOM2_STACK_PAGE: Page4K = Page4K([0u8; 4096]);
pub(crate) static mut DOM2_COL_PAGE: Page4K = Page4K([0u8; 4096]);
pub(crate) static mut DOM2_RO_COL_PAGE: Page4K = Page4K([0u8; 4096]);
pub(crate) static mut COL_B_PAGE: Page4K = Page4K([0u8; 4096]);
#[no_mangle]

pub(crate) unsafe fn get_pd_for_gib(gi: usize, fb_gi: usize) -> Option<*mut PageTable> {
    if gi < LOW_GIB_COUNT {
        Some((ptr::addr_of_mut!(PD_LOW) as *mut PageTable).add(gi))
    } else if gi == fb_gi {
        Some(ptr::addr_of_mut!(PD_FB))
    } else {
        None
    }
}

/// Ensures the 2 MiB PDE covering `phys_4k` is split into a 4 KiB PT, returning the PT pointer.
#[inline(never)]
pub(crate) unsafe fn ensure_split_pt(
    phys_4k: u64,
    fb_gi: usize,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    ioapic_base: u64,
    ecam_base: u64,
    dmar0_base: u64,
    dmar1_base: u64,
    pe: &PeLayout,
    pool: &mut PtPool,
) -> Option<*mut PageTable> {
    if phys_4k >= MAX_PHYS_ADDR {
        return None;
    }
    let gi = pdpt_index(phys_4k);
    let di = pd_index(phys_4k);
    let pd = get_pd_for_gib(gi, fb_gi)?;
    let pde_ptr = (*pd).0.as_mut_ptr().add(di);
    let cur = *pde_ptr;

    if (cur & PTE_P) != 0 && (cur & PTE_PS) == 0 {
        return Some((cur & PHYS_ADDR_MASK_4K) as *mut PageTable);
    }

    let slot = pool.alloc()?;
    if slot >= PT_POOL_COUNT {
        return None;
    }
    ptr::write_volatile(ptr::addr_of_mut!(PT_POOL_USED), pool.used());
    let pt = (ptr::addr_of_mut!(PT_POOL) as *mut PageTable).add(slot);
    let base_2m = phys_4k & !(PAGE_SIZE_2M.wrapping_sub(1));

    let mut ti = 0usize;
    while ti < 512 {
        let page_pa = base_2m.wrapping_add((ti as u64).wrapping_mul(PAGE_SIZE_4K));
        let mt = classify_page_memtype(
            page_pa,
            fb_base,
            fb_size,
            lapic_base,
            ioapic_base,
            ecam_base,
            dmar0_base,
            dmar1_base,
        );
        let rights = if mt == MemType::Wb {
            match pe_page_rights(pe, page_pa) {
                Some(r) => r,
                None => PageRights::ReadWrite,
            }
        } else {
            PageRights::ReadWrite
        };
        let pte = match encode_leaf_4k(page_pa, rights, mt) {
            Some(v) => v,
            None => return None,
        };
        *(*pt).0.as_mut_ptr().add(ti) = pte;
        ti = ti.wrapping_add(1);
    }

    let link = match encode_table_link(pt as u64) {
        Some(v) => v,
        None => return None,
    };
    *pde_ptr = link;
    Some(pt)
}

pub(crate) unsafe fn split_range_to_4k(
    start: u64,
    size: u64,
    fb_gi: usize,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    ioapic_base: u64,
    ecam_base: u64,
    dmar0_base: u64,
    dmar1_base: u64,
    pe: &PeLayout,
    pool: &mut PtPool,
) -> bool {
    if start == 0 || size == 0 {
        return true;
    }
    let end = match start.checked_add(size) {
        Some(e) => e,
        None => return false,
    };
    let mut cur = start & !(PAGE_SIZE_2M.wrapping_sub(1));
    while cur < end {
        if ensure_split_pt(
            cur,
            fb_gi,
            fb_base,
            fb_size,
            lapic_base,
            ioapic_base,
            ecam_base,
            dmar0_base,
            dmar1_base,
            pe,
            pool,
        )
        .is_none()
        {
            return false;
        }
        cur = match cur.checked_add(PAGE_SIZE_2M) {
            Some(n) => n,
            None => break,
        };
    }
    true
}

/// Looks up the live 4 KiB PTE pointer for `va` (returns None if not mapped via a 4 KiB PT).
pub(crate) unsafe fn lookup_pte_4k(va: u64) -> Option<*mut u64> {
    if va >= MAX_PHYS_ADDR {
        return None;
    }
    let pml4e = *(*ptr::addr_of!(PML4)).0.as_ptr().add(pml4_index(va));
    if (pml4e & PTE_P) == 0 {
        return None;
    }
    let pdpt = (pml4e & PHYS_ADDR_MASK_4K) as *const PageTable;
    let pdpte = *(*pdpt).0.as_ptr().add(pdpt_index(va));
    if (pdpte & PTE_P) == 0 || (pdpte & PTE_PS) != 0 {
        return None;
    }
    let pd = (pdpte & PHYS_ADDR_MASK_4K) as *const PageTable;
    let pde = *(*pd).0.as_ptr().add(pd_index(va));
    if (pde & PTE_P) == 0 || (pde & PTE_PS) != 0 {
        return None;
    }
    let pt = (pde & PHYS_ADDR_MASK_4K) as *mut PageTable;
    Some((*pt).0.as_mut_ptr().add(pt_index(va)))
}

pub(crate) unsafe fn set_4k_pte_and_invlpg(va: u64, new_pte: u64) -> bool {
    match lookup_pte_4k(va) {
        Some(ptr_pte) => {
            ptr::write_volatile(ptr_pte, new_pte);
            invlpg(va);
            true
        }
        None => false,
    }
}

/// Programs `IA32_PAT = PAT_CREATEOS_V2`, builds static 4-level page tables, audits EVERY leaf
/// with Verus-proved `ptable::audit_leaf_entry`, clears `CR4.PGE`, loads `CR3`, and locks `CR0.WP=1`.
#[inline(never)]
pub(crate) unsafe fn audit_cap_pt_critical_pages(lapic_base: u64) -> u64 {
    let mut rl = RegionList::new();
    let kpti_code_va = ptr::addr_of!(__kpti_start) as u64;
    let kpti_end_va = ptr::addr_of!(__kpti_end) as u64;
    if (kpti_code_va & 0xFFFu64) != 0 || kpti_end_va <= kpti_code_va || kpti_end_va.wrapping_sub(kpti_code_va) > 4096 {
        fatal_halt("FATAL: .kpti section misaligned or > 4096 B\n");
    }
    let kpti_pfn = kpti_code_va >> 12;
    let gdt_pfn = (ptr::addr_of!(KPTI_GDT_PAGE) as u64) >> 12;
    let idt_pfn = (ptr::addr_of!(KPTI_IDT_PAGE) as u64) >> 12;
    let entry_pfn = (ptr::addr_of!(KPTI_ENTRY_STACK) as u64) >> 12;
    let ist1_top = (ptr::addr_of!(IST1_GUARDED.stack) as u64) >> 12;
    let ist2_top = (ptr::addr_of!(IST2_GUARDED.stack) as u64) >> 12;
    let ist3_top = (ptr::addr_of!(IST3_GUARDED.stack) as u64) >> 12;
    let kstack_g = (ptr::addr_of!(KSTACK_GUARDED.guard) as u64) >> 12;
    let ist1_g = (ptr::addr_of!(IST1_GUARDED.guard) as u64) >> 12;
    let ist2_g = (ptr::addr_of!(IST2_GUARDED.guard) as u64) >> 12;
    let ist3_g = (ptr::addr_of!(IST3_GUARDED.guard) as u64) >> 12;
    let lapic_pfn = (lapic_base & !0xFFFu64) >> 12;

    if !rl.add_region(kpti_pfn, kpti_pfn.wrapping_add(1), FrameType::KptiText)
        || !rl.add_region(gdt_pfn, gdt_pfn.wrapping_add(1), FrameType::KptiRo)
        || !rl.add_region(idt_pfn, idt_pfn.wrapping_add(1), FrameType::KptiRo)
        || !rl.add_region(entry_pfn, entry_pfn.wrapping_add(1), FrameType::KptiRw)
        || !rl.add_region(ist1_top, ist1_top.wrapping_add(1), FrameType::KptiRw)
        || !rl.add_region(ist2_top, ist2_top.wrapping_add(1), FrameType::KptiRw)
        || !rl.add_region(ist3_top, ist3_top.wrapping_add(1), FrameType::KptiRw)
        || !rl.add_region(lapic_pfn, lapic_pfn.wrapping_add(1), FrameType::Mmio)
    {
        fatal_halt("FATAL: cap_pt RegionList insert failed\n");
    }

    let check_pfns: [u64; 12] = [
        kpti_pfn, gdt_pfn, idt_pfn, entry_pfn, ist1_top, ist2_top, ist3_top,
        kstack_g, ist1_g, ist2_g, ist3_g, lapic_pfn,
    ];
    let mut i = 0usize;
    while i < 12 {
        let pfn = *check_pfns.as_ptr().add(i);
        let pte = match lookup_pte_4k(pfn << 12) {
            Some(p) => ptr::read_volatile(p),
            None => fatal_halt("FATAL: cap_pt critical page missing 4K PTE\n"),
        };
        if !audit_pte_for_view(&rl, View::Kernel, pfn, pte) {
            fatal_halt("FATAL: cap_pt::audit_pte_for_view rejected critical kernel PTE\n");
        }
        i = i.wrapping_add(1);
    }
    12
}

#[inline(never)]
pub(crate) unsafe fn setup_m2b_paging_and_pat(
    pe: &PeLayout,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    acpi: &AcpiInfo,
    pool: &mut PtPool,
) -> (u64, u64, u64) {
    // 1. Program IA32_PAT (PAT0=WB, PAT1=WC, PAT3=UC) per Intel SDM Vol 3A §12.12.4:
    //    IF=0, wbinvd -> CR0.CD=1,NW=0 -> wbinvd -> flush TLBs -> wrmsr(PAT) -> wbinvd -> flush TLBs -> CR0.CD=0,NW=0
    let cr0_saved = read_cr0();
    let cr4_no_pge_pre = read_cr4() & !(1u64 << 7);
    write_cr4(cr4_no_pge_pre);
    let cur_cr3 = read_cr3();
    wbinvd();
    write_cr0((cr0_saved | (1u64 << 30)) & !(1u64 << 29));
    wbinvd();
    write_cr3(cur_cr3);
    wrmsr(0x277, PAT_CREATEOS_V2);
    wbinvd();
    write_cr3(cur_cr3);
    write_cr0(cr0_saved & !((1u64 << 30) | (1u64 << 29)));
    wbinvd();
    let pat_rb = rdmsr(0x277);
    if pat_rb != PAT_CREATEOS_V2 {
        serial_str("FATAL: IA32_PAT readback mismatch got=");
        serial_hex(pat_rb);
        serial_str("\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    // 2. Wire PML4[0] -> PDPT, PDPT[0..36] -> PD_LOW[0..36], and optional PDPT[fb_gi] -> PD_FB
    let pml4_ptr = ptr::addr_of_mut!(PML4);
    let pdpt_ptr = ptr::addr_of_mut!(PDPT);
    let fb_gi = if fb_base != 0 && fb_size != 0 && fb_base < MAX_PHYS_ADDR {
        pdpt_index(fb_base)
    } else {
        usize::MAX
    };

    *(*pml4_ptr).0.as_mut_ptr().add(0) = match encode_table_link(pdpt_ptr as u64) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_table_link(PDPT) failed\n"),
    };

    // Populate 0..36 GiB with 2 MiB leaves (WB for RAM, UC for full 2 MiB ECAM chunks, WC for full 2 MiB FB chunks)
    let mut gi = 0usize;
    while gi < LOW_GIB_COUNT {
        let pd = (ptr::addr_of_mut!(PD_LOW) as *mut PageTable).add(gi);
        *(*pdpt_ptr).0.as_mut_ptr().add(gi) = match encode_table_link(pd as u64) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_table_link(PD_LOW) failed\n"),
        };
        let mut di = 0usize;
        while di < 512 {
            let pa_2m = ((gi as u64) << 30).wrapping_add((di as u64) << 21);
            let mt = if acpi.ecam_base != 0
                && pa_2m >= acpi.ecam_base
                && pa_2m < acpi.ecam_base.wrapping_add(ECAM_SIZE_256M)
            {
                MemType::Uc
            } else if fb_base != 0
                && fb_size != 0
                && pa_2m >= fb_base
                && pa_2m.wrapping_add(PAGE_SIZE_2M) <= fb_base.wrapping_add(fb_size)
            {
                MemType::Wc
            } else {
                MemType::Wb
            };
            *(*pd).0.as_mut_ptr().add(di) = match encode_leaf_2m(pa_2m, PageRights::ReadWrite, mt) {
                Some(v) => v,
                None => fatal_halt("FATAL: encode_leaf_2m(PD_LOW) failed\n"),
            };
            di = di.wrapping_add(1);
        }
        gi = gi.wrapping_add(1);
    }

    // If GOP framebuffer sits >= 36 GiB (e.g., MSI Stealth 16 at 256 GiB = 0x40_0000_0000), map its 1 GiB slot!
    if fb_gi != usize::MAX && fb_gi >= LOW_GIB_COUNT && fb_gi < 512 {
        let pd_fb = ptr::addr_of_mut!(PD_FB);
        *(*pdpt_ptr).0.as_mut_ptr().add(fb_gi) = match encode_table_link(pd_fb as u64) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_table_link(PD_FB) failed\n"),
        };
        let mut di = 0usize;
        while di < 512 {
            let pa_2m = ((fb_gi as u64) << 30).wrapping_add((di as u64) << 21);
            let e = if pa_2m >= fb_base
                && pa_2m.wrapping_add(PAGE_SIZE_2M) <= fb_base.wrapping_add(fb_size)
            {
                match encode_leaf_2m(pa_2m, PageRights::ReadWrite, MemType::Wc) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: encode_leaf_2m(PD_FB WC) failed\n"),
                }
            } else {
                match encode_leaf_2m(pa_2m, PageRights::Unmapped, MemType::Wb) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: encode_leaf_2m(PD_FB 0) failed\n"),
                }
            };
            *(*pd_fb).0.as_mut_ptr().add(di) = e;
            di = di.wrapping_add(1);
        }
    }

    // 3. Split fine-grained regions into 4 KiB PTs:
    //    - Our kernel PE image (enforces true RX on .text, RO on .rdata/.pdata, RW on .data/.bss)
    //    - MMIO pages (LAPIC, IOAPIC, DMAR0, DMAR1) -> UC
    //    - GOP framebuffer start & end boundary 2 MiB regions -> exact WC 4 KiB pages
    if !split_range_to_4k(
        pe.image_base,
        pe.image_end.wrapping_sub(pe.image_base),
        fb_gi,
        fb_base,
        fb_size,
        lapic_base,
        acpi.ioapic_base,
        acpi.ecam_base,
        acpi.dmar0_base,
        acpi.dmar1_base,
        pe,
        pool,
    ) {
        serial_str("FATAL: failed to split kernel PE image into 4 KiB PTs\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    let mmio_pages = [lapic_base, acpi.ioapic_base, acpi.dmar0_base, acpi.dmar1_base];
    let mut mi = 0usize;
    while mi < 4 {
        let mpa = *mmio_pages.as_ptr().add(mi);
        if mpa != 0 {
            if !split_range_to_4k(
                mpa & !0xFFFu64,
                PAGE_SIZE_4K,
                fb_gi,
                fb_base,
                fb_size,
                lapic_base,
                acpi.ioapic_base,
                acpi.ecam_base,
                acpi.dmar0_base,
                acpi.dmar1_base,
                pe,
                pool,
            ) {
                serial_str("FATAL: failed to split MMIO page into 4 KiB PT\n");
                maybe_qemu_shutdown();
                halt_forever();
            }
        }
        mi = mi.wrapping_add(1);
    }

    // Phase 0 H3 hardware fix: map TCG TPM 2.0 CRB MMIO locality pages 0..4
    // (`0xFED4_0000..0xFED4_5000`) explicitly as uncached (`MemType::Uc`, `XD=1`, `RW`)
    // BEFORE Step 5's Verus `ptable::audit_leaf_entry` sweep (0 extra PT_POOL slots
    // whenever `ioapic_base` already split `[0xFEC0_0000..0xFEE0_0000)`!).
    const TPM2_MMIO_BASE: u64 = 0xFED4_0000;
    if !split_range_to_4k(
        TPM2_MMIO_BASE,
        5 * PAGE_SIZE_4K,
        fb_gi,
        fb_base,
        fb_size,
        lapic_base,
        acpi.ioapic_base,
        acpi.ecam_base,
        acpi.dmar0_base,
        acpi.dmar1_base,
        pe,
        pool,
    ) {
        fatal_halt("FATAL: failed to split TPM2 MMIO 0xFED4_0000 into 4 KiB PT\n");
    }
    let mut loc = 0u64;
    while loc < 5 {
        let pa = TPM2_MMIO_BASE.wrapping_add(loc.wrapping_mul(PAGE_SIZE_4K));
        let uc_pte = match encode_leaf_4k(pa, PageRights::ReadWrite, MemType::Uc) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(TPM2 MMIO UC) failed\n"),
        };
        match lookup_pte_4k(pa) {
            Some(p) => ptr::write_volatile(p, uc_pte),
            None => fatal_halt("FATAL: TPM2 MMIO page missing 4 KiB PTE\n"),
        }
        loc = loc.wrapping_add(1);
    }

    if fb_base != 0 && fb_size != 0 && fb_base < MAX_PHYS_ADDR {
        let fb_end = fb_base.wrapping_add(fb_size);
        let start_unaligned = (fb_base & (PAGE_SIZE_2M - 1)) != 0 || fb_size < PAGE_SIZE_2M;
        let end_unaligned = (fb_end & (PAGE_SIZE_2M - 1)) != 0;
        if start_unaligned {
            if !split_range_to_4k(
                fb_base,
                PAGE_SIZE_4K,
                fb_gi,
                fb_base,
                fb_size,
                lapic_base,
                acpi.ioapic_base,
                acpi.ecam_base,
                acpi.dmar0_base,
                acpi.dmar1_base,
                pe,
                pool,
            ) {
                serial_str("FATAL: failed to split GOP start boundary\n");
                maybe_qemu_shutdown();
                halt_forever();
            }
            if fb_gi != usize::MAX && fb_gi >= LOW_GIB_COUNT {
                // Unmap any unbacked prefix `[align_down_2m(fb_base), align_down_4k(fb_base))` in high PD_FB (P=0)
                let mut pre_va = fb_base & !(PAGE_SIZE_2M - 1);
                let pre_end = fb_base & !0xFFFu64;
                while pre_va < pre_end {
                    if let Some(p) = lookup_pte_4k(pre_va) {
                        ptr::write_volatile(p, 0);
                    }
                    pre_va = pre_va.wrapping_add(PAGE_SIZE_4K);
                }
            }
        }
        if end_unaligned {
            let last_page = fb_end.wrapping_sub(1) & !0xFFFu64;
            if !split_range_to_4k(
                last_page,
                PAGE_SIZE_4K,
                fb_gi,
                fb_base,
                fb_size,
                lapic_base,
                acpi.ioapic_base,
                acpi.ecam_base,
                acpi.dmar0_base,
                acpi.dmar1_base,
                pe,
                pool,
            ) {
                serial_str("FATAL: failed to split GOP end boundary\n");
                maybe_qemu_shutdown();
                halt_forever();
            }
            // LOW-4: Unmap the unbacked tail `[align_up_4k(fb_end), align_up_2m(fb_end))` (P=0)
            let mut tail_va = last_page.wrapping_add(PAGE_SIZE_4K);
            let tail_end = (fb_end.wrapping_add(PAGE_SIZE_2M - 1)) & !(PAGE_SIZE_2M - 1);
            while tail_va < tail_end {
                if let Some(p) = lookup_pte_4k(tail_va) {
                    ptr::write_volatile(p, 0);
                }
                tail_va = tail_va.wrapping_add(PAGE_SIZE_4K);
            }
        }
    }

    // M3: Unmap physical page 0 (0x0000..0x1000, P=0) so any kernel NULL deref immediately #PFs!
    match ensure_split_pt(0, fb_gi, fb_base, fb_size, lapic_base, acpi.ioapic_base, acpi.ecam_base, acpi.dmar0_base, acpi.dmar1_base, pe, pool) {
        Some(pt0) => ptr::write_volatile((*pt0).0.as_mut_ptr().add(0), 0),
        None => fatal_halt("FATAL: failed to split NULL guard page 0\n"),
    }
    // 4. Unmap the 4 KiB guard pages directly below KSTACK + IST1..3 stacks (P=0!)
    let stack_guards = [
        ptr::addr_of!(KSTACK_GUARDED.guard) as u64,
        ptr::addr_of!(IST1_GUARDED.guard) as u64,
        ptr::addr_of!(IST2_GUARDED.guard) as u64,
        ptr::addr_of!(IST3_GUARDED.guard) as u64,
    ];
    let mut ig = 0usize;
    while ig < 4 {
        let gva = *stack_guards.as_ptr().add(ig);
        let unmapped = match encode_leaf_4k(gva, PageRights::Unmapped, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(guard) failed\n"),
        };
        match lookup_pte_4k(gva) {
            Some(p) => ptr::write_volatile(p, unmapped),
            None => fatal_halt("FATAL: stack guard page missing 4 KiB PTE\n"),
        }
        ig = ig.wrapping_add(1);
    }

    // 4b. Seal dedicated 4 KiB KPTI GDT/TSS/CR3 and IDT pages as S_RO (Read-Only, XD=1)!
    let ro_tables = [ptr::addr_of!(KPTI_GDT_PAGE) as u64, ptr::addr_of!(KPTI_IDT_PAGE) as u64];
    let mut rt = 0usize;
    while rt < 2 {
        let tva = *ro_tables.as_ptr().add(rt);
        let ro_pte = match encode_leaf_4k(tva, PageRights::ReadOnly, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(GDT/IDT S_RO) failed\n"),
        };
        match lookup_pte_4k(tva) {
            Some(p) => ptr::write_volatile(p, ro_pte),
            None => fatal_halt("FATAL: GDT/IDT page missing 4 KiB PTE\n"),
        }
        rt = rt.wrapping_add(1);
    }

    // 4c. Cross-audit critical sealed pages against Verus-proved cap_pt::RegionList!
    let cap_audited = audit_cap_pt_critical_pages(lapic_base);

    // Verify dedicated Hardware-Wall pages each have 4 KiB PTEs
    let block_phys = ptr::addr_of!(BLOCK_CODE_PAGE) as u64;
    let col_a_phys = ptr::addr_of!(COL_A_PAGE) as u64;
    let col_b_phys = ptr::addr_of!(COL_B_PAGE) as u64;
    if lookup_pte_4k(block_phys).is_none()
        || lookup_pte_4k(col_a_phys).is_none()
        || lookup_pte_4k(col_b_phys).is_none()
    {
        serial_str("FATAL: Hardware-Wall 4 KiB pages missing 4 KiB PTEs\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    // 5. Full Pre-CR3 Verus-Proved Audit of EVERY leaf entry (2 MiB + 4 KiB)
    let mut audited_leaves = 0u64;
    let mut g = 0usize;
    while g < 512 {
        let pdpte = *(*pdpt_ptr).0.as_ptr().add(g);
        if (pdpte & PTE_P) != 0 {
            let pd = (pdpte & PHYS_ADDR_MASK_4K) as *const PageTable;
            let mut d = 0usize;
            while d < 512 {
                let pde = *(*pd).0.as_ptr().add(d);
                if (pde & PTE_P) != 0 {
                    let base_2m = ((g as u64) << 30).wrapping_add((d as u64) << 21);
                    if (pde & PTE_PS) != 0 {
                        if !audit_leaf_entry(base_2m, true, pde) {
                            serial_str("FATAL: 2M leaf failed Verus audit_leaf_entry\n");
                            maybe_qemu_shutdown();
                            halt_forever();
                        }
                        audited_leaves = audited_leaves.wrapping_add(1);
                    } else {
                        let pt = (pde & PHYS_ADDR_MASK_4K) as *const PageTable;
                        let mut t = 0usize;
                        while t < 512 {
                            let pte = *(*pt).0.as_ptr().add(t);
                            let expected_4k = base_2m.wrapping_add((t as u64) << 12);
                            if !audit_leaf_entry(expected_4k, false, pte) {
                                serial_str("FATAL: 4K leaf failed Verus audit_leaf_entry\n");
                                maybe_qemu_shutdown();
                                halt_forever();
                            }
                            audited_leaves = audited_leaves.wrapping_add(1);
                            t = t.wrapping_add(1);
                        }
                    }
                }
                d = d.wrapping_add(1);
            }
        }
        g = g.wrapping_add(1);
    }

    // 6. Verify active stack is inside 0..LOW_GIB_COUNT before CR3 switch (L6)
    let cur_rsp = read_rsp();
    if cur_rsp >= ((LOW_GIB_COUNT as u64) << 30) {
        serial_str("FATAL: UEFI stack above static 0..36 GiB identity map rsp=");
        serial_hex(cur_rsp);
        serial_str("\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
    // Clear CR4.PGE -> Load CR3 -> Lock & Verify CR0.WP=1 and EFER.NXE=1
    let cr4_no_pge = read_cr4() & !(1u64 << 7);
    write_cr4(cr4_no_pge);
    let pml4_phys = pml4_ptr as u64;
    (*ptr::addr_of_mut!(KPTI_GDT_PAGE)).kernel_cr3 = pml4_phys;
    write_cr3(pml4_phys);
    let cr0_wp = read_cr0() | (1u64 << 16);
    write_cr0(cr0_wp);
    let cr0_rb = read_cr0();
    let efer_rb = rdmsr(0xC000_0080);
    if (cr0_rb & (1u64 << 16)) == 0 || (efer_rb & (1u64 << 11)) == 0 {
        serial_str("FATAL: CR0.WP or EFER.NXE not locked after CR3 switch\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    (audited_leaves, ptr::read_volatile(ptr::addr_of!(PT_POOL_USED)) as u64, cap_audited)
}


pub(crate) unsafe fn lookup_pte_in_pml4(pml4: *const PageTable, va: u64) -> u64 {
    let pml4e = *(*pml4).0.as_ptr().add(pml4_index(va));
    if (pml4e & PTE_P) == 0 {
        return 0;
    }
    let pdpt = (pml4e & PHYS_ADDR_MASK_4K) as *const PageTable;
    let pdpte = *(*pdpt).0.as_ptr().add(pdpt_index(va));
    if (pdpte & PTE_P) == 0 || (pdpte & PTE_PS) != 0 {
        return 0;
    }
    let pd = (pdpte & PHYS_ADDR_MASK_4K) as *const PageTable;
    let pde = *(*pd).0.as_ptr().add(pd_index(va));
    if (pde & PTE_P) == 0 || (pde & PTE_PS) != 0 {
        return 0;
    }
    let pt = (pde & PHYS_ADDR_MASK_4K) as *const PageTable;
    *(*pt).0.as_ptr().add(pt_index(va))
}

#[inline(never)]
pub(crate) unsafe fn map_kpti_sup_page(d: *mut DomainPtSet, pa: u64, leaf_pte: u64) {
    let p4_i = pml4_index(pa);
    if p4_i != 0 {
        fatal_halt("FATAL: KPTI supervisor page outside PML4[0]\n");
    }
    let pdpt_i = pdpt_index(pa);
    let pd_i = pd_index(pa);
    let pt_i = pt_index(pa);

    let pdpt_addr = ptr::addr_of_mut!((*d).sup_pdpt) as u64;
    *(*d).pml4.0.as_mut_ptr().add(0) = pdpt_addr | PTE_SUP_LINK;

    let mut pd_slot = usize::MAX;
    let mut i = 0usize;
    while i < (*d).sup_pd_used {
        if *(*d).sup_pd_keys.as_ptr().add(i) == pdpt_i as u64 {
            pd_slot = i;
            break;
        }
        i = i.wrapping_add(1);
    }
    if pd_slot == usize::MAX {
        if (*d).sup_pd_used >= 2 {
            fatal_halt("FATAL: DomainPtSet sup_pds exhausted\n");
        }
        pd_slot = (*d).sup_pd_used;
        (*d).sup_pd_used = pd_slot.wrapping_add(1);
        *(*d).sup_pd_keys.as_mut_ptr().add(pd_slot) = pdpt_i as u64;
    }
    let pd_ptr = (*d).sup_pds.as_mut_ptr().add(pd_slot);
    *(*d).sup_pdpt.0.as_mut_ptr().add(pdpt_i) = (pd_ptr as u64) | PTE_SUP_LINK;

    let pt_key = ((pdpt_i as u64) << 9) | (pd_i as u64);
    let mut pt_slot = usize::MAX;
    let mut j = 0usize;
    while j < (*d).sup_pt_used {
        if *(*d).sup_pt_keys.as_ptr().add(j) == pt_key {
            pt_slot = j;
            break;
        }
        j = j.wrapping_add(1);
    }
    if pt_slot == usize::MAX {
        if (*d).sup_pt_used >= 4 {
            fatal_halt("FATAL: DomainPtSet sup_pts exhausted\n");
        }
        pt_slot = (*d).sup_pt_used;
        (*d).sup_pt_used = pt_slot.wrapping_add(1);
        *(*d).sup_pt_keys.as_mut_ptr().add(pt_slot) = pt_key;
    }
    let pt_ptr = (*d).sup_pts.as_mut_ptr().add(pt_slot);
    *(*pd_ptr).0.as_mut_ptr().add(pd_i) = (pt_ptr as u64) | PTE_SUP_LINK;
    *(*pt_ptr).0.as_mut_ptr().add(pt_i) = leaf_pte;
}

#[inline(never)]
unsafe fn populate_domain_region_list(rl: &mut RegionList, lapic_base: u64, dom2_reads_col_a: bool,
    v1_counts: Option<(usize, usize)>) {
    let col_a_readers = if dom2_reads_col_a { 1u64 << 2 } else { 0u64 };
    let entries: [(u64, FrameType); 18] = [
        ((ptr::addr_of!(__kpti_start) as u64) >> 12, FrameType::KptiText),
        ((ptr::addr_of!(KPTI_GDT_PAGE) as u64) >> 12, FrameType::KptiRo),
        ((ptr::addr_of!(KPTI_IDT_PAGE) as u64) >> 12, FrameType::KptiRo),
        ((ptr::addr_of!(KPTI_ENTRY_STACK) as u64) >> 12, FrameType::KptiRw),
        ((ptr::addr_of!(IST1_GUARDED.stack) as u64) >> 12, FrameType::KptiRw),
        ((ptr::addr_of!(IST2_GUARDED.stack) as u64) >> 12, FrameType::KptiRw),
        ((ptr::addr_of!(IST3_GUARDED.stack) as u64) >> 12, FrameType::KptiRw),
        ((ptr::addr_of!(BLOCK_CODE_PAGE) as u64) >> 12, FrameType::UserCode { dom: 1 }),
        ((ptr::addr_of!(DOM1_STACK_PAGE) as u64) >> 12, FrameType::UserStack { dom: 1 }),
        ((ptr::addr_of!(COL_A_PAGE) as u64) >> 12, FrameType::Column { owner: 1, readers_mask: col_a_readers }),
        ((ptr::addr_of!(DOM1_RO_COL_PAGE) as u64) >> 12, FrameType::Column { owner: MAX_DOMAINS, readers_mask: 1u64 << 1 }),
        ((ptr::addr_of!(DOM2_CODE_PAGE) as u64) >> 12, FrameType::UserCode { dom: 2 }),
        ((ptr::addr_of!(DOM2_STACK_PAGE) as u64) >> 12, FrameType::UserStack { dom: 2 }),
        ((ptr::addr_of!(DOM2_COL_PAGE) as u64) >> 12, FrameType::Column { owner: 2, readers_mask: 0 }),
        ((ptr::addr_of!(DOM2_RO_COL_PAGE) as u64) >> 12, FrameType::Column { owner: MAX_DOMAINS, readers_mask: 1u64 << 2 }),
        ((ptr::addr_of!(KERNEL_SECRET_PAGE) as u64) >> 12, FrameType::KData),
        ((ptr::addr_of!(COL_B_PAGE) as u64) >> 12, FrameType::Column { owner: 3, readers_mask: 0 }),
        ((lapic_base & !0xFFFu64) >> 12, FrameType::Mmio),
    ];
    let mut idx = 0usize;
    while idx < 18 {
        let (pfn, ft) = *entries.as_ptr().add(idx);
        if !rl.add_region(pfn, pfn.wrapping_add(1), ft) {
            fatal_halt("FATAL: cap_pt domain RegionList insert failed\n");
        }
        idx = idx.wrapping_add(1);
    }
    // RT4-01: Register all 11 contiguous #[repr(C)] PageTable frames of DOM1_PT and DOM2_PT as
    // FrameType::PageTable (2 RegionList entries -> 20/32 total) so `audit_domain_pml4_exhaustive`
    // verifies every traversed PML4/PDPT/PD/PT frame against `rl`!
    let d1_pt_base = (ptr::addr_of!(DOM1_PT.pml4) as u64) >> 12;
    let d1_pt_last = (ptr::addr_of!(DOM1_PT.usr_pt) as u64) >> 12;
    let d2_pt_base = (ptr::addr_of!(DOM2_PT.pml4) as u64) >> 12;
    let d2_pt_last = (ptr::addr_of!(DOM2_PT.usr_pt) as u64) >> 12;
    if d1_pt_last != d1_pt_base.wrapping_add(10) || d2_pt_last != d2_pt_base.wrapping_add(10) {
        fatal_halt("FATAL: DomainPtSet PageTable layout non-contiguous\n");
    }
    if !rl.add_region(d1_pt_base, d1_pt_base.wrapping_add(11), FrameType::PageTable)
        || !rl.add_region(d2_pt_base, d2_pt_base.wrapping_add(11), FrameType::PageTable)
    {
        fatal_halt("FATAL: cap_pt domain PageTable RegionList insert failed\n");
    }
    let b = ptr::addr_of!(V1.code) as u64 >> 12;
    let t = ptr::addr_of!(V1_PT.pml4) as u64 >> 12;
    // For the active V1 view classify exactly the granted prefix of each
    // pool. Spare frames must not acquire even hypothetical user rights.
    let (ro, rw) = v1_counts.unwrap_or((8, 12));
    if b < beat_pub::KERNEL_RESERVED_TOP_PFN || t < beat_pub::KERNEL_RESERVED_TOP_PFN
        || core::mem::size_of::<V1Pages>() != 24 * 4096
        || ptr::addr_of!(V1.stack) as u64 != (b+1)<<12
        || ptr::addr_of!(V1.ctx) as u64 != (b+2)<<12
        || ptr::addr_of!(V1.ro) as u64 != (b+3)<<12
        || ptr::addr_of!(V1.scalar) as u64 != (b+11)<<12
        || ptr::addr_of!(V1.rw) as u64 != (b+12)<<12
        || ptr::addr_of!(V1_PT.usr_pt) as u64 != (t+10)<<12
        || !rl.add_region(b, b+1, FrameType::UserCode { dom: 4 })
        || !rl.add_region(b+1, b+2, FrameType::UserStack { dom: 4 })
        || !rl.add_region(b+2, b+3+ro as u64, FrameType::Column { owner: MAX_DOMAINS, readers_mask: 1<<4 })
        || !rl.add_region(b+11, b+12+rw as u64, FrameType::Column { owner: 4, readers_mask: 1<<4 })
        || !rl.add_region(t, t+11, FrameType::PageTable)
    {
        fatal_halt("FATAL: V1 physical layout or RegionList (25/32)\n");
    }
}

/// Exhaustive 4-level domain PML4 sweep (ALL 512 entries at every reachable level!), exact
/// link-flag verification, NO huge pages (PS=0), NO duplicate PFNs (eliminating writable aliases),
/// exact 11 leaves (7 KPTI supervisor + 4 user), and negative checks on forbidden frames.
#[inline(never)]
unsafe fn audit_domain_pml4_exhaustive(
    pml4_c: *const PageTable,
    view: View,
    rl: &RegionList,
    neg_addrs: &[u64; 4],
    fb_base: u64,
) -> u64 {
    let neg = [neg_addrs[0], neg_addrs[1], neg_addrs[2], neg_addrs[3], 0, 0];
    audit_domain_pml4_exhaustive_n(pml4_c, view, rl, &neg, fb_base, 11)
}

#[inline(never)]
unsafe fn audit_domain_pml4_exhaustive_n(
    pml4_c: *const PageTable, view: View, rl: &RegionList, neg_addrs: &[u64; 6],
    fb_base: u64, expected_leaves: usize,
) -> u64 {
    let mut audited = 0u64;
    let mut seen_pfns = [0u64; 32];
    let mut seen_cnt = 0usize;
    let mut table_pfns = [0u64; 32];
    let mut table_cnt = 0usize;
    let pml4_pfn = (pml4_c as u64) >> 12;
    if pml4_pfn >= cap_pt::MAX_PFN_39 {
        fatal_halt("FATAL: domain PML4 root PFN out of 39-bit bounds\n");
    }
    table_pfns[0] = pml4_pfn;
    table_cnt = 1;
    let mut i4 = 0usize;
    while i4 < 512 {
        let e4 = ptr::read_volatile((*pml4_c).0.as_ptr().add(i4));
        if e4 != 0 {
            let is_user_tree = i4 == 2;
            let exp_link = if is_user_tree { PTE_US_LINK } else { PTE_SUP_LINK };
            // Hardware page-table walker sets bit 5 (Accessed) on live PML4/PDPT/PD links;
            // every other flag bit (P, RW, US, PWT, PCD, PS, G, NX, reserved) is checked bit-for-bit.
            let link_mask = !(PHYS_ADDR_MASK_4K | (1u64 << 5));
            if (i4 != 0 && i4 != 2) || (e4 & link_mask) != exp_link {
                fatal_halt("FATAL: cap_pt exhaustive sweep rejected PML4 link\n");
            }
            let pdpt_pfn = (e4 & PHYS_ADDR_MASK_4K) >> 12;
            if pdpt_pfn >= cap_pt::MAX_PFN_39 || table_cnt >= table_pfns.len() {
                fatal_halt("FATAL: domain PDPT PFN out of bounds or table overflow\n");
            }
            *table_pfns.as_mut_ptr().add(table_cnt) = pdpt_pfn;
            table_cnt = table_cnt.wrapping_add(1);
            let pdpt_p = (e4 & PHYS_ADDR_MASK_4K) as *const PageTable;
            let mut pdpt_has_child = false;
            let mut i3 = 0usize;
            while i3 < 512 {
                let e3 = ptr::read_volatile((*pdpt_p).0.as_ptr().add(i3));
                if e3 != 0 {
                    pdpt_has_child = true;
                    if (e3 & link_mask) != exp_link || (e3 & PTE_PS) != 0 {
                        fatal_halt("FATAL: cap_pt exhaustive sweep rejected PDPT link\n");
                    }
                    let pd_pfn = (e3 & PHYS_ADDR_MASK_4K) >> 12;
                    if pd_pfn >= cap_pt::MAX_PFN_39 || table_cnt >= table_pfns.len() {
                        fatal_halt("FATAL: domain PD PFN out of bounds or table overflow\n");
                    }
                    *table_pfns.as_mut_ptr().add(table_cnt) = pd_pfn;
                    table_cnt = table_cnt.wrapping_add(1);
                    let pd_p = (e3 & PHYS_ADDR_MASK_4K) as *const PageTable;
                    let mut pd_has_child = false;
                    let mut i2 = 0usize;
                    while i2 < 512 {
                        let e2 = ptr::read_volatile((*pd_p).0.as_ptr().add(i2));
                        if e2 != 0 {
                            pd_has_child = true;
                            if (e2 & link_mask) != exp_link || (e2 & PTE_PS) != 0 {
                                fatal_halt("FATAL: cap_pt exhaustive sweep rejected PD link\n");
                            }
                            let pt_pfn = (e2 & PHYS_ADDR_MASK_4K) >> 12;
                            if pt_pfn >= cap_pt::MAX_PFN_39 || table_cnt >= table_pfns.len() {
                                fatal_halt("FATAL: domain PT PFN out of bounds or table overflow\n");
                            }
                            *table_pfns.as_mut_ptr().add(table_cnt) = pt_pfn;
                            table_cnt = table_cnt.wrapping_add(1);
                            let pt_p = (e2 & PHYS_ADDR_MASK_4K) as *const PageTable;
                            let mut pt_has_leaf = false;
                            let mut i1 = 0usize;
                            while i1 < 512 {
                                let pte = ptr::read_volatile((*pt_p).0.as_ptr().add(i1));
                                if pte != 0 {
                                    pt_has_leaf = true;
                                    let pfn = (pte & PHYS_ADDR_MASK_4K) >> 12;
                                    if !audit_pte_for_view(rl, view, pfn, pte) {
                                        fatal_halt("FATAL: cap_pt exhaustive sweep rejected leaf PTE\n");
                                    }
                                    let mut dup = 0usize;
                                    while dup < seen_cnt {
                                        if *seen_pfns.as_ptr().add(dup) == pfn {
                                            fatal_halt("FATAL: duplicate PFN aliased inside domain CR3\n");
                                        }
                                        dup = dup.wrapping_add(1);
                                    }
                                    if seen_cnt >= seen_pfns.len() {
                                        fatal_halt("FATAL: unexpected extra leaf in domain CR3\n");
                                    }
                                    *seen_pfns.as_mut_ptr().add(seen_cnt) = pfn;
                                    seen_cnt = seen_cnt.wrapping_add(1);
                                    audited = audited.wrapping_add(1);
                                }
                                i1 = i1.wrapping_add(1);
                            }
                            if !pt_has_leaf {
                                fatal_halt("FATAL: empty present PT frame in domain CR3\n");
                            }
                        }
                        i2 = i2.wrapping_add(1);
                    }
                    if !pd_has_child {
                        fatal_halt("FATAL: empty present PD frame in domain CR3\n");
                    }
                }
                i3 = i3.wrapping_add(1);
            }
            if !pdpt_has_child {
                fatal_halt("FATAL: empty present PDPT frame in domain CR3\n");
            }
        }
        i4 = i4.wrapping_add(1);
    }
    if seen_cnt != expected_leaves {
        fatal_halt("FATAL: domain CR3 leaf count mismatch\n");
    }
    // RT4-01: Verify every traversed intermediate table PFN is a registered FrameType::PageTable
    // AND pairwise distinct (closing intermediate-to-intermediate aliasing and stray-frame links!)
    let mut ta = 0usize;
    while ta < table_cnt {
        let tp = *table_pfns.as_ptr().add(ta);
        if rl.lookup(tp) != FrameType::PageTable {
            fatal_halt("FATAL: domain CR3 intermediate frame is not registered FrameType::PageTable\n");
        }
        let mut tb = ta.wrapping_add(1);
        while tb < table_cnt {
            if tp == *table_pfns.as_ptr().add(tb) {
                fatal_halt("FATAL: duplicate intermediate page-table PFN aliased in domain CR3\n");
            }
            tb = tb.wrapping_add(1);
        }
        ta = ta.wrapping_add(1);
    }
    // Verify zero aliasing between any leaf PFN and any intermediate page-table PFN (PML4/PDPT/PD/PT)
    let mut li = 0usize;
    while li < seen_cnt {
        let lp = *seen_pfns.as_ptr().add(li);
        let mut ti = 0usize;
        while ti < table_cnt {
            if lp == *table_pfns.as_ptr().add(ti) {
                fatal_halt("FATAL: domain leaf PFN aliases an intermediate page-table PFN\n");
            }
            ti = ti.wrapping_add(1);
        }
        li = li.wrapping_add(1);
    }
    let mut n = 0usize;
    while n < if view == V1_VIEW { 6 } else { 4 } {
        let pa = *neg_addrs.as_ptr().add(n);
        let got = lookup_pte_in_pml4(pml4_c, pa);
        if got != 0 || !audit_pte_for_view(rl, view, pa >> 12, got) {
            fatal_halt("FATAL: forbidden frame leaked into domain CR3\n");
        }
        audited = audited.wrapping_add(1);
        n = n.wrapping_add(1);
    }
    if lookup_pte_in_pml4(pml4_c, RING3_EXIT_GUARD_VA) != 0
        || (fb_base != 0 && lookup_pte_in_pml4(pml4_c, fb_base) != 0)
    {
        fatal_halt("FATAL: EXIT_VA or GOP FB leaked into domain CR3\n");
    }
    audited
}

#[inline(never)]
pub(crate) unsafe fn build_and_audit_kpti_domains(lapic_base: u64, fb_base: u64) -> (u64, u64, u64, u64, u64) {
    let kpti_code_pa = ptr::addr_of!(__kpti_start) as u64;
    let gdt_pa = ptr::addr_of!(KPTI_GDT_PAGE) as u64;
    let idt_pa = ptr::addr_of!(KPTI_IDT_PAGE) as u64;
    let entry_pa = ptr::addr_of!(KPTI_ENTRY_STACK) as u64;
    let ist1_pa = ptr::addr_of!(IST1_GUARDED.stack) as u64;
    let ist2_pa = ptr::addr_of!(IST2_GUARDED.stack) as u64;
    let ist3_pa = ptr::addr_of!(IST3_GUARDED.stack) as u64;

    let d1_code_pa = ptr::addr_of!(BLOCK_CODE_PAGE) as u64;
    let d1_stk_pa = ptr::addr_of!(DOM1_STACK_PAGE) as u64;
    let d1_col_pa = ptr::addr_of!(COL_A_PAGE) as u64;
    let d1_ro_pa = ptr::addr_of!(DOM1_RO_COL_PAGE) as u64;

    let d2_code_pa = ptr::addr_of!(DOM2_CODE_PAGE) as u64;
    let d2_stk_pa = ptr::addr_of!(DOM2_STACK_PAGE) as u64;
    let d2_col_pa = ptr::addr_of!(DOM2_COL_PAGE) as u64;
    let d2_ro_pa = ptr::addr_of!(DOM2_RO_COL_PAGE) as u64;

    let secret_pa = ptr::addr_of!(KERNEL_SECRET_PAGE) as u64;
    let col_b_pa = ptr::addr_of!(COL_B_PAGE) as u64;

    let mut rl = RegionList::new();
    populate_domain_region_list(&mut rl, lapic_base, false, None);

    let sup_pages: [(u64, FrameType); 7] = [
        (kpti_code_pa, FrameType::KptiText),
        (gdt_pa, FrameType::KptiRo),
        (idt_pa, FrameType::KptiRo),
        (entry_pa, FrameType::KptiRw),
        (ist1_pa, FrameType::KptiRw),
        (ist2_pa, FrameType::KptiRw),
        (ist3_pa, FrameType::KptiRw),
    ];

    let dom_specs: [(u16, *mut DomainPtSet, u64, u64, u64, u64, u64); 2] = [
        (1, ptr::addr_of_mut!(DOM1_PT), d1_code_pa, d1_stk_pa, d1_col_pa, d1_ro_pa, d2_col_pa),
        (2, ptr::addr_of_mut!(DOM2_PT), d2_code_pa, d2_stk_pa, d2_col_pa, d2_ro_pa, d1_col_pa),
    ];

    let mut audited = 0u64;
    let mut di = 0usize;
    while di < 2 {
        let (dom, dpt, code_pa, stk_pa, col_pa, ro_pa, sib_col_pa) = *dom_specs.as_ptr().add(di);
        let view = View::Domain { dom };

        let mut s = 0usize;
        while s < 7 {
            let (pa, ft) = *sup_pages.as_ptr().add(s);
            let pfn = pa >> 12;
            let pte = encode_canonical_pte(pfn, allowed_rights(view, ft));
            map_kpti_sup_page(dpt, pa, pte);
            s = s.wrapping_add(1);
        }

        *(*dpt).pml4.0.as_mut_ptr().add(1) = 0;
        *(*dpt).pml4.0.as_mut_ptr().add(2) = (ptr::addr_of_mut!((*dpt).usr_pdpt) as u64) | PTE_US_LINK;
        *(*dpt).usr_pdpt.0.as_mut_ptr().add(0) = (ptr::addr_of_mut!((*dpt).usr_pd) as u64) | PTE_US_LINK;
        *(*dpt).usr_pd.0.as_mut_ptr().add(0) = (ptr::addr_of_mut!((*dpt).usr_pt) as u64) | PTE_US_LINK;

        let pte_code = encode_canonical_pte(code_pa >> 12, allowed_rights(view, FrameType::UserCode { dom }));
        let pte_stk = encode_canonical_pte(stk_pa >> 12, allowed_rights(view, FrameType::UserStack { dom }));
        let pte_col = encode_canonical_pte(col_pa >> 12, allowed_rights(view, FrameType::Column { owner: dom, readers_mask: 0 }));
        let pte_ro = encode_canonical_pte(ro_pa >> 12, allowed_rights(view, FrameType::Column { owner: MAX_DOMAINS, readers_mask: 1u64 << dom }));

        let upt = (*dpt).usr_pt.0.as_mut_ptr();
        *upt.add(0) = pte_code;
        *upt.add(1) = 0;
        *upt.add(2) = pte_stk;
        *upt.add(3) = 0;
        *upt.add(4) = pte_col;
        *upt.add(5) = 0;
        *upt.add(6) = pte_ro;

        let pml4_c = ptr::addr_of!((*dpt).pml4);
        let neg_addrs: [u64; 4] = [secret_pa, sib_col_pa, col_b_pa, lapic_base];
        audited = audited.wrapping_add(audit_domain_pml4_exhaustive(
            pml4_c, view, &rl, &neg_addrs, fb_base,
        ));
        di = di.wrapping_add(1);
    }

    for (pa, ft) in sup_pages {
        map_kpti_sup_page(ptr::addr_of_mut!(V1_PT), pa,
            encode_canonical_pte(pa >> 12, allowed_rights(V1_VIEW, ft)));
    }
    v1_revoke(lapic_base, fb_base);
    build_v1l_domain(lapic_base, fb_base);
    (
        ptr::addr_of!(DOM1_PT.pml4) as u64,
        ptr::addr_of!(DOM2_PT.pml4) as u64,
        ptr::addr_of!(V1_PT.pml4) as u64,
        ptr::addr_of!(V1L_PT.pml4) as u64,
        audited,
    )
}


pub(crate) unsafe fn isolate_col_a_and_unmap_col_b() {
    let col_a_phys = ptr::addr_of!(COL_A_PAGE) as u64;
    let col_b_phys = ptr::addr_of!(COL_B_PAGE) as u64;
    let pte_a = match encode_column_pte_for_caller(col_a_phys, 1, 1, true) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_column_pte(A) failed\n"),
    };
    let pte_b_unmapped = match encode_column_pte_for_caller(col_b_phys, 2, 1, true) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_column_pte(B=0) failed\n"),
    };
    set_4k_pte_and_invlpg(col_a_phys, pte_a);
    set_4k_pte_and_invlpg(col_b_phys, pte_b_unmapped);
}

pub(crate) unsafe fn restore_col_b_ro_and_read() -> u64 {
    let col_b_phys = ptr::addr_of!(COL_B_PAGE) as u64;
    let pte_b_ro = match encode_column_pte_for_caller(col_b_phys, 2, 2, false) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_column_pte(B=RO) failed\n"),
    };
    set_4k_pte_and_invlpg(col_b_phys, pte_b_ro);
    ptr::read_volatile(col_b_phys as *const u64)
}

pub(crate) unsafe fn init_dom1_column_sentinels(sentinel: u64, ro_magic: u64) {
    let col_b_phys = ptr::addr_of!(COL_B_PAGE) as u64;
    ptr::write_volatile(col_b_phys as *mut u64, sentinel);
    ptr::write_volatile((*ptr::addr_of_mut!(DOM1_RO_COL_PAGE)).0.as_mut_ptr() as *mut u64, ro_magic);
}

/// Verifies the live Ring-0 `RSP` is strictly inside `KSTACK_GUARDED.stack` and that
/// `KSTACK_GUARDED.guard` directly below it is unmapped (`P=0`).
pub(crate) unsafe fn verify_kstack_active_and_guarded() -> (u64, u64, u64, u64) {
    let rsp = read_rsp();
    let guard_va = ptr::addr_of!(KSTACK_GUARDED.guard) as u64;
    let stack_base = ptr::addr_of!(KSTACK_GUARDED.stack) as u64;
    let stack_top = stack_base.wrapping_add(16384);
    if rsp < stack_base || rsp >= stack_top {
        fatal_halt("FATAL: RSP outside KSTACK_GUARDED.stack after stack switch\n");
    }
    assert_kernel_page_unmapped(guard_va, "FATAL: KSTACK_GUARDED.guard still mapped after stack switch\n");
    (rsp, stack_base, stack_top, guard_va)
}

/// Seals all 39 upper Kernel CR3 page-table pages (`PML4` + `PDPT` + `PD_LOW[0..36]` + `PD_FB`)
/// as `S_RO` (`P=1, R/W=0, U/S=0, NX=1`) under `CR0.WP=1` after ECAM unmap.
/// Returns exact count of sealed pages (39).
#[inline(never)]
pub(crate) unsafe fn seal_upper_kernel_pts_ro() -> u64 {
    let mut sealed = 0u64;
    let fixed: [u64; 3] = [
        ptr::addr_of!(PML4) as u64,
        ptr::addr_of!(PDPT) as u64,
        ptr::addr_of!(PD_FB) as u64,
    ];
    let mut i = 0usize;
    while i < 3 {
        let pa = *fixed.as_ptr().add(i);
        let ro_pte = match encode_leaf_4k(pa, PageRights::ReadOnly, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(upper KPT S_RO) failed\n"),
        };
        if !set_4k_pte_and_invlpg(pa, ro_pte) {
            fatal_halt("FATAL: failed to seal upper Kernel PT page S_RO\n");
        }
        sealed = sealed.wrapping_add(1);
        i = i.wrapping_add(1);
    }
    let mut gi = 0usize;
    while gi < LOW_GIB_COUNT {
        let pa = (ptr::addr_of!(PD_LOW) as *const PageTable).add(gi) as u64;
        let ro_pte = match encode_leaf_4k(pa, PageRights::ReadOnly, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(PD_LOW S_RO) failed\n"),
        };
        if !set_4k_pte_and_invlpg(pa, ro_pte) {
            fatal_halt("FATAL: failed to seal PD_LOW page S_RO\n");
        }
        sealed = sealed.wrapping_add(1);
        gi = gi.wrapping_add(1);
    }
    sealed
}

#[derive(Copy, Clone)]
pub struct KernelPtSweepReport {
    pub leaves_2m: u64,
    pub leaves_4k: u64,
    pub exec_4k: u64,
    pub kpt_upper_ro: u64,
}

/// Exhaustive 4-level hardware walk of the LIVE Kernel CR3 (`read_cr3()`), verifying EVERY
/// present PML4/PDPT/PD link via Verus `cap_pt::audit_kernel_cr3_link` and EVERY present
/// 2 MiB / 4 KiB leaf via Verus `cap_pt::audit_kernel_cr3_leaf`:
///   - ZERO user-accessible (`U/S = 1`) links or leaves anywhere in Kernel CR3
///   - ZERO 1 GiB huge pages (`PDPT.PS = 0`)
///   - ZERO W^X violations (`!(R/W && !NX)`) across all 2 MiB and 4 KiB leaves
///   - ZERO executable 2 MiB pages; ONLY PE `.text` / `.kpti` (`S_RX`) 4 KiB leaves are executable
/// Walks all 4 levels of live Kernel `PML4` for `va` and halts fail-closed if ANY present
/// 1 GiB (`PDPT.PS=1`), 2 MiB (`PD.PS=1`), or 4 KiB (`PT.P=1`) leaf maps `va`.
#[inline(never)]
unsafe fn assert_kernel_page_unmapped(va: u64, msg: &str) {
    if va == 0 {
        return;
    }
    let aligned = va & !0xFFFu64;
    let pml4_pa = read_cr3() & PHYS_ADDR_MASK_4K;
    let pml4_p = pml4_pa as *const PageTable;
    let e4 = ptr::read_volatile((*pml4_p).0.as_ptr().add(pml4_index(aligned)));
    if (e4 & PTE_P) == 0 {
        return;
    }
    let pdpt_p = (e4 & PHYS_ADDR_MASK_4K) as *const PageTable;
    let e3 = ptr::read_volatile((*pdpt_p).0.as_ptr().add(pdpt_index(aligned)));
    if (e3 & PTE_P) == 0 {
        return;
    }
    if (e3 & PTE_PS) != 0 {
        fatal_halt(msg); // Present 1 GiB huge page covers `va`!
    }
    let pd_p = (e3 & PHYS_ADDR_MASK_4K) as *const PageTable;
    let e2 = ptr::read_volatile((*pd_p).0.as_ptr().add(pd_index(aligned)));
    if (e2 & PTE_P) == 0 {
        return;
    }
    if (e2 & PTE_PS) != 0 {
        fatal_halt(msg); // Present 2 MiB huge page covers `va`!
    }
    let pt_p = (e2 & PHYS_ADDR_MASK_4K) as *const PageTable;
    let e1 = ptr::read_volatile((*pt_p).0.as_ptr().add(pt_index(aligned)));
    if (e1 & PTE_P) != 0 {
        fatal_halt(msg); // Present 4 KiB leaf covers `va`!
    }
}

#[inline(always)]
unsafe fn assert_kernel_page_sro(va: u64, msg: &str) {
    let pte = match lookup_pte_4k(va & !0xFFFu64) { Some(p) => ptr::read_volatile(p), None => 0 };
    let is_sro = (pte & PTE_P) != 0
        && (pte & PHYS_ADDR_MASK_4K) == (va & !0xfff)
        && (pte & (1u64 << 1)) == 0
        && (pte & (1u64 << 2)) == 0
        && (pte & (1u64 << 63)) != 0;
    if !is_sro {
        fatal_halt(msg);
    }
}

#[inline(never)]
#[inline(never)]
pub(crate) unsafe fn sweep_kernel_cr3_common(
    pe: &PeLayout,
    acpi: &AcpiInfo,
) -> KernelPtSweepReport {
    let pml4_pa = read_cr3() & PHYS_ADDR_MASK_4K;
    let pml4_p = pml4_pa as *const PageTable;
    let mut leaves_2m = 0u64;
    let mut leaves_4k = 0u64;
    let mut exec_4k = 0u64;

    let mut i4 = 0usize;
    while i4 < 512 {
        let e4 = ptr::read_volatile((*pml4_p).0.as_ptr().add(i4));
        if e4 != 0 {
            if !audit_kernel_cr3_link(e4) {
                fatal_halt("FATAL: kernel CR3 exhaustive sweep rejected PML4 link\n");
            }
            let pdpt_p = (e4 & PHYS_ADDR_MASK_4K) as *const PageTable;
            let mut i3 = 0usize;
            while i3 < 512 {
                let e3 = ptr::read_volatile((*pdpt_p).0.as_ptr().add(i3));
                if e3 != 0 {
                    if !audit_kernel_cr3_link(e3) {
                        fatal_halt("FATAL: kernel CR3 exhaustive sweep rejected PDPT link\n");
                    }
                    let pd_p = (e3 & PHYS_ADDR_MASK_4K) as *const PageTable;
                    let mut i2 = 0usize;
                    while i2 < 512 {
                        let e2 = ptr::read_volatile((*pd_p).0.as_ptr().add(i2));
                        if e2 != 0 {
                            let va_2m = ((i4 as u64) << 39) | ((i3 as u64) << 30) | ((i2 as u64) << 21);
                            if (e2 & PTE_PS) != 0 {
                                if !audit_kernel_cr3_leaf(e2, va_2m, true, false) {
                                    fatal_halt("FATAL: kernel CR3 exhaustive sweep rejected 2M leaf\n");
                                }
                                leaves_2m = leaves_2m.wrapping_add(1);
                            } else {
                                if !audit_kernel_cr3_link(e2) {
                                    fatal_halt("FATAL: kernel CR3 exhaustive sweep rejected PD link\n");
                                }
                                let pt_p = (e2 & PHYS_ADDR_MASK_4K) as *const PageTable;
                                let mut i1 = 0usize;
                                while i1 < 512 {
                                    let pte = ptr::read_volatile((*pt_p).0.as_ptr().add(i1));
                                    if pte != 0 {
                                        let va_4k = va_2m | ((i1 as u64) << 12);
                                        let allow_exec = matches!(pe_page_rights(pe, va_4k), Some(PageRights::ReadExec));
                                        if !audit_kernel_cr3_leaf(pte, va_4k, false, allow_exec) {
                                            fatal_halt("FATAL: kernel CR3 exhaustive sweep rejected 4K leaf\n");
                                        }
                                        if (pte & (1u64 << 63)) == 0 {
                                            exec_4k = exec_4k.wrapping_add(1);
                                        }
                                        leaves_4k = leaves_4k.wrapping_add(1);
                                    }
                                    i1 = i1.wrapping_add(1);
                                }
                            }
                        }
                        i2 = i2.wrapping_add(1);
                    }
                }
                i3 = i3.wrapping_add(1);
            }
        }
        i4 = i4.wrapping_add(1);
    }

    if exec_4k == 0 || leaves_4k == 0 {
        fatal_halt("FATAL: kernel CR3 exhaustive sweep vacuous (0 executable or 4K leaves)\n");
    }

    // Explicit unmap & S_RO security assertions on critical hardware / descriptor pages!
    // Verify EVERY 2 MiB slot across the entire 256 MiB ECAM window is unmapped (P=0)!
    if acpi.ecam_base != 0 {
        let mut ecam_pa = acpi.ecam_base & !(PAGE_SIZE_2M.wrapping_sub(1));
        let ecam_end = acpi.ecam_base.wrapping_add(ECAM_SIZE_256M);
        while ecam_pa < ecam_end {
            assert_kernel_page_unmapped(ecam_pa, "FATAL: Kernel CR3 sweep found ECAM 2 MiB page still mapped\n");
            ecam_pa = ecam_pa.wrapping_add(PAGE_SIZE_2M);
        }
    }
    assert_kernel_page_unmapped(acpi.dmar0_base, "FATAL: final Kernel CR3 sweep found DMAR0 still mapped\n");
    assert_kernel_page_unmapped(acpi.dmar1_base, "FATAL: final Kernel CR3 sweep found DMAR1 still mapped\n");
    assert_kernel_page_sro(ptr::addr_of!(KPTI_GDT_PAGE) as u64, "FATAL: KPTI_GDT_PAGE not S_RO\n");
    assert_kernel_page_sro(ptr::addr_of!(KPTI_IDT_PAGE) as u64, "FATAL: KPTI_IDT_PAGE not S_RO\n");
    let vtd_pages = vtd_ro_page_addrs();
    let mut vp = 0usize;
    while vp < crate::iommu::vtd_ro_count() {
        assert_kernel_page_sro(*vtd_pages.as_ptr().add(vp), "FATAL: VT-d table page not S_RO\n");
        vp = vp.wrapping_add(1);
    }
    // Verify NULL guard page 0 and all 4 Ring-0 stack guard pages remain unmapped (P=0).
    match lookup_pte_4k(0) {
        Some(p) if (ptr::read_volatile(p) & PTE_P) == 0 => {}
        _ => fatal_halt("FATAL: NULL guard page 0 mapped in Kernel CR3 sweep\n"),
    }
    assert_kernel_page_unmapped(ptr::addr_of!(KSTACK_GUARDED.guard) as u64, "FATAL: KSTACK_GUARDED.guard mapped\n");
    assert_kernel_page_unmapped(ptr::addr_of!(IST1_GUARDED.guard) as u64, "FATAL: IST1_GUARDED.guard mapped\n");
    assert_kernel_page_unmapped(ptr::addr_of!(IST2_GUARDED.guard) as u64, "FATAL: IST2_GUARDED.guard mapped\n");
    assert_kernel_page_unmapped(ptr::addr_of!(IST3_GUARDED.guard) as u64, "FATAL: IST3_GUARDED.guard mapped\n");

    // Verify all 39 upper Kernel CR3 page-table pages (PML4, PDPT, PD_LOW[0..36], PD_FB) are S_RO!
    let mut kpt_upper_ro = 0u64;
    assert_kernel_page_sro(ptr::addr_of!(PML4) as u64, "FATAL: Kernel PML4 not S_RO\n");
    kpt_upper_ro = kpt_upper_ro.wrapping_add(1);
    assert_kernel_page_sro(ptr::addr_of!(PDPT) as u64, "FATAL: Kernel PDPT not S_RO\n");
    kpt_upper_ro = kpt_upper_ro.wrapping_add(1);
    assert_kernel_page_sro(ptr::addr_of!(PD_FB) as u64, "FATAL: Kernel PD_FB not S_RO\n");
    kpt_upper_ro = kpt_upper_ro.wrapping_add(1);
    let mut ugi = 0usize;
    while ugi < LOW_GIB_COUNT {
        let pa = (ptr::addr_of!(PD_LOW) as *const PageTable).add(ugi) as u64;
        assert_kernel_page_sro(pa, "FATAL: Kernel PD_LOW page not S_RO\n");
        kpt_upper_ro = kpt_upper_ro.wrapping_add(1);
        ugi = ugi.wrapping_add(1);
    }

    KernelPtSweepReport {
        leaves_2m,
        leaves_4k,
        exec_4k,
        kpt_upper_ro,
    }
}

pub(crate) unsafe fn sweep_kernel_cr3_exhaustive(
    pe: &PeLayout,
    acpi: &AcpiInfo,
    final_steady_state: bool,
) -> KernelPtSweepReport {
    let rep = sweep_kernel_cr3_common(pe, acpi);
    if final_steady_state {
        assert_kernel_page_unmapped(acpi.ioapic_base, "FATAL: final Kernel CR3 sweep found IOAPIC still mapped\n");
        assert_kernel_page_sro(ptr::addr_of!(KPTI_CLEAN_XSAVE_PAGE) as u64, "FATAL: KPTI_CLEAN_XSAVE_PAGE not S_RO\n");
        assert_kernel_page_sro(ptr::addr_of!(BLOCK_CODE_PAGE) as u64, "FATAL: BLOCK_CODE_PAGE not S_RO\n");
        assert_kernel_page_sro(ptr::addr_of!(DOM2_CODE_PAGE) as u64, "FATAL: DOM2_CODE_PAGE not S_RO\n");
        assert_kernel_page_sro(ptr::addr_of!(V1.code) as u64, "FATAL: V1 code not S_RO\n");
        assert_v1l_seals();
        assert_v1l_cache_seals();
    }
    rep
}

/// Verifies all 5 TCG TPM 2.0 CRB MMIO locality pages (`0xFED4_0000..0xFED4_5000`) are mapped
/// strictly uncached (`MemType::Uc`, `PageRights::ReadWrite`, `XD=1`) in active Kernel CR3.
#[inline(never)]
pub(crate) unsafe fn verify_tpm2_mmio_uc() -> bool {
    const TPM2_MMIO_BASE: u64 = 0xFED4_0000;
    let mut loc = 0u64;
    while loc < 5 {
        let pa = TPM2_MMIO_BASE.wrapping_add(loc.wrapping_mul(PAGE_SIZE_4K));
        let expected = match encode_leaf_4k(pa, PageRights::ReadWrite, MemType::Uc) {
            Some(v) => v,
            None => return false,
        };
        let actual = match lookup_pte_4k(pa) {
            Some(p) => ptr::read_volatile(p),
            None => return false,
        };
        if actual != expected {
            return false;
        }
        loc = loc.wrapping_add(1);
    }
    true
}

/// Phase 0 Production Microkernel final Kernel CR3 sweep: runs full 4-level Verus
/// `audit_kernel_cr3_leaf`/`audit_kernel_cr3_link` sweep + ECAM/DMAR/IOAPIC/NULL/Guard unmap +
/// GDT/IDT/VT-d/KPT/XSAVE `S_RO` + TPM2 MMIO `UC` checks WITHOUT pulling any legacy
/// `DOM1`/`DOM2`/`V1`/`V1L` statics into `createos-prod.efi`!
#[inline(never)]
pub(crate) unsafe fn sweep_kernel_cr3_prod(
    pe: &PeLayout,
    acpi: &AcpiInfo,
) -> KernelPtSweepReport {
    let rep = sweep_kernel_cr3_common(pe, acpi);
    assert_kernel_page_unmapped(acpi.ioapic_base, "FATAL: prod CR3 sweep found IOAPIC still mapped\n");
    assert_kernel_page_sro(ptr::addr_of!(KPTI_CLEAN_XSAVE_PAGE) as u64, "FATAL: prod KPTI_CLEAN_XSAVE_PAGE not S_RO\n");
    if !verify_tpm2_mmio_uc() {
        fatal_halt("FATAL: prod CR3 sweep found TPM2 0xFED4_0000..0xFED4_5000 not UC\n");
    }
    rep
}


// DOM_V1L has an independent root. The only persistent user data is the pool.
// A published range changes ownership in PublisherV2 without moving any cells.
use system_isolation_v2::v1l_audit::{StaticFrames, audit_pte_ft, audit_pte_agreement,
    build_v1l_regions, lookup_v1l_ft};
use beat_pub_v2::{AttemptCapV2, AttemptDescriptorV2, AttemptPageGrantV2, PageRange, PoolGeom, DOM_V1L,
    V1L_BLOCKS, V1L_BLOCK_PAGES, MAX_V1L_ROWS, V1L_CODE_SLOTS};
use system_isolation_v2::resident::V1LCodeCache;
use crate::types::V1LCacheError;
use beat_pub_v2::{ExitV2, IngressCapV2, ElemType, region_of, MAX_LOGICAL_REGIONS, MAX_SNAP_BLOCKS};
static V1L_CODE_CACHE: crate::KCell<V1LCodeCache> = crate::KCell::new();
const V1L_PAGE_COUNT: usize = V1L_CODE_SLOTS + 3 + POOL_PAGES;
const _: () = assert!(V1L_BLOCKS <= 64);
const V1L_VIEW: View = View::Domain { dom: DOM_V1L };
const POOL_PAGES: usize = V1L_BLOCKS * V1L_BLOCK_PAGES as usize;

// PT[6] is a single U_RW page. Only the immutable context caps lengths.
// All fields use integer types for which every bit pattern is valid.
#[repr(C, align(4096))]
struct ScalarOutPageV2 {
    scalar_export: i64,
    fuel_exhausted: u64,
    regs: [i64; 32],
    active_lens: [u64; MAX_LOGICAL_REGIONS],
    reserved: [u64; 446],
}

#[repr(C, align(4096))]
struct V1LPages {
    code: [Page4K; V1L_CODE_SLOTS],
    stack: Page4K,
    ctx: Page4K,
    scalar: ScalarOutPageV2,
    pool: [Page4K; POOL_PAGES],
}
static mut V1L_PT: DomainPtSet = DomainPtSet::new();
static mut V1L_PAGES: V1LPages = V1LPages {
    code: [const { Page4K([0; 4096]) }; V1L_CODE_SLOTS], stack: Page4K([0; 4096]),
    ctx: Page4K([0; 4096]),
    scalar: ScalarOutPageV2 {
        scalar_export: 0, fuel_exhausted: 0, regs: [0; 32],
        active_lens: [0; MAX_LOGICAL_REGIONS], reserved: [0; 446],
    },
    pool: [const { Page4K([0; 4096]) }; POOL_PAGES],
};

#[repr(C)]
struct AttemptCtxV1L {
    region_ptrs: [u64; 16],
    scalar_out_ptr: u64,
    region_lens: [u64; 16],
    high_ptrs: [u64; 16],
    high_lens: [u64; 16],
}
const _: () = {
    assert!(core::mem::size_of::<ScalarOutPageV2>() == 4096);
    assert!(core::mem::offset_of!(ScalarOutPageV2, scalar_export) == 0);
    assert!(core::mem::offset_of!(ScalarOutPageV2, fuel_exhausted) == 8);
    assert!(core::mem::offset_of!(ScalarOutPageV2, regs) == 16);
    assert!(core::mem::offset_of!(ScalarOutPageV2, active_lens) == 272);
    assert!(core::mem::offset_of!(ScalarOutPageV2, reserved) == 528);
    assert!(core::mem::offset_of!(V1LPages, scalar) == 10 * 4096);
    assert!(core::mem::size_of::<AttemptCtxV1L>() == 520);
    assert!(core::mem::offset_of!(AttemptCtxV1L, high_ptrs) == 264);
    assert!(core::mem::offset_of!(AttemptCtxV1L, high_lens) == 392);
    assert!(core::mem::offset_of!(AttemptCtxV1L, scalar_out_ptr) == 128);
    assert!(core::mem::offset_of!(AttemptCtxV1L, region_lens) == 136);
    assert!(V1L_CODE_SLOTS == 8 && V1L_PAGE_COUNT == 395 && V1L_PAGE_COUNT <= 7*64);
    assert!(core::mem::size_of::<V1LPages>() == 395 * 4096);
    assert!(core::mem::offset_of!(V1LPages, pool) == 11 * 4096);
    assert!(core::mem::offset_of!(DomainPtSet, usr_pt) == 10 * 4096);
    assert!(V1L_BLOCK_PAGES == 8 && MAX_V1L_ROWS == 4096 && V1L_BLOCKS == 48);
    assert!(core::mem::offset_of!(DomainPtSet, sup_pdpt) == 4096);
    assert!(core::mem::offset_of!(DomainPtSet, usr_pdpt) == 8 * 4096);
    assert!(core::mem::offset_of!(DomainPtSet, usr_pd) == 9 * 4096);
    assert!(7 + 1 + 4 + 16 + 1 <= cap_pt::MAX_REGIONS);
};

pub const fn region_va(r: usize) -> u64 { USER_CODE_VA + (8 + 9 * r as u64) * 4096 }
pub const fn guard_va(r: usize) -> u64 { region_va(r) + 0x8000 }
pub(crate) unsafe fn v1l_code() -> u64 { ptr::addr_of!(V1L_PAGES.code) as u64 }


// The single BSP holds the cache cell during install/unload. Revocation clears
// the physical link and PT before the proof state permits any writable alias.
fn cache_pa(c: usize) -> u64 {
    assert!(c < V1L_CODE_SLOTS);
    unsafe { v1l_code() + c as u64 * 4096 }
}

unsafe fn assert_v1l_cache_seals() {
    for i in 0..V1L_CODE_SLOTS {
        assert_kernel_page_sro(cache_pa(i), "FATAL: resident code not S_RO\n");
    }
}

unsafe fn v1l_detached() -> bool {
    ptr::read_volatile(ptr::addr_of!(V1L_PT.pml4.0[2])) == 0
        && ptr::read_volatile(ptr::addr_of!(V1L_PT.usr_pt.0[0])) == 0
}

// Called only after the verified Loading transition. No writable reference
// survives re-sealing. Serialize before observing the actual sealed bytes.
#[inline(never)]
unsafe fn write_cache_page(c: usize, bytes: &[u8]) {
    if !v1l_detached() || bytes.len() > 4096 { fatal_halt("FATAL: V1L linked load\n"); }
    let pa = cache_pa(c);
    let rw = ptable::encode_block_code_pte(pa, ptable::BlockPhase::Loading).unwrap();
    let ro = encode_leaf_4k(pa, PageRights::ReadOnly, MemType::Wb).unwrap();
    if !set_4k_pte_and_invlpg(pa, rw) { fatal_halt("FATAL: V1L loading\n"); }
    crate::memset(pa as *mut u8, 0xcc, 4096);
    if !bytes.is_empty() { crate::memcpy(pa as *mut u8, bytes.as_ptr(), bytes.len()); }
    if !set_4k_pte_and_invlpg(pa, ro) { fatal_halt("FATAL: V1L seal\n"); }
    let _ = crate::cpu::cpuid(0, 0);
    assert_kernel_page_sro(pa, "FATAL: V1L code seal readback\n");
}

unsafe fn cache_scrubbed(c: usize) -> bool {
    let pa = cache_pa(c);
    assert_kernel_page_sro(pa, "FATAL: V1L scrub not sealed\n");
    (0..512).all(|i| ptr::read_volatile((pa as *const u64).add(i)) == 0xcccc_cccc_cccc_cccc)
}

#[inline(never)]
unsafe fn unload_cache(cache: &mut V1LCodeCache) {
    if !v1l_detached() || !cache.begin_unload() { fatal_halt("FATAL: V1L linked unload\n"); }
    for c in 0..V1L_CODE_SLOTS { write_cache_page(c, &[]); }
    let witnessed = core::array::from_fn(|c| cache_scrubbed(c));
    if !cache.finish_unload(&witnessed) { fatal_halt("FATAL: V1L residual cache bytes\n"); }
}

pub(crate) unsafe fn v1l_uninstall() {
    V1L_CODE_CACHE.with(|cell| unload_cache(cell.as_mut().unwrap()));
}

#[inline(never)]
unsafe fn sealed_report(c: usize, len: usize) -> validator::BlockReport {
    let pa = cache_pa(c);
    assert_kernel_page_sro(pa, "FATAL: V1L cache patrol permissions\n");
    let page = &*ptr::slice_from_raw_parts(pa as *const u8, 4096);
    if len == 0 || len > 4096 || page[len..].iter().any(|&x| x != 0xcc) {
        fatal_halt("FATAL: V1L cache length or padding\n");
    }
    match validator_v2::validate_block_v2(&page[..len], 512) {
        Ok(report) if !report.uses_avx2 => report,
        _ => fatal_halt("FATAL: V1L sealed validator\n"),
    }
}

#[inline(never)]
unsafe fn patrol_one(cache: &V1LCodeCache, c: usize) {
    match cache.report(c) {
        Some(expected) if c < cache.count_chunks() => {
            let pa = cache_pa(c);
            assert_kernel_page_sro(pa, "FATAL: V1L cache patrol permissions\n");
            let page = &*ptr::slice_from_raw_parts(pa as *const u8, 4096);
            if let Err(msg) = crate::patrol::check(page, expected) {
                fatal_halt(msg);
            }
        }
        None if c >= cache.count_chunks() && cache_scrubbed(c) => {}
        _ => fatal_halt("FATAL: V1L cache occupancy or scrub\n"),
    }
}

#[inline(never)]
unsafe fn patrol_slots(cache: &V1LCodeCache) {
    for c in 0..V1L_CODE_SLOTS { patrol_one(cache, c); }
}

pub(crate) unsafe fn v1l_patrol_slot(c: usize) {
    V1L_CODE_CACHE.with(|cell| patrol_one(cell.as_ref().unwrap(), c));
}

#[inline(never)]
unsafe fn install_slot(cache: &mut V1LCodeCache, c: usize, bytes: &[u8], sha: &[u32; 8])
    -> Result<(), V1LCacheError>
{
    let mut admitted = validator_v2::LiveSwapSlotV2::new();
    if bytes.is_empty() || bytes.len() > 4096
        || admitted.try_admit_and_swap(bytes, 512, false).is_err() || admitted.active_uses_avx2() {
        return Err(V1LCacheError::Invalid);
    }
    if admitted.active_sha256().words != *sha { return Err(V1LCacheError::WrongSha); }
    if !cache.begin_load(c) { fatal_halt("FATAL: V1L invalid load transition\n"); }
    write_cache_page(c, bytes);
    let report = sealed_report(c, bytes.len());
    if !cache.seal(c, report, &admitted) { fatal_halt("FATAL: V1L post-seal identity\n"); }
    Ok(())
}

#[inline(never)]
pub(crate) unsafe fn v1l_install_program(version: u64, digest: [u8; 32], chunks: &[&[u8]],
    sha: &[[u32; 8]], lapic: u64, fb: u64) -> Result<(), V1LCacheError>
{
    if !v1l_detached() { return Err(V1LCacheError::Linked); }
    if chunks.len() != sha.len() || chunks.is_empty() || chunks.len() > V1L_CODE_SLOTS {
        return Err(V1LCacheError::Invalid);
    }
    audit_v1l(None, lapic, fb, true);
    V1L_CODE_CACHE.with(|cell| {
        let cache = cell.as_mut().unwrap();
        if !cache.configure(digest, version, chunks.len()) { return Err(V1LCacheError::Busy); }
        for (c, &bytes) in chunks.iter().enumerate() {
            if let Err(e) = install_slot(cache, c, bytes, &sha[c]) {
                // A rejected later chunk must discard the entire partial installation.
                unload_cache(cache);
                return Err(e);
            }
        }
        patrol_slots(cache);
        crate::faults::maybe_trigger_cache_fault(cache_pa(0));
        Ok(())
    })
}

#[inline(never)]
pub(crate) unsafe fn v1l_select_chunk(cap: &AttemptCapV2, c: usize) -> Result<(), V1LCacheError> {
    let d = cap.desc();
    let word = V1L_CODE_CACHE.with(|cell| {
        let cache = cell.as_mut().unwrap();
        match cache.map_chunk(c, d) {
            Some(pte) => Ok(pte),
            None if cache.count_chunks() == 0 => Err(V1LCacheError::Empty),
            None if c >= cache.count_chunks() => Err(V1LCacheError::OutOfRange),
            None => Err(V1LCacheError::Identity),
        }
    })?;
    let pa = cache_pa(c);
    assert_kernel_page_sro(pa, "FATAL: V1L selected code writable\n");
    if word != (pa | PTE_P | cap_pt::PTE_US | cap_pt::PTE_A) {
        fatal_halt("FATAL: V1L noncanonical cache leaf\n");
    }
    // Each entry reloads CR3 with PGE and PCIDE disabled. Only PT[0] changes.
    let leaf = ptr::addr_of_mut!(V1L_PT.usr_pt.0[0]);
    ptr::write_volatile(leaf, word);
    if ptr::read_volatile(leaf) != word { fatal_halt("FATAL: V1L cache leaf readback\n"); }
    Ok(())
}

pub(crate) unsafe fn v1l_pool_geometry() -> PoolGeom {
    PoolGeom { base_pfn: ptr::addr_of!(V1L_PAGES.pool) as u64 >> 12,
        blocks: V1L_BLOCKS, block_pages: V1L_BLOCK_PAGES }
}

fn v1l_range(d: &AttemptDescriptorV2, r: usize) -> Option<(PageRange, bool)> {
    if r >= MAX_LOGICAL_REGIONS { return None; }
    let bit = 1u32 << r;
    let rank = |mask: u32| (mask & (bit - 1)).count_ones() as usize;
    if d.ro_mask & bit != 0 {
        Some((d.grant.ro_in[rank(d.ro_mask)], false))
    } else if d.rw_mask & bit != 0 {
        Some((d.grant.rw_out[rank(d.rw_mask)], true))
    } else { None }
}

#[inline(never)]
unsafe fn v1l_check_grant(cap: &AttemptCapV2) {
    let d = cap.desc();
    let g = &d.grant;
    let h = v1l_pool_geometry();
    let b = v1l_code() >> 12;
    if h != cap.geom() || g.dom_id != DOM_V1L || g.code_pfn as u64 != b || g.stack_pfn as u64 != b+8
        || g.ctx_pfn as u64 != b+9 || g.scalar_out_pfn as u64 != b+10 || h.base_pfn != b+11
        || g.expected_nrows > MAX_V1L_ROWS || beat_pub_v2::validate_grant_v2(h, d).is_err()
    {
        fatal_halt("FATAL: V1L grant geometry or masks\n");
    }
    // Distinct aligned block numbers imply pairwise disjoint page intervals.
    let mut occupied = 0u64;
    for r in 0..MAX_LOGICAL_REGIONS {
        if let Some((a, _)) = v1l_range(d, r) {
            let delta = (a.base_pfn as u64).wrapping_sub(h.base_pfn);
            let n = g.region_lens[r] as usize;
            if delta >= POOL_PAGES as u64 || delta % V1L_BLOCK_PAGES != 0
                || n > MAX_V1L_ROWS || a.page_count as usize != (n * a.elem.bytes()).div_ceil(4096).max(1)
            {
                fatal_halt("FATAL: V1L range shape\n");
            }
            let bit = 1u64 << (delta / V1L_BLOCK_PAGES);
            if occupied & bit != 0 { fatal_halt("FATAL: V1L block overlap\n"); }
            occupied |= bit;
        } else if g.region_lens[r] != 0 {
            fatal_halt("FATAL: V1L unmapped length\n");
        }
    }
}

unsafe fn v1l_kpti() -> [(u64, FrameType); 7] {
    [
        (ptr::addr_of!(__kpti_start) as u64, FrameType::KptiText),
        (ptr::addr_of!(KPTI_GDT_PAGE) as u64, FrameType::KptiRo),
        (ptr::addr_of!(KPTI_IDT_PAGE) as u64, FrameType::KptiRo),
        (ptr::addr_of!(KPTI_ENTRY_STACK) as u64, FrameType::KptiRw),
        (ptr::addr_of!(IST1_GUARDED.stack) as u64, FrameType::KptiRw),
        (ptr::addr_of!(IST2_GUARDED.stack) as u64, FrameType::KptiRw),
        (ptr::addr_of!(IST3_GUARDED.stack) as u64, FrameType::KptiRw),
    ]
}

#[inline(never)]
unsafe fn populate_v1l_region_list(rl: &mut RegionList, active: Option<&AttemptCapV2>, write: bool) -> usize {
    let mut add = |p, n, ft| {
        if !rl.add_region(p, p+n, ft) { fatal_halt("FATAL: V1L RegionList\n"); }
    };
    for (pa, ft) in v1l_kpti() { add(pa >> 12, 1, ft); }
    add(ptr::addr_of!(V1L_PT) as u64 >> 12, 11, FrameType::PageTable);
    let Some(cap) = active else { return 0; };
    let g = cap.grant();
    let column = |w| FrameType::Column {
        owner: if w { DOM_V1L } else { MAX_DOMAINS }, readers_mask: 1 << DOM_V1L,
    };
    add(g.code_pfn as u64, V1L_CODE_SLOTS as u64, FrameType::UserCode { dom: DOM_V1L });
    add(g.stack_pfn as u64, 1, FrameType::UserStack { dom: DOM_V1L });
    add(g.ctx_pfn as u64, 1, column(false));
    add(g.scalar_out_pfn as u64, 1, column(true));
    let mut expected = if write { 0 } else { 3 };
    let list = if write { g.rw_out.get(..g.rw_out_count).unwrap() } else { g.ro_in.get(..g.ro_in_count).unwrap() };
    for a in list {
        add(a.base_pfn as u64, a.page_count as u64, column(write));
        expected += a.page_count as usize;
    }
    expected
}

// Only follow a link after proving its address belongs to this root's table set.
// Each table can appear at most once, and every present table must have a child.
unsafe fn v1l_table(e: u64, flags: u64, seen: &mut u16) -> *const PageTable {
    let pa = e & PHYS_ADDR_MASK_4K;
    let index = pa.wrapping_sub(ptr::addr_of!(V1L_PT) as u64) >> 12;
    if e & !PHYS_ADDR_MASK_4K != (flags | cap_pt::PTE_A) || index >= 11 || *seen & (1 << index) != 0 {
        fatal_halt("FATAL: V1L foreign, duplicate or malformed link\n");
    }
    *seen |= 1 << index;
    pa as *const PageTable
}

// Choose the pass by virtual index, never by the untrusted frame.
fn rw_slot(active: Option<&AttemptCapV2>, i: usize) -> bool {
    (8..296).contains(&i) && active.is_some_and(|c| c.desc().rw_mask & (1u32 << ((i-8)/9)) != 0)
}

#[inline(never)]
unsafe fn audit_domain_pml4_exhaustive_v1l(
    root: *const PageTable, rl: &RegionList, neg: &[u64; 6], fb: u64, expected: usize,
    active: Option<&AttemptCapV2>, write: bool,
) {
    let mut seen = [0u64; 7];
    let mut kpti = [0u64; 8];
    let mut judged = 0usize;
    let mut nk = 0usize;
    let mut leaves = 0usize;
    let mut tables = 1u16;
    let b = v1l_code() >> 12;
    let t = root as u64 >> 12;
    if t+11 > cap_pt::MAX_PFN_39 || b+V1L_PAGE_COUNT as u64 > cap_pt::MAX_PFN_39 {
        fatal_halt("FATAL: V1L PFN bounds\n");
    }
    for i4 in 0..512 {
        let e4 = ptr::read_volatile((*root).0.as_ptr().add(i4));
        if e4 == 0 { continue; }
        let flags = match i4 {
            0 => PTE_SUP_LINK, 2 => PTE_US_LINK,
            _ => fatal_halt("FATAL: V1L root slot\n"),
        };
        let pdpt = v1l_table(e4, flags, &mut tables);
        let before4 = leaves;
        for i3 in 0..512 {
            let e3 = ptr::read_volatile((*pdpt).0.as_ptr().add(i3));
            if e3 == 0 { continue; }
            let pd = v1l_table(e3, flags, &mut tables);
            let before3 = leaves;
            for i2 in 0..512 {
                let e2 = ptr::read_volatile((*pd).0.as_ptr().add(i2));
                if e2 == 0 { continue; }
                let pt = v1l_table(e2, flags, &mut tables);
                let before2 = leaves;
                for i1 in 0..512 {
                    let e = ptr::read_volatile((*pt).0.as_ptr().add(i1));
                    if e == 0 { continue; }
                    let p = (e & PHYS_ADDR_MASK_4K) >> 12;
                    let mine = i4 != 2 || rw_slot(active, i1) == write;
                    if (t..t+11).contains(&p) || (mine && !audit_pte_for_view(rl, V1L_VIEW, p, e)) || e & 1 == 0 {
                        fatal_halt("FATAL: V1L leaf rights or table alias\n");
                    }
                    if i4 == 2 {
                        judged += mine as usize;
                        let index = p.wrapping_sub(b) as usize;
                        if index < V1L_CODE_SLOTS || index >= V1L_PAGE_COUNT || seen[index / 64] & (1 << (index % 64)) != 0 {
                            fatal_halt("FATAL: V1L foreign or repeated user PFN\n");
                        }
                        seen[index / 64] |= 1 << (index % 64);
                    } else {
                        let vpn = (i3 << 18) | (i2 << 9) | i1;
                        if p != vpn as u64 || nk >= 7 || kpti.iter().take(nk).any(|&prior| prior == p)
                            || !matches!(rl.lookup(p), FrameType::KptiText | FrameType::KptiRo | FrameType::KptiRw)
                        {
                            fatal_halt("FATAL: V1L KPTI alias or foreign leaf\n");
                        }
                        kpti[nk] = p;
                        nk += 1;
                    }
                    leaves += 1;
                }
                if leaves == before2 { fatal_halt("FATAL: V1L empty PT\n"); }
            }
            if leaves == before3 { fatal_halt("FATAL: V1L empty PD\n"); }
        }
        if leaves == before4 { fatal_halt("FATAL: V1L empty PDPT\n"); }
    }
    if judged != expected || nk != 7 { fatal_halt("FATAL: V1L leaf count\n"); }
    for &pa in neg {
        let got = lookup_pte_in_pml4(root, pa);
        if got != 0 || !audit_pte_for_view(rl, V1L_VIEW, pa >> 12, got) {
            fatal_halt("FATAL: V1L forbidden mapping\n");
        }
    }
    if lookup_pte_in_pml4(root, RING3_EXIT_GUARD_VA) != 0
        || (fb != 0 && lookup_pte_in_pml4(root, fb) != 0) {
        fatal_halt("FATAL: V1L exit or FB mapped\n");
    }
}

fn v1l_leaf(i: usize, d: &AttemptDescriptorV2) -> Option<u64> {
    let g = &d.grant;
    match i {
        // Only map_chunk may install a cache leaf, after both map auditors.
        0 => None,
        2 => Some(g.stack_pfn as u64),
        4 => Some(g.ctx_pfn as u64),
        6 => Some(g.scalar_out_pfn as u64),
        8..=295 => {
            let (a, _) = v1l_range(d, (i - 8) / 9)?;
            let k = (i - 8) % 9;
            (k < a.page_count as usize).then_some(a.base_pfn as u64 + k as u64)
        }
        _ => None,
    }
}

// The legacy list is independent of the fast classifier. Keep it in HAL
// storage and release the reset frame before entering the locked insertion.
static V1L_SLOW_LIST: crate::KCell<RegionList> = crate::KCell::new();

#[inline(never)]
fn reset_v1l_list(slot: &mut Option<RegionList>) -> &mut RegionList {
    slot.insert(RegionList::new())
}

#[inline(never)]
unsafe fn v1l_frames() -> StaticFrames {
    StaticFrames {
        kpti: v1l_kpti().map(|(pa, _)| u32::try_from(pa >> 12).ok().unwrap()),
        tables: u32::try_from(ptr::addr_of!(V1L_PT) as u64 >> 12).ok().unwrap(),
    }
}

#[inline(never)]
unsafe fn v1l_boot_witness() {
    let s = v1l_frames();
    let b = v1l_code() >> 12;
    let pool = v1l_pool_geometry().base_pfn;
    if pool != b + 11 || b + V1L_PAGE_COUNT as u64 > cap_pt::MAX_PFN_39 || s.tables as u64 + 11 > cap_pt::MAX_PFN_39 {
        fatal_halt("FATAL: V1L static bounds\n");
    }
    let block = |i: usize| PageRange { elem: ElemType::I64, base_pfn: pool as u32 + 8 * i as u32, page_count: 8 };
    let code = b as u32;
    let g = AttemptPageGrantV2 {
        dom_id: DOM_V1L, code_pfn: code, stack_pfn: code+8, ctx_pfn: code+9, scalar_out_pfn: code+10,
        ro_in: core::array::from_fn(block), ro_in_count: 16,
        rw_out: core::array::from_fn(|i| block(32+i)), rw_out_count: 16,
        declared_out_count: 16, expected_nrows: MAX_V1L_ROWS, region_lens: [MAX_V1L_ROWS as u16; MAX_LOGICAL_REGIONS],
    };
    V1L_SLOW_LIST.with(|slot| {
        for write in [false, true] {
            let h = system_isolation_v2::grant::select_half(&g,write);
            let spare = PageRange { page_count: if write { 0 } else { 16*8 }, ..block(16) };
            let rl = reset_v1l_list(slot);
            if !build_v1l_regions(rl,&s,Some(&h),spare) || rl.count() != if write { 28 } else { 29 } {
                fatal_halt("FATAL: V1L maximal RegionList overlap or bounds\n");
            }
            for p in s.kpti.into_iter().chain(s.tables..s.tables+11).map(u64::from).chain(b..b+V1L_PAGE_COUNT as u64) {
                let other = if write { pool..pool+128 } else { pool+256..pool+384 };
                let ft = lookup_v1l_ft(&s,Some(&g),p);
                let pte = encode_canonical_pte(p,allowed_rights(V1L_VIEW,ft));
                if other.contains(&p) {
                    if rl.lookup(p) != FrameType::Unused || audit_pte_for_view(rl,V1L_VIEW,p,pte) {
                        fatal_halt("FATAL: V1L cross-half leaf\n");
                    }
                } else if rl.lookup(p) != ft || !audit_pte_agreement(rl,V1L_VIEW,ft,p,pte) {
                    fatal_halt("FATAL: V1L maximal lookup mismatch\n");
                }
            }
        }
    });
}

const V1L_USER_LINK: u64 = PTE_US_LINK | cap_pt::PTE_A;

#[inline(never)]
unsafe fn assert_v1l_seals() {
    for i in 1..=9 {
        let pa = ptr::addr_of!(V1L_PT) as u64 + i * 4096;
        assert_kernel_page_sro(pa, "FATAL: V1L upper table not identity S_RO\n");
    }
}

#[inline(never)]
unsafe fn audit_v1l_fast(active: Option<&AttemptCapV2>) -> usize {
    assert_v1l_seals();
    let sup = ptr::addr_of!(V1L_PT.sup_pdpt) as u64 | PTE_SUP_LINK | cap_pt::PTE_A;
    let user = if active.is_some() { ptr::addr_of!(V1L_PT.usr_pdpt) as u64 | V1L_USER_LINK } else { 0 };
    if ptr::read_volatile(ptr::addr_of!(V1L_PT.usr_pdpt.0[0]))
            != (ptr::addr_of!(V1L_PT.usr_pd) as u64 | V1L_USER_LINK)
        || ptr::read_volatile(ptr::addr_of!(V1L_PT.usr_pd.0[0]))
            != (ptr::addr_of!(V1L_PT.usr_pt) as u64 | V1L_USER_LINK) {
        fatal_halt("FATAL: V1L sealed user link\n");
    }
    for i in 0..512 {
        let want = match i { 0 => sup, 2 => user, _ => 0 };
        if ptr::read_volatile(ptr::addr_of!(V1L_PT.pml4.0[i])) != want {
            fatal_halt("FATAL: V1L unexpected root entry\n");
        }
    }

    let s = v1l_frames();
    let b = v1l_code() >> 12;
    let mut seen = [0u64; 7];
    let mut leaves = 0usize;
    for i in 0..512 {
        let actual = ptr::read_volatile(ptr::addr_of!(V1L_PT.usr_pt.0[i]));
        match active.and_then(|c| v1l_leaf(i, c.desc()).map(|p| (c, p))) {
            None => if actual != 0 { fatal_halt("FATAL: V1L nonzero guard or inactive leaf\n"); },
            Some((cap, p)) => {
                let k = p.wrapping_sub(b) as usize;
                if k < V1L_CODE_SLOTS || k >= V1L_PAGE_COUNT || p.wrapping_sub(s.tables as u64) < 11 || seen[k/64] & (1 << (k%64)) != 0 {
                    fatal_halt("FATAL: V1L foreign, table or repeated user frame\n");
                }
                seen[k/64] |= 1 << (k%64);
                let ft = lookup_v1l_ft(&s, Some(cap.grant()), p);
                let r = cap.planned_ring3_rights_for_pfn(p);
                if !r.present || !r.user || r != allowed_rights(V1L_VIEW, ft)
                    || !audit_pte_ft(V1L_VIEW, ft, p, actual) {
                    fatal_halt("FATAL: V1L cap, frame or canonical PTE mismatch\n");
                }
                leaves += 1;
            }
        }
    }
    let expected = active.map_or(0, |cap| {
        let g = cap.grant();
        3 + g.ro_in.get(..g.ro_in_count).unwrap().iter()
            .chain(g.rw_out.get(..g.rw_out_count).unwrap())
            .map(|a| a.page_count as usize).sum::<usize>()
    });
    if leaves != expected { fatal_halt("FATAL: V1L fast leaf count\n"); }
    leaves
}

#[inline(never)]
unsafe fn audit_v1l(active: Option<&AttemptCapV2>, lapic: u64, fb: u64, differential: bool) {
    let leaves = audit_v1l_fast(active);
    if differential {
        V1L_SLOW_LIST.with(|slot| {
            let mut judged = 0;
            let mut passes = 0;
            for write in [false, true] {
                let rl = reset_v1l_list(slot);
                judged += audit_v1l_slow(rl, active, lapic, fb, write);
                passes |= if write { 2 } else { 1 };
            }
            if passes != 3 || judged != leaves { fatal_halt("FATAL: V1L differential leaf count\n"); }
        });
    }
}

#[inline(never)]
unsafe fn audit_v1l_slow(rl: &mut RegionList, active: Option<&AttemptCapV2>,
                         lapic: u64, fb: u64, write: bool) -> usize {
    let expected = populate_v1l_region_list(rl, active, write);
    let root = ptr::addr_of!(V1L_PT.pml4);
    let neg = [ptr::addr_of!(KERNEL_SECRET_PAGE) as u64, ptr::addr_of!(COL_A_PAGE) as u64,
        ptr::addr_of!(COL_B_PAGE) as u64, lapic, ptr::addr_of!(DOM2_COL_PAGE) as u64,
        ptr::addr_of!(KPTI_CLEAN_XSAVE_PAGE) as u64];
    let link = if active.is_some() { ptr::addr_of!(V1L_PT.usr_pdpt) as u64 | V1L_USER_LINK } else { 0 };
    if ptr::read_volatile(ptr::addr_of!(V1L_PT.pml4.0[2])) != link {
        fatal_halt("FATAL: V1L root link\n");
    }
    audit_domain_pml4_exhaustive_v1l(root, rl, &neg, fb, expected, active, write);
    let s = v1l_frames();
    for i in 0..512 {
        let actual = ptr::read_volatile(ptr::addr_of!(V1L_PT.usr_pt.0[i]));
        if rw_slot(active, i) != write { continue; }
        let want = match active.and_then(|cap| v1l_leaf(i, cap.desc()).map(|p| (cap,p))) {
            Some((cap,p)) => {
                let rights = cap.planned_ring3_rights_for_pfn(p);
                let ft = rl.lookup(p);
                if !rights.present || !rights.user || rights != allowed_rights(V1L_VIEW, ft)
                    || ft != lookup_v1l_ft(&s, Some(cap.grant()), p) {
                    fatal_halt("FATAL: V1L cap vs frame rights\n");
                }
                encode_canonical_pte(p, rights)
            }
            None => 0,
        };
        if actual != want || lookup_pte_in_pml4(root, USER_CODE_VA + i as u64 * 4096) != want {
            fatal_halt("FATAL: V1L unexpected leaf or guard\n");
        }
    }
    expected
}

unsafe fn v1l_zero_pages(p: *mut u64, pages: usize) {
    for i in 0..pages * 512 { ptr::write_volatile(p.add(i), 0); }
}

// Byte bounds are checked before a single tail byte is touched. Use aligned
// full words for the bulk, leaving a byte loop for an unaligned prefix.
unsafe fn clear_tail(a: PageRange, rows: usize) {
    let base = ((a.base_pfn as u64) << 12) as *mut u8;
    let used_bytes = rows * a.elem.bytes();
    let mut offset = used_bytes;
    let end = a.page_count as usize * 4096;
    if offset > end { fatal_halt("FATAL: V1L prefix bounds\n"); }
    while offset % 8 != 0 { ptr::write_volatile(base.add(offset), 0); offset += 1; }
    while offset < end { ptr::write_volatile(base.add(offset).cast::<u64>(), 0); offset += 8; }
    // Separate volatile pass, including the partial word at the boundary.
    let mut check = used_bytes;
    while check % 8 != 0 {
        if ptr::read_volatile(base.add(check)) != 0 { fatal_halt("FATAL: V1L C1 readback\n"); }
        check += 1;
    }
    while check < end {
        if ptr::read_volatile(base.add(check).cast::<u64>()) != 0 { fatal_halt("FATAL: V1L C1 readback\n"); }
        check += 8;
    }
}

pub(crate) unsafe fn read_element(a: PageRange, i: usize) -> i64 {
    let p = ((a.base_pfn as u64) << 12) as *const u8;
    match a.elem {
        ElemType::I64 => ptr::read_volatile(p.cast::<i64>().add(i)),
        ElemType::U32 => ptr::read_volatile(p.cast::<u32>().add(i)) as i64,
        ElemType::U8 => ptr::read_volatile(p.add(i)) as i64,
    }
}

#[inline(never)]
pub(crate) unsafe fn v1l_ingress(cap: &IngressCapV2, init: impl Fn(usize, usize) -> i64, lapic: u64, fb: u64) {
    audit_v1l(None, lapic, fb, true);
    if !v1l_detached() { fatal_halt("FATAL: V1L linked ingress\n"); }
    let d = cap.desc();
    for c in 0..d.grant.declared_out_count {
        let a = d.grant.rw_out[c];
        let n = d.grant.region_lens[region_of(d.rw_mask,c)] as usize;
        let col = ((a.base_pfn as u64) << 12) as *mut u8;
        if n > MAX_V1L_ROWS || n*a.elem.bytes() > a.page_count as usize*4096 {
            fatal_halt("FATAL: V1L ingress bounds\n");
        }
        for j in 0..n {
            let value = init(c,j);
            match a.elem {
                ElemType::I64 => ptr::write_volatile(col.cast::<i64>().add(j),value),
                ElemType::U32 => ptr::write_volatile(col.cast::<u32>().add(j),value as u32),
                ElemType::U8 => ptr::write_volatile(col.add(j),value as u8),
            }
        }
        clear_tail(a, n);
    }
}

pub(crate) unsafe fn v1l_copy_region(cap: &AttemptCapV2, r: usize, dst: &mut [i64]) {
    let Some((a, false)) = v1l_range(cap.desc(), r) else { fatal_halt("FATAL: V1L input\n"); };
    if dst.len() != cap.grant().region_lens[r] as usize { fatal_halt("FATAL: V1L copy length\n"); }
    for (i, v) in dst.iter_mut().enumerate() { *v = read_element(a,i); }
}

pub(crate) unsafe fn v1l_region_matches(cap: &AttemptCapV2, r: usize, src: &[i64]) -> bool {
    let Some((a, writable)) = v1l_range(cap.desc(), r) else { return false; };
    let p = ((a.base_pfn as u64) << 12) as *const i64;
    if src.len() != cap.grant().region_lens[r] as usize { return false; }
    for (j, &v) in src.iter().enumerate() {
        if read_element(a,j) != v { return false; }
    }
    if writable {
        for j in src.len()*a.elem.bytes()..a.page_count as usize * 4096 {
            if ptr::read_volatile(p.cast::<u8>().add(j)) != 0 { return false; }
        }
    }
    true
}

pub(crate) unsafe fn v1l_scalar() -> i64 {
    ptr::read_volatile(ptr::addr_of!(V1L_PAGES.scalar.scalar_export))
}

pub(crate) unsafe fn v1l_regs_match(expected: &[i64; 32]) -> bool {
    for (i, &value) in expected.iter().enumerate() {
        if ptr::read_volatile(ptr::addr_of!(V1L_PAGES.scalar.regs[i])) != value { return false; }
    }
    true
}

// Ring 3 has exited. Keep only one volatile sample of each untrusted field.
// Do not modify any candidate until the entire set has passed validation.
#[inline(never)]
pub(crate) unsafe fn v1l_collect(cap: &AttemptCapV2, clean: bool) -> (ExitV2, [usize; MAX_SNAP_BLOCKS]) {
    let g = cap.grant();
    let fuel = ptr::read_volatile(ptr::addr_of!(V1L_PAGES.scalar.fuel_exhausted));
    let mut out_lens = [0usize; MAX_SNAP_BLOCKS];
    let mut valid = true;
    for j in 0..g.declared_out_count {
        let r = region_of(cap.desc().rw_mask, j);
        let n = ptr::read_volatile(ptr::addr_of!(V1L_PAGES.scalar.active_lens[r]));
        valid &= n <= g.region_lens[r] as u64;
        out_lens[j] = n as usize;
    }
    // Check the reserved words before erasure, including on failed exits.
    for i in 0..446 {
        valid &= ptr::read_volatile(ptr::addr_of!(V1L_PAGES.scalar.reserved[i])) == 0;
    }
    let exit = if fuel != 0 {
        ExitV2::FuelExhausted
    } else if !valid {
        ExitV2::Fault
    } else if !clean {
        ExitV2::Interrupted
    } else {
        // A shortened result still owns its entire granted interval. Clear
        // even complete excess pages, using only the validated stack copy.
        for j in 0..g.declared_out_count {
            let range = g.rw_out[j];
            clear_tail(range, out_lens[j]);
        }
        ExitV2::Clean { nrows: g.expected_nrows, ncols: g.declared_out_count, scalar: v1l_scalar() }
    };
    (exit, out_lens)
}

#[inline(never)]
pub(crate) unsafe fn v1l_map(cap: &AttemptCapV2, lapic: u64, fb: u64, differential: bool) {
    v1l_check_grant(cap);
    if !V1L_CODE_CACHE.with(|cache| cache.as_mut().unwrap().link()) {
        fatal_halt("FATAL: V1L link while loading\n");
    }
    if V1L_PT.pml4.0[2] != 0 { fatal_halt("FATAL: V1L remap\n"); }
    v1l_zero_pages(ptr::addr_of_mut!(V1L_PAGES.stack).cast(), 1);
    v1l_zero_pages(ptr::addr_of_mut!(V1L_PAGES.scalar).cast(), 1);
    let d = cap.desc();
    for r in 0..MAX_LOGICAL_REGIONS {
        ptr::write_volatile(ptr::addr_of_mut!(V1L_PAGES.scalar.active_lens[r]), d.grant.region_lens[r] as u64);
    }
    // Build in place to avoid putting the expanded ABI on the kernel stack.
    let ctx = ptr::addr_of_mut!(V1L_PAGES.ctx).cast::<AttemptCtxV1L>();
    v1l_zero_pages(ctx.cast(), 1);
    ptr::write_volatile(ptr::addr_of_mut!((*ctx).scalar_out_ptr), USER_CODE_VA + 0x6000);
    for r in 0..MAX_LOGICAL_REGIONS {
        if let Some((a, writable)) = v1l_range(d, r) {
            if writable { v1l_zero_pages(((a.base_pfn as u64) << 12) as *mut u64, a.page_count as usize); }
            let (addr,len) = if r < 16 {
                (ptr::addr_of_mut!((*ctx).region_ptrs[r]), ptr::addr_of_mut!((*ctx).region_lens[r]))
            } else {
                (ptr::addr_of_mut!((*ctx).high_ptrs[r-16]), ptr::addr_of_mut!((*ctx).high_lens[r-16]))
            };
            ptr::write_volatile(addr, region_va(r));
            ptr::write_volatile(len, d.grant.region_lens[r] as u64);
        }
    }
    let pt = ptr::addr_of_mut!(V1L_PT.usr_pt).cast::<u64>();
    for i in 0..512 {
        if let Some(p) = v1l_leaf(i, d) {
            ptr::write_volatile(pt.add(i), encode_canonical_pte(p, cap.planned_ring3_rights_for_pfn(p)));
        }
    }
    ptr::write_volatile(ptr::addr_of_mut!(V1L_PT.pml4.0[2]), ptr::addr_of!(V1L_PT.usr_pdpt) as u64 | V1L_USER_LINK);
    audit_v1l(Some(cap), lapic, fb, differential);
}

#[inline(never)]
pub(crate) unsafe fn v1l_revoke(lapic: u64, fb: u64, differential: bool) {
    ptr::write_volatile(ptr::addr_of_mut!(V1L_PT.pml4.0[2]), 0);
    v1l_zero_pages(ptr::addr_of_mut!(V1L_PT.usr_pt).cast(), 1);
    V1L_CODE_CACHE.with(|cache| cache.as_mut().unwrap().unlink());
    v1l_zero_pages(ptr::addr_of_mut!(V1L_PAGES.stack).cast(), 2);
    let scalar = ptr::addr_of_mut!(V1L_PAGES.scalar).cast::<u64>();
    v1l_zero_pages(scalar, 1);
    for i in 0..512 {
        if ptr::read_volatile(scalar.add(i)) != 0 { fatal_halt("FATAL: V1L scalar revoke\n"); }
    }
    assert_v1l_cache_seals();
    audit_v1l(None, lapic, fb, differential);
}

/// (Theorem R1/R3/R6 Hardware Barrier) Volatile-scrub ALL `384` pages (`1.5 MiB`) of
/// `V1L_PAGES.pool`, verify `V1L_PT.pml4[2] == 0` (user PTEs unmapped), AND issue a
/// synchronous `CR3` reload full TLB flush (`CR4.PGE = 0`)!
#[inline(never)]
pub(crate) unsafe fn v1l_scrub_pool_and_flush_tlb() -> (bool, bool) {
    let pool_ptr = ptr::addr_of_mut!(V1L_PAGES.pool).cast::<u8>();
    let pool_bytes = POOL_PAGES * 4096;
    crate::secret::hal_explicit_zero(pool_ptr, pool_bytes);
    let pte_unmapped = ptr::read_volatile(ptr::addr_of!(V1L_PT.pml4.0[2])) == 0;
    crate::cpu::write_cr3(crate::cpu::read_cr3());
    crate::cpu::mfence();
    (pte_unmapped, true)
}

#[inline(never)]
unsafe fn build_v1l_domain(lapic: u64, fb: u64) {
    v1l_boot_witness();
    for (pa, ft) in v1l_kpti() {
        map_kpti_sup_page(ptr::addr_of_mut!(V1L_PT), pa,
            encode_canonical_pte(pa >> 12, allowed_rights(V1L_VIEW, ft)));
    }
    // SDM 093 Vol. 3A §5.8. Pre-set A on every present non-leaf before
    // sealing. Canonical KPTI leaves already include A, and D when writable.
    V1L_PT.pml4.0[0] |= cap_pt::PTE_A;
    for i in 1..=3 {
        let entries = (ptr::addr_of!(V1L_PT) as u64 + i * 4096) as *mut u64;
        for j in 0..512 {
            let e = ptr::read_volatile(entries.add(j));
            if e != 0 { ptr::write_volatile(entries.add(j), e | cap_pt::PTE_A); }
        }
    }
    V1L_PT.usr_pd.0[0] = ptr::addr_of!(V1L_PT.usr_pt) as u64 | V1L_USER_LINK;
    V1L_PT.usr_pdpt.0[0] = ptr::addr_of!(V1L_PT.usr_pd) as u64 | V1L_USER_LINK;
    for i in 1..=9 {
        let pa = ptr::addr_of!(V1L_PT) as u64 + i * 4096;
        let ro = encode_leaf_4k(pa, PageRights::ReadOnly, MemType::Wb).unwrap();
        if !set_4k_pte_and_invlpg(pa, ro) { fatal_halt("FATAL: V1L upper seal\n"); }
    }
    V1L_CODE_CACHE.with(|cache| *cache = Some(V1LCodeCache::new()));
    v1l_uninstall();
    v1l_revoke(lapic, fb, true);
    serial_str("V1L_DOMAIN: OK cr3=");
    serial_hex(ptr::addr_of!(V1L_PT) as u64);
    serial_str(" code_pfn=");
    serial_hex(v1l_code() >> 12);
    serial_str(" pool_pfn=");
    serial_hex(v1l_pool_geometry().base_pfn);
    serial_str(" blocks=48 stride=9 rl=16+22/32 (OPT) audited=7 upper_sro=9 maximal_rl=29\n");
}

use beat_pub::{AttemptCap, AttemptPageGrant};
use crate::types::V1GrantPfns;

pub(crate) unsafe fn v1_pfns() -> V1GrantPfns {
    let b = ptr::addr_of!(V1.code) as u64 >> 12;
    V1GrantPfns {
        code: b, stack: b+1, ctx: b+2, scalar: b+11,
        ro: core::array::from_fn(|i| b+3+i as u64),
        rw: core::array::from_fn(|i| b+12+i as u64),
    }
}

#[inline(never)]
pub(crate) unsafe fn v1_check_grant(g: &AttemptPageGrant) {
    let p = v1_pfns();
    if g.dom_id != 4 || g.code_pfn != p.code || g.stack_pfn != p.stack
        || g.ctx_pfn != p.ctx || g.scalar_out_pfn != p.scalar
        || g.ro_in_count > 8 || g.rw_out_count > 12
        || g.ro_in_pfns != p.ro || g.rw_out_pfns != p.rw {
        fatal_halt("FATAL: V1 grant does not name the dedicated pages\n");
    }
}

pub(crate) unsafe fn v1_input(i: usize, vals: &[i64; 8]) {
    if V1_PT.pml4.0[2] != 0 || i >= 8 { fatal_halt("FATAL: V1 input staging\n"); }
    let page = ptr::addr_of_mut!(V1.ro[i]).cast::<u8>();
    crate::memset(page, 0, 4096);
    crate::memcpy(page, vals.as_ptr().cast(), 64);
}

pub(crate) unsafe fn v1_read(ro: bool, i: usize, row: usize) -> i64 {
    let page = if ro { ptr::addr_of!(V1.ro[i]) } else { ptr::addr_of!(V1.rw[i]) };
    ptr::read_volatile(page.cast::<i64>().add(row))
}

pub(crate) unsafe fn v1_scalar() -> i64 {
    ptr::read_volatile(ptr::addr_of!(V1.scalar).cast::<i64>())
}

unsafe fn clear_attempt() {
    crate::memset(ptr::addr_of_mut!(V1.stack).cast(), 0, 4096);
    crate::memset(ptr::addr_of_mut!(V1.scalar).cast(), 0, 4096);
    crate::memset(ptr::addr_of_mut!(V1.rw).cast(), 0, 12 * 4096);
}

pub(crate) unsafe fn v1_code() -> u64 { ptr::addr_of!(V1.code) as u64 }

pub(crate) unsafe fn v1_check_scrubbed() {
    let pa = v1_code();
    assert_kernel_page_sro(pa, "FATAL: V1 code is writable\n");
    for i in 0..4096 {
        if ptr::read_volatile((pa as *const u8).add(i)) != 0xcc {
            fatal_halt("FATAL: V1 residual code\n");
        }
    }
}

#[inline(never)]
pub(crate) unsafe fn v1_revoke(lapic: u64, fb: u64) {
    // Only the kernel CR3 is live. PGE and PCIDE are off, so the next CR3
    // load flushes prior user translations before they could be reused.
    ptr::write_volatile(ptr::addr_of_mut!(V1_PT.pml4.0[2]), 0);
    crate::memset(ptr::addr_of_mut!(V1_PT.usr_pt).cast(), 0, 4096);
    clear_attempt();
    crate::memset(ptr::addr_of_mut!(V1.ctx).cast(), 0, 4096);
    crate::memset(ptr::addr_of_mut!(V1.ro).cast(), 0, 8 * 4096);
    let pa = v1_code();
    let loading = ptable::encode_block_code_pte(pa, ptable::BlockPhase::Loading).unwrap();
    if !set_4k_pte_and_invlpg(pa, loading) { fatal_halt("FATAL: V1 scrub loading\n"); }
    crate::memset(pa as *mut u8, 0xcc, 4096);
    let ro = encode_leaf_4k(pa, PageRights::ReadOnly, MemType::Wb).unwrap();
    if !set_4k_pte_and_invlpg(pa, ro) { fatal_halt("FATAL: V1 scrub seal\n"); }
    let _ = crate::cpu::cpuid(0, 0);
    v1_check_scrubbed();
    audit_v1(None, lapic, fb);
}

#[inline(never)]
pub(crate) unsafe fn v1_map(cap: &AttemptCap, map: &[u8; 16], ro: u16, rw: u16, lapic: u64, fb: u64) {
    let g = cap.desc().grant;
    v1_check_grant(&g);
    if V1_PT.pml4.0[2] != 0 || ro & rw != 0 || ro.count_ones() as usize != g.ro_in_count
        || rw.count_ones() as usize != g.rw_out_count {
        fatal_halt("FATAL: invalid V1 masks\n");
    }
    clear_attempt();
    let mut ctx = AttemptCtxV1 { region_ptrs: [0; 16], scalar_out_ptr: USER_CODE_VA + 0x6000 };
    let mut ri = 0;
    let mut wi = 0;
    for r in 0..16 {
        let (page, idx) = if ro & (1<<r) != 0 {
            ri += 1;
            (8, ri-1)
        } else if rw & (1<<r) != 0 {
            wi += 1;
            (17, wi-1)
        } else { continue };
        if map[r] != idx { fatal_halt("FATAL: V1 region order\n"); }
        ctx.region_ptrs[r] = USER_CODE_VA + (page + idx as u64)*4096;
    }
    ptr::write_volatile(ptr::addr_of_mut!(V1.ctx).cast::<AttemptCtxV1>(), ctx);
    let pt = ptr::addr_of_mut!(V1_PT.usr_pt.0).cast::<u64>();
    for i in 0..512 {
        if let Some(pfn) = v1_leaf(i, &g) {
            ptr::write_volatile(pt.add(i), encode_canonical_pte(pfn, cap.planned_ring3_rights_for_pfn(pfn)));
        }
    }
    V1_PT.usr_pd.0[0] = ptr::addr_of!(V1_PT.usr_pt) as u64 | PTE_US_LINK;
    V1_PT.usr_pdpt.0[0] = ptr::addr_of!(V1_PT.usr_pd) as u64 | PTE_US_LINK;
    V1_PT.pml4.0[2] = ptr::addr_of!(V1_PT.usr_pdpt) as u64 | PTE_US_LINK;
    audit_v1(Some(cap), lapic, fb);
}

fn v1_leaf(i: usize, g: &AttemptPageGrant) -> Option<u64> {
    match i {
        0 => Some(g.code_pfn),
        2 => Some(g.stack_pfn),
        4 => Some(g.ctx_pfn),
        6 => Some(g.scalar_out_pfn),
        8..=15 if i-8 < g.ro_in_count => Some(g.ro_in_pfns[i-8]),
        17..=28 if i-17 < g.rw_out_count => Some(g.rw_out_pfns[i-17]),
        _ => None,
    }
}

#[inline(never)]
unsafe fn audit_v1(active: Option<&AttemptCap>, lapic: u64, fb: u64) {
    let mut rl = RegionList::new();
    let grant = active.map(|cap| cap.desc().grant);
    populate_domain_region_list(&mut rl, lapic, false, grant.map(|g| (g.ro_in_count, g.rw_out_count)));
    let root = ptr::addr_of!(V1_PT.pml4);
    let neg = [ptr::addr_of!(KERNEL_SECRET_PAGE) as u64, ptr::addr_of!(COL_A_PAGE) as u64,
        ptr::addr_of!(COL_B_PAGE) as u64, lapic, ptr::addr_of!(DOM2_COL_PAGE) as u64,
        ptr::addr_of!(KPTI_CLEAN_XSAVE_PAGE) as u64];
    let expected = grant.map_or(7, |g| 11 + g.ro_in_count + g.rw_out_count);
    let link = if active.is_some() { ptr::addr_of!(V1_PT.usr_pdpt) as u64 | PTE_US_LINK } else { 0 };
    if ptr::read_volatile(ptr::addr_of!(V1_PT.pml4.0[2])) != link {
        fatal_halt("FATAL: V1 root link\n");
    }
    for i in 0..512 {
        let actual = ptr::read_volatile(ptr::addr_of!(V1_PT.usr_pt.0[i]));
        let want = match (active, grant.as_ref().and_then(|g| v1_leaf(i, g))) {
            (Some(cap), Some(pfn)) => {
                let rights = cap.planned_ring3_rights_for_pfn(pfn);
                if !rights.present || !rights.user || rights != allowed_rights(V1_VIEW, rl.lookup(pfn)) {
                    fatal_halt("FATAL: V1 AttemptCap / cap_pt disagreement\n");
                }
                encode_canonical_pte(pfn, rights)
            }
            _ => 0,
        };
        if actual != want || (active.is_some() && lookup_pte_in_pml4(root, USER_CODE_VA + (i as u64)*4096) != want) {
            fatal_halt("FATAL: V1 unexpected leaf or guard\n");
        }
    }
    audit_domain_pml4_exhaustive_n(root, V1_VIEW, &rl, &neg, fb, expected);
}

// A watermark measures the deepest changed byte, including the caller chain.
// Never touch the current frame, even if the probe is above its bottom.
#[inline(never)]
pub fn kstack_paint() {
    let probe = 0u8;
    unsafe {
        let start = ptr::addr_of_mut!(KSTACK_GUARDED.stack).cast::<u8>();
        let limit = (ptr::addr_of!(probe) as u64).min(read_rsp()).saturating_sub(256);
        if limit <= start as u64 || limit >= start as u64 + 16384 {
            fatal_halt("FATAL: watermark outside guarded stack\n");
        }
        for i in 0..(limit - start as u64) as usize {
            ptr::write_volatile(start.add(i), 0xa5 ^ (i as u8));
        }
    }
}

#[inline(never)]
pub fn kstack_high_water() -> u64 {
    unsafe {
        let start = ptr::addr_of!(KSTACK_GUARDED.stack).cast::<u8>();
        for i in 0..16384 {
            if ptr::read_volatile(start.add(i)) != (0xa5 ^ (i as u8)) { return (16384-i) as u64; }
        }
    }
    0
}

/// Hardware Torn-Column Enforcement (DOM1): unmaps DOM1's `USER_COL_VA` (`PT[4] = 0`) so any
/// Ring-3 read/write to a torn column physically traps `#PF` until zeroed and remapped!
#[inline(never)]
pub(crate) unsafe fn unmap_dom1_col_torn() {
    ptr::write_volatile((*ptr::addr_of_mut!(DOM1_PT)).usr_pt.0.as_mut_ptr().add(4), 0);
    invlpg(USER_COL_VA);
}

/// Restores DOM1's canonical Verus-encoded `USER_COL_VA` PTE (`PT[4]`) after zeroing.
#[inline(never)]
pub(crate) unsafe fn remap_dom1_col_clean() {
    let col_pa = ptr::addr_of!(COL_A_PAGE) as u64;
    let pte = encode_canonical_pte(
        col_pa >> 12,
        allowed_rights(View::Domain { dom: 1 }, FrameType::Column { owner: 1, readers_mask: 0 }),
    );
    ptr::write_volatile((*ptr::addr_of_mut!(DOM1_PT)).usr_pt.0.as_mut_ptr().add(4), pte);
    invlpg(USER_COL_VA);
}

/// Hardware Torn-Column Enforcement (DOM2): unmaps DOM2's `USER_COL_VA` (`PT[4] = 0`) so any
/// Ring-3 read/write to a torn column physically traps `#PF` until zeroed and remapped!
#[inline(never)]
pub(crate) unsafe fn unmap_dom2_col_torn() {
    ptr::write_volatile((*ptr::addr_of_mut!(DOM2_PT)).usr_pt.0.as_mut_ptr().add(4), 0);
    invlpg(USER_COL_VA);
}

/// Restores DOM2's canonical Verus-encoded `USER_COL_VA` PTE (`PT[4]`) after zeroing.
#[inline(never)]
pub(crate) unsafe fn remap_dom2_col_clean() {
    let col_pa = ptr::addr_of!(DOM2_COL_PAGE) as u64;
    let pte = encode_canonical_pte(
        col_pa >> 12,
        allowed_rights(View::Domain { dom: 2 }, FrameType::Column { owner: 2, readers_mask: 0 }),
    );
    ptr::write_volatile((*ptr::addr_of_mut!(DOM2_PT)).usr_pt.0.as_mut_ptr().add(4), pte);
    invlpg(USER_COL_VA);
}

/// Lightweight canonical `U_RO` remap of DOM2 `PT[6]` -> `COL_A_PAGE` (no 2 KiB RegionList on stack).
#[inline(never)]
pub(crate) unsafe fn remap_dom2_ro_col_to_dom1_col_a_fast() {
    let col_a_pa = ptr::addr_of!(COL_A_PAGE) as u64;
    let col_a_pfn = col_a_pa >> 12;
    let ft = FrameType::Column { owner: 1, readers_mask: 1u64 << 2 };
    let pte = encode_canonical_pte(col_a_pfn, allowed_rights(View::Domain { dom: 2 }, ft));
    let is_u_ro = (pte & PTE_P) != 0
        && (pte & (1u64 << 1)) == 0
        && (pte & (1u64 << 2)) != 0
        && (pte & (1u64 << 63)) != 0;
    if !is_u_ro {
        fatal_halt("FATAL: DOM2 shared column PTE is not strictly U_RO\n");
    }
    ptr::write_volatile((*ptr::addr_of_mut!(DOM2_PT)).usr_pt.0.as_mut_ptr().add(6), pte);
}

/// Maps DOM1's `COL_A_PAGE` into DOM2's `USER_RO_COL_VA` (`PT[6]`) strictly as `U_RO` and
/// re-runs the FULL exhaustive 4-level `cap_pt` sweep over `DOM2_PT.pml4` against the 18-entry
/// `RegionList` (proving exact 11 leaves, 0 duplicate PFNs / no writable alias, and forbidden
/// frames `KERNEL_SECRET_PAGE`, `DOM1_STACK_PAGE`, `COL_B_PAGE`, `LAPIC`, `EXIT_VA`, `GOP FB` P=0).
#[inline(never)]
pub(crate) unsafe fn map_dom2_ro_col_to_dom1_col_a_and_audit(lapic_base: u64, fb_base: u64) {
    remap_dom2_ro_col_to_dom1_col_a_fast();
    let mut rl = RegionList::new();
    populate_domain_region_list(&mut rl, lapic_base, true, None);
    let neg_addrs: [u64; 4] = [
        ptr::addr_of!(KERNEL_SECRET_PAGE) as u64,
        ptr::addr_of!(DOM1_STACK_PAGE) as u64,
        ptr::addr_of!(COL_B_PAGE) as u64,
        lapic_base,
    ];
    let _ = audit_domain_pml4_exhaustive(
        ptr::addr_of!(DOM2_PT.pml4),
        View::Domain { dom: 2 },
        &rl,
        &neg_addrs,
        fb_base,
    );
}

/// Hardware Torn-Producer Defense: unmaps DOM2's `USER_RO_COL_VA` (`PT[6] = 0`) while
/// Producer DOM1's `COL_A_PAGE` is torn so DOM2 physically cannot read torn data.
#[inline(never)]
pub(crate) unsafe fn unmap_dom2_ro_col_on_producer_torn() {
    ptr::write_volatile((*ptr::addr_of_mut!(DOM2_PT)).usr_pt.0.as_mut_ptr().add(6), 0);
}
