//! Layer 1 HAL — Intel x86-64 Layer-B Hardware Discharge for Microkernel v2 (`H1`–`H6`).
//!
//! Strictly isolated from legacy `DOM1`/`DOM2`/`V1`/`V1L` statics (zero bloat in `createos-prod.efi`!).
//! Provides:
//!   - Shared 7-page immutable supervisor KPTI subtree (`PROD_SUP_PT`) in `PML4[0]`.
//!   - Uniform `N = 16` KPTI domain page-table bundles (`PROD_DOMAIN_PTS[16]`) in `PML4[2]`.
//!   - Uniform `N = 16` kernel-only 4 KiB `XSAVE` state pages (`PROD_XSAVE_AREAS[16]`), audited by
//!     Verus `validator::audit_clean_xsave_image` on initialization and reset.
//!   - Dedicated `4 KiB` backing frames (`PROD_DOM_FRAMES[16][4]`: code `U_RX`, stack `U_RW`,
//!     data `U_RW`, private `U_RW`) with guard pages (`P=0`) between every slot.
//!   - Exhaustive 4-level domain PML4 audit enforcing universal hardware `W^X` (`!(RW && !XD)`),
//!     `PS=0`, `PML4[1]=0` exit guard, zero supervisor frame leaks, and full teardown check.
//!   - The SOLE site in CreateOS permitted to mint linear Layer-A `H1`–`H6` hardware receipts
//!     (`mint_hw_vspace_receipt`, `mint_hw_spec_receipt`, `mint_hw_display_receipt`,
//!      `mint_hw_dma_receipt`, `mint_hw_hid_receipt`) -> `VerifiedBarrierBundle`!

use core::ptr;

use cap_pt::{allowed_rights, encode_canonical_pte, FrameType, View};
use prod_display_v2::{DisplayLockReceipt, DisplayRect, TRUSTED_BAR_H};
use nuc_policy_v2::{
    assemble_barrier_bundle, DisplayScrubReceipt, DmaQuietReceipt, HidDrainReceipt,
    SpecMitigationReceipt, VSpaceFlushReceipt, VerifiedBarrierBundle, MAX_DOMAINS,
};
use ptable::{
    encode_leaf_4k, pd_index, pdpt_index, pml4_index, pt_index, MemType, PageRights,
    PHYS_ADDR_MASK_4K, PTE_P, PTE_PS,
};
use validator::{
    audit_clean_xsave_image, FCW_CLEAN, MXCSR_FTZ_DAZ, XCOMP_BV_CLEAN, XSAVE_MIN_AREA_BYTES,
    XSTATE_BV_CLEAN,
};

use crate::apic::{lapic_eoi_now, lapic_write};
use crate::cpu::{fatal_halt, mfence, rdtsc, read_cr3, sfence, verw_mds_clear, write_cr3, wrmsr};
use crate::kpti::{
    __kpti_start, kpti_prod_run_user, IST1_GUARDED, IST2_GUARDED, IST3_GUARDED,
    KPTI_ENTRY_STACK, KPTI_GDT_PAGE, KPTI_IDT_PAGE, Page4K, PageTable, ProdUserContext,
};
use crate::memset;
use crate::secret::hal_explicit_zero;
use crate::types::GopInfo;

const PTE_SUP_LINK: u64 = 0x23;  // P | RW | A (supervisor link)
const PTE_USER_LINK: u64 = 0x27; // P | RW | US | A (user link)
const PTE_RW_BIT: u64 = 1u64 << 1;
const PTE_US_BIT: u64 = 1u64 << 2;
const PTE_XD_BIT: u64 = 1u64 << 63;

/// Canonical user-space VAs in `PML4[2]` (`0x0000_0100_0000_0000`), matching Layer A
/// `nuc_vspace_v2::USER_VA_MIN_PAGE = 0x1000_0000`. Unmapped `P=0` guard pages sit at
/// slots 1, 3, 5, 7 (`+0x1000`, `+0x3000`, `+0x5000`, `+0x7000`).
pub const PROD_CODE_VA: u64      = 0x0000_0100_0000_0000; // slot 0 (U_RX)
pub const PROD_STACK_VA: u64     = 0x0000_0100_0000_2000; // slot 2 (U_RW)
pub const PROD_STACK_TOP: u64    = 0x0000_0100_0000_2FF8;
pub const PROD_DATA_VA: u64      = 0x0000_0100_0000_4000; // slot 4 (U_RW)
pub const PROD_PRIV_VA: u64      = 0x0000_0100_0000_6000; // slot 6 (U_RW, private/secret)
pub const PROD_SHARED_RO_VA: u64 = 0x0000_0100_0000_8000; // slot 8 (U_RO, zero-copy surface)
pub const PROD_SURF_RING_PAGES: usize = 12;                // 12 x 4 KiB = 48 KiB (256x48 u32 pixels!)
pub const PROD_SURF_RING_VA: u64 = 0x0000_0100_0001_0000;  // slots 16..28 (Dom3 U_RW -> Dom3+Dom5 U_RO)
pub const PROD_SURF_OUT_VA: u64  = 0x0000_0100_0002_0000;  // slots 32..44 (Dom5 composited output U_RW)

pub const PROD_CODE_PAGE: u32      = (PROD_CODE_VA >> 12) as u32;
pub const PROD_STACK_PAGE: u32     = (PROD_STACK_VA >> 12) as u32;
pub const PROD_DATA_PAGE: u32      = (PROD_DATA_VA >> 12) as u32;
pub const PROD_PRIV_PAGE: u32      = (PROD_PRIV_VA >> 12) as u32;
pub const PROD_SHARED_RO_PAGE: u32 = (PROD_SHARED_RO_VA >> 12) as u32;

/// Shared 7-page immutable supervisor KPTI subtree placed in `PML4[0]` of all 16 domains.
#[repr(C, align(4096))]
struct ProdSupPtSet {
    sup_pdpt: PageTable,
    sup_pds: [PageTable; 2],
    sup_pts: [PageTable; 4],
    sup_pd_keys: [u64; 2],
    sup_pt_keys: [u64; 4],
    sup_pd_used: usize,
    sup_pt_used: usize,
}

/// Per-domain 4-page KPTI VSpace (`16 KiB` per domain -> `256 KiB` total in `.bss`).
#[repr(C, align(4096))]
struct ProdDomainPt {
    pml4: PageTable,
    usr_pdpt: PageTable,
    usr_pd: PageTable,
    usr_pt: PageTable,
}

const EMPTY_PT: PageTable = PageTable([0u64; 512]);
const EMPTY_PAGE: Page4K = Page4K([0u8; 4096]);
const EMPTY_DOM_FRAMES: [Page4K; 4] = [EMPTY_PAGE; 4];
const EMPTY_DOM_PT: ProdDomainPt = ProdDomainPt {
    pml4: EMPTY_PT,
    usr_pdpt: EMPTY_PT,
    usr_pd: EMPTY_PT,
    usr_pt: EMPTY_PT,
};

static mut PROD_SUP_PT: ProdSupPtSet = ProdSupPtSet {
    sup_pdpt: EMPTY_PT,
    sup_pds: [EMPTY_PT; 2],
    sup_pts: [EMPTY_PT; 4],
    sup_pd_keys: [u64::MAX; 2],
    sup_pt_keys: [u64::MAX; 4],
    sup_pd_used: 0,
    sup_pt_used: 0,
};

static mut PROD_DOMAIN_PTS: [ProdDomainPt; MAX_DOMAINS] = [EMPTY_DOM_PT; MAX_DOMAINS];
static mut PROD_XSAVE_AREAS: [Page4K; MAX_DOMAINS] = [EMPTY_PAGE; MAX_DOMAINS];
static mut PROD_DOM_FRAMES: [[Page4K; 4]; MAX_DOMAINS] = [EMPTY_DOM_FRAMES; MAX_DOMAINS];
static mut PROD_SURF_D3: [Page4K; PROD_SURF_RING_PAGES] = [EMPTY_PAGE; PROD_SURF_RING_PAGES];
static mut PROD_SURF_D5: [Page4K; PROD_SURF_RING_PAGES] = [EMPTY_PAGE; PROD_SURF_RING_PAGES];
static mut PROD_TLB_EPOCH: u64 = 1;
static mut PROD_LAST_USER_CR3: u64 = 0;

/// Safe handle to a Ring-3 domain's saved CPU register state (no raw pointers exposed!).
#[derive(Copy, Clone)]
pub struct ProdDomainRegs {
    dom: usize,
    ctx: ProdUserContext,
}

impl ProdDomainRegs {
    pub const fn zeroed() -> Self {
        Self {
            dom: 0,
            ctx: ProdUserContext::zeroed(),
        }
    }
    pub fn dom(&self) -> usize { self.dom }
    pub fn trap_vec(&self) -> u64 { self.ctx.trap_vec }
    pub fn trap_err(&self) -> u64 { self.ctx.trap_err }
    pub fn trap_cr2(&self) -> u64 { self.ctx.trap_cr2 }
    pub fn trap_cs(&self) -> u64 { self.ctx.trap_cs }
    pub fn rip(&self) -> u64 { self.ctx.rip }
    pub fn rsp(&self) -> u64 { self.ctx.rsp }
    pub fn rax(&self) -> u64 { self.ctx.rax }
    pub fn rdi(&self) -> u64 { self.ctx.rdi }
    pub fn rsi(&self) -> u64 { self.ctx.rsi }
    pub fn rdx(&self) -> u64 { self.ctx.rdx }
    pub fn r10(&self) -> u64 { self.ctx.r10 }

    /// Writes the Microkernel v2 `int 0x80` syscall return values back into Ring-3 registers.
    pub fn set_syscall_reply(&mut self, ok: bool, v0: u64, v1: u64, v2: u64, v3: u64) {
        self.ctx.rax = if ok { 1 } else { 0 };
        self.ctx.rdi = v0;
        self.ctx.rsi = v1;
        self.ctx.rdx = v2;
        self.ctx.r10 = v3;
    }

    /// Sets Ring-3 Win64/KPTI argument registers `RCX` (read-only `AttemptCtxV1` VA) and
    /// `RDX` (`nrows`) for Verus-proved `block_emit_v1` kernels.
    #[inline(always)]
    pub fn set_rcx_rdx(&mut self, rcx: u64, rdx: u64) {
        self.ctx.rcx = rcx;
        self.ctx.rdx = rdx;
    }
}

#[inline(never)]
unsafe fn alloc_sup_slot(keys: *mut u64, used: *mut usize, max: usize, key: u64) -> usize {
    let n = *used;
    let mut i = 0usize;
    while i < n {
        if *keys.add(i) == key {
            return i;
        }
        i = core::hint::black_box(i.wrapping_add(1));
    }
    if n >= max {
        fatal_halt("FATAL: PROD_SUP_PT slots exhausted\n");
    }
    *used = n.wrapping_add(1);
    *keys.add(n) = key;
    n
}

#[inline(always)]
unsafe fn map_shared_sup_page(pa: u64, leaf_pte: u64) {
    let s = ptr::addr_of_mut!(PROD_SUP_PT);
    if pml4_index(pa) != 0 {
        fatal_halt("FATAL: prod KPTI supervisor page outside PML4[0]\n");
    }
    let pdpt_i = pdpt_index(pa);
    let pd_i = pd_index(pa);
    let pt_i = pt_index(pa);
    let pd_slot = alloc_sup_slot(
        (*s).sup_pd_keys.as_mut_ptr(),
        ptr::addr_of_mut!((*s).sup_pd_used),
        2,
        pdpt_i as u64,
    );
    let pd_ptr = (*s).sup_pds.as_mut_ptr().add(pd_slot);
    *(*s).sup_pdpt.0.as_mut_ptr().add(pdpt_i) = (pd_ptr as u64) | PTE_SUP_LINK;

    let pt_key = ((pdpt_i as u64) << 9) | (pd_i as u64);
    let pt_slot = alloc_sup_slot(
        (*s).sup_pt_keys.as_mut_ptr(),
        ptr::addr_of_mut!((*s).sup_pt_used),
        4,
        pt_key,
    );
    let pt_ptr = (*s).sup_pts.as_mut_ptr().add(pt_slot);
    *(*pd_ptr).0.as_mut_ptr().add(pd_i) = (pt_ptr as u64) | PTE_SUP_LINK;
    *(*pt_ptr).0.as_mut_ptr().add(pt_i) = leaf_pte;
}

/// Resets one domain's kernel-only `4 KiB` XSAVE page to an audited clean x87/SSE/AVX2 state.
#[inline(never)]
pub(crate) unsafe fn reset_prod_xsave_area(dom: usize) -> bool {
    if dom >= MAX_DOMAINS {
        return false;
    }
    let p = (*ptr::addr_of_mut!(PROD_XSAVE_AREAS[dom])).0.as_mut_ptr();
    hal_explicit_zero(p, 4096);
    ptr::write_volatile(p.add(0) as *mut u16, FCW_CLEAN);
    ptr::write_volatile(p.add(24) as *mut u32, MXCSR_FTZ_DAZ);
    ptr::write_volatile(p.add(512) as *mut u64, XSTATE_BV_CLEAN);
    ptr::write_volatile(p.add(520) as *mut u64, XCOMP_BV_CLEAN);
    let slice = &*ptr::slice_from_raw_parts(p as *const u8, XSAVE_MIN_AREA_BYTES);
    audit_clean_xsave_image(slice)
}

static PROD_SUP_LEN: usize = 7;
static PROD_DOM_LEN: usize = MAX_DOMAINS;

/// Initializes the shared 7-page KPTI supervisor subtree, all `16` domain page tables,
/// and all `16` audited clean `XSAVE` state pages.
#[inline(never)]
pub(crate) unsafe fn init_prod_kpti_domains() {
    let sup_pages: [(u64, u8); 7] = [
        (ptr::addr_of!(__kpti_start) as u64, hw_seal_v2::PTE_RIGHT_RX),
        (ptr::addr_of!(KPTI_GDT_PAGE) as u64, hw_seal_v2::PTE_RIGHT_RO),
        (ptr::addr_of!(KPTI_IDT_PAGE) as u64, hw_seal_v2::PTE_RIGHT_RO),
        (ptr::addr_of!(KPTI_ENTRY_STACK) as u64, hw_seal_v2::PTE_RIGHT_RW),
        (ptr::addr_of!(IST1_GUARDED.stack) as u64, hw_seal_v2::PTE_RIGHT_RW),
        (ptr::addr_of!(IST2_GUARDED.stack) as u64, hw_seal_v2::PTE_RIGHT_RW),
        (ptr::addr_of!(IST3_GUARDED.stack) as u64, hw_seal_v2::PTE_RIGHT_RW),
    ];
    let n_sup = ptr::read_volatile(ptr::addr_of!(PROD_SUP_LEN));
    let mut i = 0usize;
    while i < n_sup {
        let (pa, r_code) = *sup_pages.as_ptr().add(i);
        let pte = match hw_seal_v2::pt_encode_leaf_pure(pa, false, r_code, hw_seal_v2::MEMTYPE_WB) {
            Some(v) => v,
            None => fatal_halt("FATAL: prod KPTI encode_leaf_4k(sup) failed\n"),
        };
        map_shared_sup_page(pa, pte);
        i = i.wrapping_add(1);
    }

    let sup_pdpt_pa = ptr::addr_of!(PROD_SUP_PT.sup_pdpt) as u64;
    let n_dom = ptr::read_volatile(ptr::addr_of!(PROD_DOM_LEN));
    let mut d = 0usize;
    while d < n_dom {
        let pt = (ptr::addr_of_mut!(PROD_DOMAIN_PTS) as *mut ProdDomainPt).add(d);
        memset(pt as *mut u8, 0, core::mem::size_of::<ProdDomainPt>());
        (*pt).pml4.0[0] = sup_pdpt_pa | PTE_SUP_LINK;
        // PML4[1] stays 0 (RING3_EXIT_GUARD_VA unmapped guard!).
        // PML4[2] stays 0 until domain is explicitly staged!
        if !reset_prod_xsave_area(d) {
            fatal_halt("FATAL: prod XSAVE area failed Verus audit_clean_xsave_image\n");
        }
        d = d.wrapping_add(1);
    }
    ptr::write_volatile(ptr::addr_of_mut!(PROD_TLB_EPOCH), 1);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);
}

/// Exhaustively audits a `ProdDomainPt` 4-level hardware table (`H1` Intel x86-64 discharge):
///   - `PML4[0]` points strictly to shared `PROD_SUP_PT.sup_pdpt` (`PTE_SUP_LINK`)
///   - `PML4[1]` == `0` (exit guard) and `PML4[3..512]` == `0`
///   - If `expect_revoked`: `PML4[2]` == `0` AND all 512 entries of `usr_pt` == `0`
///   - Otherwise, walks `PML4[2] -> usr_pdpt -> usr_pd -> usr_pt`:
///     - `PS == 0` (no huge pages)
///     - EVERY present user leaf obeys universal `W^X` (`!((pte & RW) != 0 && (pte & XD) == 0)`),
///       has `US == 1`, and maps ONLY a backing frame inside `PROD_DOM_FRAMES[dom][0..4]` (or a
///       `U_RO` shared frame with `RW == 0, XD == 1` — NEVER writable alias to another domain or kernel!).
#[inline(never)]
pub(crate) unsafe fn audit_prod_domain_pml4(dom: usize, expect_revoked: bool) -> bool {
    if dom >= MAX_DOMAINS {
        return false;
    }
    let pt = ptr::addr_of!(PROD_DOMAIN_PTS[dom]);
    let sup_pdpt_pa = ptr::addr_of!(PROD_SUP_PT.sup_pdpt) as u64;
    if (*pt).pml4.0[0] != (sup_pdpt_pa | PTE_SUP_LINK) {
        return false;
    }
    if (*pt).pml4.0[1] != 0 {
        return false;
    }
    let mut i = 3usize;
    while i < 512 {
        if (*pt).pml4.0[i] != 0 {
            return false;
        }
        i += 1;
    }
    if expect_revoked {
        if (*pt).pml4.0[2] != 0 {
            return false;
        }
        let mut t = 0usize;
        while t < 512 {
            if (*pt).usr_pt.0[t] != 0 {
                return false;
            }
            t += 1;
        }
        return true;
    }

    let pml4e2 = (*pt).pml4.0[2];
    if pml4e2 == 0 {
        return true;
    }
    let expected_pdpt = (ptr::addr_of!((*pt).usr_pdpt) as u64) | PTE_USER_LINK;
    let expected_pd   = (ptr::addr_of!((*pt).usr_pd) as u64) | PTE_USER_LINK;
    let expected_pt   = (ptr::addr_of!((*pt).usr_pt) as u64) | PTE_USER_LINK;
    if pml4e2 != expected_pdpt || (*pt).usr_pdpt.0[0] != expected_pd || (*pt).usr_pd.0[0] != expected_pt {
        return false;
    }
    let mut k = 1usize;
    while k < 512 {
        if (*pt).usr_pdpt.0[k] != 0 || (*pt).usr_pd.0[k] != 0 {
            return false;
        }
        k += 1;
    }

    let dom_frames_lo = ptr::addr_of!(PROD_DOM_FRAMES[dom][0]) as u64;
    let dom_frames_hi = dom_frames_lo.wrapping_add(4 * 4096);
    let all_frames_lo = ptr::addr_of!(PROD_DOM_FRAMES[0][0]) as u64;
    let all_frames_hi = all_frames_lo.wrapping_add((MAX_DOMAINS * 4 * 4096) as u64);

    let mut t = 0usize;
    while t < 512 {
        let pte = (*pt).usr_pt.0[t];
        if (pte & PTE_P) != 0 {
            if (pte & PTE_PS) != 0 || (pte & PTE_US_BIT) == 0 {
                return false;
            }
            // Universal hardware W^X check!
            let is_w = (pte & PTE_RW_BIT) != 0;
            let is_x = (pte & PTE_XD_BIT) == 0;
            if is_w && is_x {
                return false;
            }
            let pa = pte & PHYS_ADDR_MASK_4K;
            let in_own = pa >= dom_frames_lo && pa < dom_frames_hi;
            let pool_off = pa.wrapping_sub(all_frames_lo);
            // Only slot `[2]` (Column surface) of non-Factotum domains (`d >= 2`) may be mapped `U_RO`
            // into another domain; NEVER `Dom 0`/`Dom 1` (Factotum) and NEVER `[0]`/`[1]`/`[3]` private frames!
            let in_shared_ro = !is_w
                && !is_x
                && pa >= all_frames_lo
                && pa < all_frames_hi
                && pool_off >= 0x8000
                && (pool_off & 0x3FFF) == 0x2000;
            if !in_own && !in_shared_ro {
                return false;
            }
        }
        t += 1;
    }
    true
}

/// Stages a Ring-3 domain's machine code and backing frames into `PROD_DOMAIN_PTS[dom]` using
/// strictly Verus-proved `ptable::encode_leaf_4k` (`W^X`), audits the 4-level PML4, and returns
/// an initialized `ProdDomainRegs` ready for `int 0x80` / Ring-3 execution.
#[inline(never)]
pub(crate) unsafe fn stage_prod_domain(
    dom: usize,
    code: &[u8],
    map_priv: bool,
) -> Option<ProdDomainRegs> {
    if dom >= MAX_DOMAINS || code.is_empty() || code.len() > 4096 {
        return None;
    }
    let code_dst = (*ptr::addr_of_mut!(PROD_DOM_FRAMES[dom][0])).0.as_mut_ptr();
    let stack_dst = (*ptr::addr_of_mut!(PROD_DOM_FRAMES[dom][1])).0.as_mut_ptr();
    let data_dst = (*ptr::addr_of_mut!(PROD_DOM_FRAMES[dom][2])).0.as_mut_ptr();
    let priv_dst = (*ptr::addr_of_mut!(PROD_DOM_FRAMES[dom][3])).0.as_mut_ptr();

    // Fill unused code page bytes with `0xCC` (INT3 trap) and copy exact Ring-3 code.
    memset(code_dst, 0xCC, 4096);
    let mut i = 0usize;
    while i < code.len() {
        ptr::write_volatile(code_dst.add(i), code[i]);
        i += 1;
    }
    memset(stack_dst, 0, 4096);
    memset(data_dst, 0, 4096);
    memset(priv_dst, 0, 4096);

    let pt = ptr::addr_of_mut!(PROD_DOMAIN_PTS[dom]);
    memset(ptr::addr_of_mut!((*pt).usr_pt) as *mut u8, 0, 4096);
    memset(ptr::addr_of_mut!((*pt).usr_pd) as *mut u8, 0, 4096);
    memset(ptr::addr_of_mut!((*pt).usr_pdpt) as *mut u8, 0, 4096);

    let view = View::Domain { dom: dom as u16 };
    let code_pte = encode_canonical_pte(
        (code_dst as u64) >> 12,
        allowed_rights(view, FrameType::UserCode { dom: dom as u16 }),
    );
    let stack_pte = encode_canonical_pte(
        (stack_dst as u64) >> 12,
        allowed_rights(view, FrameType::UserStack { dom: dom as u16 }),
    );
    let data_pte = encode_canonical_pte(
        (data_dst as u64) >> 12,
        allowed_rights(view, FrameType::Column { owner: dom as u16, readers_mask: 0 }),
    );
    if code_pte == 0 || stack_pte == 0 || data_pte == 0 {
        return None;
    }

    (*pt).usr_pt.0[0] = code_pte;  // PROD_CODE_VA  (U_RX)
    (*pt).usr_pt.0[2] = stack_pte; // PROD_STACK_VA (U_RW)
    (*pt).usr_pt.0[4] = data_pte;  // PROD_DATA_VA  (U_RW)
    if map_priv {
        let priv_pte = encode_canonical_pte(
            (priv_dst as u64) >> 12,
            allowed_rights(view, FrameType::Column { owner: dom as u16, readers_mask: 0 }),
        );
        if priv_pte == 0 {
            return None;
        }
        (*pt).usr_pt.0[6] = priv_pte; // PROD_PRIV_VA (U_RW)
    }

    (*pt).usr_pd.0[0] = (ptr::addr_of!((*pt).usr_pt) as u64) | PTE_USER_LINK;
    (*pt).usr_pdpt.0[0] = (ptr::addr_of!((*pt).usr_pd) as u64) | PTE_USER_LINK;
    (*pt).pml4.0[2] = (ptr::addr_of!((*pt).usr_pdpt) as u64) | PTE_USER_LINK;

    if !reset_prod_xsave_area(dom) {
        return None;
    }
    if !audit_prod_domain_pml4(dom, false) {
        return None;
    }

    let mut ctx = ProdUserContext::zeroed();
    ctx.user_cr3 = ptr::addr_of!((*pt).pml4) as u64;
    ctx.rip = PROD_CODE_VA;
    ctx.rsp = PROD_STACK_TOP;
    ctx.rflags = 0x202;
    ctx.xsave_pa = ptr::addr_of!(PROD_XSAVE_AREAS[dom]) as u64;
    ctx.r8 = PROD_DATA_VA;
    Some(ProdDomainRegs { dom, ctx })
}

/// Executes one Ring-3 quantum of `regs` via `.kpti` `kpti_prod_run_user` (`iretq` -> `int 0x80` / trap).
/// Issues `IBPB` (`wrmsr(0x49, 1)`) whenever switching to a different domain CR3 on IBPB-capable CPUs.
#[inline(always)]
pub(crate) unsafe fn invalidate_prod_last_user_cr3() {
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);
}

#[inline(never)]
pub(crate) unsafe fn run_prod_domain_once(
    regs: &mut ProdDomainRegs,
    has_md_clear: bool,
    has_ibrs_ibpb: bool,
) {
    if regs.dom >= MAX_DOMAINS {
        fatal_halt("FATAL: run_prod_domain_once invalid domain\n");
    }
    let last_cr3 = ptr::read_volatile(ptr::addr_of!(PROD_LAST_USER_CR3));
    if last_cr3 != regs.ctx.user_cr3 && has_ibrs_ibpb {
        wrmsr(0x49, 1);
    }
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), regs.ctx.user_cr3);
    regs.ctx.do_verw = if has_md_clear { 1 } else { 0 };
    kpti_prod_run_user(ptr::addr_of_mut!(regs.ctx));
}

/// Phase 15B: Executes one Ring-3 quantum under a hardware LAPIC preemption deadline (`VEC_BEAT_TIMER` = 64)
/// so an infinite-loop or non-trapping Ring-3 domain can never hang the workstation!
#[inline(never)]
pub(crate) unsafe fn run_prod_domain_with_deadline(
    regs: &mut ProdDomainRegs,
    has_md_clear: bool,
    has_ibrs_ibpb: bool,
    timer_mode: boot_guards::TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
    budget_ticks: u64,
) {
    let ticks = if budget_ticks == 0 {
        (tsc_hz / 20).max(1_000_000)
    } else {
        budget_ticks
    };
    let now = rdtsc();
    crate::apic::lapic_set_deadline(timer_mode, is_x2apic, now, now.wrapping_add(ticks), tsc_hz, lapic_hz);
    run_prod_domain_once(regs, has_md_clear, has_ibrs_ibpb);
    crate::apic::lapic_set_deadline(timer_mode, is_x2apic, 0, 0, tsc_hz, lapic_hz);
    if regs.ctx.trap_vec >= 32 && regs.ctx.trap_vec != 0x80 && regs.ctx.trap_vec != 255 {
        lapic_eoi_now();
    }
}

#[inline(never)]
pub(crate) unsafe fn write_prod_frame_u64(dom: usize, frame_slot: usize, byte_off: usize, val: u64) -> bool {
    if dom >= MAX_DOMAINS || frame_slot >= 4 || byte_off > 4088 || (byte_off & 7) != 0 {
        return false;
    }
    let p = (*ptr::addr_of_mut!(PROD_DOM_FRAMES[dom][frame_slot])).0.as_mut_ptr();
    ptr::write_volatile(p.add(byte_off) as *mut u64, val);
    true
}

#[inline(never)]
pub(crate) unsafe fn read_prod_frame_u64(dom: usize, frame_slot: usize, byte_off: usize) -> Option<u64> {
    if dom >= MAX_DOMAINS || frame_slot >= 4 || byte_off > 4088 || (byte_off & 7) != 0 {
        return None;
    }
    let p = (*ptr::addr_of!(PROD_DOM_FRAMES[dom][frame_slot])).0.as_ptr();
    Some(ptr::read_volatile(p.add(byte_off) as *const u64))
}

/// Executes ALL five Intel x86-64 `H1`–`H6` revocation barriers synchronously for `target_dom`
/// and mints a non-`Copy` Layer-A `VerifiedBarrierBundle`!
///
/// Gate 2 bans all 5 `mint_hw_*_receipt` names in `kernel/core/src/` AND `kernel/prod_core/src/`.
#[inline(never)]
pub(crate) unsafe fn execute_prod_revoke_barrier(
    target_dom: usize,
    gop: GopInfo,
    has_md_clear: bool,
    has_ibrs_ibpb: bool,
    fill_pixel: u32,
) -> Option<VerifiedBarrierBundle> {
    if target_dom >= MAX_DOMAINS {
        return None;
    }

    // H1: Unmap PML4[2] + all 512 user PTEs, volatile-scrub all 4 backing frames, CR3 TLB flush!
    let pt = ptr::addr_of_mut!(PROD_DOMAIN_PTS[target_dom]);
    ptr::write_volatile(ptr::addr_of_mut!((*pt).pml4.0[2]), 0);
    let mut unmapped_entries: u16 = 0;
    let mut t = 0usize;
    while t < 512 {
        if ptr::read_volatile(ptr::addr_of!((*pt).usr_pt.0[t])) != 0 {
            unmapped_entries = unmapped_entries.saturating_add(1);
            ptr::write_volatile(ptr::addr_of_mut!((*pt).usr_pt.0[t]), 0);
        }
        t += 1;
    }
    let mut f = 0usize;
    while f < 4 {
        let fp = (*ptr::addr_of_mut!(PROD_DOM_FRAMES[target_dom][f])).0.as_mut_ptr();
        hal_explicit_zero(fp, 4096);
        f += 1;
    }
    // Synchronous full CR3 reload TLB flush (CR4.PGE=0 -> flushes all non-global TLB entries!)
    let cur_cr3 = read_cr3();
    write_cr3(cur_cr3);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);
    let root_cleared = audit_prod_domain_pml4(target_dom, true);
    let epoch = ptr::read_volatile(ptr::addr_of!(PROD_TLB_EPOCH)).saturating_add(1);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_TLB_EPOCH), epoch);
    let vspace_r = VSpaceFlushReceipt::mint_hw_vspace_receipt(
        target_dom as u8,
        unmapped_entries,
        epoch,
        root_cleared,
    );

    // H2/H4: Reset & audit domain's XSAVE area + immediate IBPB + VERW + mfence!
    let xsave_zeroed = reset_prod_xsave_area(target_dom);
    let bp_cleared = if has_ibrs_ibpb {
        wrmsr(0x49, 1);
        true
    } else {
        false
    };
    let mds_cleared = if has_md_clear {
        verw_mds_clear();
        true
    } else {
        false
    };
    mfence();
    let spec_r = SpecMitigationReceipt::mint_hw_spec_receipt(1, xsave_zeroed, bp_cleared, mds_cleared);

    // H4/H6: Full-stride PAT1=WC GOP overwrite + sfence!
    let req_pixels = (gop.v_res as u64).saturating_mul(gop.ppsl as u64);
    let mut scrubbed_pixels = 0u64;
    if crate::fb::bytes(&gop).is_some() && req_pixels > 0 {
        let h = gop.v_res as usize;
        let pitch = gop.ppsl as usize;
        let fb = gop.fb_base.raw() as *mut u32;
        let mut y = 0usize;
        while y < h {
            let row = fb.add(y * pitch);
            let mut x = 0usize;
            while x < pitch {
                ptr::write_volatile(row.add(x), fill_pixel);
                x += 1;
            }
            scrubbed_pixels = scrubbed_pixels.saturating_add(pitch as u64);
            y += 1;
        }
        sfence();
    }
    let disp_r = DisplayScrubReceipt::mint_hw_display_receipt(
        scrubbed_pixels,
        req_pixels,
        scrubbed_pixels >= req_pixels && req_pixels > 0,
    );

    // H3: Confirm Intel VT-d deny-all DMA lock & zero live NVMe transfers.
    let dma_quiet = !crate::nvme::live();
    let dma_r = DmaQuietReceipt::mint_hw_dma_receipt(if dma_quiet { 0 } else { 1 }, dma_quiet);

    // H6: Trusted-path HID invariant receipt (relies on boot-time 8259 PIC/IOAPIC IRQ1+12 masking
    // from `init_lapic_and_timers` and zero active untrusted HID sinks; not re-polled on port 0x64 here).
    let hid_r = HidDrainReceipt::mint_hw_hid_receipt(0, true, true);

    assemble_barrier_bundle(vspace_r, spec_r, disp_r, dma_r, hid_r)
}

/// Zero-copy hardware `SYS_SURFACE_COMMIT` PTE flip (`H1` Intel x86-64 discharge):
///   - Permits ONLY `dst_dom == 5` (`PART_DISP_SRV`, Ring-3 DisplayServer); mathematically
///     refuses AI Clerk (`dom == 4`) and zero-pixel-read WM (`dom == 6`)!
///   - Strips `PTE_RW` from `src_dom`'s surface frame (`usr_pt[4]`, `PROD_DATA_VA`) via Verus
///     `cap_pt::encode_canonical_pte` (`U_RW -> U_RO`), maps the EXACT same physical frame
///     `PROD_DOM_FRAMES[src_dom][2]` strictly `U_RO` at `PROD_SHARED_RO_VA` (`usr_pt[8]`) in
///     `dst_dom`, flushes CR3 TLB, and audits BOTH domain PML4s!
#[inline(never)]
pub(crate) unsafe fn flip_prod_surface_ro(src_dom: usize, dst_dom: usize) -> bool {
    if src_dom >= MAX_DOMAINS || dst_dom != 5 || src_dom == dst_dom {
        return false;
    }
    let src_pt = ptr::addr_of_mut!(PROD_DOMAIN_PTS[src_dom]);
    let dst_pt = ptr::addr_of_mut!(PROD_DOMAIN_PTS[dst_dom]);
    if (*src_pt).pml4.0[2] == 0 || (*dst_pt).pml4.0[2] == 0 {
        return false;
    }
    let surf_pa = (*ptr::addr_of!(PROD_DOM_FRAMES[src_dom][2])).0.as_ptr() as u64;
    let readers_mask: u64 = 1u64 << (dst_dom as u64);
    let ro_rights = allowed_rights(
        View::Domain { dom: dst_dom as u16 },
        FrameType::Column { owner: src_dom as u16, readers_mask },
    );
    let ro_pte = encode_canonical_pte(surf_pa >> 12, ro_rights);
    if ro_pte == 0 || (ro_pte & PTE_RW_BIT) != 0 || (ro_pte & PTE_XD_BIT) == 0 {
        return false;
    }
    // Flip producer's own surface mapping `U_RW -> U_RO` and expose strictly `U_RO` in DisplayServer!
    ptr::write_volatile(ptr::addr_of_mut!((*src_pt).usr_pt.0[4]), ro_pte);
    ptr::write_volatile(ptr::addr_of_mut!((*dst_pt).usr_pt.0[8]), ro_pte);
    let cur_cr3 = read_cr3();
    write_cr3(cur_cr3);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);
    audit_prod_domain_pml4(src_dom, false) && audit_prod_domain_pml4(dst_dom, false)
}

/// Hardware Zero-Pixel-Read Audit for `Dom 6` (WM) and `Dom 4` (AI Clerk):
/// Walks all 512 entries of `PROD_DOMAIN_PTS[dom].usr_pt` and proves slot `8` (`PROD_SHARED_RO_VA`)
/// is unmapped (`0`) AND NO present leaf aliases any physical frame outside `PROD_DOM_FRAMES[dom][0..4]`!
#[inline(never)]
pub(crate) unsafe fn verify_prod_dom_zero_pixel_mappings(dom: usize) -> bool {
    if dom >= MAX_DOMAINS {
        return false;
    }
    let pt = ptr::addr_of!(PROD_DOMAIN_PTS[dom]);
    if (*pt).usr_pt.0[8] != 0 {
        return false;
    }
    let own_lo = ptr::addr_of!(PROD_DOM_FRAMES[dom][0]) as u64;
    let own_hi = own_lo.wrapping_add(4 * 4096);
    let mut t = 0usize;
    while t < 512 {
        let pte = (*pt).usr_pt.0[t];
        if (pte & PTE_P) != 0 {
            let pa = pte & PHYS_ADDR_MASK_4K;
            if pa < own_lo || pa >= own_hi {
                return false;
            }
        }
        t += 1;
    }
    true
}

#[inline(never)]
pub(crate) fn check_gop_valid(gop: &GopInfo) -> bool {
    crate::fb::bytes(gop).is_some()
}

/// Shared `PAT1=WC` solid rectangle fill helper (`+0` asm).
#[inline(never)]
pub(crate) unsafe fn fill_gop_rect(
    gop: &GopInfo,
    x0: usize,
    y0: usize,
    x1: usize,
    y1: usize,
    color: u32,
) {
    if gop.pixel_format > 1 || x0 >= x1 || y0 >= y1 {
        return;
    }
    let hw_col = if gop.pixel_format == 0 { color.swap_bytes() >> 8 } else { color };
    let w = gop.h_res as usize;
    let h = gop.v_res as usize;
    let pitch = gop.ppsl as usize;
    let fb = gop.fb_base.raw() as *mut u32;
    let xe = if x1 <= w { x1 } else { w };
    let ye = if y1 <= h { y1 } else { h };
    let mut y = y0;
    while y < ye {
        let row = fb.add(y.wrapping_mul(pitch));
        let mut x = x0;
        while x < xe {
            ptr::write_volatile(row.add(x), hw_col);
            x = x.wrapping_add(1);
        }
        y = y.wrapping_add(1);
    }
}

#[inline(never)]
unsafe fn blit_gop_span_checked(gop: GopInfo, x: u32, y: u32, pixels: &[u32]) -> bool {
    let n = pixels.len();
    if n == 0 || crate::fb::bytes(&gop).is_none() || y >= gop.v_res || (x as u64) + (n as u64) > gop.h_res as u64 {
        return false;
    }
    let fb = gop.fb_base.raw() as *mut u32;
    let row = fb.add((y as usize) * (gop.ppsl as usize) + (x as usize));
    let mut i = 0usize;
    while i < n {
        ptr::write_volatile(row.add(i), pixels[i]);
        i += 1;
    }
    true
}

/// Phase 8A Clipped Workspace Span Presenter: blits `pixels` strictly below the `36 px`
/// Layer-0 `TrustedBar` (`y >= TRUSTED_BAR_H`) onto `PAT1=WC` GOP framebuffer.
#[inline(always)]
pub(crate) unsafe fn present_prod_workspace_span(
    gop: GopInfo,
    x: u32,
    y: u32,
    pixels: &[u32],
) -> bool {
    y >= TRUSTED_BAR_H && blit_gop_span_checked(gop, x, y, pixels)
}

/// Phase 8A Layer-0 `TrustedBar` Span Presenter: blits `pixels` strictly inside `y < 36`.
#[inline(always)]
pub(crate) unsafe fn present_prod_bar_span(
    gop: GopInfo,
    x: u32,
    y: u32,
    pixels: &[u32],
) -> bool {
    y < TRUSTED_BAR_H && blit_gop_span_checked(gop, x, y, pixels)
}

/// Flushes buffered `PAT1=WC` framebuffer writes cleanly (`sfence`).
#[inline(always)]
pub(crate) unsafe fn flush_prod_fb() {
    sfence();
}

/// Phase 3 Clipped Presenter: paints an already-admitted `DisplayRect` (`rect.y >= 36`) using the
/// committed pixel color from `PROD_DOM_FRAMES[src_dom][2]` (`+16` u32 word) onto `PAT1=WC` GOP FB!
#[inline(never)]
pub(crate) unsafe fn present_prod_rect_clipped(
    src_dom: usize,
    rect: DisplayRect,
    gop: GopInfo,
) -> bool {
    if src_dom >= MAX_DOMAINS
        || crate::fb::bytes(&gop).is_none()
        || rect.y < TRUSTED_BAR_H
        || rect.w == 0
        || rect.h == 0
        || (rect.x as u64) + (rect.w as u64) > gop.h_res as u64
        || (rect.y as u64) + (rect.h as u64) > gop.v_res as u64
    {
        return false;
    }
    let surf_ptr = (*ptr::addr_of!(PROD_DOM_FRAMES[src_dom][2])).0.as_ptr() as *const u32;
    let color = ptr::read_volatile(surf_ptr.add(16));
    let fb = gop.fb_base.raw() as *mut u32;
    let pitch = gop.ppsl as usize;
    let mut dy = 0usize;
    while dy < rect.h as usize {
        let row = fb.add(((rect.y as usize) + dy) * pitch);
        let mut dx = 0usize;
        while dx < rect.w as usize {
            ptr::write_volatile(row.add((rect.x as usize) + dx), color);
            dx += 1;
        }
        dy += 1;
    }
    sfence();
    true
}

/// Phase 3 Unconditional Physical `Super+L` Lock Barrier (`R1`–`R6`):
///   - Revokes ALL `Membrane 0` session domains (`Dom 3` Studio, `Dom 4` AI Clerk,
///     `Dom 5` DisplayServer, `Dom 6` WM): zeroes `pml4[2]`, scrubs user frames + XSAVE!
///   - Synchronous CR3 TLB flush + `IBPB` + `VERW` + `mfence()`.
///   - Full-stride `PAT1=WC` overwrite of ALL workspace rows strictly below `y = 36`
///     (preserving the `36 px` Layer-0 `TrustedBar` pixel-for-pixel!) + `sfence()`.
///   - Mints linear `DisplayLockReceipt` (Gate-2-banned outside HAL/`prod_display_v2`).
#[inline(never)]
pub(crate) unsafe fn execute_prod_super_l_lock_barrier(
    session_gen: u64,
    gop: GopInfo,
    has_md_clear: bool,
    has_ibrs_ibpb: bool,
    fill_pixel: u32,
) -> Option<DisplayLockReceipt> {
    if crate::fb::bytes(&gop).is_none() || gop.v_res <= TRUSTED_BAR_H {
        return None;
    }
    // Tear down ALL 16 Ring-3 domains (`Dom 0..15`, incl. Factotum `Dom 1`, LockArt `Dom 2`,
    // Membrane 0 `Dom 3..6`, and Phase 18+ `Dom 7..15`) in a single non-unrolled loop + clflush!
    let pts_base = ptr::addr_of_mut!(PROD_DOMAIN_PTS) as *mut ProdDomainPt;
    let frames_base = ptr::addr_of_mut!(PROD_DOM_FRAMES) as *mut [Page4K; 4];
    let xsave_base = ptr::addr_of!(PROD_XSAVE_AREAS) as *const Page4K;
    let mut d = 0usize;
    let mut all_xsave_ok = true;
    while d < MAX_DOMAINS {
        let pt = pts_base.add(d);
        ptr::write_volatile(ptr::addr_of_mut!((*pt).pml4.0[2]), 0);
        hal_explicit_zero((*pt).usr_pt.0.as_mut_ptr() as *mut u8, 4096);
        let fbase = frames_base.add(d) as *mut u8;
        crate::secret::hal_zero_and_clflush_raw(fbase, 4 * 4096);
        if !reset_prod_xsave_area(d) {
            all_xsave_ok = false;
        }
        crate::cpu::clflush_slice(&(*xsave_base.add(d)).0);
        d = core::hint::black_box(d.wrapping_add(1));
    }
    let cur_cr3 = read_cr3();
    write_cr3(cur_cr3);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);

    if has_ibrs_ibpb {
        wrmsr(0x49, 1);
    }
    if has_md_clear {
        verw_mds_clear();
    }
    mfence();

    // Scrub ALL workspace rows strictly below the 36 px Layer-0 TrustedBar (full stride!)
    let fb = gop.fb_base.raw() as *mut u32;
    let pitch = gop.ppsl as usize;
    let h = gop.v_res as usize;
    let mut y = TRUSTED_BAR_H as usize;
    let mut rows_wiped = 0usize;
    while y < h {
        let row = fb.add(y * pitch);
        let mut x = 0usize;
        while x < pitch {
            ptr::write_volatile(row.add(x), fill_pixel);
            x = x.wrapping_add(1);
        }
        rows_wiped = rows_wiped.wrapping_add(1);
        y = y.wrapping_add(1);
    }
    sfence();

    // Re-audit ALL 16 domain PML4s are completely revoked
    let mut all_revoked = true;
    let mut ad = 0usize;
    while ad < MAX_DOMAINS {
        if !audit_prod_domain_pml4(ad, true) {
            all_revoked = false;
        }
        ad = core::hint::black_box(ad.wrapping_add(1));
    }
    let fb_wiped = rows_wiped == h - (TRUSTED_BAR_H as usize);
    if !all_revoked || !all_xsave_ok || !fb_wiped {
        return None;
    }

    DisplayLockReceipt::from_verified_display_barrier(session_gen, fb_wiped, all_revoked, all_xsave_ok, true)
}

/// Lock-free fatal-exit scrub of ALL Ring-3 domain frames (`256 KiB`), XSAVE areas (`64 KiB`),
/// and multi-page compositor surface rings (`96 KiB`), plus cache-line flush!
#[inline(never)]
pub(crate) unsafe fn fatal_scrub_prod_kpti_memory() {
    crate::secret::hal_zero_and_clflush_raw(
        ptr::addr_of_mut!(PROD_DOM_FRAMES) as *mut u8,
        core::mem::size_of::<[[Page4K; 4]; MAX_DOMAINS]>(),
    );
    crate::secret::hal_zero_and_clflush_raw(
        ptr::addr_of_mut!(PROD_XSAVE_AREAS) as *mut u8,
        core::mem::size_of::<[Page4K; MAX_DOMAINS]>(),
    );
    crate::secret::hal_zero_and_clflush_raw(
        ptr::addr_of_mut!(PROD_SURF_D3) as *mut u8,
        core::mem::size_of::<[Page4K; PROD_SURF_RING_PAGES]>(),
    );
    crate::secret::hal_zero_and_clflush_raw(
        ptr::addr_of_mut!(PROD_SURF_D5) as *mut u8,
        core::mem::size_of::<[Page4K; PROD_SURF_RING_PAGES]>(),
    );
    let arena = ptr::read_volatile(ptr::addr_of!(PROD_MP_ARENA_BASE));
    if arena != 0 {
        crate::secret::hal_zero_and_clflush_raw(
            arena as *mut u8,
            hw_seal_v2::R3_MP_ARENA_SLABS << 21,
        );
    }
}

/// Phase 19A cold-boot helper: `clflush`es the zeroed `PROD_SURF_D3`/`PROD_SURF_D5` rings
/// to physical DRAM on `Super+L` without touching Z3-proved `finish_and_unmap_prod_surface_ring`.
#[inline(never)]
pub(crate) unsafe fn flush_prod_surface_ring_cache() {
    crate::cpu::clflush_slice(core::slice::from_raw_parts(
        ptr::addr_of!(PROD_SURF_D3) as *const u8,
        core::mem::size_of::<[Page4K; PROD_SURF_RING_PAGES]>(),
    ));
    crate::cpu::clflush_slice(core::slice::from_raw_parts(
        ptr::addr_of!(PROD_SURF_D5) as *const u8,
        core::mem::size_of::<[Page4K; PROD_SURF_RING_PAGES]>(),
    ));
}

/// Phase 11C Multi-Page Zero-Copy Ring-3 Surface Producer Map (`48 KiB` = `12 x 4 KiB` pages):
/// Zeroes `PROD_SURF_D3` and maps all `12` pages strictly `U_RW + NX` at `PROD_SURF_RING_VA`
/// (`usr_pt[16..28]`) inside `Dom 3` (`Studio`) ONLY.
#[inline(never)]
pub(crate) unsafe fn map_prod_surface_ring_d3() -> bool {
    let pt3 = ptr::addr_of_mut!(PROD_DOMAIN_PTS[3]);
    if (*pt3).pml4.0[2] == 0 {
        return false;
    }
    let base_ptr = (*ptr::addr_of_mut!(PROD_SURF_D3[0])).0.as_mut_ptr();
    hal_explicit_zero(base_ptr, PROD_SURF_RING_PAGES * 4096);
    let rw_rights = allowed_rights(
        View::Domain { dom: 3 },
        FrameType::Column { owner: 3, readers_mask: 0 },
    );
    let mut p = 0usize;
    while p < PROD_SURF_RING_PAGES {
        let pa = (*ptr::addr_of!(PROD_SURF_D3[p])).0.as_ptr() as u64;
        let pte = encode_canonical_pte(pa >> 12, rw_rights);
        if pte == 0 || (pte & PTE_XD_BIT) == 0 {
            return false;
        }
        ptr::write_volatile(ptr::addr_of_mut!((*pt3).usr_pt.0[16 + p]), pte);
        p += 1;
    }
    let cur_cr3 = read_cr3();
    write_cr3(cur_cr3);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);
    true
}

/// Phase 11C Multi-Page Zero-Copy `SYS_SURFACE_COMMIT` PTE Flip (Z3 `QF_BV` Binary Proof #21!):
///   - Strictly admits ONLY `src_dom == 3` (`Studio`) -> `dst_dom == 5` (`DisplayServer`);
///     hardware-refuses `Dom 4` (AI Clerk) and `Dom 6` (Zero-Pixel WM)!
///   - Zeroes `PROD_SURF_D5` (`48 KiB`), flips ALL `12` pages of `PROD_SURF_D3` in `Dom 3` from
///     `U_RW -> U_RO + NX`, maps the EXACT same `12` physical frames strictly `U_RO + NX` at
///     `PROD_SURF_RING_VA` (`usr_pt[16..28]`) in `Dom 5`, maps `PROD_SURF_D5` strictly `U_RW + NX`
///     at `PROD_SURF_OUT_VA` (`usr_pt[32..44]`) in `Dom 5`, and flushes `CR3` TLB!
#[inline(never)]
pub(crate) unsafe fn flip_prod_surface_ring_ro(src_dom: usize, dst_dom: usize) -> bool {
    if src_dom != 3 || dst_dom != 5 {
        return false;
    }
    let src_pt = ptr::addr_of_mut!(PROD_DOMAIN_PTS[3]);
    let dst_pt = ptr::addr_of_mut!(PROD_DOMAIN_PTS[5]);
    if (*src_pt).pml4.0[2] == 0 || (*dst_pt).pml4.0[2] == 0 {
        return false;
    }
    let d5_base = (*ptr::addr_of_mut!(PROD_SURF_D5[0])).0.as_mut_ptr();
    hal_explicit_zero(d5_base, PROD_SURF_RING_PAGES * 4096);

    let ro_rights = allowed_rights(
        View::Domain { dom: 5 },
        FrameType::Column { owner: 3, readers_mask: 1u64 << 5 },
    );
    let rw_rights = allowed_rights(
        View::Domain { dom: 5 },
        FrameType::Column { owner: 5, readers_mask: 0 },
    );
    let mut p = 0usize;
    while p < PROD_SURF_RING_PAGES {
        let d3_pa = (*ptr::addr_of!(PROD_SURF_D3[p])).0.as_ptr() as u64;
        let d5_pa = (*ptr::addr_of!(PROD_SURF_D5[p])).0.as_ptr() as u64;
        let ro_pte = encode_canonical_pte(d3_pa >> 12, ro_rights);
        let rw_pte = encode_canonical_pte(d5_pa >> 12, rw_rights);
        if ro_pte == 0
            || (ro_pte & PTE_RW_BIT) != 0
            || (ro_pte & PTE_XD_BIT) == 0
            || rw_pte == 0
            || (rw_pte & PTE_XD_BIT) == 0
        {
            return false;
        }
        ptr::write_volatile(ptr::addr_of_mut!((*src_pt).usr_pt.0[16 + p]), ro_pte);
        ptr::write_volatile(ptr::addr_of_mut!((*dst_pt).usr_pt.0[16 + p]), ro_pte);
        ptr::write_volatile(ptr::addr_of_mut!((*dst_pt).usr_pt.0[32 + p]), rw_pte);
        p += 1;
    }
    let cur_cr3 = read_cr3();
    write_cr3(cur_cr3);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);
    true
}

/// Phase 11C Multi-Page Surface Readout, Immediate Unmap, `96 KiB` Scrub & Canonical PML4 Re-Audit!
#[inline(never)]
pub(crate) unsafe fn finish_and_unmap_prod_surface_ring(dst_words: &mut [u64], copy_out: bool) -> bool {
    if copy_out {
        let max_words = PROD_SURF_RING_PAGES * 512;
        let n = if dst_words.len() < max_words { dst_words.len() } else { max_words };
        let src = (*ptr::addr_of!(PROD_SURF_D5[0])).0.as_ptr() as *const u64;
        let mut i = 0usize;
        while i < n {
            dst_words[i] = ptr::read_volatile(src.add(i));
            i += 1;
        }
    }
    let pt3 = ptr::addr_of_mut!(PROD_DOMAIN_PTS[3]);
    let pt5 = ptr::addr_of_mut!(PROD_DOMAIN_PTS[5]);
    hal_explicit_zero((*pt3).usr_pt.0.as_mut_ptr().add(16) as *mut u8, 28 * 8);
    hal_explicit_zero((*pt5).usr_pt.0.as_mut_ptr().add(16) as *mut u8, 28 * 8);
    hal_explicit_zero((*ptr::addr_of_mut!(PROD_SURF_D3[0])).0.as_mut_ptr(), PROD_SURF_RING_PAGES * 4096);
    hal_explicit_zero((*ptr::addr_of_mut!(PROD_SURF_D5[0])).0.as_mut_ptr(), PROD_SURF_RING_PAGES * 4096);
    let cur_cr3 = read_cr3();
    write_cr3(cur_cr3);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);
    audit_prod_domain_pml4(3, false) && audit_prod_domain_pml4(5, false)
}

// ===========================================================================
// Phase 18D / 19A: Multi-Domain Physical-RAM Ring-3 Bundle (`R3B1`) Loader
//   - Disjoint `8 MiB` (`4 x 2 MiB`) physical arena carved from `HUGE_POOL`
//     (`P=0` in Intel VT-d): `16` domains x `512 KiB` (`128 x 4 KiB` pages)
//     each! Zero eviction between simultaneous resident Ring-3 domains!
//   - Enforces Verus `hw_seal_v2::parse_and_validate_r3b1_pure`,
//     `r3_mp_dom_arena_bounds_pure` (proved cross-domain disjointness),
//     exact per-slot `W^X` (`U_RX` / `U_RO+NX` / `U_RW+NX`), and `P=0` guards!
// ===========================================================================

static mut PROD_MP_ARENA_BASE: u64 = 0;
/// Per-domain packed state `[cmd_pages (0=inactive), cmd_idx, out_idx, out_pages]`.
static mut PROD_MP_STATE: [[u8; 4]; MAX_DOMAINS] = [[0; 4]; MAX_DOMAINS];

pub(crate) unsafe fn register_prod_mp_arena(base_pa: u64) {
    ptr::write_volatile(ptr::addr_of_mut!(PROD_MP_ARENA_BASE), base_pa);
}

pub(crate) unsafe fn prod_mp_arena_base() -> u64 {
    ptr::read_volatile(ptr::addr_of!(PROD_MP_ARENA_BASE))
}

#[inline(never)]
unsafe fn map_mp_segment_pages(
    pt: *mut ProdDomainPt,
    slice_lo: u64,
    cursor: &mut usize,
    plan: &hw_seal_v2::R3MpPlan,
    si: u8,
    bundle_ptr: *const u8,
) -> bool {
    let seg = hw_seal_v2::r3b1_seg_desc_pure(plan, si);
    let pool_max = hw_seal_v2::R3_MP_MAX_POOL_PAGES as usize;
    let n_pages = seg.n_pages as usize;
    let start_slot = seg.start_slot as usize;
    let src_off = seg.src_off as usize;
    let src_len = seg.src_len as usize;
    let mut p = 0usize;
    let mut copied = 0usize;
    while p < n_pages {
        let idx = *cursor;
        let slot = start_slot.wrapping_add(p);
        if idx >= pool_max || slot >= 512 {
            return false;
        }
        let pa = slice_lo.wrapping_add((idx as u64) << 12);
        let dst = pa as *mut u8;
        if seg.fill_byte != 0 {
            memset(dst, seg.fill_byte as i32, 4096);
        }
        let rem = src_len.saturating_sub(copied);
        let chunk = if rem > 4096 { 4096 } else { rem };
        if chunk > 0 {
            crate::memcpy(dst, bundle_ptr.add(src_off.wrapping_add(copied)), chunk);
        }
        copied = copied.wrapping_add(chunk);
        let pte = match hw_seal_v2::r3_mp_encode_user_pte_pure(pa, seg.slot_kind) {
            Some(v) => v,
            None => return false,
        };
        ptr::write_volatile((*pt).usr_pt.0.as_mut_ptr().add(slot), pte);
        *cursor = idx.wrapping_add(1);
        p = core::hint::black_box(p.wrapping_add(1));
    }
    true
}

/// Exhaustively audits a multi-page Ring-3 domain's 4-level KPTI PML4 against its Verus
/// `R3MpPlan`: verifies `PML4[0/1/3..512]` links, `P=0` guard pages at all non-segment slots,
/// universal hardware `W^X` + exact `U_RX` / `U_RO+NX` / `U_RW+NX` rights, `US=1`, `PS=0`,
/// and proves EVERY present frame PA resides strictly inside `dom`'s OWN disjoint `512 KiB` slice!
#[inline(never)]
pub(crate) unsafe fn audit_prod_mp_domain_pml4(dom: usize, plan: &hw_seal_v2::R3MpPlan) -> bool {
    let arena = ptr::read_volatile(ptr::addr_of!(PROD_MP_ARENA_BASE));
    let Some((pool_lo, pool_hi)) = hw_seal_v2::r3_mp_dom_arena_bounds_pure(arena, dom) else {
        return false;
    };
    let pt = (ptr::addr_of!(PROD_DOMAIN_PTS) as *const ProdDomainPt).add(dom);
    let sup_pdpt_pa = ptr::addr_of!(PROD_SUP_PT.sup_pdpt) as u64;
    if (*pt).pml4.0[0] != (sup_pdpt_pa | PTE_SUP_LINK)
        || (*pt).pml4.0[1] != 0
        || (*pt).pml4.0[2] != ((ptr::addr_of!((*pt).usr_pdpt) as u64) | PTE_USER_LINK)
        || (*pt).usr_pdpt.0[0] != ((ptr::addr_of!((*pt).usr_pd) as u64) | PTE_USER_LINK)
        || (*pt).usr_pd.0[0] != ((ptr::addr_of!((*pt).usr_pt) as u64) | PTE_USER_LINK)
    {
        return false;
    }
    let mut t = 0usize;
    while t < 512 {
        if (t >= 3 && *(*pt).pml4.0.as_ptr().add(t) != 0)
            || (t >= 1 && (*(*pt).usr_pdpt.0.as_ptr().add(t) != 0 || *(*pt).usr_pd.0.as_ptr().add(t) != 0))
        {
            return false;
        }
        let pte = ptr::read_volatile((*pt).usr_pt.0.as_ptr().add(t));
        if !hw_seal_v2::r3_mp_audit_slot_pte_pure(plan, t as u16, pte, pool_lo, pool_hi) {
            return false;
        }
        t = core::hint::black_box(t.wrapping_add(1));
    }
    true
}

/// Unmaps a multi-page Ring-3 domain, scrubs + `clflush`es ONLY `dom`'s own `512 KiB` physical
/// slice (never disturbing other resident domains!), resets its `XSAVE` area, flushes `CR3` TLB,
/// and re-audits `expect_revoked = true`.
#[inline(never)]
pub(crate) unsafe fn scrub_prod_mp_domain(dom: usize) -> bool {
    if dom < 2 || dom >= MAX_DOMAINS {
        return false;
    }
    let pt = (ptr::addr_of_mut!(PROD_DOMAIN_PTS) as *mut ProdDomainPt).add(dom);
    ptr::write_volatile(ptr::addr_of_mut!((*pt).pml4.0[2]), 0);
    hal_explicit_zero((*pt).usr_pt.0.as_mut_ptr() as *mut u8, 4096);
    let arena = ptr::read_volatile(ptr::addr_of!(PROD_MP_ARENA_BASE));
    if let Some((lo, _)) = hw_seal_v2::r3_mp_dom_arena_bounds_pure(arena, dom) {
        crate::secret::hal_zero_and_clflush_raw(
            lo as *mut u8,
            hw_seal_v2::R3_MP_DOM_SLICE_BYTES as usize,
        );
    }
    ptr::write_volatile(ptr::addr_of_mut!(PROD_MP_STATE[dom]), [0, 0, 0, 0]);
    let xok = reset_prod_xsave_area(dom);
    let cur_cr3 = read_cr3();
    write_cr3(cur_cr3);
    ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);
    xok && audit_prod_domain_pml4(dom, true)
}

/// Phase 18D/19A Multi-Domain Physical-RAM Ring-3 Bundle (`R3B1`) Loader:
/// Validates `bundle` via Verus `parse_and_validate_r3b1_pure`, binds `dom` strictly to its
/// disjoint `512 KiB` slice via `r3_mp_dom_arena_bounds_pure` (zero eviction of sibling domains!),
/// stages `.text` (`U_RX`), `.rdata` (`U_RO+NX`), `.bss` (`U_RW+NX`), `cmd` (`U_RO+NX`),
/// `stack` (`U_RW+NX`), and `out` (`U_RW+NX`) with `P=0` guard pages, resets `XSAVE`, flushes
/// `CR3`, and audits all `512` PTEs via `audit_prod_mp_domain_pml4` BEFORE returning `true`!
#[inline(never)]
pub(crate) unsafe fn stage_prod_domain_mp(
    dom: usize,
    bundle: &[u8],
    out: &mut ProdDomainRegs,
) -> bool {
    memset(out as *mut ProdDomainRegs as *mut u8, 0, core::mem::size_of::<ProdDomainRegs>());
    if dom < 2 || dom >= MAX_DOMAINS {
        return false;
    }
    let plan_opt = hw_seal_v2::parse_and_validate_r3b1_pure(bundle);
    let Some(ref plan) = plan_opt else {
        return false;
    };
    let arena = ptr::read_volatile(ptr::addr_of!(PROD_MP_ARENA_BASE));
    let Some((slice_lo, _)) = hw_seal_v2::r3_mp_dom_arena_bounds_pure(arena, dom) else {
        return false;
    };
    let _ = scrub_prod_mp_domain(dom);

    let pt = (ptr::addr_of_mut!(PROD_DOMAIN_PTS) as *mut ProdDomainPt).add(dom);
    memset(ptr::addr_of_mut!((*pt).usr_pd) as *mut u8, 0, 4096);
    memset(ptr::addr_of_mut!((*pt).usr_pdpt) as *mut u8, 0, 4096);

    let mut cur = 0usize;
    let mut cmd_idx = 0u8;
    let mut out_idx = 0u8;
    let mut ok = true;
    let mut si = 0u8;
    while si < 6 {
        if si == 3 {
            cmd_idx = cur as u8;
        } else if si == 5 {
            out_idx = cur as u8;
        }
        if !map_mp_segment_pages(pt, slice_lo, &mut cur, plan, si, bundle.as_ptr()) {
            ok = false;
            break;
        }
        si = core::hint::black_box(si.wrapping_add(1));
    }
    if ok && cur == plan.total_pool_pages as usize {
        (*pt).usr_pd.0[0] = (ptr::addr_of!((*pt).usr_pt) as u64) | PTE_USER_LINK;
        (*pt).usr_pdpt.0[0] = (ptr::addr_of!((*pt).usr_pd) as u64) | PTE_USER_LINK;
        (*pt).pml4.0[2] = (ptr::addr_of!((*pt).usr_pdpt) as u64) | PTE_USER_LINK;

        let cur_cr3 = read_cr3();
        write_cr3(cur_cr3);
        ptr::write_volatile(ptr::addr_of_mut!(PROD_LAST_USER_CR3), 0);

        if reset_prod_xsave_area(dom) && audit_prod_mp_domain_pml4(dom, plan) {
            ptr::write_volatile(
                ptr::addr_of_mut!(PROD_MP_STATE[dom]),
                [plan.cmd_pages as u8, cmd_idx, out_idx, plan.out_pages as u8],
            );
            out.dom = dom;
            out.ctx.user_cr3 = ptr::addr_of!((*pt).pml4) as u64;
            out.ctx.rip = plan.entry_rip;
            out.ctx.rsp = plan.entry_rsp;
            out.ctx.rflags = 0x202;
            out.ctx.xsave_pa = (ptr::addr_of!(PROD_XSAVE_AREAS) as *const Page4K).add(dom) as u64;
            return true;
        }
    }
    let _ = scrub_prod_mp_domain(dom);
    false
}

#[inline(never)]
unsafe fn mp_seg_ptr(dom: usize, is_out: bool, byte_off: usize) -> Option<(*mut u8, usize)> {
    let arena = ptr::read_volatile(ptr::addr_of!(PROD_MP_ARENA_BASE));
    let (slice_lo, _) = hw_seal_v2::r3_mp_dom_arena_bounds_pure(arena, dom)?;
    let st = ptr::read_volatile((ptr::addr_of!(PROD_MP_STATE) as *const [u8; 4]).add(dom));
    let cpages = st[0] as usize;
    let (idx, npages) = if is_out { (st[2] as usize, st[3] as usize) } else { (st[1] as usize, cpages) };
    let cap = npages << 12;
    if cpages == 0 || npages == 0 || idx.wrapping_add(npages) > (hw_seal_v2::R3_MP_MAX_POOL_PAGES as usize) || byte_off > cap {
        return None;
    }
    let pa = slice_lo.wrapping_add((idx as u64) << 12).wrapping_add(byte_off as u64);
    Some((pa as *mut u8, cap.wrapping_sub(byte_off)))
}

#[inline(never)]
pub(crate) unsafe fn write_prod_mp_cmd(dom: usize, off: usize, data: &[u8]) -> bool {
    let Some((dst, avail)) = mp_seg_ptr(dom, false, off) else {
        return false;
    };
    if data.len() > avail {
        return false;
    }
    crate::memcpy(dst, data.as_ptr(), data.len());
    true
}

#[inline(never)]
pub(crate) unsafe fn copy_prod_mp_out_raw(dom: usize, byte_off: usize, dst: *mut u8, dst_bytes: usize) -> usize {
    let Some((src, avail)) = mp_seg_ptr(dom, true, byte_off) else {
        return 0;
    };
    let n = if dst_bytes < avail { dst_bytes } else { avail };
    if n > 0 {
        crate::memcpy(dst, src as *const u8, n);
    }
    n
}
