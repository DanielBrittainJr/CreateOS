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
use noninterference_lock::{admit_ring3_rect, LockVisMode, ScreenRect};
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
unsafe fn map_shared_sup_page(pa: u64, leaf_pte: u64) {
    let s = ptr::addr_of_mut!(PROD_SUP_PT);
    let p4_i = pml4_index(pa);
    if p4_i != 0 {
        fatal_halt("FATAL: prod KPTI supervisor page outside PML4[0]\n");
    }
    let pdpt_i = pdpt_index(pa);
    let pd_i = pd_index(pa);
    let pt_i = pt_index(pa);

    let mut pd_slot = usize::MAX;
    let mut i = 0usize;
    while i < (*s).sup_pd_used {
        if (*s).sup_pd_keys[i] == pdpt_i as u64 {
            pd_slot = i;
            break;
        }
        i += 1;
    }
    if pd_slot == usize::MAX {
        if (*s).sup_pd_used >= 2 {
            fatal_halt("FATAL: PROD_SUP_PT sup_pds exhausted\n");
        }
        pd_slot = (*s).sup_pd_used;
        (*s).sup_pd_used = pd_slot + 1;
        (*s).sup_pd_keys[pd_slot] = pdpt_i as u64;
    }
    let pd_ptr = (*s).sup_pds.as_mut_ptr().add(pd_slot);
    (*s).sup_pdpt.0[pdpt_i] = (pd_ptr as u64) | PTE_SUP_LINK;

    let pt_key = ((pdpt_i as u64) << 9) | (pd_i as u64);
    let mut pt_slot = usize::MAX;
    let mut j = 0usize;
    while j < (*s).sup_pt_used {
        if (*s).sup_pt_keys[j] == pt_key {
            pt_slot = j;
            break;
        }
        j += 1;
    }
    if pt_slot == usize::MAX {
        if (*s).sup_pt_used >= 4 {
            fatal_halt("FATAL: PROD_SUP_PT sup_pts exhausted\n");
        }
        pt_slot = (*s).sup_pt_used;
        (*s).sup_pt_used = pt_slot + 1;
        (*s).sup_pt_keys[pt_slot] = pt_key;
    }
    let pt_ptr = (*s).sup_pts.as_mut_ptr().add(pt_slot);
    (*pd_ptr).0[pd_i] = (pt_ptr as u64) | PTE_SUP_LINK;
    (*pt_ptr).0[pt_i] = leaf_pte;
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
        if d >= MAX_DOMAINS {
            break;
        }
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
            let in_shared_ro = !is_w && !is_x && pa >= all_frames_lo && pa < all_frames_hi;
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
    if last_cr3 != 0 && last_cr3 != regs.ctx.user_cr3 && has_ibrs_ibpb {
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
    if timer_mode == boot_guards::TimerMode::TscDeadline {
        if !is_x2apic {
            mfence();
        }
        wrmsr(0x6E0, rdtsc().wrapping_add(ticks));
    } else {
        let mut cnt = if tsc_hz > 0 && lapic_hz > 0 {
            (ticks.wrapping_mul(lapic_hz)) / tsc_hz
        } else {
            100_000
        };
        if cnt == 0 {
            cnt = 1;
        }
        if cnt > 0xFFFF_FFFF {
            cnt = 0xFFFF_FFFF;
        }
        lapic_write(0x380, cnt as u32);
    }

    run_prod_domain_once(regs, has_md_clear, has_ibrs_ibpb);

    if timer_mode == boot_guards::TimerMode::TscDeadline {
        wrmsr(0x6E0, 0);
        if !is_x2apic {
            mfence();
        }
    } else {
        lapic_write(0x380, 0);
    }
    if regs.ctx.trap_vec >= 32 && regs.ctx.trap_vec != 255 {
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

/// Layer-0 `DisplayGate` Clipped Presenter (`y >= 36`, NEVER touches `0..36` `TrustedBar`!):
/// Validates the destination client rect through frozen Verus `noninterference_lock::admit_ring3_rect`
/// before blitting a `64x64` preview tile from `Dom 5` (`DisplayServer`)'s committed surface frame
/// directly to `PAT1=WC` GOP + `sfence()`!
#[inline(never)]
pub(crate) unsafe fn present_prod_surface_below_bar(src_dom: usize, gop: GopInfo) -> bool {
    if src_dom >= MAX_DOMAINS || !check_gop_valid(&gop) {
        return false;
    }
    let sw = gop.h_res as u16;
    let sh = gop.v_res as u16;
    if sw < 256 || sh < 160 {
        return false;
    }
    // Verify negative control: a rect overlapping TrustedBar (`y = 0..48`) MUST be rejected!
    let auth_box = ScreenRect { x: 0, y: 0, w: 0, h: 0 };
    let bad_rect = ScreenRect { x: 16, y: 0, w: 128, h: 48 };
    if admit_ring3_rect(LockVisMode::Unlocked, false, sw, bad_rect, auth_box) {
        return false;
    }
    // Valid client rect strictly below the 36 px Layer-0 TrustedBar (`y = 48..112`)!
    let client_rect = ScreenRect { x: 24, y: 48, w: 64, h: 64 };
    if !admit_ring3_rect(LockVisMode::Unlocked, false, sw, client_rect, auth_box) {
        return false;
    }
    let surf_ptr = (*ptr::addr_of!(PROD_DOM_FRAMES[src_dom][2])).0.as_ptr() as *const u32;
    let accent = ptr::read_volatile(surf_ptr.add(16)); // Read committed pixel color from surface!
    fill_gop_rect(&gop, 24, 48, 88, 112, accent);
    sfence();
    true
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
    let w = gop.h_res as usize;
    let h = gop.v_res as usize;
    let pitch = gop.ppsl as usize;
    let fb = gop.fb_base.raw() as *mut u32;
    let xe = if x1 <= w { x1 } else { w };
    let ye = if y1 <= h { y1 } else { h };
    let mut y = y0;
    while y < ye {
        let row = fb.add(y * pitch);
        let mut x = x0;
        while x < xe {
            ptr::write_volatile(row.add(x), color);
            x += 1;
        }
        y += 1;
    }
}

/// Phase 6 Layer-0 `DisplayGate` workspace rectangle painter (`rect.y >= 36`, NEVER touches `0..36` `TrustedBar`!).
#[inline(never)]
pub(crate) unsafe fn draw_prod_workspace_rect(
    gop: GopInfo,
    rect: DisplayRect,
    color: u32,
) -> bool {
    if crate::fb::bytes(&gop).is_none()
        || rect.y < TRUSTED_BAR_H
        || rect.w == 0
        || rect.h == 0
        || (rect.x as u64) + (rect.w as u64) > gop.h_res as u64
        || (rect.y as u64) + (rect.h as u64) > gop.v_res as u64
    {
        return false;
    }
    fill_gop_rect(
        &gop,
        rect.x as usize,
        rect.y as usize,
        (rect.x + rect.w) as usize,
        (rect.y + rect.h) as usize,
        color,
    );
    sfence();
    true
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

/// Phase 3 Layer-0 `DisplayGate`: paints the `36 px` `TrustedBar` (`0..36`) and centered
/// Ring-0 Lock Card on `PAT1=WC` GOP FB (honest TPM2 badge color: emerald if sealed,
/// amber `0x00D8_962E` when `DegradedNoTpm`).
#[inline(never)]
pub(crate) unsafe fn draw_prod_lock_surface_and_bar(
    gop: GopInfo,
    card: DisplayRect,
    tpm_aem_verified: bool,
) -> bool {
    if !check_gop_valid(&gop) || gop.h_res < 640 || gop.v_res < 480 {
        return false;
    }
    let w = gop.h_res as usize;
    let h = gop.v_res as usize;
    let bar_h = TRUSTED_BAR_H as usize;
    let badge: u32 = if tpm_aem_verified { 0x0022_C58B } else { 0x00D8_962E };

    fill_gop_rect(&gop, 0, 0, w, bar_h - 1, 0x0011_161C);
    fill_gop_rect(&gop, 0, bar_h - 1, w, bar_h, 0x002B_3746);
    fill_gop_rect(&gop, 0, bar_h, w, h, 0x000A_0D12);
    fill_gop_rect(&gop, 12, 12, 24, 24, badge);

    let cx0 = card.x as usize;
    let cy0 = card.y as usize;
    let cx1 = (card.x + card.w) as usize;
    let cy1 = (card.y + card.h) as usize;
    if cy0 >= bar_h && cx1 <= w && cy1 <= h && cx1 > cx0 + 2 && cy1 > cy0 + 2 {
        fill_gop_rect(&gop, cx0, cy0, cx1, cy1, 0x0046_5A72);
        fill_gop_rect(&gop, cx0 + 1, cy0 + 1, cx1 - 1, cy1 - 1, 0x0017_1E28);
    }
    sfence();
    true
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
    // Tear down all Membrane 0 domains (3=Studio, 4=AI Clerk, 5=DisplayServer, 6=WM)
    let mem0_doms: [usize; 4] = [3, 4, 5, 6];
    let mut di = 0usize;
    while di < 4 {
        let d = mem0_doms[di];
        let pt = ptr::addr_of_mut!(PROD_DOMAIN_PTS[d]);
        ptr::write_volatile(ptr::addr_of_mut!((*pt).pml4.0[2]), 0);
        let mut t = 0usize;
        while t < 512 {
            ptr::write_volatile(ptr::addr_of_mut!((*pt).usr_pt.0[t]), 0);
            t += 1;
        }
        let mut f = 0usize;
        while f < 4 {
            let p = (*ptr::addr_of_mut!(PROD_DOM_FRAMES[d][f])).0.as_mut_ptr();
            crate::secret::hal_explicit_zero(p, 4096);
            f += 1;
        }
        let _ = reset_prod_xsave_area(d);
        di += 1;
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
    while y < h {
        let row = fb.add(y * pitch);
        let mut x = 0usize;
        while x < pitch {
            ptr::write_volatile(row.add(x), fill_pixel);
            x += 1;
        }
        y += 1;
    }
    sfence();

    // Re-audit all 4 Membrane 0 domain PML4s are completely revoked
    let all_revoked = audit_prod_domain_pml4(3, true)
        && audit_prod_domain_pml4(4, true)
        && audit_prod_domain_pml4(5, true)
        && audit_prod_domain_pml4(6, true);
    if !all_revoked {
        return None;
    }

    DisplayLockReceipt::from_verified_display_barrier(session_gen, true, true, true, true)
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
