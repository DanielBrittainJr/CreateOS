//! CreateOS v2 — Slice 3 Formally Verified Frame-Typed `RegionList`, `PtPool`, and
//! KPTI Exact-Equality PTE Auditor (`verified/cap_pt.rs`).
//!
//! 100% `#![no_std]`, zero `unsafe`, zero `assume`/`external_body`, zero floats,
//! 100% Gate 8 total `pub` exec API (ZERO `requires` on any `pub fn`, using
//! `#[verifier::type_invariant]` + checked total returns).
//!
//! Formally proves:
//!   1. `RegionList` refines the abstract frame-type map `ft_at(pfn) -> FrameType` over all
//!      39-bit physical frames (`0..MAX_PFN_39 = 512 GiB / 4 KiB`), with sorted non-overlapping
//!      regions preserved by every `add_region` call.
//!   2. Global W^X Lemma (`lemma_global_wx`): for EVERY `View` and EVERY `FrameType`,
//!      `!(r.writable && r.executable)`.
//!   3. Kernel-View No-Execute Lemma (`lemma_kernel_nx_non_code`): in `View::Kernel`, ONLY
//!      `KText` and `KptiText` are executable (user code, stacks, columns, page tables, data,
//!      MMIO, and framebuffer are strictly NX).
//!   4. Strict KPTI Non-Mapping Lemma (`lemma_domain_kpti_isolation`): in `View::Domain(d)`,
//!      kernel `.text`/`.rodata`/`.data`/`.bss`/stack, ALL page tables, framebuffer, MMIO,
//!      unused RAM, and non-authorized sibling domain frames are strictly unmapped (`P = 0`),
//!      while the 7 KPTI supervisor pages are supervisor-only (`user == false`).
//!   5. Exact-Equality Leaf PTE Auditor (`audit_pte_for_view`): checks bit-for-bit equality
//!      between a raw 64-bit x86-64 PTE and the unique canonical PTE permitted for `(view, ft, pfn)`.
//!   6. `PtPool`: monotonic collision-free page-table frame allocator with `#[verifier::type_invariant]`.

#![no_std]

use vstd::prelude::*;

verus! {

pub const MAX_PFN_39: u64 = 0x0800_0000; // 512 GiB / 4 KiB = 2^27 frames (39-bit HAW on MSI Stealth 16)
pub const MAX_REGIONS: usize = 32;
pub const MAX_DOMAINS: u16 = 64;

pub const PTE_P: u64 = 1u64 << 0;
pub const PTE_RW: u64 = 1u64 << 1;
pub const PTE_US: u64 = 1u64 << 2;
pub const PTE_PWT: u64 = 1u64 << 3;
pub const PTE_PCD: u64 = 1u64 << 4;
pub const PTE_A: u64 = 1u64 << 5;
pub const PTE_D: u64 = 1u64 << 6;
pub const PTE_PS: u64 = 1u64 << 7;
pub const PTE_G: u64 = 1u64 << 8;
pub const PTE_XD: u64 = 1u64 << 63;
pub const PTE_ADDR_MASK_4K: u64 = 0x000F_FFFF_FFFF_F000;
pub const PTE_ADDR_MASK_2M: u64 = 0x000F_FFFF_FFE0_0000;
pub const PTE_RESERVED_HIGH_MASK: u64 = 0x7FF0_0000_0000_0000;
pub const PTE_2M_MBZ_MASK: u64 = 0x0000_0000_001F_E000;
pub const MAX_PHYS_ADDR_39: u64 = 1u64 << 39;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum FrameType {
    Unused,
    KText,
    KRo,
    KData,
    KStack,
    KptiText,
    KptiRo,
    KptiRw,
    PageTable,
    UserCode { dom: u16 },
    UserStack { dom: u16 },
    Column { owner: u16, readers_mask: u64 },
    Framebuffer,
    Mmio,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum View {
    Kernel,
    Domain { dom: u16 },
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Rights {
    pub present: bool,
    pub user: bool,
    pub writable: bool,
    pub executable: bool,
    pub pat_wc: bool,
    pub pat_uc: bool,
}

pub open spec fn unmapped_rights() -> Rights {
    Rights {
        present: false,
        user: false,
        writable: false,
        executable: false,
        pat_wc: false,
        pat_uc: false,
    }
}

pub open spec fn domain_can_read_col(dom: u16, readers_mask: u64) -> bool {
    dom < MAX_DOMAINS && (((readers_mask >> (dom as u64)) & 1u64) != 0u64)
}

pub open spec fn allowed_rights_spec(view: View, ft: FrameType) -> Rights {
    match view {
        View::Kernel => match ft {
            FrameType::Unused => unmapped_rights(),
            FrameType::KText | FrameType::KptiText => Rights {
                present: true, user: false, writable: false, executable: true,
                pat_wc: false, pat_uc: false,
            },
            // Note: `FrameType::PageTable` models the target steady-state read-only PT policy;
            // in Milestone 1 HAL, live page-table pools stay S_RW in Kernel CR3 for dynamic
            // DOM1/DOM2 column/code swaps (explicitly documented in SECURITY-MODEL.md).
            FrameType::KRo | FrameType::KptiRo | FrameType::PageTable => Rights {
                present: true, user: false, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::KData
            | FrameType::KStack
            | FrameType::KptiRw
            | FrameType::UserCode { .. }
            | FrameType::UserStack { .. }
            | FrameType::Column { .. } => Rights {
                present: true, user: false, writable: true, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::Framebuffer => Rights {
                present: true, user: false, writable: true, executable: false,
                pat_wc: true, pat_uc: false,
            },
            FrameType::Mmio => Rights {
                present: true, user: false, writable: true, executable: false,
                pat_wc: false, pat_uc: true,
            },
        },
        View::Domain { dom } => match ft {
            FrameType::KptiText => Rights {
                present: true, user: false, writable: false, executable: true,
                pat_wc: false, pat_uc: false,
            },
            FrameType::KptiRo => Rights {
                present: true, user: false, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::KptiRw => Rights {
                present: true, user: false, writable: true, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::UserCode { dom: d } => {
                if d == dom {
                    Rights {
                        present: true, user: true, writable: false, executable: true,
                        pat_wc: false, pat_uc: false,
                    }
                } else {
                    unmapped_rights()
                }
            },
            FrameType::UserStack { dom: d } => {
                if d == dom {
                    Rights {
                        present: true, user: true, writable: true, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                } else {
                    unmapped_rights()
                }
            },
            FrameType::Column { owner, readers_mask } => {
                if owner == dom {
                    Rights {
                        present: true, user: true, writable: true, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                } else if domain_can_read_col(dom, readers_mask) {
                    Rights {
                        present: true, user: true, writable: false, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                } else {
                    unmapped_rights()
                }
            },
            // KPTI ceiling: kernel text/ro/data/stack, page tables, FB, MMIO, Unused are ALL P=0!
            FrameType::Unused
            | FrameType::KText
            | FrameType::KRo
            | FrameType::KData
            | FrameType::KStack
            | FrameType::PageTable
            | FrameType::Framebuffer
            | FrameType::Mmio => unmapped_rights(),
        },
    }
}

/// Global W^X Theorem: NO frame in ANY view is ever both writable and executable!
pub proof fn lemma_global_wx(view: View, ft: FrameType)
    ensures
        !(allowed_rights_spec(view, ft).writable && allowed_rights_spec(view, ft).executable),
{
}

/// Kernel-View No-Execute Theorem: in View::Kernel, ONLY KText and KptiText are executable!
pub proof fn lemma_kernel_nx_non_code(ft: FrameType)
    ensures
        allowed_rights_spec(View::Kernel, ft).executable ==> (ft == FrameType::KText || ft == FrameType::KptiText),
{
}

/// Strict KPTI Isolation Theorem: in View::Domain(d), kernel internals, page tables,
/// framebuffer, MMIO, and unused frames are strictly unmapped (`P = 0`), and all KPTI
/// supervisor pages are non-user (`user == false`).
pub proof fn lemma_domain_kpti_isolation(d: u16, ft: FrameType)
    ensures
        match ft {
            FrameType::Unused
            | FrameType::KText
            | FrameType::KRo
            | FrameType::KData
            | FrameType::KStack
            | FrameType::PageTable
            | FrameType::Framebuffer
            | FrameType::Mmio => !allowed_rights_spec(View::Domain { dom: d }, ft).present,
            FrameType::KptiText | FrameType::KptiRo | FrameType::KptiRw =>
                !allowed_rights_spec(View::Domain { dom: d }, ft).user,
            FrameType::UserCode { dom } =>
                dom != d ==> !allowed_rights_spec(View::Domain { dom: d }, ft).present,
            FrameType::UserStack { dom } =>
                dom != d ==> !allowed_rights_spec(View::Domain { dom: d }, ft).present,
            FrameType::Column { owner, readers_mask } =>
                (owner != d && !domain_can_read_col(d, readers_mask))
                    ==> !allowed_rights_spec(View::Domain { dom: d }, ft).present,
        },
{
}

/// Total executable rights lookup (Gate 8: ZERO `requires`).
pub fn allowed_rights(view: View, ft: FrameType) -> (r: Rights)
    ensures
        r == allowed_rights_spec(view, ft),
        !(r.writable && r.executable),
{
    let r = match view {
        View::Kernel => match ft {
            FrameType::Unused => Rights {
                present: false, user: false, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::KText | FrameType::KptiText => Rights {
                present: true, user: false, writable: false, executable: true,
                pat_wc: false, pat_uc: false,
            },
            FrameType::KRo | FrameType::KptiRo | FrameType::PageTable => Rights {
                present: true, user: false, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::KData
            | FrameType::KStack
            | FrameType::KptiRw
            | FrameType::UserCode { .. }
            | FrameType::UserStack { .. }
            | FrameType::Column { .. } => Rights {
                present: true, user: false, writable: true, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::Framebuffer => Rights {
                present: true, user: false, writable: true, executable: false,
                pat_wc: true, pat_uc: false,
            },
            FrameType::Mmio => Rights {
                present: true, user: false, writable: true, executable: false,
                pat_wc: false, pat_uc: true,
            },
        },
        View::Domain { dom } => match ft {
            FrameType::KptiText => Rights {
                present: true, user: false, writable: false, executable: true,
                pat_wc: false, pat_uc: false,
            },
            FrameType::KptiRo => Rights {
                present: true, user: false, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::KptiRw => Rights {
                present: true, user: false, writable: true, executable: false,
                pat_wc: false, pat_uc: false,
            },
            FrameType::UserCode { dom: d } => {
                if d == dom {
                    Rights {
                        present: true, user: true, writable: false, executable: true,
                        pat_wc: false, pat_uc: false,
                    }
                } else {
                    Rights {
                        present: false, user: false, writable: false, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                }
            },
            FrameType::UserStack { dom: d } => {
                if d == dom {
                    Rights {
                        present: true, user: true, writable: true, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                } else {
                    Rights {
                        present: false, user: false, writable: false, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                }
            },
            FrameType::Column { owner, readers_mask } => {
                if owner == dom {
                    Rights {
                        present: true, user: true, writable: true, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                } else if dom < MAX_DOMAINS && (((readers_mask >> (dom as u64)) & 1u64) != 0u64) {
                    Rights {
                        present: true, user: true, writable: false, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                } else {
                    Rights {
                        present: false, user: false, writable: false, executable: false,
                        pat_wc: false, pat_uc: false,
                    }
                }
            },
            FrameType::Unused
            | FrameType::KText
            | FrameType::KRo
            | FrameType::KData
            | FrameType::KStack
            | FrameType::PageTable
            | FrameType::Framebuffer
            | FrameType::Mmio => Rights {
                present: false, user: false, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            },
        },
    };
    proof { lemma_global_wx(view, ft); }
    r
}

// ---------------------------------------------------------------------------
// Canonical 4 KiB Leaf PTE Encoder + Exact-Equality Auditor (Gate 8 Total)
// ---------------------------------------------------------------------------
pub open spec fn canonical_pte_spec(pfn: u64, r: Rights) -> u64 {
    if !r.present || pfn >= MAX_PFN_39 {
        0u64
    } else {
        let pa: u64 = pfn << 12u64;
        let rw: u64 = if r.writable { PTE_RW | PTE_D } else { 0u64 };
        let us: u64 = if r.user { PTE_US } else { 0u64 };
        let xd: u64 = if r.executable { 0u64 } else { PTE_XD };
        let mt: u64 = if r.pat_uc {
            PTE_PWT | PTE_PCD
        } else if r.pat_wc {
            PTE_PWT
        } else {
            0u64
        };
        pa | PTE_P | PTE_A | rw | us | xd | mt
    }
}

/// Total canonical 4 KiB leaf PTE encoder (returns `0` if unmapped or `pfn >= MAX_PFN_39`).
pub fn encode_canonical_pte(pfn: u64, r: Rights) -> (pte: u64)
    ensures
        pte == canonical_pte_spec(pfn, r),
        (!r.present || pfn >= MAX_PFN_39) ==> pte == 0u64,
        (r.present && pfn < MAX_PFN_39) ==> ((pte & PTE_P) == PTE_P),
        (r.present && pfn < MAX_PFN_39 && !r.writable) ==> ((pte & PTE_RW) == 0u64),
        (r.present && pfn < MAX_PFN_39 && !r.executable) ==> ((pte & PTE_XD) == PTE_XD),
        (r.present && pfn < MAX_PFN_39 && !r.user) ==> ((pte & PTE_US) == 0u64),
{
    if !r.present || pfn >= MAX_PFN_39 {
        return 0u64;
    }
    let pa: u64 = pfn << 12u64;
    let rw: u64 = if r.writable { PTE_RW | PTE_D } else { 0u64 };
    let us: u64 = if r.user { PTE_US } else { 0u64 };
    let xd: u64 = if r.executable { 0u64 } else { PTE_XD };
    let mt: u64 = if r.pat_uc {
        PTE_PWT | PTE_PCD
    } else if r.pat_wc {
        PTE_PWT
    } else {
        0u64
    };
    let pte: u64 = pa | PTE_P | PTE_A | rw | us | xd | mt;
    proof {
        let is_w = r.writable;
        let is_u = r.user;
        let is_x = r.executable;
        let is_wc = r.pat_wc;
        let is_uc = r.pat_uc;
        assert(
            (pfn < 0x0800_0000u64)
            ==> (
                (((pa | (1u64 << 0) | (1u64 << 5) | rw | us | xd | mt) & (1u64 << 0)) == (1u64 << 0))
                && (!is_w ==> (((pa | (1u64 << 0) | (1u64 << 5) | rw | us | xd | mt) & (1u64 << 1)) == 0u64))
                && (!is_u ==> (((pa | (1u64 << 0) | (1u64 << 5) | rw | us | xd | mt) & (1u64 << 2)) == 0u64))
                && (!is_x ==> (((pa | (1u64 << 0) | (1u64 << 5) | rw | us | xd | mt) & (1u64 << 63)) == (1u64 << 63)))
            )
        ) by (bit_vector)
            requires
                pa == (pfn << 12u64),
                rw == (if is_w { (1u64 << 1) | (1u64 << 6) } else { 0u64 }),
                us == (if is_u { 1u64 << 2 } else { 0u64 }),
                xd == (if is_x { 0u64 } else { 1u64 << 63 }),
                mt == (if is_uc { (1u64 << 3) | (1u64 << 4) } else if is_wc { 1u64 << 3 } else { 0u64 });
    }
    pte
}

// ---------------------------------------------------------------------------
// Compact Sorted Non-Overlapping `RegionList` Refining `ft_at(pfn)`
// ---------------------------------------------------------------------------
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Region {
    pub start_pfn: u64,
    pub end_pfn: u64,
    pub ftype: FrameType,
}

pub struct RegionList {
    regions: [Region; MAX_REGIONS],
    len: usize,
}

impl RegionList {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.len <= MAX_REGIONS
        && (forall|i: int| 0 <= i < self.len ==> (
            self.regions[i].start_pfn < self.regions[i].end_pfn
            && self.regions[i].end_pfn <= MAX_PFN_39
        ))
        && (forall|i: int, j: int| 0 <= i < j < self.len ==>
            self.regions[i].end_pfn <= self.regions[j].start_pfn
        )
    }

    pub closed spec fn len_spec(&self) -> nat {
        self.len as nat
    }

    spec fn lookup_from(&self, idx: int, pfn: u64) -> FrameType
        decreases (self.len as int) - idx,
    {
        if idx < 0 || idx >= (self.len as int) {
            FrameType::Unused
        } else if self.regions[idx].start_pfn <= pfn && pfn < self.regions[idx].end_pfn {
            self.regions[idx].ftype
        } else {
            self.lookup_from(idx + 1, pfn)
        }
    }

    /// Abstract frame-type map `ft: pfn -> FrameType` refined by this `RegionList`.
    pub closed spec fn ft_at(&self, pfn: u64) -> FrameType {
        self.lookup_from(0, pfn)
    }

    proof fn lemma_lookup_from_match(&self, idx: int, k: int, pfn: u64)
        requires
            self.inv(),
            0 <= idx <= k < self.len,
            self.regions[k].start_pfn <= pfn && pfn < self.regions[k].end_pfn,
        ensures
            self.lookup_from(idx, pfn) == self.regions[k].ftype,
        decreases k - idx,
    {
        if idx < k {
            assert(self.regions[idx].end_pfn <= self.regions[k].start_pfn);
            self.lemma_lookup_from_match(idx + 1, k, pfn);
        }
    }

    proof fn lemma_lookup_from_none(&self, idx: int, pfn: u64)
        requires
            0 <= idx <= self.len,
            forall|k: int| idx <= k < self.len ==> !(self.regions[k].start_pfn <= pfn && pfn < self.regions[k].end_pfn),
        ensures
            self.lookup_from(idx, pfn) == FrameType::Unused,
        decreases (self.len as int) - idx,
    {
        if idx < self.len {
            self.lemma_lookup_from_none(idx + 1, pfn);
        }
    }

    /// Total constructor (Gate 8: ZERO `requires`).
    pub fn new() -> (rl: Self)
        ensures
            rl.len_spec() == 0,
            forall|p: u64| rl.ft_at(p) == FrameType::Unused,
    {
        let empty = Region { start_pfn: 0, end_pfn: 0, ftype: FrameType::Unused };
        RegionList {
            regions: [empty; MAX_REGIONS],
            len: 0,
        }
    }

    pub fn count(&self) -> (n: usize)
        ensures
            n as nat == self.len_spec(),
            n <= MAX_REGIONS,
    {
        proof { use_type_invariant(self); }
        self.len
    }

    /// Total exact lookup refining `ft_at(pfn)` (Gate 8: ZERO `requires`).
    pub fn lookup(&self, pfn: u64) -> (ft: FrameType)
        ensures
            ft == self.ft_at(pfn),
    {
        proof { use_type_invariant(self); }
        let mut i: usize = 0;
        let lim = if self.len <= MAX_REGIONS { self.len } else { MAX_REGIONS };
        while i < lim
            invariant
                self.inv(),
                lim == self.len,
                0 <= i <= self.len,
                self.ft_at(pfn) == self.lookup_from(i as int, pfn),
            decreases self.len - i,
        {
            let r = self.regions[i];
            if pfn >= r.start_pfn && pfn < r.end_pfn {
                return r.ftype;
            }
            i = i.wrapping_add(1);
        }
        FrameType::Unused
    }

    /// Total sorted non-overlapping region insertion (Gate 8: ZERO `requires`).
    /// Returns `true` iff `[start_pfn, end_pfn)` was valid, non-overlapping, and inserted;
    /// on `false`, leaves `self` completely unchanged!
    pub fn add_region(&mut self, start_pfn: u64, end_pfn: u64, ftype: FrameType) -> (ok: bool)
        ensures
            !ok ==> (
                final(self).len_spec() == old(self).len_spec()
                && forall|p: u64| final(self).ft_at(p) == old(self).ft_at(p)
            ),
            ok ==> (
                final(self).len_spec() == old(self).len_spec() + 1
                && start_pfn < end_pfn
                && end_pfn <= MAX_PFN_39
                && (forall|p: u64| start_pfn <= p && p < end_pfn ==> final(self).ft_at(p) == ftype)
                && (forall|p: u64| !(start_pfn <= p && p < end_pfn) ==> final(self).ft_at(p) == old(self).ft_at(p))
            ),
    {
        proof { use_type_invariant(&*self); }
        if start_pfn >= end_pfn || end_pfn > MAX_PFN_39 || self.len >= MAX_REGIONS {
            return false;
        }

        // Find insertion index `pos` where all i < pos have regions[i].end_pfn <= start_pfn
        let mut pos: usize = 0;
        while pos < self.len && self.regions[pos].end_pfn <= start_pfn
            invariant
                self.inv(),
                0 <= pos <= self.len,
                forall|i: int| 0 <= i < pos ==> self.regions[i].end_pfn <= start_pfn,
            decreases self.len - pos,
        {
            pos = pos.wrapping_add(1);
        }

        // Check non-overlap with region at `pos` (if any)
        if pos < self.len && self.regions[pos].start_pfn < end_pfn {
            return false;
        }

        // Whole-struct swap pattern for #[verifier::type_invariant] mutation
        let mut cur = RegionList::new();
        core::mem::swap(self, &mut cur);
        let ghost old_rl = cur;
        let old_len = cur.len;
        let mut arr = cur.regions;

        // Shift [pos..old_len) right by 1
        let mut j: usize = old_len;
        while j > pos
            invariant
                old_rl.inv(),
                old_len == old_rl.len,
                old_len < MAX_REGIONS,
                pos <= j <= old_len,
                forall|k: int| 0 <= k < j ==> arr[k] == old_rl.regions[k],
                forall|k: int| j <= k < old_len ==> arr[k + 1] == old_rl.regions[k],
            decreases j - pos,
        {
            let prev = j.wrapping_sub(1);
            if j < MAX_REGIONS && prev < MAX_REGIONS {
                arr[j] = arr[prev];
            }
            j = prev;
        }
        if pos < MAX_REGIONS { arr[pos] = Region { start_pfn, end_pfn, ftype }; }

        let new_len = old_len.wrapping_add(1);
        proof {
            assert(forall|i: int| 0 <= i < pos ==> arr[i] == old_rl.regions[i]);
            assert(arr[pos as int] == Region { start_pfn, end_pfn, ftype });
            assert(forall|i: int| pos < i < new_len ==> arr[i] == old_rl.regions[i - 1]);
            assert forall|i: int| 0 <= i < new_len implies (arr[i].start_pfn < arr[i].end_pfn && arr[i].end_pfn <= MAX_PFN_39) by {
                if i < pos {
                    assert(arr[i] == old_rl.regions[i]);
                } else if i == pos {
                } else {
                    assert(arr[i] == old_rl.regions[i - 1]);
                }
            };
            assert forall|i: int, k: int| 0 <= i < k < new_len implies arr[i].end_pfn <= arr[k].start_pfn by {
                if k < pos {
                    assert(old_rl.regions[i].end_pfn <= old_rl.regions[k].start_pfn);
                } else if k == pos {
                    assert(old_rl.regions[i].end_pfn <= start_pfn);
                } else if i < pos && k > pos {
                    assert(old_rl.regions[i].end_pfn <= old_rl.regions[k - 1].start_pfn);
                } else if i == pos {
                    assert(end_pfn <= old_rl.regions[pos as int].start_pfn);
                    if k - 1 > pos {
                        assert(old_rl.regions[pos as int].end_pfn <= old_rl.regions[k - 1].start_pfn);
                    }
                } else {
                    assert(old_rl.regions[i - 1].end_pfn <= old_rl.regions[k - 1].start_pfn);
                }
            };
        }

        let new_rl = RegionList {
            regions: arr,
            len: new_len,
        };

        proof {

            assert forall|p: u64| start_pfn <= p && p < end_pfn implies new_rl.ft_at(p) == ftype by {
                new_rl.lemma_lookup_from_match(0, pos as int, p);
            };

            assert forall|p: u64| !(start_pfn <= p && p < end_pfn) implies new_rl.ft_at(p) == old_rl.ft_at(p) by {
                if exists|k: int| 0 <= k < old_rl.len && old_rl.regions[k].start_pfn <= p && p < old_rl.regions[k].end_pfn {
                    let k = choose|k: int| 0 <= k < old_rl.len && old_rl.regions[k].start_pfn <= p && p < old_rl.regions[k].end_pfn;
                    old_rl.lemma_lookup_from_match(0, k, p);
                    if k < pos {
                        assert(new_rl.regions[k] == old_rl.regions[k]);
                        new_rl.lemma_lookup_from_match(0, k, p);
                    } else {
                        assert(new_rl.regions[k + 1] == old_rl.regions[k]);
                        new_rl.lemma_lookup_from_match(0, k + 1, p);
                    }
                } else {
                    old_rl.lemma_lookup_from_none(0, p);
                    assert forall|k: int| 0 <= k < new_rl.len implies !(new_rl.regions[k].start_pfn <= p && p < new_rl.regions[k].end_pfn) by {
                        if k < pos {
                            assert(new_rl.regions[k] == old_rl.regions[k]);
                        } else if k == pos {
                            assert(!(start_pfn <= p && p < end_pfn));
                        } else {
                            assert(new_rl.regions[k] == old_rl.regions[k - 1]);
                        }
                    };
                    new_rl.lemma_lookup_from_none(0, p);
                }
            };
        }

        *self = new_rl;
        true
    }
}

/// Exact-Equality Leaf PTE Auditor (Gate 8: ZERO `requires`).
/// Returns `true` iff `pte` is bit-for-bit equal to the unique canonical PTE permitted
/// by `regions` for `(view, pfn)`.
pub fn audit_pte_for_view(regions: &RegionList, view: View, pfn: u64, pte: u64) -> (ok: bool)
    ensures
        ok <==> (pte == canonical_pte_spec(pfn, allowed_rights_spec(view, regions.ft_at(pfn)))),
        ok ==> !(allowed_rights_spec(view, regions.ft_at(pfn)).writable
                 && allowed_rights_spec(view, regions.ft_at(pfn)).executable),
{
    let ft = regions.lookup(pfn);
    let r = allowed_rights(view, ft);
    let expected = encode_canonical_pte(pfn, r);
    pte == expected
}

// ---------------------------------------------------------------------------
// Cut 2: Top-Level Hardware-Bit W^X & KPTI Non-Interference Theorems +
//        Total Exhaustive Kernel CR3 Link & Leaf Auditors (Gate 8 Total)
// ---------------------------------------------------------------------------

pub open spec fn pte_is_present(pte: u64) -> bool {
    (pte & PTE_P) != 0u64
}

pub open spec fn pte_is_writable(pte: u64) -> bool {
    pte_is_present(pte) && (pte & PTE_RW) != 0u64
}

pub open spec fn pte_is_user(pte: u64) -> bool {
    pte_is_present(pte) && (pte & PTE_US) != 0u64
}

pub open spec fn pte_is_ps(pte: u64) -> bool {
    pte_is_present(pte) && (pte & PTE_PS) != 0u64
}

pub open spec fn pte_is_executable(pte: u64) -> bool {
    pte_is_present(pte) && (pte & PTE_XD) == 0u64
}

pub open spec fn pte_user_readable(pte: u64) -> bool {
    pte_is_present(pte) && pte_is_user(pte)
}

pub open spec fn pte_user_writable(pte: u64) -> bool {
    pte_user_readable(pte) && pte_is_writable(pte)
}

pub open spec fn pte_user_executable(pte: u64) -> bool {
    pte_user_readable(pte) && pte_is_executable(pte)
}

/// Bit-vector refinement lemma connecting abstract `Rights` to actual x86-64
/// silicon PTE bits produced by `canonical_pte_spec(pfn, r)`.
pub proof fn lemma_canonical_pte_hw_bits(pfn: u64, r: Rights)
    ensures
        pte_is_present(canonical_pte_spec(pfn, r)) <==> (r.present && pfn < MAX_PFN_39),
        pte_is_writable(canonical_pte_spec(pfn, r)) <==> (r.present && pfn < MAX_PFN_39 && r.writable),
        pte_is_user(canonical_pte_spec(pfn, r)) <==> (r.present && pfn < MAX_PFN_39 && r.user),
        pte_is_executable(canonical_pte_spec(pfn, r)) <==> (r.present && pfn < MAX_PFN_39 && r.executable),
        !pte_is_ps(canonical_pte_spec(pfn, r)),
{
    if !r.present || pfn >= MAX_PFN_39 {
        assert((0u64 & (1u64 << 0)) == 0u64) by (bit_vector);
    } else {
        let pa: u64 = pfn << 12u64;
        let is_w = r.writable;
        let is_u = r.user;
        let is_x = r.executable;
        let is_wc = r.pat_wc;
        let is_uc = r.pat_uc;
        let rw: u64 = if is_w { PTE_RW | PTE_D } else { 0u64 };
        let us: u64 = if is_u { PTE_US } else { 0u64 };
        let xd: u64 = if is_x { 0u64 } else { PTE_XD };
        let mt: u64 = if is_uc {
            PTE_PWT | PTE_PCD
        } else if is_wc {
            PTE_PWT
        } else {
            0u64
        };
        let pte: u64 = pa | PTE_P | PTE_A | rw | us | xd | mt;
        assert(
            (pfn < 0x0800_0000u64)
            ==> (
                ((pte & (1u64 << 0)) != 0u64)
                && (((pte & (1u64 << 1)) != 0u64) <==> is_w)
                && (((pte & (1u64 << 2)) != 0u64) <==> is_u)
                && (((pte & (1u64 << 7)) == 0u64))
                && (((pte & (1u64 << 63)) == 0u64) <==> is_x)
            )
        ) by (bit_vector)
            requires
                pa == (pfn << 12u64),
                rw == (if is_w { (1u64 << 1) | (1u64 << 6) } else { 0u64 }),
                us == (if is_u { 1u64 << 2 } else { 0u64 }),
                xd == (if is_x { 0u64 } else { 1u64 << 63 }),
                mt == (if is_uc { (1u64 << 3) | (1u64 << 4) } else if is_wc { 1u64 << 3 } else { 0u64 }),
                pte == (pa | (1u64 << 0) | (1u64 << 5) | rw | us | xd | mt);
    }
}

/// Top-Level Hardware-Bit Global W^X Theorem:
/// For EVERY `RegionList`, EVERY `View`, and EVERY physical frame `pfn`, any PTE passing
/// `audit_pte_for_view` is guaranteed at the x86-64 hardware-bit level to NEVER be both
/// writable (`P=1 & R/W=1`) and executable (`P=1 & NX=0`), and NEVER a huge page (`PS=0`).
pub proof fn theorem_hardware_pte_wx(regions: &RegionList, view: View, pfn: u64, pte: u64)
    requires
        pte == canonical_pte_spec(pfn, allowed_rights_spec(view, regions.ft_at(pfn))),
    ensures
        !(pte_is_writable(pte) && pte_is_executable(pte)),
        !pte_is_ps(pte),
{
    let ft = regions.ft_at(pfn);
    let r = allowed_rights_spec(view, ft);
    lemma_global_wx(view, ft);
    lemma_canonical_pte_hw_bits(pfn, r);
}

/// Top-Level Hardware-Bit KPTI Non-Interference Theorem (seL4/Atmosphere-class):
/// For ANY `RegionList`, ANY two distinct Ring-3 domains `d1 != d2`, and ANY physical frame
/// `pfn` whose leaf PTEs `pte1` (in `CR3(d1)`) and `pte2` (in `CR3(d2)`) pass `audit_pte_for_view`:
///   1. Exclusive Writer: `d1` and `d2` can NEVER both hold user write rights to `pfn`.
///   2. Non-Interference Channel Law: if `d1` can write `pfn` and `d2` can read `pfn`, then
///      `pfn` MUST be an explicitly authorized `Column { owner: d1, readers_mask }` granting `d2`.
///   3. Kernel/PT/MMIO/FB/Unused Strict Non-Presence: `pte1 == 0` (`P = 0`) for all privileged frames.
///   4. KPTI Supervisor Pinning: KPTI trampoline/GDT/stack pages are strictly `U/S = 0`.
///   5. Domain Code Isolation & W^X: any user-executable frame in `d1` is strictly read-only,
///      unreadable by `d2`, and owned by `UserCode { dom: d1 }`.
pub proof fn theorem_hardware_kpti_noninterference(
    regions: &RegionList,
    d1: u16,
    d2: u16,
    pfn: u64,
    pte1: u64,
    pte2: u64,
)
    requires
        d1 != d2,
        pte1 == canonical_pte_spec(pfn, allowed_rights_spec(View::Domain { dom: d1 }, regions.ft_at(pfn))),
        pte2 == canonical_pte_spec(pfn, allowed_rights_spec(View::Domain { dom: d2 }, regions.ft_at(pfn))),
    ensures
        !(pte_user_writable(pte1) && pte_user_writable(pte2)),
        (pte_user_writable(pte1) && pte_user_readable(pte2)) ==> (
            exists|rm: u64|
                regions.ft_at(pfn) == (FrameType::Column { owner: d1, readers_mask: rm })
                && domain_can_read_col(d2, rm)
        ),
        match regions.ft_at(pfn) {
            FrameType::Unused
            | FrameType::KText
            | FrameType::KRo
            | FrameType::KData
            | FrameType::KStack
            | FrameType::PageTable
            | FrameType::Framebuffer
            | FrameType::Mmio => pte1 == 0u64 && !pte_is_present(pte1),
            FrameType::KptiText | FrameType::KptiRo | FrameType::KptiRw => !pte_is_user(pte1),
            _ => true,
        },
        pte_user_executable(pte1) ==> (
            !pte_is_writable(pte1)
            && !pte_user_readable(pte2)
            && regions.ft_at(pfn) == (FrameType::UserCode { dom: d1 })
        ),
{
    let ft = regions.ft_at(pfn);
    let r1 = allowed_rights_spec(View::Domain { dom: d1 }, ft);
    let r2 = allowed_rights_spec(View::Domain { dom: d2 }, ft);
    lemma_global_wx(View::Domain { dom: d1 }, ft);
    lemma_domain_kpti_isolation(d1, ft);
    lemma_domain_kpti_isolation(d2, ft);
    lemma_canonical_pte_hw_bits(pfn, r1);
    lemma_canonical_pte_hw_bits(pfn, r2);
    match ft {
        FrameType::Column { owner, readers_mask } => {
            if pte_user_writable(pte1) && pte_user_readable(pte2) {
                assert(owner == d1);
                assert(domain_can_read_col(d2, readers_mask));
            }
        }
        _ => {}
    }
}

/// Total Executable Kernel CR3 Non-Leaf Link Auditor (Gate 8: ZERO `requires`).
/// Verifies every present PML4/PDPT/PD intermediate link in Kernel CR3 has:
///   - `P == 1`
///   - `U/S == 0` (zero user-accessible upper branches)
///   - `PS == 0` (zero 1 GiB huge pages or misclassified leaves)
pub fn audit_kernel_cr3_link(entry: u64) -> (ok: bool)
    ensures
        ok ==> pte_is_present(entry),
        ok ==> !pte_is_user(entry),
        ok ==> !pte_is_ps(entry),
{
    let present = (entry & PTE_P) != 0u64;
    let user = (entry & PTE_US) != 0u64;
    let ps = (entry & PTE_PS) != 0u64;
    present && !user && !ps
}

/// Total Executable Kernel CR3 Leaf Auditor (Gate 8: ZERO `requires`).
/// Verifies bit-for-bit on EVERY present 2 MiB or 4 KiB leaf in Kernel `PML4`:
///   - `P == 1`, `U/S == 0`, `G == 0`, `PS == is_2m`
///   - Strict identity mapping `PA == expected_va < 512 GiB` (eliminates physical-frame W^X aliasing!)
///   - Reserved high bits `[62:52]` == 0 and 2 MiB MBZ bits `[20:13]` == 0
///   - Non-WB (`PWT | PCD != 0`, i.e., UC/WC MMIO/GOP) strictly non-executable (`NX == 1`)
///   - Global W^X: NEVER `R/W == 1 && NX == 0`
///   - Strict Code Pinning: executable (`NX == 0`) ONLY when `!is_2m && allow_exec`
pub fn audit_kernel_cr3_leaf(
    pte: u64,
    expected_va: u64,
    is_2m: bool,
    allow_exec: bool,
) -> (ok: bool)
    ensures
        ok ==> pte_is_present(pte),
        ok ==> !pte_is_user(pte),
        ok ==> (pte & PTE_G) == 0u64,
        ok ==> (pte & PTE_RESERVED_HIGH_MASK) == 0u64,
        ok ==> (is_2m ==> (pte & PTE_2M_MBZ_MASK) == 0u64),
        ok ==> (is_2m ==> (pte & PTE_ADDR_MASK_2M) == expected_va),
        ok ==> (!is_2m ==> (pte & PTE_ADDR_MASK_4K) == expected_va),
        ok ==> expected_va < MAX_PHYS_ADDR_39,
        ok ==> (((pte & (PTE_PWT | PTE_PCD)) != 0u64) ==> !pte_is_executable(pte)),
        ok ==> !(pte_is_writable(pte) && pte_is_executable(pte)),
        ok ==> (pte_is_executable(pte) ==> (!is_2m && allow_exec)),
        ok ==> (pte_is_ps(pte) <==> is_2m),
{
    let present = (pte & PTE_P) != 0u64;
    let writable = (pte & PTE_RW) != 0u64;
    let user = (pte & PTE_US) != 0u64;
    let ps = (pte & PTE_PS) != 0u64;
    let global = (pte & PTE_G) != 0u64;
    let reserved = (pte & PTE_RESERVED_HIGH_MASK) != 0u64;
    let non_wb = (pte & (PTE_PWT | PTE_PCD)) != 0u64;
    let executable = (pte & PTE_XD) == 0u64;

    if !present || user || global || reserved || (ps != is_2m) || expected_va >= MAX_PHYS_ADDR_39 {
        return false;
    }
    if is_2m {
        if (pte & PTE_2M_MBZ_MASK) != 0u64 || (pte & PTE_ADDR_MASK_2M) != expected_va {
            return false;
        }
    } else if (pte & PTE_ADDR_MASK_4K) != expected_va {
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

// ---------------------------------------------------------------------------
// Monotonic Collision-Free `PtPool` Allocator (Gate 8 Total)
// ---------------------------------------------------------------------------
pub struct PtPool {
    cap: usize,
    used: usize,
}

impl PtPool {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.used <= self.cap
    }

    pub closed spec fn cap_spec(&self) -> nat { self.cap as nat }
    pub closed spec fn used_spec(&self) -> nat { self.used as nat }

    pub fn new(cap: usize) -> (p: Self)
        ensures
            p.cap_spec() == cap as nat,
            p.used_spec() == 0,
    {
        PtPool { cap, used: 0 }
    }

    pub fn used(&self) -> (u: usize)
        ensures
            u as nat == self.used_spec(),
            u as nat <= self.cap_spec(),
    {
        proof { use_type_invariant(self); }
        self.used
    }

    pub fn alloc(&mut self) -> (res: Option<usize>)
        ensures
            match res {
                Some(idx) => {
                    (idx as nat) == old(self).used_spec()
                    && (idx as nat) < old(self).cap_spec()
                    && final(self).used_spec() == old(self).used_spec() + 1
                    && final(self).cap_spec() == old(self).cap_spec()
                },
                None => {
                    old(self).used_spec() == old(self).cap_spec()
                    && final(self).used_spec() == old(self).used_spec()
                    && final(self).cap_spec() == old(self).cap_spec()
                },
            },
    {
        proof { use_type_invariant(&*self); }
        if self.used >= self.cap {
            return None;
        }
        let idx = self.used;
        let cap = self.cap;
        *self = PtPool { cap, used: idx + 1 };
        Some(idx)
    }
}

} // verus!
