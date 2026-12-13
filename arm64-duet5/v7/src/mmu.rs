// V7 stage-1 EL1&0 identity page tables for 0..4 GiB, 4 KiB granule, T0SZ=32 (lookup starts at
// level 1). Single core, one EL0 user region.
//
// no_std / no allocation: only `core` is used. All storage lives inside `Tables`
// (zero-initialised by `Tables::new()`, so a `static mut` lands in BSS).
//
// Interface: MAIR, Layout, Tables::new, Tables::build, Tables::audit, Tables::root, validate,
// storage_ok, reserved_clear (as V6). Tables fields are `pub` so host tests can walk/corrupt them;
// the kernel must not write them.
//
// V7 image map (every boundary page aligned, `Layout` fields in capitals):
//   BASE  .. USER   kernel text           EL1 RX, EL0 none   (PXN=0 UXN=1)
//   USER  .. RO     user text             EL1 RO, EL0 RO+X   (AP=11 PXN=1 UXN=0)
//   RO    .. RW     kernel rodata         EL1 RO             (PXN UXN)
//   RW    .. GUARD  kernel rw, with the V6 fixed table area GUARD-0x1b000..GUARD-0x4000 RO XN
//                   and the 16 KiB fault stack GUARD-0x4000..GUARD
//   GUARD           one invalid page (kernel stack guard)
//   GUARD+0x1000 .. UG   64 KiB kernel stack (UG == GUARD+0x11000)
//   UG              one invalid page (user stack guard)
//   UG+0x1000  .. UG+0x11000   64 KiB user stack   EL1 RW, EL0 RW   (AP=01 PXN UXN)
//   UG+0x11000 .. END          1024*256*4 canvas   EL1 RW, EL0 RW   (END == UG+0x111000)
// Everything else in 0..4 GiB: identity, EL1 only, XN (device / NC / WB as in V6).
// Table descriptors: APTable=00, PXNTable=0 everywhere; UXNTable=1 except on the ancestors
// (level-1 and level-2 table descriptors) whose range overlaps user text [USER, RO).
//
// Absolute self pointers: `new()` writes nothing but zeros. `build()` takes the addresses of its
// own storage at run time (identity map: VA == PA), so it must be called on the final object
// (e.g. the static in BSS), never on a copy that is moved afterwards. `audit()` recomputes those
// addresses and rejects tables whose table descriptors point anywhere else (e.g. after a move).
// It never dereferences an address read from a descriptor: a table pointer is only accepted if it
// equals the address of one of this object's own arrays, and then that array is indexed directly.
//
// Caller duties (not done here): cache/TLB maintenance and DSB/ISB before enabling the MMU,
// MAIR/TCR/TTBR0 programming, and keeping `Tables` inside [rw, guard) of the kernel image.

#![allow(dead_code)]

pub const MAIR: u64 = 0x44ff00; // attr0 Device-nGnRnE, attr1 Normal WB RW-alloc, attr2 Normal NC

pub const PAGE: u64 = 0x1000;
pub const BLOCK2M: u64 = 0x20_0000;
pub const GIB: u64 = 0x4000_0000;
pub const VA_TOP: u64 = 0x1_0000_0000; // 4 GiB, T0SZ = 32
pub const NL3: usize = 16; // pool of level-3 tables for arbitrary 2 MiB splits

// V7 fixed sizes.
pub const KSTACK: u64 = 0x10000; // kernel stack above the kernel guard page
pub const UG_OFF: u64 = PAGE + KSTACK; // ug - guard
pub const USTACK: u64 = 0x10000;
pub const CANVAS: u64 = 1024 * 256 * 4;
pub const UEND_OFF: u64 = PAGE + USTACK + CANVAS; // end - ug
pub const TABLE_AREA: (u64, u64) = (0x1b000, 0x4000); // [guard-0x1b000, guard-0x4000) RO

// Descriptor bits (ARM ARM D8.3, VMSAv8-64 stage 1, 4 KiB granule).
pub const D_TABLE: u64 = 0b11; // level 1/2 table descriptor
pub const D_BLOCK: u64 = 0b01; // level 1/2 block descriptor
pub const D_PAGE: u64 = 0b11; // level 3 page descriptor
pub const UXN_TABLE: u64 = 1 << 60;
pub const AF: u64 = 1 << 10;
pub const SH_INNER: u64 = 0b11 << 8;
pub const AP_RO: u64 = 1 << 7; // AP[2]
pub const AP_EL0: u64 = 1 << 6; // AP[1]: EL0 access
pub const PXN: u64 = 1 << 53;
pub const UXN: u64 = 1 << 54;
pub const ADDR_MASK: u64 = 0x0000_FFFF_FFFF_F000; // output address bits [47:12]

const fn attr(i: u64) -> u64 {
    i << 2
}
pub const DEVICE_RW: u64 = attr(0) | AF | PXN | UXN;
pub const WB_RW: u64 = attr(1) | SH_INNER | AF | PXN | UXN;
pub const NC_RW: u64 = attr(2) | SH_INNER | AF | PXN | UXN;
pub const WB_RX: u64 = attr(1) | SH_INNER | AF | AP_RO | UXN; // kernel text: PXN = 0
pub const WB_RO: u64 = attr(1) | SH_INNER | AF | AP_RO | PXN | UXN;
pub const USER_RX: u64 = attr(1) | SH_INNER | AF | AP_RO | AP_EL0 | PXN; // AP=11, UXN = 0
pub const USER_RW: u64 = attr(1) | SH_INNER | AF | AP_EL0 | PXN | UXN; // AP=01

// Fixed address map.
pub const HS_RAM: u64 = 0x8000_0000;
pub const HS_NC1: (u64, u64) = (0xfd61_7000, 0xfde0_0000);
pub const HS_NC2: (u64, u64) = (0xffec_7000, 0xfffc_7000);
pub const QEMU_RAM: (u64, u64) = (0x4000_0000, 0x5000_0000);
pub const QEMU_FB: (u64, u64) = (0x4400_0000, 0x447e_9000);
pub const QEMU_BASES: [u64; 2] = [0x4020_0000, 0x4000_0000];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub base: usize,
    pub ro: usize,
    pub rw: usize,
    pub guard: usize,
    pub end: usize,
    pub qemu: bool,
    /// Start of user text (end of kernel text).
    pub user: usize,
    /// User stack guard page (invalid); must equal guard + 0x11000.
    pub ug: usize,
}

#[repr(C, align(4096))]
pub struct Tables {
    pub root: [u64; 512],
    pub l2: [[u64; 512]; 4],
    pub l3: [[u64; 512]; NL3],
    pub used: usize,
}

fn overlap(a: u64, b: u64, r: (u64, u64)) -> bool {
    a < r.1 && r.0 < b
}

/// Layout rules shared by build and audit.
pub fn validate(l: Layout) -> bool {
    let (base, user, ro, rw, guard, ug, end) = (
        l.base as u64,
        l.user as u64,
        l.ro as u64,
        l.rw as u64,
        l.guard as u64,
        l.ug as u64,
        l.end as u64,
    );
    if (base | user | ro | rw | guard | ug | end) & (PAGE - 1) != 0 {
        return false;
    }
    if !(base < user
        && user < ro
        && ro < rw
        && rw < guard
        && guard - rw >= TABLE_AREA.0
        && guard.checked_add(UG_OFF) == Some(ug)
        && ug.checked_add(UEND_OFF) == Some(end))
    {
        return false;
    }
    if l.qemu {
        QEMU_BASES.contains(&base) && end <= QEMU_RAM.1 && !overlap(base, end, QEMU_FB)
    } else {
        base == HS_RAM
            && end <= VA_TOP
            && !overlap(base, end, HS_NC1)
            && !overlap(base, end, HS_NC2)
    }
}

/// Where the table storage [start, start+len) may live: entirely inside [rw, guard) of the
/// kernel, or (host tests) entirely above 4 GiB. Anything else below 4 GiB is rejected.
pub fn storage_ok(l: Layout, start: u64, len: u64) -> bool {
    let Some(stop) = start.checked_add(len) else {
        return false;
    };
    if len == 0 || start & (PAGE - 1) != 0 || stop > ADDR_MASK + PAGE {
        return false;
    }
    if start >= VA_TOP {
        return cfg!(test);
    }
    start >= l.rw as u64 && stop <= l.guard as u64
}

/// A reserved range (FDT etc.) must not overlap the kernel image, guards, stacks or user region.
pub fn reserved_clear(l: Layout, start: usize, len: usize) -> bool {
    let (s, n) = (start as u64, len as u64);
    match s.checked_add(n) {
        Some(e) => n > 0 && validate(l) && !overlap(s, e, (l.base as u64, l.end as u64)),
        None => false,
    }
}

// ---------------------------------------------------------------- builder

/// Builder's view of the wanted leaf attributes of one 4 KiB page (0 = invalid).
fn want(l: &Layout, a: u64) -> u64 {
    let (base, user, ro, rw, guard, ug, end) = (
        l.base as u64,
        l.user as u64,
        l.ro as u64,
        l.rw as u64,
        l.guard as u64,
        l.ug as u64,
        l.end as u64,
    );
    if a >= base && a < end {
        if a < user {
            return WB_RX;
        }
        if a < ro {
            return USER_RX;
        }
        if a < rw {
            return WB_RO;
        }
        if a >= guard - TABLE_AREA.0 && a < guard - TABLE_AREA.1 {
            return WB_RO;
        }
        if a < guard {
            return WB_RW;
        }
        if a < guard + PAGE {
            return 0;
        }
        if a < ug {
            return WB_RW;
        }
        if a < ug + PAGE {
            return 0;
        }
        return USER_RW;
    }
    if l.qemu && a >= QEMU_RAM.0 && a < QEMU_RAM.1 {
        return if a >= QEMU_FB.0 && a < QEMU_FB.1 {
            NC_RW
        } else {
            WB_RW
        };
    }
    if a < HS_RAM {
        DEVICE_RW
    } else if (a >= HS_NC1.0 && a < HS_NC1.1) || (a >= HS_NC2.0 && a < HS_NC2.1) {
        NC_RW
    } else {
        WB_RW
    }
}

/// Builder's table-descriptor attribute for a table covering [va, va+size).
fn want_table(l: &Layout, va: u64, size: u64) -> u64 {
    if va < l.ro as u64 && (l.user as u64) < va + size {
        D_TABLE
    } else {
        UXN_TABLE | D_TABLE
    }
}

fn addr_of(p: *const u64) -> Option<u64> {
    let a = p as usize as u64;
    if a & !ADDR_MASK != 0 {
        None
    } else {
        Some(a)
    }
}

impl Tables {
    pub const fn new() -> Self {
        Tables {
            root: [0; 512],
            l2: [[0; 512]; 4],
            l3: [[0; 512]; NL3],
            used: 0,
        }
    }

    /// Physical (== virtual, identity) address of the level-1 root table.
    pub fn root(&self) -> usize {
        self.root.as_ptr() as usize
    }

    fn clear(&mut self) {
        self.root = [0; 512];
        self.l2 = [[0; 512]; 4];
        self.l3 = [[0; 512]; NL3];
        self.used = 0;
    }

    /// Build in place. Returns false (and leaves all-zero tables) on a bad layout, bad storage
    /// location, host address beyond 48 bits, or L3 pool exhaustion.
    pub fn build(&mut self, l: Layout) -> bool {
        self.clear();
        let me = self.root.as_ptr() as usize as u64;
        if !validate(l) || !storage_ok(l, me, core::mem::size_of::<Self>() as u64) {
            return false;
        }
        if self.fill(&l) {
            true
        } else {
            self.clear();
            false
        }
    }

    fn fill(&mut self, l: &Layout) -> bool {
        let g = l.guard as u64;
        let ug = l.ug as u64;
        let cuts = [
            l.base as u64,
            l.user as u64,
            l.ro as u64,
            l.rw as u64,
            g - TABLE_AREA.0,
            g - TABLE_AREA.1,
            g,
            g + PAGE,
            ug,
            ug + PAGE,
            l.end as u64,
            HS_RAM,
            HS_NC1.0,
            HS_NC1.1,
            HS_NC2.0,
            HS_NC2.1,
            QEMU_RAM.0,
            QEMU_RAM.1,
            QEMU_FB.0,
            QEMU_FB.1,
        ];
        for gi in 0..4 {
            let Some(t) = addr_of(self.l2[gi].as_ptr()) else {
                return false;
            };
            self.root[gi] = t | want_table(l, gi as u64 * GIB, GIB);
            for bi in 0..512 {
                let va = (gi as u64) * GIB + (bi as u64) * BLOCK2M;
                let split = cuts.iter().any(|&c| c > va && c < va + BLOCK2M);
                if !split {
                    let a = want(l, va);
                    if a == 0 {
                        return false; // cannot happen with a valid layout (guards are cuts)
                    }
                    self.l2[gi][bi] = va | a | D_BLOCK;
                    continue;
                }
                let k = self.used;
                if k >= NL3 {
                    return false;
                }
                let Some(t3) = addr_of(self.l3[k].as_ptr()) else {
                    return false;
                };
                self.used = k + 1;
                for pi in 0..512 {
                    let pa = va + (pi as u64) * PAGE;
                    let a = want(l, pa);
                    self.l3[k][pi] = if a == 0 { 0 } else { pa | a | D_PAGE };
                }
                self.l2[gi][bi] = t3 | want_table(l, va, BLOCK2M);
            }
        }
        true
    }

    // ------------------------------------------------------------ audit

    /// Independent check of every descriptor. Exact-match on every entry, so any stray bit,
    /// wrong address, wrong attribute, foreign table pointer, duplicate or orphan L3 fails.
    pub fn audit(&self, l: Layout) -> bool {
        if !validate(l) {
            return false;
        }
        let me = self.root.as_ptr() as usize as u64;
        if me != self.root() as u64 || !storage_ok(l, me, core::mem::size_of::<Self>() as u64) {
            return false;
        }
        let used = self.used;
        if used > NL3 {
            return false;
        }
        let spec = Spec::new(&l);
        let l3_base = self.l3.as_ptr() as usize as u64;
        let mut seen = [false; NL3];
        for (i, &d) in self.root.iter().enumerate() {
            if i >= 4 {
                if d != 0 {
                    return false;
                }
                continue;
            }
            let t = self.l2[i].as_ptr() as usize as u64;
            if t & !ADDR_MASK != 0 || d != t | spec.table(i as u64 * GIB, GIB) {
                return false;
            }
            for (bi, &e) in self.l2[i].iter().enumerate() {
                let va = (i as u64) * GIB + (bi as u64) * BLOCK2M;
                match e & 3 {
                    D_BLOCK => {
                        let (a, next) = spec.at(va);
                        if a == 0 || next < va + BLOCK2M || e != va | a | D_BLOCK {
                            return false;
                        }
                    }
                    D_TABLE => {
                        let p = e & ADDR_MASK;
                        if e != p | spec.table(va, BLOCK2M) || p < l3_base {
                            return false;
                        }
                        let off = p - l3_base;
                        let k = (off / PAGE) as usize;
                        if off % PAGE != 0 || k >= used || seen[k] {
                            return false;
                        }
                        seen[k] = true;
                        for (pi, &x) in self.l3[k].iter().enumerate() {
                            let pa = va + (pi as u64) * PAGE;
                            let (a, _) = spec.at(pa);
                            let good = if a == 0 { 0 } else { pa | a | D_PAGE };
                            if x != good {
                                return false;
                            }
                        }
                    }
                    _ => return false, // whole 0..4 GiB must be mapped at level 2
                }
            }
        }
        for k in 0..NL3 {
            if k < used {
                if !seen[k] {
                    return false;
                }
            } else if self.l3[k].iter().any(|&x| x != 0) {
                return false;
            }
        }
        true
    }
}

/// Audit's own model: ordered rules, first match wins. `at(a)` returns the attributes at `a`
/// and the lowest address above `a` where the answer could change.
struct Spec {
    rules: [(u64, u64, u64); 16],
    n: usize,
    utext: (u64, u64),
}

impl Spec {
    fn new(l: &Layout) -> Self {
        let g = l.guard as u64;
        let ug = l.ug as u64;
        let mut rules = [(0u64, 0u64, 0u64); 16];
        let mut n = 0;
        // No indexing panics (a panic location would add absolute pointers to rodata).
        let mut push = |r: (u64, u64, u64)| {
            if let Some(slot) = rules.get_mut(n) {
                *slot = r;
                n += 1;
            }
        };
        push((g, g + PAGE, 0));
        push((ug, ug + PAGE, 0));
        push((g - 0x1b000, g - 0x4000, WB_RO));
        push((l.base as u64, l.user as u64, WB_RX));
        push((l.user as u64, l.ro as u64, USER_RX));
        push((l.ro as u64, l.rw as u64, WB_RO));
        push((l.rw as u64, ug, WB_RW));
        push((ug, l.end as u64, USER_RW));
        if l.qemu {
            push((QEMU_FB.0, QEMU_FB.1, NC_RW));
            push((QEMU_RAM.0, QEMU_RAM.1, WB_RW));
        }
        push((HS_NC1.0, HS_NC1.1, NC_RW));
        push((HS_NC2.0, HS_NC2.1, NC_RW));
        push((0, HS_RAM, DEVICE_RW));
        push((HS_RAM, VA_TOP, WB_RW));
        Spec {
            rules,
            n,
            utext: (l.user as u64, l.ro as u64),
        }
    }

    fn at(&self, a: u64) -> (u64, u64) {
        let mut next = VA_TOP;
        for &(s, e, at) in self.rules.iter().take(self.n) {
            if a >= s && a < e {
                return (at, next.min(e));
            }
            if s > a {
                next = next.min(s); // a higher-priority rule starts later
            }
        }
        (0, a + PAGE) // unreachable for a < 4 GiB: last two rules cover everything
    }

    /// Expected non-address bits of a table descriptor covering [va, va+size).
    fn table(&self, va: u64, size: u64) -> u64 {
        if overlap(va, va + size, self.utext) {
            0b11
        } else {
            (1 << 60) | 0b11
        }
    }
}
