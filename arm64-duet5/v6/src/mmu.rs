// Stage-1 EL1 identity page tables for 0..4 GiB, 4 KiB granule, T0SZ=32 (lookup starts at level 1).
//
// no_std / no allocation: only `core` is used. All storage lives inside `Tables`
// (zero-initialised by `Tables::new()`, so a `static mut` lands in BSS).
//
// Interface (as requested):
//   MAIR, Layout, Tables::new, Tables::build, Tables::audit, Tables::root
// Additions (documented, additive only):
//   * Tables fields are `pub` so host tests can walk/corrupt them; the kernel must not write them.
//   * `validate(layout)`        – the layout rules used by build and audit.
//   * `storage_ok(layout,a,n)` – the rule for where the table storage itself may live.
//   * `reserved_clear(layout,a,n)` – check that a reserved range (e.g. FDT from x0, size from its
//     header) does not overlap the kernel image/stack. Layout has no FDT field, so build/audit
//     cannot check the FDT themselves; the caller must call this with the real FDT range.
//   * Constants below (attribute words, NL3, ranges).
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

// Descriptor bits (ARM ARM D8.3, VMSAv8-64 stage 1, 4 KiB granule).
pub const D_TABLE: u64 = 0b11; // level 1/2 table descriptor
pub const D_BLOCK: u64 = 0b01; // level 1/2 block descriptor
pub const D_PAGE: u64 = 0b11; // level 3 page descriptor
pub const UXN_TABLE: u64 = 1 << 60;
pub const AF: u64 = 1 << 10;
pub const SH_INNER: u64 = 0b11 << 8;
pub const AP_RO: u64 = 1 << 7; // AP[2]; AP[1] (EL0 access) always 0: EL1 only
pub const PXN: u64 = 1 << 53;
pub const UXN: u64 = 1 << 54;
pub const ADDR_MASK: u64 = 0x0000_FFFF_FFFF_F000; // output address bits [47:12]

const fn attr(i: u64) -> u64 {
    i << 2
}
pub const DEVICE_RW: u64 = attr(0) | AF | PXN | UXN;
pub const WB_RW: u64 = attr(1) | SH_INNER | AF | PXN | UXN;
pub const NC_RW: u64 = attr(2) | SH_INNER | AF | PXN | UXN;
pub const WB_RX: u64 = attr(1) | SH_INNER | AF | AP_RO | UXN; // text: PXN = 0
pub const WB_RO: u64 = attr(1) | SH_INNER | AF | AP_RO | PXN | UXN;

// Fixed address map.
pub const HS_RAM: u64 = 0x8000_0000;
pub const HS_NC1: (u64, u64) = (0xfd61_7000, 0xfde0_0000);
pub const HS_NC2: (u64, u64) = (0xffec_7000, 0xfffc_7000);
pub const QEMU_RAM: (u64, u64) = (0x4000_0000, 0x5000_0000);
pub const QEMU_FB: (u64, u64) = (0x4400_0000, 0x447e_9000);
pub const QEMU_BASES: [u64; 2] = [0x4020_0000, 0x4000_0000];

#[derive(Clone, Copy)]
pub struct Layout {
    pub base: usize,
    pub ro: usize,
    pub rw: usize,
    pub guard: usize,
    pub end: usize,
    pub qemu: bool,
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
    let (base, ro, rw, guard, end) = (
        l.base as u64,
        l.ro as u64,
        l.rw as u64,
        l.guard as u64,
        l.end as u64,
    );
    if (base | ro | rw | guard | end) & (PAGE - 1) != 0 {
        return false;
    }
    // Eight 64 KiB stacks, each with a guard and a separate 16 KiB fault stack.
    if !(base < ro
        && ro < rw
        && rw < guard
        && guard < end
        && guard - rw >= 0x1b000
        && end - guard >= 0xa4000)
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

/// A reserved range (FDT etc.) must not overlap the kernel image, guard or stack.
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
    let (base, ro, rw, guard, end) = (
        l.base as u64,
        l.ro as u64,
        l.rw as u64,
        l.guard as u64,
        l.end as u64,
    );
    if a >= base && a < end {
        if a < ro {
            return WB_RX;
        }
        if a < rw {
            return WB_RO;
        }
        if (guard - 0x1b000..guard - 0x4000).contains(&a) {
            return WB_RO;
        }
        if a >= guard && a - guard < 8 * 0x15000 && (a - guard) % 0x15000 == 0 {
            return 0;
        }
        return WB_RW;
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
        let cuts = [
            l.base as u64,
            l.ro as u64,
            l.rw as u64,
            g,
            g + PAGE,
            g - 0x1b000,
            g - 0x4000,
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
            self.root[gi] = t | UXN_TABLE | D_TABLE;
            for bi in 0..512 {
                let va = (gi as u64) * GIB + (bi as u64) * BLOCK2M;
                let split = (va < g + 8 * 0x15000 && va + BLOCK2M > g)
                    || cuts.iter().any(|&c| c > va && c < va + BLOCK2M);
                if !split {
                    let a = want(l, va);
                    if a == 0 {
                        return false; // cannot happen with a valid layout (guard is a cut)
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
                self.l2[gi][bi] = t3 | UXN_TABLE | D_TABLE;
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
            if t & !ADDR_MASK != 0 || d != t | UXN_TABLE | D_TABLE {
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
                        if e != p | UXN_TABLE | D_TABLE || p < l3_base {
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
    rules: [(u64, u64, u64); 18],
    n: usize,
}

impl Spec {
    fn new(l: &Layout) -> Self {
        let g = l.guard as u64;
        let mut rules = [(0u64, 0u64, 0u64); 18];
        let mut n = 0;
        let mut push = |r: (u64, u64, u64)| {
            rules[n] = r;
            n += 1;
        };
        for i in 0..8 {
            let p = g + i * 0x15000;
            push((p, p + PAGE, 0));
        }
        push((g - 0x1b000, g - 0x4000, WB_RO));
        push((l.base as u64, l.ro as u64, WB_RX));
        push((l.ro as u64, l.rw as u64, WB_RO));
        push((l.rw as u64, l.end as u64, WB_RW));
        if l.qemu {
            push((QEMU_FB.0, QEMU_FB.1, NC_RW));
            push((QEMU_RAM.0, QEMU_RAM.1, WB_RW));
        }
        push((HS_NC1.0, HS_NC1.1, NC_RW));
        push((HS_NC2.0, HS_NC2.1, NC_RW));
        push((0, HS_RAM, DEVICE_RW));
        push((HS_RAM, VA_TOP, WB_RW));
        Spec { rules, n }
    }

    fn at(&self, a: u64) -> (u64, u64) {
        let mut next = VA_TOP;
        for &(s, e, at) in &self.rules[..self.n] {
            if a >= s && a < e {
                return (at, next.min(e));
            }
            if s > a {
                next = next.min(s); // a higher-priority rule starts later
            }
        }
        (0, a + PAGE) // unreachable for a < 4 GiB: last two rules cover everything
    }
}
