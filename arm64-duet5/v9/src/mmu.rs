// V8 stage-1 EL1&0 identity page tables for 0..4 GiB, 4 KiB granule, T0SZ=32 (lookup starts at
// level 1). Three roots selected by ASID: 0 = kernel only, 1 = process A, 2 = process B.
//
// no_std / no allocation: only `core` is used. All storage lives inside `Tables` (zero-initialised
// by `Tables::new()`, so a `static mut` lands in BSS). size_of::<Tables>() == 0x15000 <= 0x16000.
//
// Interface: MAIR, Layout, Tables::new, build, audit, root(asid) (raw physical root address, no
// ASID bits; 0 for asid > 2), validate, storage_ok, reserved_clear. Fields are `pub` so host tests
// can walk/corrupt them; the kernel must not write them.
//
// V8 image map (Layout fields in capitals, every boundary page aligned):
//   BASE .. A      kernel text        all roots: EL1 RX                      (global)
//   A    .. B      user A text        asid1: USER_RX nG; asid0/2: WB RO XN AP=10 nG
//   B    .. RO     user B text        asid2: USER_RX nG; asid0/1: WB RO XN AP=10 nG
//   RO   .. RW     kernel rodata      EL1 RO XN                              (global)
//   RW   .. GUARD  kernel rw; [GUARD-0x1b000, GUARD-0x4000) RO XN (tables, boot map)
//   GUARD .. UG    8 kernel guards at GUARD + i*0x15000 (invalid), the rest EL1 RW (global)
//   UG = GUARD+0xa4000: process A  [UG, UG+0x8a000):  guard, 32 KiB stack, secret page, 512 KiB canvas
//   UG+0x8a000:          process B  same shape, ends at END = UG + 0x114000
//     owner root: USER_RW nG (AP=01 PXN UXN); other roots: WB RW XN AP=00 nG; guards invalid
// Everything else in 0..4 GiB: identity, EL1 only, XN, global (device / NC / WB as V6/V7).
// Every process VA leaf (A..RO and UG..END) has nG=1 in every root, everything else nG=0.
// Table descriptors: APTable=00, PXNTable=0; UXNTable=1 except root and L2 entries on the path to
// the image block in roots 1 and 2 (their own user text lives there).
// Sharing: the three non-image GiB L2 tables and every non-image L3 are one copy used by all
// roots. Per root: its L1, the image GiB L2 (identical except the image block entry) and the
// image block L3. Image is 2 MiB aligned and at most 2 MiB long, so it is exactly one L2 entry.
//
// Absolute self pointers: build() takes the addresses of its own storage at run time (identity
// map), so call it on the final object. audit() recomputes them and never dereferences a
// descriptor address: a table pointer is accepted only if it equals one of its own arrays.
// Caller duties: cache/TLB maintenance, MAIR/TCR/TTBR0 programming, placing Tables in the
// fixed table area.

#![allow(dead_code)]

pub const MAIR: u64 = 0x44ff00; // attr0 Device-nGnRnE, attr1 Normal WB RW-alloc, attr2 Normal NC

pub const PAGE: u64 = 0x1000;
pub const BLOCK2M: u64 = 0x20_0000;
pub const GIB: u64 = 0x4000_0000;
pub const VA_TOP: u64 = 0x1_0000_0000; // 4 GiB, T0SZ = 32
pub const NROOT: usize = 3;
pub const NL3: usize = 8; // shared pool of level-3 tables for non-image 2 MiB splits

// V8 fixed offsets.
pub const KGUARDS: u64 = 8;
pub const KG_STEP: u64 = 0x15000; // kernel guard i at guard + i*KG_STEP, 64 KiB stack above
pub const UG_OFF: u64 = 0xa4000; // process A guard = guard + UG_OFF
pub const USPAN: u64 = 0x8a000; // one process region: guard, stack, secret, canvas
pub const USTACK: (u64, u64) = (0x1000, 0x9000); // offsets inside a process region
pub const SECRET: u64 = 0x9000;
pub const CANVAS: (u64, u64) = (0xa000, 0x8a000);
pub const END_OFF: u64 = UG_OFF + 2 * USPAN; // end - guard
pub const IMAGE_MAX: u64 = 0x20_0000;
pub const TABLE_AREA: (u64, u64) = (0x1b000, 0x4000); // [guard-0x1b000, guard-0x4000) RO

// Descriptor bits (ARM ARM D8.3, VMSAv8-64 stage 1, 4 KiB granule).
pub const D_TABLE: u64 = 0b11;
pub const D_BLOCK: u64 = 0b01;
pub const D_PAGE: u64 = 0b11;
pub const UXN_TABLE: u64 = 1 << 60;
pub const AF: u64 = 1 << 10;
pub const NG: u64 = 1 << 11;
pub const SH_INNER: u64 = 0b11 << 8;
pub const AP_RO: u64 = 1 << 7; // AP[2]
pub const AP_EL0: u64 = 1 << 6; // AP[1]
pub const PXN: u64 = 1 << 53;
pub const UXN: u64 = 1 << 54;
pub const ADDR_MASK: u64 = 0x0000_FFFF_FFFF_F000;

const fn attr(i: u64) -> u64 {
    i << 2
}
pub const DEVICE_RW: u64 = attr(0) | AF | PXN | UXN;
pub const WB_RW: u64 = attr(1) | SH_INNER | AF | PXN | UXN;
pub const NC_RW: u64 = attr(2) | SH_INNER | AF | PXN | UXN;
pub const WB_RX: u64 = attr(1) | SH_INNER | AF | AP_RO | UXN; // kernel text: PXN = 0
pub const WB_RO: u64 = attr(1) | SH_INNER | AF | AP_RO | PXN | UXN;
pub const USER_RX: u64 = attr(1) | SH_INNER | AF | AP_RO | AP_EL0 | PXN | NG; // AP=11
pub const USER_RW: u64 = attr(1) | SH_INNER | AF | AP_EL0 | PXN | UXN | NG; // AP=01
pub const OTHER_TEXT: u64 = WB_RO | NG; // AP=10, EL1 read only
pub const OTHER_DATA: u64 = WB_RW | NG; // AP=00, EL1 read/write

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
    /// Start of user A text (end of kernel text).
    pub a: usize,
    /// Start of user B text.
    pub b: usize,
    pub ro: usize,
    pub rw: usize,
    pub guard: usize,
    pub end: usize,
    pub qemu: bool,
}

#[repr(C, align(4096))]
pub struct Tables {
    pub root: [[u64; 512]; NROOT],
    /// Shared L2 for the three GiBs without the image, in ascending GiB order.
    pub l2: [[u64; 512]; 3],
    /// Per-root L2 for the image GiB.
    pub l2x: [[u64; 512]; NROOT],
    /// Per-root L3 for the image 2 MiB block.
    pub l3x: [[u64; 512]; NROOT],
    /// Shared L3 pool.
    pub l3: [[u64; 512]; NL3],
    pub used: usize,
}

fn overlap(a: u64, b: u64, r: (u64, u64)) -> bool {
    a < r.1 && r.0 < b
}

/// Layout rules shared by build and audit.
pub fn validate(l: Layout) -> bool {
    let (base, a, b, ro, rw, guard, end) = (
        l.base as u64,
        l.a as u64,
        l.b as u64,
        l.ro as u64,
        l.rw as u64,
        l.guard as u64,
        l.end as u64,
    );
    if (base | a | b | ro | rw | guard | end) & (PAGE - 1) != 0 || base & (BLOCK2M - 1) != 0 {
        return false;
    }
    if !(base < a
        && a < b
        && b < ro
        && ro < rw
        && rw < guard
        && guard - rw >= TABLE_AREA.0
        && guard.checked_add(END_OFF) == Some(end)
        && end - base <= IMAGE_MAX)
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

/// A reserved range (FDT etc.) must not overlap the kernel image, guards, stacks or user regions.
pub fn reserved_clear(l: Layout, start: usize, len: usize) -> bool {
    let (s, n) = (start as u64, len as u64);
    match s.checked_add(n) {
        Some(e) => n > 0 && validate(l) && !overlap(s, e, (l.base as u64, l.end as u64)),
        None => false,
    }
}

// ---------------------------------------------------------------- builder

/// Builder's view of the wanted leaf attributes of one page in root `asid` (0 = invalid).
fn want(l: &Layout, asid: usize, a: u64) -> u64 {
    let (base, ua, ub, ro, rw, g, end) = (
        l.base as u64,
        l.a as u64,
        l.b as u64,
        l.ro as u64,
        l.rw as u64,
        l.guard as u64,
        l.end as u64,
    );
    if a >= base && a < end {
        if a < ua {
            return WB_RX;
        }
        if a < ub {
            return if asid == 1 { USER_RX } else { OTHER_TEXT };
        }
        if a < ro {
            return if asid == 2 { USER_RX } else { OTHER_TEXT };
        }
        if a < rw {
            return WB_RO;
        }
        if a >= g - TABLE_AREA.0 && a < g - TABLE_AREA.1 {
            return WB_RO;
        }
        if a < g {
            return WB_RW;
        }
        let ug = g + UG_OFF;
        if a < ug {
            return if (a - g) % KG_STEP == 0 { 0 } else { WB_RW };
        }
        let off = a - ug;
        if off % USPAN == 0 {
            return 0; // process guard
        }
        let owner = (off / USPAN) as usize + 1;
        return if owner == asid { USER_RW } else { OTHER_DATA };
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

/// Table descriptor bits: UXNTable clear only on the image path of the user roots.
fn table_bits(asid: usize, image_path: bool) -> u64 {
    if image_path && (asid == 1 || asid == 2) {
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

fn img(l: &Layout) -> (usize, usize) {
    let b = l.base as u64;
    (((b >> 30) & 3) as usize, ((b >> 21) & 511) as usize)
}

/// Shared L2 slot for GiB `gi` (never the image GiB `ig`).
fn shared_slot(gi: usize, ig: usize) -> usize {
    if gi < ig {
        gi
    } else {
        gi - 1
    }
}

impl Tables {
    pub const fn new() -> Self {
        Tables {
            root: [[0; 512]; NROOT],
            l2: [[0; 512]; 3],
            l2x: [[0; 512]; NROOT],
            l3x: [[0; 512]; NROOT],
            l3: [[0; 512]; NL3],
            used: 0,
        }
    }

    /// Raw physical (== virtual, identity) address of the level-1 root for `asid`, 0 if invalid.
    pub fn root(&self, asid: usize) -> usize {
        match self.root.get(asid) {
            Some(r) => r.as_ptr() as usize,
            None => 0,
        }
    }

    fn clear(&mut self) {
        self.root = [[0; 512]; NROOT];
        self.l2 = [[0; 512]; 3];
        self.l2x = [[0; 512]; NROOT];
        self.l3x = [[0; 512]; NROOT];
        self.l3 = [[0; 512]; NL3];
        self.used = 0;
    }

    /// Build in place. Returns false (and leaves all-zero tables) on a bad layout, bad storage
    /// location, host address beyond 48 bits, or L3 pool exhaustion.
    pub fn build(&mut self, l: Layout) -> bool {
        self.clear();
        let me = self as *const Self as usize as u64;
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

    /// One non-image L2 entry (block or shared L3 split) for the 2 MiB block at `va`.
    fn shared_entry(&mut self, l: &Layout, va: u64) -> Option<u64> {
        let mut cuts = [HS_NC1.0, HS_NC1.1, HS_NC2.0, HS_NC2.1, HS_RAM, 0, 0, 0, 0];
        if l.qemu {
            cuts[5] = QEMU_RAM.0;
            cuts[6] = QEMU_RAM.1;
            cuts[7] = QEMU_FB.0;
            cuts[8] = QEMU_FB.1;
        }
        if !cuts.iter().any(|&c| c > va && c < va + BLOCK2M) {
            let a = want(l, 0, va);
            return if a == 0 { None } else { Some(va | a | D_BLOCK) };
        }
        let k = self.used;
        let t = self.l3.get_mut(k)?;
        let p = addr_of(t.as_ptr())?;
        for (pi, e) in t.iter_mut().enumerate() {
            let pa = va + (pi as u64) * PAGE;
            let a = want(l, 0, pa);
            *e = if a == 0 { 0 } else { pa | a | D_PAGE };
        }
        self.used = k + 1;
        Some(p | UXN_TABLE | D_TABLE)
    }

    fn fill(&mut self, l: &Layout) -> bool {
        let (ig, ib) = img(l);
        // shared GiBs
        for gi in 0..4usize {
            if gi == ig {
                continue;
            }
            let s = shared_slot(gi, ig);
            for bi in 0..512usize {
                let va = (gi as u64) * GIB + (bi as u64) * BLOCK2M;
                let Some(e) = self.shared_entry(l, va) else {
                    return false;
                };
                if let Some(x) = self.l2.get_mut(s).and_then(|t| t.get_mut(bi)) {
                    *x = e;
                }
            }
        }
        // image GiB: entries other than the image block are the same in every root
        for bi in 0..512usize {
            if bi == ib {
                continue;
            }
            let va = (ig as u64) * GIB + (bi as u64) * BLOCK2M;
            let Some(e) = self.shared_entry(l, va) else {
                return false;
            };
            for t in self.l2x.iter_mut() {
                t[bi] = e;
            }
        }
        let iva = (ig as u64) * GIB + (ib as u64) * BLOCK2M;
        for asid in 0..NROOT {
            let Some(p3) = addr_of(self.l3x[asid].as_ptr()) else {
                return false;
            };
            for pi in 0..512usize {
                let pa = iva + (pi as u64) * PAGE;
                let a = want(l, asid, pa);
                self.l3x[asid][pi] = if a == 0 { 0 } else { pa | a | D_PAGE };
            }
            self.l2x[asid][ib & 511] = p3 | table_bits(asid, true);
            for gi in 0..4usize {
                let t = if gi == ig {
                    self.l2x[asid].as_ptr()
                } else {
                    self.l2[shared_slot(gi, ig) % 3].as_ptr()
                };
                let Some(p2) = addr_of(t) else {
                    return false;
                };
                self.root[asid][gi] = p2 | table_bits(asid, gi == ig);
            }
        }
        true
    }

    // ------------------------------------------------------------ audit

    /// Independent check of every descriptor of all three roots. Exact match on every entry, so
    /// any stray bit, wrong address, wrong attribute, foreign/duplicate/orphan table, unshared
    /// copy or wrong per-root difference fails.
    pub fn audit(&self, l: Layout) -> bool {
        if !validate(l) {
            return false;
        }
        let me = self as *const Self as usize as u64;
        if me != self.root(0) as u64 || !storage_ok(l, me, core::mem::size_of::<Self>() as u64) {
            return false;
        }
        let used = self.used;
        if used > NL3 {
            return false;
        }
        let specs = [Spec::new(&l, 0), Spec::new(&l, 1), Spec::new(&l, 2)];
        let ig = (l.base as u64 / GIB) as usize;
        let ib = ((l.base as u64 % GIB) / BLOCK2M) as usize;
        let iva = l.base as u64;
        let mut seen = [false; NL3];
        // level 1
        for (asid, r) in self.root.iter().enumerate() {
            for (gi, &d) in r.iter().enumerate() {
                if gi >= 4 {
                    if d != 0 {
                        return false;
                    }
                    continue;
                }
                let t = if gi == ig {
                    self.l2x[asid].as_ptr()
                } else {
                    let s = if gi < ig { gi } else { gi - 1 };
                    match self.l2.get(s) {
                        Some(x) => x.as_ptr(),
                        None => return false,
                    }
                };
                let t = t as usize as u64;
                let uxnt = if gi == ig && asid != 0 { 0 } else { 1u64 << 60 };
                if t & !ADDR_MASK != 0 || d != t | uxnt | 0b11 {
                    return false;
                }
            }
        }
        // per root: identical outside the image block, own image L3 inside
        for asid in 0..NROOT {
            for bi in 0..512 {
                if bi != ib && self.l2x[asid][bi] != self.l2x[0][bi] {
                    return false;
                }
            }
            let p = self.l3x[asid].as_ptr() as usize as u64;
            let uxnt = if asid != 0 { 0 } else { 1u64 << 60 };
            match self.l2x[asid].get(ib) {
                Some(&e) if e == p | uxnt | 0b11 => {}
                _ => return false,
            }
            for (pi, &x) in self.l3x[asid].iter().enumerate() {
                let pa = iva + pi as u64 * PAGE;
                let (a, _) = specs[asid].at(pa);
                if x != if a == 0 { 0 } else { pa | a | 0b11 } {
                    return false;
                }
            }
        }
        // shared L2s, then the image GiB L2 of root 0 (the others equal it, checked above)
        let mut gva = 0u64;
        for t in self.l2.iter() {
            if gva == ig as u64 * GIB {
                gva += GIB;
            }
            for (bi, &e) in t.iter().enumerate() {
                if !self.shared_ok(&specs, &mut seen, gva + bi as u64 * BLOCK2M, e) {
                    return false;
                }
            }
            gva += GIB;
        }
        for (bi, &e) in self.l2x[0].iter().enumerate() {
            if bi == ib {
                continue;
            }
            let va = ig as u64 * GIB + bi as u64 * BLOCK2M;
            if !self.shared_ok(&specs, &mut seen, va, e) {
                return false;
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

    /// A non-image L2 entry: uniform block or a pool L3 (used once) whose pages match all roots.
    fn shared_ok(&self, specs: &[Spec; 3], seen: &mut [bool; NL3], va: u64, e: u64) -> bool {
        match e & 3 {
            0b01 => specs.iter().all(|s| {
                let (a, next) = s.at(va);
                a != 0 && next >= va + BLOCK2M && e == va | a | 0b01 && a & NG == 0
            }),
            0b11 => {
                let base = self.l3.as_ptr() as usize as u64;
                let p = e & ADDR_MASK;
                if e != p | (1 << 60) | 0b11 || p < base {
                    return false;
                }
                let off = p - base;
                let k = (off / PAGE) as usize;
                if off % PAGE != 0 || k >= self.used || k >= NL3 || seen[k] {
                    return false;
                }
                seen[k] = true;
                self.l3[k].iter().enumerate().all(|(pi, &x)| {
                    let pa = va + pi as u64 * PAGE;
                    specs.iter().all(|s| {
                        let (a, _) = s.at(pa);
                        a & NG == 0 && x == if a == 0 { 0 } else { pa | a | 0b11 }
                    })
                })
            }
            _ => false, // whole 0..4 GiB must be mapped at level 2
        }
    }
}

/// Audit's own model: ordered rules, first match wins. `at(a)` returns the attributes at `a`
/// and the lowest address above `a` where the answer could change. Attribute words are written
/// out from the bit layout again, not taken from the builder's constants.
struct Spec {
    rules: [(u64, u64, u64); 24],
    n: usize,
}

impl Spec {
    fn new(l: &Layout, asid: usize) -> Self {
        const WB: u64 = (1 << 2) | (3 << 8) | (1 << 10) | (1 << 53) | (1 << 54);
        const G: u64 = 1 << 11;
        let text_k = WB & !(1 << 53) | (1 << 7);
        let ro_k = WB | (1 << 7);
        let utext = ro_k & !(1 << 54) | (1 << 6) | G;
        let udata = WB | (1 << 6) | G;
        let nc = WB & !(3 << 2) | (2 << 2);
        let dev = (1 << 10) | (1 << 53) | (1 << 54);
        let g = l.guard as u64;
        let ua = g + 0xa4000;
        let ub = ua + 0x8a000;
        let mut rules = [(0u64, 0u64, 0u64); 24];
        let mut n = 0;
        // No indexing panics (a panic location would add absolute pointers to rodata).
        let mut push = |r: (u64, u64, u64)| {
            if let Some(slot) = rules.get_mut(n) {
                *slot = r;
                n += 1;
            }
        };
        for i in 0..8 {
            let p = g + i * 0x15000;
            push((p, p + PAGE, 0));
        }
        push((ua, ua + PAGE, 0));
        push((ub, ub + PAGE, 0));
        push((g - 0x1b000, g - 0x4000, ro_k));
        push((l.base as u64, l.a as u64, text_k));
        push((
            l.a as u64,
            l.b as u64,
            if asid == 1 { utext } else { ro_k | G },
        ));
        push((
            l.b as u64,
            l.ro as u64,
            if asid == 2 { utext } else { ro_k | G },
        ));
        push((l.ro as u64, l.rw as u64, ro_k));
        push((l.rw as u64, ua, WB));
        push((ua, ub, if asid == 1 { udata } else { WB | G }));
        push((ub, l.end as u64, if asid == 2 { udata } else { WB | G }));
        if l.qemu {
            push((0x4400_0000, 0x447e_9000, nc));
            push((0x4000_0000, 0x5000_0000, WB));
        }
        push((0xfd61_7000, 0xfde0_0000, nc));
        push((0xffec_7000, 0xfffc_7000, nc));
        push((0, 0x8000_0000, dev));
        push((0x8000_0000, 0x1_0000_0000, WB));
        Spec { rules, n }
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
}
