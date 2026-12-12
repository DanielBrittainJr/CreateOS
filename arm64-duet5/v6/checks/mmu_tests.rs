// Host tests for src/mmu.rs. Run:
//   rustc --test --edition=2021 checks/mmu_tests.rs -o work/mmu-tests.exe ; work/mmu-tests.exe
// The expectations here are written independently from the bit layout in the ARM ARM
// (literal numbers, not the constants from mmu.rs) and checked with a separate table walker.
#[path = "../src/mmu.rs"]
mod mmu;
use mmu::{Layout, Tables};

const PG: u64 = 0x1000;

// Independent attribute words: AttrIndx<<2 | SH | AF | AP[2] | PXN | UXN
const DEV: u64 = (0 << 2) | (1 << 10) | (1 << 53) | (1 << 54);
const WB: u64 = (1 << 2) | (3 << 8) | (1 << 10) | (1 << 53) | (1 << 54);
const NC: u64 = (2 << 2) | (3 << 8) | (1 << 10) | (1 << 53) | (1 << 54);
const TEXT: u64 = (1 << 2) | (3 << 8) | (1 << 10) | (1 << 7) | (1 << 54);
const RODATA: u64 = TEXT | (1 << 53);

fn qemu(base: usize) -> Layout {
    Layout {
        base,
        ro: base + 0x1_3000,
        rw: base + 0x2_1000,
        guard: base + 0x5_7000,
        end: base + 0xf_b000,
        qemu: true,
    }
}
fn homestar() -> Layout {
    let b = 0x8000_0000;
    Layout {
        base: b,
        ro: b + 0x2_5000,
        rw: b + 0x3_0000,
        guard: b + 0x20_0000,
        end: b + 0x2a_4000,
        qemu: false,
    }
}

/// Test-side spec: plain if-chain, per page. None = must fault.
fn spec(l: &Layout, a: u64) -> Option<u64> {
    let k = |x: usize| x as u64;
    if a >= k(l.base) && a < k(l.end) {
        if a < k(l.ro) {
            return Some(TEXT);
        } else if a < k(l.rw) {
            return Some(RODATA);
        } else if (k(l.guard) - 0x1b000..k(l.guard) - 0x4000).contains(&a) {
            return Some(RODATA);
        } else if (0..8).any(|i| a == k(l.guard) + i * 0x15000) {
            return None;
        }
        return Some(WB);
    }
    if l.qemu && (0x4000_0000..0x5000_0000).contains(&a) {
        return Some(if (0x4400_0000..0x447e_9000).contains(&a) {
            NC
        } else {
            WB
        });
    }
    if a < 0x8000_0000 {
        Some(DEV)
    } else if (0xfd61_7000..0xfde0_0000).contains(&a) || (0xffec_7000..0xfffc_7000).contains(&a) {
        Some(NC)
    } else {
        Some(WB)
    }
}

/// Test-side walker. Resolves table addresses only by matching them to the object's own arrays.
fn walk(t: &Tables, va: u64) -> Option<(u64, u64)> {
    let r = t.root[(va >> 30) as usize];
    if r & 3 != 3 {
        return None;
    }
    let l2i = (0..4).find(|&i| t.l2[i].as_ptr() as u64 == r & 0xFFFF_FFFF_F000)?;
    let e = t.l2[l2i][((va >> 21) & 511) as usize];
    let leaf = match e & 3 {
        1 => (e & 0xFFFF_FFE0_0000, e, va & 0x1F_FFFF),
        3 => {
            let k = (0..mmu::NL3).find(|&k| t.l3[k].as_ptr() as u64 == e & 0xFFFF_FFFF_F000)?;
            let p = t.l3[k][((va >> 12) & 511) as usize];
            if p & 3 != 3 {
                return None;
            }
            (p & 0xFFFF_FFFF_F000, p, va & 0xFFF)
        }
        _ => return None,
    };
    let attrs = leaf.1 & !0xFFFF_FFFF_F003u64;
    Some((leaf.0 + leaf.2, attrs))
}

fn built(l: Layout) -> Box<Tables> {
    let mut t = Box::new(Tables::new());
    assert!(
        (t.root() as u64) >= 0x1_0000_0000,
        "host heap below 4 GiB: storage rule would reject"
    );
    assert!(t.build(l));
    assert!(t.audit(l));
    t
}

fn sweep(t: &Tables, l: &Layout) {
    let mut a = 0u64;
    while a < 0x1_0000_0000 {
        let got = walk(t, a);
        match spec(l, a) {
            None => assert!(got.is_none(), "page {a:#x} should fault"),
            Some(want) => assert_eq!(got, Some((a, want)), "page {a:#x}"),
        }
        a += PG;
    }
}

#[test]
fn shape_and_constants() {
    assert_eq!(mmu::MAIR, 0x44ff00);
    assert_eq!(std::mem::align_of::<Tables>(), 4096);
    assert!(std::mem::size_of::<Tables>() < 256 * 1024);
    static ZERO: Tables = Tables::new(); // const-constructible (BSS)
    assert!(ZERO.root.iter().all(|&x| x == 0) && ZERO.used == 0);
}

#[test]
fn full_sweep_all_layouts() {
    for l in [qemu(0x4020_0000), qemu(0x4000_0000), homestar()] {
        let t = built(l);
        assert_eq!(t.root() % 4096, 0);
        // 48-bit host pointer survives in descriptors (no 32-bit truncation)
        assert_eq!(t.root[0] & 0xFFFF_FFFF_F000, t.l2[0].as_ptr() as u64);
        assert!(t.root[4..].iter().all(|&x| x == 0));
        sweep(&t, &l);
    }
}

#[test]
fn exact_boundaries() {
    let l = qemu(0x4020_0000);
    let t = built(l);
    let at = |a: u64| walk(&t, a).map(|x| x.1);
    assert_eq!(at(0x3fff_f000), Some(DEV));
    assert_eq!(at(0x4000_0000), Some(WB));
    assert_eq!(at(0x401f_f000), Some(WB));
    assert_eq!(at(0x4020_0000), Some(TEXT));
    assert_eq!(at(l.ro as u64 - PG), Some(TEXT));
    assert_eq!(at(l.ro as u64), Some(RODATA));
    assert_eq!(at(l.rw as u64), Some(WB));
    assert_eq!(at(l.guard as u64 - PG), Some(WB));
    assert_eq!(at(l.guard as u64), None);
    assert_eq!(at(l.guard as u64 + PG), Some(WB));
    assert_eq!(at(0x43ff_f000), Some(WB));
    assert_eq!(at(0x4400_0000), Some(NC));
    assert_eq!(at(0x447e_8000), Some(NC));
    assert_eq!(at(0x447e_9000), Some(WB));
    assert_eq!(at(0x4fff_f000), Some(WB));
    assert_eq!(at(0x5000_0000), Some(DEV));
    assert_eq!(at(0xfd61_6000), Some(WB));
    assert_eq!(at(0xfd61_7000), Some(NC));
    assert_eq!(at(0xfddf_f000), Some(NC));
    assert_eq!(at(0xfde0_0000), Some(WB));
    assert_eq!(at(0xffec_6000), Some(WB));
    assert_eq!(at(0xffec_7000), Some(NC));
    assert_eq!(at(0xfffc_6000), Some(NC));
    assert_eq!(at(0xfffc_7000), Some(WB));
    assert_eq!(at(0xffff_f000), Some(WB));
    // Homestar: 0x40000000.. is device (no QEMU override)
    let t = built(homestar());
    assert_eq!(walk(&t, 0x4400_0000).map(|x| x.1), Some(DEV));
    assert_eq!(walk(&t, 0x8000_0000).map(|x| x.1), Some(TEXT));
    assert_eq!(walk(&t, 0x8020_0000), None); // guard
}

#[test]
fn guard_must_be_invalid() {
    for l in [qemu(0x4020_0000), homestar()] {
        let mut t = built(l);
        let g = l.guard as u64;
        assert!(walk(&t, g).is_none());
        // find the guard L3 slot via the walker path and make it valid
        let e = t.l2[(g >> 30) as usize][((g >> 21) & 511) as usize];
        let k = (0..mmu::NL3)
            .find(|&k| t.l3[k].as_ptr() as u64 == e & 0xFFFF_FFFF_F000)
            .unwrap();
        t.l3[k][((g >> 12) & 511) as usize] = g | WB | 3;
        assert!(!t.audit(l));
        // layouts with no room for a stack above the guard, or guard below rw
        let mut b = l;
        b.guard = b.end - 0x1000;
        assert!(!Tables::new_boxed().build(b));
        let mut b = l;
        b.guard = b.rw - 0x1000;
        assert!(!Tables::new_boxed().build(b));
        // auditing against a layout with a different guard fails
        let mut b = l;
        b.guard += 0x1000;
        assert!(!t.audit(b));
    }
}

trait Boxed {
    fn new_boxed() -> Box<Tables>;
}
impl Boxed for Tables {
    fn new_boxed() -> Box<Tables> {
        Box::new(Tables::new())
    }
}

#[test]
fn bad_layouts() {
    let q = qemu(0x4020_0000);
    let h = homestar();
    let mut bad = Vec::new();
    let mut m = |l: Layout, f: &dyn Fn(&mut Layout)| {
        let mut x = l;
        f(&mut x);
        bad.push(x);
    };
    m(q, &|l| l.base = 0x4010_0000); // wrong QEMU base
    m(q, &|l| l.guard = usize::MAX & !4095);
    m(q, &|l| l.ro += 8); // misaligned
    m(q, &|l| l.end += 1);
    m(q, &|l| l.ro = l.base); // empty text
    m(q, &|l| l.rw = l.ro); // empty rodata
    m(q, &|l| l.rw = l.end); // order
    m(q, &|l| l.end = 0x4400_1000); // overlaps dummy framebuffer
    m(q, &|l| {
        l.guard = 0x4fff_0000;
        l.end = 0x5000_1000
    }); // beyond QEMU RAM
    m(q, &|l| l.qemu = false); // QEMU base on Homestar
    m(h, &|l| l.qemu = true); // Homestar base on QEMU
    m(h, &|l| l.base = 0x8020_0000);
    m(h, &|l| {
        l.guard = 0xfd60_0000;
        l.end = 0xfd61_8000
    }); // into NC1
    m(h, &|l| {
        l.guard = 0xfe00_0000;
        l.end = 0xfe10_0000
    }); // spans NC1
    m(h, &|l| {
        l.guard = 0xfff0_0000;
        l.end = 0xfff1_0000
    }); // into NC2/ramoops
    for l in bad {
        assert!(!mmu::validate(l));
        let mut t = Tables::new_boxed();
        assert!(!t.build(l));
        assert!(
            t.root.iter().all(|&x| x == 0) && t.used == 0,
            "failed build leaves zero tables"
        );
        assert!(!t.audit(l));
    }
    // a never-built table never passes audit
    assert!(!Tables::new_boxed().audit(q));
}

#[test]
fn storage_overlap_rule() {
    let l = qemu(0x4020_0000);
    let n = std::mem::size_of::<Tables>() as u64;
    let rw = l.rw as u64;
    // fits in [rw, guard)? the sample layout's rw region is 0x36000 bytes: make a larger one
    let big = Layout {
        base: 0x4020_0000,
        ro: 0x4021_0000,
        rw: 0x4030_0000,
        guard: 0x4040_0000,
        end: 0x404a_4000,
        qemu: true,
    };
    assert!(mmu::validate(big));
    assert!(mmu::storage_ok(big, 0x4030_0000, n));
    assert!(!mmu::storage_ok(big, 0x4021_0000, n)); // overlaps RO data
    assert!(!mmu::storage_ok(big, 0x4020_0000, n)); // overlaps text
    assert!(!mmu::storage_ok(big, 0x4040_0000 - n + PG, n)); // overlaps guard
    assert!(!mmu::storage_ok(big, 0x4040_1000, 0x1000)); // in stack
    assert!(!mmu::storage_ok(big, 0x4400_0000, n)); // framebuffer
    assert!(!mmu::storage_ok(big, 0x4030_0800, n)); // misaligned
    assert!(!mmu::storage_ok(big, 0xffff_f000, n)); // straddles 4 GiB
    assert!(!mmu::storage_ok(big, 0x1_0000_0000_0000, n)); // beyond 48 bits
    assert!(!mmu::storage_ok(big, u64::MAX - 0xfff, n)); // overflow
    assert!(mmu::storage_ok(big, 0x7ff0_0000_0000, n)); // host-style high pointer
    assert!(mmu::storage_ok(l, rw, n));
    let tight = Layout {
        guard: (rw + n + 0x5000) as usize,
        ..l
    };
    assert!(mmu::validate(tight) && mmu::storage_ok(tight, rw, n));
    assert!(!mmu::storage_ok(tight, rw + 0x6000, n)); // one page over the guard
                                                      // reserved ranges (FDT) must not overlap the kernel
    assert!(mmu::reserved_clear(l, 0x4000_0000, 0x20_0000)); // QEMU DTB below 0x40200000 image
    assert!(!mmu::reserved_clear(qemu(0x4000_0000), 0x4000_0000, 0x1000)); // image at RAM base
    assert!(!mmu::reserved_clear(l, l.guard, 1));
    assert!(!mmu::reserved_clear(l, l.end - 1, 1));
    assert!(mmu::reserved_clear(l, l.end, 0x1000));
    assert!(!mmu::reserved_clear(l, 0, 0));
    assert!(!mmu::reserved_clear(l, usize::MAX, 2));
}

#[test]
fn corruption_detected() {
    for l in [qemu(0x4020_0000), homestar()] {
        let t0 = built(l);
        let used = t0.used;
        assert!(used >= 3 && used < mmu::NL3);
        let kb = l.base as u64;
        let (gi, bi) = ((kb >> 30) as usize, ((kb >> 21) & 511) as usize);
        let mut t = Tables::new_boxed();
        // every single-bit flip in representative descriptors is caught
        type Slot = fn(&mut Tables, usize, usize) -> &mut u64;
        let slots: [(&str, Slot); 7] = [
            ("root0", |t, _, _| &mut t.root[0]),
            ("root3", |t, _, _| &mut t.root[3]),
            ("root7", |t, _, _| &mut t.root[7]),
            ("l2 block", |t, _, _| &mut t.l2[0][5]),
            ("l2 kernel table", |t, g, b| &mut t.l2[g][b]),
            ("l3 text page", |t, _, _| &mut t.l3[0][0x10]),
            ("l3 unused pool", |t, _, _| &mut t.l3[mmu::NL3 - 1][9]),
        ];
        for (name, s) in slots {
            for bit in 0..64 {
                assert!(t.build(l));
                *s(&mut t, gi, bi) ^= 1 << bit;
                assert!(!t.audit(l), "{name} bit {bit} not caught");
            }
        }
        // redirect a table pointer to another (valid, own) L3 => duplicate reference
        assert!(t.build(l));
        let mine = t.l2[gi][bi] & 0xFFFF_FFFF_F000;
        let other = (0..used)
            .map(|k| t.l3[k].as_ptr() as u64)
            .find(|&p| p != mine)
            .unwrap();
        t.l2[gi][bi] = other | (1 << 60) | 3;
        assert!(!t.audit(l));
        // redirect a table pointer outside the object (never dereferenced, just rejected)
        assert!(t.build(l));
        t.l2[gi][bi] = 0x1234_5000 | (1 << 60) | 3;
        assert!(!t.audit(l));
        t.l2[gi][bi] = (t.l3.as_ptr() as u64 + 0x1000 * mmu::NL3 as u64) | (1 << 60) | 3;
        assert!(!t.audit(l));
        // tamper used count
        assert!(t.build(l));
        t.used = used + 1;
        assert!(!t.audit(l));
        t.used = used - 1;
        assert!(!t.audit(l));
        t.used = usize::MAX;
        assert!(!t.audit(l));
        // replace a split with a block that is not uniform
        assert!(t.build(l));
        t.l2[gi][bi] = (kb & !0x1F_FFFF) | WB | 1;
        assert!(!t.audit(l));
        // invalidate a whole 2 MiB region
        assert!(t.build(l));
        t.l2[1][0] = 0;
        assert!(!t.audit(l));
        // copying the object elsewhere: descriptors still point at the old storage
        assert!(t.build(l));
        let mut c = Tables::new_boxed();
        c.root = t.root;
        c.l2 = t.l2;
        c.l3 = t.l3;
        c.used = t.used;
        assert!(!c.audit(l));
        assert!(c.build(l) && c.audit(l)); // rebuilding in final storage is fine
                                           // audit with the wrong platform layout
        assert!(!t.audit(if l.qemu {
            homestar()
        } else {
            qemu(0x4020_0000)
        }));
    }
}

#[test]
fn many_splits_fit_pool() {
    // worst realistic case: every kernel boundary in its own 2 MiB block
    let l = Layout {
        base: 0x4020_0000,
        ro: 0x4060_1000,
        rw: 0x40a0_3000,
        guard: 0x40e0_5000,
        end: 0x4120_7000,
        qemu: true,
    };
    let t = built(l);
    assert!(t.used <= mmu::NL3);
    sweep(&t, &l);
}
#[test]
fn eight_guard_faults_at_realistic_offsets() {
    for mut l in [qemu(0x40200000), homestar()] {
        l.guard = l.base + 0x60000;
        l.end = l.guard + 0xa4000;
        let mut t = built(l);
        for j in 5..=27 {
            assert_eq!(walk(&t, (l.guard - j * 4096) as u64).unwrap().1, RODATA);
        }
        for i in 0..8 {
            let g = (l.guard + i * 0x15000) as u64;
            assert_eq!(walk(&t, g), None);
            assert_eq!(walk(&t, g - PG).unwrap().1, WB);
            assert_eq!(walk(&t, g + PG).unwrap().1, WB);
            let desc = t.l2[(g >> 30) as usize][((g >> 21) & 511) as usize];
            let k = ((desc & 0x0000fffffffff000) - t.l3.as_ptr() as u64) / 4096;
            let p = ((g >> 12) & 511) as usize;
            t.l3[k as usize][p] = g | WB | 3;
            assert!(!t.audit(l));
            t.l3[k as usize][p] = 0;
        }
        assert!(t.audit(l));
        l.end -= 4096;
        assert!(!mmu::validate(l));
    }
}
