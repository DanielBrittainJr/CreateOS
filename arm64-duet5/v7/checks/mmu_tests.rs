// Host tests for src/mmu.rs (V7: EL0 user text / stack / canvas). Run:
//   rustc --test --edition=2021 -O checks/mmu_tests.rs -o work/mmu_tests.exe ; work/mmu_tests.exe
// The expectations here are written independently from the bit layout in the ARM ARM
// (literal numbers, not the constants from mmu.rs) and checked with a separate table walker.
#[path = "../src/mmu.rs"]
mod mmu;
use mmu::{Layout, Tables};

const PG: u64 = 0x1000;

// Independent attribute words: AttrIndx<<2 | SH | AF | AP[2] | AP[1] | PXN | UXN
const DEV: u64 = (0 << 2) | (1 << 10) | (1 << 53) | (1 << 54);
const WB: u64 = (1 << 2) | (3 << 8) | (1 << 10) | (1 << 53) | (1 << 54);
const NC: u64 = (2 << 2) | (3 << 8) | (1 << 10) | (1 << 53) | (1 << 54);
const TEXT: u64 = (1 << 2) | (3 << 8) | (1 << 10) | (1 << 7) | (1 << 54);
const RODATA: u64 = TEXT | (1 << 53);
const UTEXT: u64 = (1 << 2) | (3 << 8) | (1 << 10) | (1 << 7) | (1 << 6) | (1 << 53);
const UDATA: u64 = WB | (1 << 6);

/// Set guard and the two fixed offsets that follow it.
fn at_guard(mut l: Layout, g: usize) -> Layout {
    l.guard = g;
    l.ug = g + 0x11000;
    l.end = g + 0x11000 + 0x111000;
    l
}
fn qemu(base: usize) -> Layout {
    at_guard(
        Layout {
            base,
            user: base + 0x1_0000,
            ro: base + 0x1_3000,
            rw: base + 0x2_1000,
            guard: 0,
            ug: 0,
            end: 0,
            qemu: true,
        },
        base + 0x5_7000,
    )
}
fn homestar() -> Layout {
    let b = 0x8000_0000;
    at_guard(
        Layout {
            base: b,
            user: b + 0x2_0000,
            ro: b + 0x2_5000,
            rw: b + 0x3_0000,
            guard: 0,
            ug: 0,
            end: 0,
            qemu: false,
        },
        b + 0x20_0000,
    )
}
fn layouts() -> [Layout; 3] {
    [qemu(0x4020_0000), qemu(0x4000_0000), homestar()]
}

/// Test-side spec: plain if-chain, per page. None = must fault.
fn spec(l: &Layout, a: u64) -> Option<u64> {
    let k = |x: usize| x as u64;
    if a >= k(l.base) && a < k(l.end) {
        return if a < k(l.user) {
            Some(TEXT)
        } else if a < k(l.ro) {
            Some(UTEXT)
        } else if a < k(l.rw) {
            Some(RODATA)
        } else if (k(l.guard) - 0x1b000..k(l.guard) - 0x4000).contains(&a) {
            Some(RODATA)
        } else if a == k(l.guard) || a == k(l.guard) + 0x11000 {
            None
        } else if a > k(l.guard) + 0x11000 {
            Some(UDATA)
        } else {
            Some(WB)
        };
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
/// Returns (pa, leaf attrs, OR of the upper bits [63:59] of every table descriptor on the path).
fn walk3(t: &Tables, va: u64) -> Option<(u64, u64, u64)> {
    let r = t.root[(va >> 30) as usize];
    if r & 3 != 3 {
        return None;
    }
    let mut tb = r & (0x1f << 59);
    let l2i = (0..4).find(|&i| t.l2[i].as_ptr() as u64 == r & 0xFFFF_FFFF_F000)?;
    let e = t.l2[l2i][((va >> 21) & 511) as usize];
    let leaf = match e & 3 {
        1 => (e & 0xFFFF_FFE0_0000, e, va & 0x1F_FFFF),
        3 => {
            tb |= e & (0x1f << 59);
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
    Some((leaf.0 + leaf.2, attrs, tb))
}
fn walk(t: &Tables, va: u64) -> Option<(u64, u64)> {
    walk3(t, va).map(|x| (x.0, x.1))
}

/// Effective rights from the hardware rules (ARM ARM D8.4 for stage 1 EL1&0, no PAN/WXN):
/// (el0 read, el0 write, el0 exec, el1 write, el1 exec).
fn rights(attrs: u64, tb: u64) -> (bool, bool, bool, bool, bool) {
    let el0 = attrs & (1 << 6) != 0;
    let ro = attrs & (1 << 7) != 0;
    let pxn = attrs & (1 << 53) != 0 || tb & (1 << 59) != 0;
    let uxn = attrs & (1 << 54) != 0 || tb & (1 << 60) != 0;
    let el0_w = el0 && !ro;
    // APTable bits 61/62 would further restrict; they must be zero (checked separately).
    (
        el0,
        el0_w,
        !uxn && el0, // EL0 instruction fetch needs EL0 read permission
        !ro,
        !pxn && !el0_w, // EL1 cannot execute EL0-writable memory
    )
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
    assert!(
        std::mem::size_of::<Tables>() as u64 <= 0x17000,
        "fits the fixed RO table area"
    );
    static ZERO: Tables = Tables::new(); // const-constructible (BSS)
    assert!(ZERO.root.iter().all(|&x| x == 0) && ZERO.used == 0);
    assert_eq!(mmu::USER_RX, UTEXT);
    assert_eq!(mmu::USER_RW, UDATA);
    for l in layouts() {
        assert!(mmu::validate(l));
        assert_eq!(l.ug, l.guard + 0x11000);
        assert_eq!(l.end, l.ug + 0x111000);
        assert_eq!((l.ug + 0x11000) % 4096, 0); // __user_canvas page aligned
        assert_eq!(l.end - (l.ug + 0x11000), 1024 * 256 * 4);
    }
}

#[test]
fn full_sweep_all_layouts() {
    for l in layouts() {
        let t = built(l);
        assert_eq!(t.root() % 4096, 0);
        // 48-bit host pointer survives in descriptors (no 32-bit truncation)
        assert_eq!(t.root[0] & 0xFFFF_FFFF_F000, t.l2[0].as_ptr() as u64);
        assert!(t.root[4..].iter().all(|&x| x == 0));
        sweep(&t, &l);
    }
}

/// Every page of 4 GiB: identity, and the effective EL0/EL1 rights match the intended sets.
#[test]
fn el0_rights_whole_space() {
    for l in layouts() {
        let t = built(l);
        let k = |x: usize| x as u64;
        let ucanvas = k(l.ug) + 0x11000;
        let mut a = 0u64;
        let mut x0 = 0u64;
        while a < 0x1_0000_0000 {
            if let Some((pa, attrs, tb)) = walk3(&t, a) {
                assert_eq!(pa, a, "identity");
                assert_eq!(
                    tb & (0b1111 << 59) & !(1 << 60),
                    0,
                    "APTable/PXNTable/NSTable at {a:#x}"
                );
                let (r0, w0, x0e, w1, x1) = rights(attrs, tb);
                let utext = a >= k(l.user) && a < k(l.ro);
                let udata = a > k(l.ug) && a < k(l.end);
                assert_eq!(r0, utext || udata, "EL0 read {a:#x}");
                assert_eq!(w0, udata, "EL0 write {a:#x}");
                assert_eq!(x0e, utext, "EL0 exec {a:#x}");
                assert_eq!(x1, a >= k(l.base) && a < k(l.user), "EL1 exec {a:#x}");
                if utext {
                    assert!(!w1, "user text writable at EL1");
                }
                // UXNTable clear only on ancestors of user text
                let blk = a & !0x1F_FFFF;
                let anc_user = blk < k(l.ro) && k(l.user) < blk + 0x20_0000;
                let gib = a & !0x3FFF_FFFF;
                let anc_gib = gib < k(l.ro) && k(l.user) < gib + 0x4000_0000;
                let want_uxnt = !anc_gib || (walk_is_l3(&t, a) && !anc_user);
                assert_eq!(tb & (1 << 60) != 0, want_uxnt, "UXNTable on path of {a:#x}");
                if x0e {
                    x0 += 1;
                }
            } else {
                assert!(a == k(l.guard) || a == k(l.ug), "unexpected hole {a:#x}");
            }
            a += PG;
        }
        assert_eq!(x0 * PG, k(l.ro) - k(l.user));
        assert!(ucanvas < k(l.end));
    }
}

fn walk_is_l3(t: &Tables, va: u64) -> bool {
    let r = t.root[(va >> 30) as usize];
    let l2i = (0..4)
        .find(|&i| t.l2[i].as_ptr() as u64 == r & 0xFFFF_FFFF_F000)
        .unwrap();
    t.l2[l2i][((va >> 21) & 511) as usize] & 3 == 3
}

/// Count table descriptors with UXNTable clear: exactly the ancestors of user text.
#[test]
fn uxn_table_only_on_user_text_ancestors() {
    for l in layouts() {
        let t = built(l);
        let (u, r) = (l.user as u64, l.ro as u64);
        for gi in 0..4u64 {
            let d = t.root[gi as usize];
            let anc = gi * 0x4000_0000 < r && u < (gi + 1) * 0x4000_0000;
            assert_eq!(d & (1 << 60) == 0, anc, "root {gi}");
            assert_eq!(
                d >> 59,
                if anc { 0 } else { 0b00010 },
                "root {gi} upper bits"
            );
            for bi in 0..512u64 {
                let e = t.l2[gi as usize][bi as usize];
                if e & 3 == 3 {
                    let va = gi * 0x4000_0000 + bi * 0x20_0000;
                    let anc = va < r && u < va + 0x20_0000;
                    assert_eq!(e >> 59, if anc { 0 } else { 0b00010 }, "l2 {va:#x}");
                }
            }
        }
    }
}

#[test]
fn exact_boundaries() {
    let l = qemu(0x4020_0000);
    let t = built(l);
    let at = |a: u64| walk(&t, a).map(|x| x.1);
    let k = |x: usize| x as u64;
    assert_eq!(at(0x3fff_f000), Some(DEV));
    assert_eq!(at(0x4000_0000), Some(WB));
    assert_eq!(at(0x401f_f000), Some(WB));
    assert_eq!(at(0x4020_0000), Some(TEXT));
    assert_eq!(at(k(l.user) - PG), Some(TEXT));
    assert_eq!(at(k(l.user)), Some(UTEXT));
    assert_eq!(at(k(l.ro) - PG), Some(UTEXT));
    assert_eq!(at(k(l.ro)), Some(RODATA));
    assert_eq!(at(k(l.rw)), Some(WB));
    assert_eq!(at(k(l.guard) - 0x1c000), Some(WB));
    assert_eq!(at(k(l.guard) - 0x1b000), Some(RODATA));
    assert_eq!(at(k(l.guard) - 0x5000), Some(RODATA));
    assert_eq!(at(k(l.guard) - 0x4000), Some(WB));
    assert_eq!(at(k(l.guard) - PG), Some(WB));
    assert_eq!(at(k(l.guard)), None);
    assert_eq!(at(k(l.guard) + PG), Some(WB));
    assert_eq!(at(k(l.ug) - PG), Some(WB));
    assert_eq!(at(k(l.ug)), None);
    assert_eq!(at(k(l.ug) + PG), Some(UDATA));
    assert_eq!(at(k(l.ug) + 0x11000), Some(UDATA)); // canvas start
    assert_eq!(at(k(l.end) - PG), Some(UDATA));
    assert_eq!(at(k(l.end)), Some(WB));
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
    let h = homestar();
    let t = built(h);
    assert_eq!(walk(&t, 0x4400_0000).map(|x| x.1), Some(DEV));
    assert_eq!(walk(&t, 0x8000_0000).map(|x| x.1), Some(TEXT));
    assert_eq!(walk(&t, 0x8002_0000).map(|x| x.1), Some(UTEXT));
    assert_eq!(walk(&t, 0x8020_0000), None); // kernel guard
    assert_eq!(walk(&t, 0x8021_1000), None); // user guard
    assert_eq!(walk(&t, 0x8021_2000).map(|x| x.1), Some(UDATA));
}

#[test]
fn guards_must_be_invalid() {
    for l in layouts() {
        for g in [l.guard as u64, l.ug as u64] {
            let mut t = built(l);
            assert!(walk(&t, g).is_none());
            let e = t.l2[(g >> 30) as usize][((g >> 21) & 511) as usize];
            let k = (0..mmu::NL3)
                .find(|&k| t.l3[k].as_ptr() as u64 == e & 0xFFFF_FFFF_F000)
                .unwrap();
            for attrs in [WB, UDATA, RODATA] {
                t.l3[k][((g >> 12) & 511) as usize] = g | attrs | 3;
                assert!(!t.audit(l));
            }
            t.l3[k][((g >> 12) & 511) as usize] = 0;
            assert!(t.audit(l));
        }
        // layouts with misplaced guards
        let mut b = l;
        b.guard = b.rw - 0x1000;
        assert!(!Tables::new_boxed().build(b));
        let mut b = l;
        b.ug += 0x1000;
        assert!(!mmu::validate(b));
        let mut b = l;
        b.ug -= 0x1000;
        assert!(!mmu::validate(b));
        // auditing against a layout with a different guard fails
        let t = built(l);
        assert!(!t.audit(at_guard(l, l.guard + 0x1000)));
        assert!(!t.audit(at_guard(l, l.guard - 0x1000)));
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
    m(q, &|l| *l = at_guard(*l, usize::MAX & !4095 - 0x200000)); // overflowing tail
    m(q, &|l| l.ro += 8); // misaligned
    m(q, &|l| l.user += 8);
    m(q, &|l| l.ug += 8);
    m(q, &|l| l.end += 1);
    m(q, &|l| l.end += 0x1000); // canvas size wrong
    m(q, &|l| l.end -= 0x1000);
    m(q, &|l| l.user = l.base); // empty kernel text
    m(q, &|l| l.user = l.ro); // empty user text
    m(q, &|l| l.user = l.base - 0x1000); // user below base
    m(q, &|l| l.user = l.rw); // user text past rodata start
    m(q, &|l| l.ro = l.user); // empty user text
    m(q, &|l| l.rw = l.ro); // empty rodata
    m(q, &|l| l.rw = l.end); // order
    m(q, &|l| l.rw = l.guard - 0x1a000); // no room for table area
    m(q, &|l| *l = at_guard(*l, 0x43f0_0000)); // overlaps dummy framebuffer
    m(q, &|l| *l = at_guard(*l, 0x4fff_0000)); // beyond QEMU RAM
    m(q, &|l| l.qemu = false); // QEMU base on Homestar
    m(h, &|l| l.qemu = true); // Homestar base on QEMU
    m(h, &|l| l.base = 0x8020_0000);
    m(h, &|l| *l = at_guard(*l, 0xfd50_0000)); // into NC1
    m(h, &|l| *l = at_guard(*l, 0xfdd0_0000)); // spans NC1 end
    m(h, &|l| *l = at_guard(*l, 0xffe0_0000)); // into NC2/ramoops
    m(h, &|l| *l = at_guard(*l, 0xfff0_0000)); // beyond 4 GiB
    for l in bad {
        assert!(!mmu::validate(l), "{l:x?}");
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
    let big = at_guard(
        Layout {
            base: 0x4020_0000,
            user: 0x4020_8000,
            ro: 0x4021_0000,
            rw: 0x4030_0000,
            guard: 0,
            ug: 0,
            end: 0,
            qemu: true,
        },
        0x4040_0000,
    );
    assert!(mmu::validate(big));
    assert!(mmu::storage_ok(big, 0x4030_0000, n));
    assert!(!mmu::storage_ok(big, 0x4021_0000, n)); // overlaps RO data
    assert!(!mmu::storage_ok(big, 0x4020_8000, n)); // user text
    assert!(!mmu::storage_ok(big, 0x4020_0000, n)); // overlaps text
    assert!(!mmu::storage_ok(big, 0x4040_0000 - n + PG, n)); // overlaps guard
    assert!(!mmu::storage_ok(big, 0x4040_1000, 0x1000)); // in kernel stack
    assert!(!mmu::storage_ok(big, 0x4041_2000, 0x1000)); // in user stack
    assert!(!mmu::storage_ok(big, 0x4042_2000, 0x1000)); // in canvas
    assert!(!mmu::storage_ok(big, 0x4400_0000, n)); // framebuffer
    assert!(!mmu::storage_ok(big, 0x4030_0800, n)); // misaligned
    assert!(!mmu::storage_ok(big, 0xffff_f000, n)); // straddles 4 GiB
    assert!(!mmu::storage_ok(big, 0x1_0000_0000_0000, n)); // beyond 48 bits
    assert!(!mmu::storage_ok(big, u64::MAX - 0xfff, n)); // overflow
    assert!(mmu::storage_ok(big, 0x7ff0_0000_0000, n)); // host-style high pointer
    assert!(mmu::storage_ok(l, rw, n));
    let tight = at_guard(l, (rw + n + 0x5000) as usize);
    assert!(mmu::validate(tight) && mmu::storage_ok(tight, rw, n));
    assert!(!mmu::storage_ok(tight, rw + 0x6000, n)); // one page over the guard
                                                      // reserved ranges (FDT) must not overlap the kernel or user region
    assert!(mmu::reserved_clear(l, 0x4000_0000, 0x20_0000)); // QEMU DTB below 0x40200000 image
    assert!(!mmu::reserved_clear(qemu(0x4000_0000), 0x4000_0000, 0x1000)); // image at RAM base
    assert!(!mmu::reserved_clear(l, l.guard, 1));
    assert!(!mmu::reserved_clear(l, l.ug + 0x20000, 1)); // canvas
    assert!(!mmu::reserved_clear(l, l.end - 1, 1));
    assert!(mmu::reserved_clear(l, l.end, 0x1000));
    assert!(!mmu::reserved_clear(l, 0, 0));
    assert!(!mmu::reserved_clear(l, usize::MAX, 2));
}

fn slot_of(t: &Tables, a: u64) -> (usize, usize) {
    let e = t.l2[(a >> 30) as usize][((a >> 21) & 511) as usize];
    let k = (0..mmu::NL3)
        .find(|&k| t.l3[k].as_ptr() as u64 == e & 0xFFFF_FFFF_F000)
        .expect("split block");
    (k, ((a >> 12) & 511) as usize)
}

/// Targeted malicious edits that would widen EL0 or EL1 rights must all fail audit.
#[test]
fn malicious_changes_detected() {
    for l in layouts() {
        let k = |x: usize| x as u64;
        let mut t = built(l);
        let mut try_edit = |name: &str, f: &dyn Fn(&mut Tables)| {
            assert!(t.build(l));
            f(&mut t);
            assert!(!t.audit(l), "{name} not caught");
        };
        let kt = k(l.base) + PG;
        let ut = k(l.user);
        let cv = k(l.ug) + 0x11000;
        let ks = k(l.guard) + PG;
        let ro = k(l.ro);
        try_edit("kernel text EL0 readable", &|t| {
            let (a, b) = slot_of(t, kt);
            t.l3[a][b] |= 1 << 6;
        });
        try_edit("kernel text EL0 exec", &|t| {
            let (a, b) = slot_of(t, kt);
            t.l3[a][b] = (t.l3[a][b] & !(1 << 54)) | (1 << 6);
        });
        try_edit("user text writable", &|t| {
            let (a, b) = slot_of(t, ut);
            t.l3[a][b] &= !(1 << 7);
        });
        try_edit("user text EL1 exec", &|t| {
            let (a, b) = slot_of(t, ut);
            t.l3[a][b] &= !(1 << 53);
        });
        try_edit("user text not EL0", &|t| {
            let (a, b) = slot_of(t, ut);
            t.l3[a][b] &= !(1 << 6);
        });
        try_edit("canvas EL0 exec (W^X)", &|t| {
            let (a, b) = slot_of(t, cv);
            t.l3[a][b] &= !(1 << 54);
        });
        try_edit("canvas EL1 exec", &|t| {
            let (a, b) = slot_of(t, cv);
            t.l3[a][b] &= !(1 << 53);
        });
        try_edit("kernel stack EL0", &|t| {
            let (a, b) = slot_of(t, ks);
            t.l3[a][b] |= 1 << 6;
        });
        try_edit("rodata EL0", &|t| {
            let (a, b) = slot_of(t, ro);
            t.l3[a][b] |= 1 << 6;
        });
        try_edit("canvas remapped onto kernel text", &|t| {
            let (a, b) = slot_of(t, cv);
            t.l3[a][b] = (t.l3[a][b] & !0xFFFF_FFFF_F000) | k(l.base);
        });
        try_edit("UXNTable cleared on unrelated GiB", &|t| {
            t.root[3] &= !(1 << 60);
        });
        try_edit("UXNTable cleared on a non-user split block", &|t| {
            let mut n = 0;
            for gi in 0..4 {
                for bi in 0..512 {
                    if t.l2[gi][bi] & 3 == 3 && t.l2[gi][bi] & (1 << 60) != 0 && n == 0 {
                        t.l2[gi][bi] &= !(1 << 60);
                        n += 1;
                    }
                }
            }
            assert_eq!(n, 1);
        });
        try_edit("UXNTable set on user text ancestor (DoS)", &|t| {
            let g = ut;
            t.l2[(g >> 30) as usize][((g >> 21) & 511) as usize] |= 1 << 60;
        });
        for bit in 59..64 {
            try_edit("APTable/PXNTable/NSTable on root", &|t| {
                t.root[(ut >> 30) as usize] ^= 1 << bit;
            });
            try_edit("table bits on l2", &|t| {
                let g = cv;
                t.l2[(g >> 30) as usize][((g >> 21) & 511) as usize] ^= 1 << bit;
            });
        }
        try_edit("device block made EL0", &|t| {
            t.l2[0][0] |= 1 << 6;
        });
        try_edit("RAM block made EL0 exec", &|t| {
            t.l2[3][100] = (t.l2[3][100] & !(1 << 54)) | (1 << 6);
        });
    }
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
        let slots: [(&str, Slot); 8] = [
            ("root0", |t, _, _| &mut t.root[0]),
            ("root3", |t, _, _| &mut t.root[3]),
            ("root7", |t, _, _| &mut t.root[7]),
            ("l2 block", |t, _, _| &mut t.l2[0][5]),
            ("l2 kernel table", |t, g, b| &mut t.l2[g][b]),
            ("l3 text page", |t, _, _| &mut t.l3[0][0x10]),
            ("l3 kernel text page", |t, _, _| &mut t.l3[0][0x1]),
            ("l3 unused pool", |t, _, _| &mut t.l3[mmu::NL3 - 1][9]),
        ];
        for (name, s) in slots {
            for bit in 0..64 {
                assert!(t.build(l));
                *s(&mut t, gi, bi) ^= 1 << bit;
                assert!(!t.audit(l), "{name} bit {bit} not caught");
            }
        }
        // every single-bit flip of every descriptor in the kernel/user image L3 tables
        assert!(t.build(l));
        let mut img = Vec::new();
        let mut a = l.base as u64;
        while a < l.end as u64 {
            img.push(slot_of(&t, a));
            a += PG;
        }
        for &(k3, p) in &img {
            for bit in 0..64 {
                t.l3[k3][p] ^= 1 << bit;
                assert!(!t.audit(l), "image l3[{k3}][{p}] bit {bit}");
                t.l3[k3][p] ^= 1 << bit;
            }
        }
        assert!(t.audit(l));
        // redirect a table pointer to another (valid, own) L3 => duplicate reference
        assert!(t.build(l));
        let mine = t.l2[gi][bi] & 0xFFFF_FFFF_F000;
        let other = (0..used)
            .map(|k| t.l3[k].as_ptr() as u64)
            .find(|&p| p != mine)
            .unwrap();
        t.l2[gi][bi] = other | 3;
        assert!(!t.audit(l));
        // redirect a table pointer outside the object (never dereferenced, just rejected)
        assert!(t.build(l));
        t.l2[gi][bi] = 0x1234_5000 | 3;
        assert!(!t.audit(l));
        t.l2[gi][bi] = (t.l3.as_ptr() as u64 + 0x1000 * mmu::NL3 as u64) | 3;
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
        t.l2[gi][bi] = (kb & !0x1F_FFFF) | UTEXT | 1;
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
                                           // audit with the wrong platform layout, or a shifted user text
        assert!(!t.audit(if l.qemu {
            homestar()
        } else {
            qemu(0x4020_0000)
        }));
        let mut s = l;
        s.user += 0x1000;
        assert!(!t.audit(s));
        let mut s = l;
        s.ro -= 0x1000;
        assert!(!t.audit(s));
    }
}

#[test]
fn many_splits_fit_pool() {
    // worst realistic case: every boundary in its own 2 MiB block, user text spanning
    // several blocks (one whole block mapped as a user block descriptor).
    let l = at_guard(
        Layout {
            base: 0x4020_0000,
            user: 0x4060_1000,
            ro: 0x40a0_3000,
            rw: 0x40e0_5000,
            guard: 0,
            ug: 0,
            end: 0,
            qemu: true,
        },
        0x4120_7000,
    );
    let t = built(l);
    assert!(t.used <= mmu::NL3);
    sweep(&t, &l);
    // the whole-block user text is a level-2 block with UTEXT
    let e = t.l2[1][(0x4080_0000u64 >> 21 & 511) as usize];
    assert_eq!(e, 0x4080_0000 | UTEXT | 1);
    // Homestar with guard at NC1-adjacent spot still fits
    let h = at_guard(homestar(), 0xfd40_0000);
    assert!(mmu::validate(h));
    let t = built(h);
    sweep(&t, &h);
}

#[test]
fn guard_offsets_realistic() {
    for mut l in [qemu(0x4020_0000), homestar()] {
        l = at_guard(l, l.base + 0x60000);
        let mut t = built(l);
        for j in 5..=27 {
            assert_eq!(walk(&t, (l.guard - j * 4096) as u64).unwrap().1, RODATA);
        }
        for j in 1..=4 {
            assert_eq!(walk(&t, (l.guard - j * 4096) as u64).unwrap().1, WB); // fault stack
        }
        for (g, below, above) in [(l.guard, WB, WB), (l.ug, WB, UDATA)] {
            let g = g as u64;
            assert_eq!(walk(&t, g), None);
            assert_eq!(walk(&t, g - PG).unwrap().1, below);
            assert_eq!(walk(&t, g + PG).unwrap().1, above);
            let (k, p) = slot_of(&t, g);
            t.l3[k][p] = g | WB | 3;
            assert!(!t.audit(l));
            t.l3[k][p] = 0;
        }
        assert!(t.audit(l));
        sweep(&t, &l);
        l.end -= 4096;
        assert!(!mmu::validate(l));
    }
}
