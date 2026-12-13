// Host tests for src/mmu.rs (V8: three ASID roots, two EL0 processes). Run:
//   rustc --edition 2021 --test -O checks/mmu_tests.rs -o work/rt-mmu.exe ; work/rt-mmu.exe
// Expectations are written independently with literal bit numbers and checked with a separate
// table walker that resolves table addresses only by matching the object's own arrays.
#[path = "../src/mmu.rs"]
mod mmu;
use mmu::{Layout, Tables};

const PG: u64 = 0x1000;
const NGB: u64 = 1 << 11;
const DEV: u64 = (1 << 10) | (1 << 53) | (1 << 54);
const WB: u64 = (1 << 2) | (3 << 8) | (1 << 10) | (1 << 53) | (1 << 54);
const NC: u64 = (2 << 2) | (3 << 8) | (1 << 10) | (1 << 53) | (1 << 54);
const TEXT: u64 = (1 << 2) | (3 << 8) | (1 << 10) | (1 << 7) | (1 << 54);
const RODATA: u64 = TEXT | (1 << 53);
const UTEXT: u64 = RODATA & !(1 << 54) | (1 << 6) | NGB;
const UDATA: u64 = WB | (1 << 6) | NGB;
const OTEXT: u64 = RODATA | NGB;
const ODATA: u64 = WB | NGB;

fn mk(base: usize, a: usize, b: usize, ro: usize, rw: usize, guard: usize, qemu: bool) -> Layout {
    Layout {
        base,
        a,
        b,
        ro,
        rw,
        guard,
        end: guard + 0xa4000 + 2 * 0x8a000,
        qemu,
    }
}
fn qemu(base: usize) -> Layout {
    mk(
        base,
        base + 0x1_0000,
        base + 0x1_2000,
        base + 0x1_4000,
        base + 0x2_0000,
        base + 0x4_8000,
        true,
    )
}
fn homestar() -> Layout {
    let b = 0x8000_0000;
    mk(
        b,
        b + 0x2_0000,
        b + 0x2_3000,
        b + 0x2_5000,
        b + 0x2_a000,
        b + 0x4_5000,
        false,
    )
}
fn layouts() -> [Layout; 3] {
    [qemu(0x4020_0000), qemu(0x4000_0000), homestar()]
}
fn ug(l: &Layout) -> u64 {
    l.guard as u64 + 0xa4000
}

/// Test-side spec per root (0 kernel, 1 = A, 2 = B). None = must fault.
fn spec(l: &Layout, asid: usize, a: u64) -> Option<u64> {
    let k = |x: usize| x as u64;
    let g = k(l.guard);
    let ua = ug(l);
    let ub = ua + 0x8a000;
    if a >= k(l.base) && a < k(l.end) {
        return if a < k(l.a) {
            Some(TEXT)
        } else if a < k(l.b) {
            Some(if asid == 1 { UTEXT } else { OTEXT })
        } else if a < k(l.ro) {
            Some(if asid == 2 { UTEXT } else { OTEXT })
        } else if a < k(l.rw) {
            Some(RODATA)
        } else if (g - 0x1b000..g - 0x4000).contains(&a) {
            Some(RODATA)
        } else if a < g {
            Some(WB)
        } else if a < ua {
            if (0..8).any(|i| a == g + i * 0x15000) {
                None
            } else {
                Some(WB)
            }
        } else if a == ua || a == ub {
            None
        } else if a < ub {
            Some(if asid == 1 { UDATA } else { ODATA })
        } else {
            Some(if asid == 2 { UDATA } else { ODATA })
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

fn find_l2(t: &Tables, p: u64) -> Option<&[u64; 512]> {
    t.l2.iter()
        .chain(t.l2x.iter())
        .find(|x| x.as_ptr() as u64 == p)
}
fn find_l3(t: &Tables, p: u64) -> Option<&[u64; 512]> {
    t.l3.iter()
        .chain(t.l3x.iter())
        .find(|x| x.as_ptr() as u64 == p)
}

/// (pa, leaf attrs, OR of upper bits [63:59] of the table descriptors on the path).
fn walk3(t: &Tables, asid: usize, va: u64) -> Option<(u64, u64, u64)> {
    let r = t.root[asid][(va >> 30) as usize];
    if r & 3 != 3 {
        return None;
    }
    let mut tb = r & (0x1f << 59);
    let l2 = find_l2(t, r & 0xFFFF_FFFF_F000)?;
    let e = l2[((va >> 21) & 511) as usize];
    let (pa, d) = match e & 3 {
        1 => ((e & 0xFFFF_FFE0_0000) + (va & 0x1F_FFFF), e),
        3 => {
            tb |= e & (0x1f << 59);
            let l3 = find_l3(t, e & 0xFFFF_FFFF_F000)?;
            let p = l3[((va >> 12) & 511) as usize];
            if p & 3 != 3 {
                return None;
            }
            ((p & 0xFFFF_FFFF_F000) + (va & 0xFFF), p)
        }
        _ => return None,
    };
    Some((pa, d & !0xFFFF_FFFF_F003u64, tb))
}
fn walk(t: &Tables, asid: usize, va: u64) -> Option<(u64, u64)> {
    walk3(t, asid, va).map(|x| (x.0, x.1))
}

/// (el0 read, el0 write, el0 exec, el1 write, el1 exec) per ARM ARM stage-1 EL1&0, no PAN/WXN.
fn rights(attrs: u64, tb: u64) -> (bool, bool, bool, bool, bool) {
    let el0 = attrs & (1 << 6) != 0;
    let ro = attrs & (1 << 7) != 0;
    let pxn = attrs & (1 << 53) != 0 || tb & (1 << 59) != 0;
    let uxn = attrs & (1 << 54) != 0 || tb & (1 << 60) != 0;
    let el0_w = el0 && !ro;
    (el0, el0_w, !uxn && el0, !ro, !pxn && !el0_w)
}

fn built(l: Layout) -> Box<Tables> {
    let mut t = Box::new(Tables::new());
    assert!(t.root(0) as u64 >= 0x1_0000_0000, "host heap below 4 GiB");
    assert!(t.build(l), "{l:x?}");
    assert!(t.audit(l));
    t
}

#[test]
fn shape_and_constants() {
    assert_eq!(mmu::MAIR, 0x44ff00);
    assert_eq!(std::mem::align_of::<Tables>(), 4096);
    assert!(
        std::mem::size_of::<Tables>() <= 0x16000,
        "{:#x}",
        std::mem::size_of::<Tables>()
    );
    static ZERO: Tables = Tables::new();
    assert!(ZERO.root.iter().flatten().all(|&x| x == 0) && ZERO.used == 0);
    assert_eq!(mmu::USER_RX, UTEXT);
    assert_eq!(mmu::USER_RW, UDATA);
    for l in layouts() {
        assert!(mmu::validate(l));
        assert_eq!(l.end as u64, ug(&l) + 0x114000);
        assert!(l.end - l.base <= 0x20_0000);
    }
    let t = built(qemu(0x4020_0000));
    for a in 0..3 {
        assert_eq!(t.root(a), t.root[a].as_ptr() as usize);
        assert_eq!(t.root(a) % 4096, 0);
    }
    assert_eq!(t.root(3), 0);
    assert_eq!(t.root(usize::MAX), 0);
}

#[test]
fn full_sweep_all_roots() {
    for l in layouts() {
        let t = built(l);
        for asid in 0..3 {
            assert!(t.root[asid][4..].iter().all(|&x| x == 0));
            let mut a = 0u64;
            while a < 0x1_0000_0000 {
                match spec(&l, asid, a) {
                    None => assert!(
                        walk(&t, asid, a).is_none(),
                        "asid {asid} {a:#x} should fault"
                    ),
                    Some(w) => assert_eq!(walk(&t, asid, a), Some((a, w)), "asid {asid} {a:#x}"),
                }
                a += PG;
            }
        }
    }
}

/// Every page of 4 GiB in every root: identity, effective rights, nG and UXNTable path.
#[test]
fn rights_and_ng_whole_space() {
    for l in layouts() {
        let t = built(l);
        let k = |x: usize| x as u64;
        let (ua, ub) = (ug(&l), ug(&l) + 0x8a000);
        for asid in 0..3 {
            let mut a = 0u64;
            let mut x0 = 0;
            while a < 0x1_0000_0000 {
                let Some((pa, at, tb)) = walk3(&t, asid, a) else {
                    a += PG;
                    continue;
                };
                assert_eq!(pa, a);
                assert_eq!(tb & !(1 << 60), 0, "APTable/PXNTable/NSTable at {a:#x}");
                let (r0, w0, x0e, _w1, x1) = rights(at, tb);
                let text_a = (k(l.a)..k(l.b)).contains(&a);
                let text_b = (k(l.b)..k(l.ro)).contains(&a);
                let data_a = a > ua && a < ub;
                let data_b = a > ub && a < k(l.end);
                let own_text = (asid == 1 && text_a) || (asid == 2 && text_b);
                let own_data = (asid == 1 && data_a) || (asid == 2 && data_b);
                assert_eq!(r0, own_text || own_data, "asid {asid} EL0 read {a:#x}");
                assert_eq!(w0, own_data, "asid {asid} EL0 write {a:#x}");
                assert_eq!(x0e, own_text, "asid {asid} EL0 exec {a:#x}");
                assert_eq!(x1, a >= k(l.base) && a < k(l.a), "EL1 exec {a:#x}");
                let process = text_a || text_b || data_a || data_b;
                assert_eq!(at & NGB != 0, process, "asid {asid} nG {a:#x}");
                // UXNTable clear only on the image path of roots 1/2
                let img = a & !0x1F_FFFF == k(l.base);
                let img_gib = a >> 30 == k(l.base) >> 30;
                let want_clear = asid != 0 && img_gib && (img || walk_is_block(&t, asid, a));
                assert_eq!(
                    tb & (1 << 60) == 0,
                    want_clear,
                    "asid {asid} UXNTable {a:#x}"
                );
                if x0e {
                    x0 += 1;
                }
                a += PG;
            }
            let want = match asid {
                1 => k(l.b) - k(l.a),
                2 => k(l.ro) - k(l.b),
                _ => 0,
            };
            assert_eq!(x0 * PG, want, "asid {asid} executable bytes");
        }
    }
}

fn walk_is_block(t: &Tables, asid: usize, va: u64) -> bool {
    let r = t.root[asid][(va >> 30) as usize];
    find_l2(t, r & 0xFFFF_FFFF_F000).unwrap()[((va >> 21) & 511) as usize] & 3 == 1
}

#[test]
fn sharing_and_per_root_difference() {
    for l in layouts() {
        let t = built(l);
        let ig = (l.base >> 30) as usize;
        let ib = ((l.base >> 21) & 511) as usize;
        for gi in 0..4 {
            let p: Vec<u64> = (0..3).map(|a| t.root[a][gi] & 0xFFFF_FFFF_F000).collect();
            if gi == ig {
                assert!(
                    p[0] != p[1] && p[1] != p[2] && p[0] != p[2],
                    "image GiB L2 per root"
                );
            } else {
                assert!(p[0] == p[1] && p[1] == p[2], "GiB {gi} L2 shared");
            }
        }
        for bi in 0..512 {
            let e: Vec<u64> = (0..3).map(|a| t.l2x[a][bi]).collect();
            if bi == ib {
                assert!(e[0] != e[1] && e[1] != e[2]);
                for a in 0..3 {
                    assert_eq!(e[a] & 0xFFFF_FFFF_F000, t.l3x[a].as_ptr() as u64);
                }
            } else {
                assert!(e[0] == e[1] && e[1] == e[2], "bi {bi} must be shared");
            }
        }
        // shared splits: NC1 start, NC2 (both ends in one block), QEMU framebuffer end
        assert_eq!(t.used, if l.qemu { 3 } else { 2 }, "used {}", t.used);
        // the roots differ from each other only on process pages
        let mut a = l.base as u64;
        while a < l.end as u64 {
            let w: Vec<_> = (0..3).map(|s| walk(&t, s, a)).collect();
            let process = a >= l.a as u64 && a < l.ro as u64 || a > ug(&l);
            if !process {
                assert!(w[0] == w[1] && w[1] == w[2], "{a:#x}");
            }
            a += PG;
        }
    }
}

#[test]
fn guards_invalid_everywhere() {
    for l in layouts() {
        let g = l.guard as u64;
        let mut guards: Vec<u64> = (0..8).map(|i| g + i * 0x15000).collect();
        guards.push(ug(&l));
        guards.push(ug(&l) + 0x8a000);
        for (i, &p) in guards.iter().enumerate() {
            if i < 8 {
                // 64 KiB kernel stack above each kernel guard
                assert_eq!(walk(&built(l), 0, p + PG).unwrap().1, WB);
                assert_eq!(walk(&built(l), 0, p + 0x10000).unwrap().1, WB);
            }
            for asid in 0..3 {
                let mut t = built(l);
                assert!(walk(&t, asid, p).is_none());
                let idx = ((p >> 12) & 511) as usize;
                for at in [WB, UDATA, ODATA, RODATA] {
                    t.l3x[asid][idx] = p | at | 3;
                    assert!(!t.audit(l), "guard {p:#x} asid {asid}");
                }
                t.l3x[asid][idx] = 0;
                assert!(t.audit(l));
            }
        }
        // process layout pieces in the owner root
        let t = built(l);
        for (s, base) in [(1, ug(&l)), (2, ug(&l) + 0x8a000)] {
            for off in [0x1000u64, 0x8000, 0x9000, 0xa000, 0x89000] {
                assert_eq!(walk(&t, s, base + off).unwrap().1, UDATA, "{off:#x}");
            }
        }
        assert!(!t.audit(Layout {
            guard: l.guard + 0x1000,
            end: l.end + 0x1000,
            ..l
        }));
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
    m(q, &|l| l.base = 0x4010_0000);
    m(q, &|l| l.base = 0x4040_0000);
    m(q, &|l| l.a += 8);
    m(q, &|l| l.b += 8);
    m(q, &|l| l.end += 0x1000);
    m(q, &|l| l.end -= 0x1000);
    m(q, &|l| l.a = l.base);
    m(q, &|l| l.b = l.a);
    m(q, &|l| l.ro = l.b);
    m(q, &|l| l.b = l.ro + 0x1000);
    m(q, &|l| l.rw = l.ro);
    m(q, &|l| l.rw = l.guard - 0x1a000);
    m(q, &|l| {
        l.guard += 0x1000;
        l.end += 0x1000
    }); // image > 2 MiB
    m(q, &|l| {
        l.guard = usize::MAX & !4095;
        l.end = 0
    });
    m(q, &|l| l.qemu = false);
    m(h, &|l| l.qemu = true);
    m(h, &|l| l.base = 0x8020_0000);
    m(h, &|l| {
        l.guard += 0x4000;
        l.end += 0x4000
    });
    for l in bad {
        assert!(!mmu::validate(l), "{l:x?}");
        let mut t = Box::new(Tables::new());
        assert!(!t.build(l));
        assert!(t.root.iter().flatten().all(|&x| x == 0) && t.used == 0);
        assert!(!t.audit(l));
    }
    assert!(!Tables::new().audit(q), "never-built tables fail");
}

#[test]
fn storage_and_reserved() {
    let l = qemu(0x4020_0000);
    let n = std::mem::size_of::<Tables>() as u64;
    let g = l.guard as u64;
    assert!(mmu::storage_ok(l, g - 0x1b000, n));
    assert!(!mmu::storage_ok(l, l.ro as u64, n));
    assert!(!mmu::storage_ok(l, g - n + PG, n));
    assert!(!mmu::storage_ok(l, g + PG, PG));
    assert!(!mmu::storage_ok(l, g - 0x1b000 + 0x800, n));
    assert!(!mmu::storage_ok(l, 0x1_0000_0000_0000, n));
    assert!(!mmu::storage_ok(l, u64::MAX - 0xfff, n));
    assert!(mmu::storage_ok(l, 0x7ff0_0000_0000, n));
    assert!(mmu::reserved_clear(l, 0x4000_0000, 0x20_0000));
    assert!(!mmu::reserved_clear(qemu(0x4000_0000), 0x4000_0000, 0x1000));
    assert!(!mmu::reserved_clear(l, l.guard, 1));
    assert!(!mmu::reserved_clear(l, ug(&l) as usize + 0x9000, 1)); // secret page
    assert!(!mmu::reserved_clear(l, l.end - 1, 1));
    assert!(mmu::reserved_clear(l, l.end, 0x1000));
    assert!(!mmu::reserved_clear(l, 0, 0));
    assert!(!mmu::reserved_clear(l, usize::MAX, 2));
}

/// Targeted edits that widen rights, break sharing or drop nG must all fail audit.
#[test]
fn malicious_changes_detected() {
    for l in layouts() {
        let mut t = built(l);
        let k = |x: usize| x as u64;
        let i = |a: u64| ((a >> 12) & 511) as usize;
        let ig = (l.base >> 30) as usize;
        let ib = ((l.base >> 21) & 511) as usize;
        let (ta, tb_, sa, sb) = (k(l.a), k(l.b), ug(&l) + 0x9000, ug(&l) + 0x8a000 + 0x9000);
        let kt = k(l.base) + PG;
        let mut edit = |name: &str, f: &dyn Fn(&mut Tables)| {
            assert!(t.build(l));
            f(&mut t);
            assert!(!t.audit(l), "{name} not caught");
        };
        edit("B can read A secret", &|t| t.l3x[2][i(sa)] |= 1 << 6);
        edit("A can read B secret", &|t| t.l3x[1][i(sb)] |= 1 << 6);
        edit("kernel root EL0 data", &|t| t.l3x[0][i(sa)] |= 1 << 6);
        edit("B can exec A text", &|t| t.l3x[2][i(ta)] = t.l3x[1][i(ta)]);
        edit("A text EL0 in kernel root", &|t| t.l3x[0][i(ta)] |= 1 << 6);
        edit("A can exec B text", &|t| t.l3x[1][i(tb_)] &= !(1 << 54));
        edit("A text writable", &|t| t.l3x[1][i(ta)] &= !(1 << 7));
        edit("A text EL1 exec", &|t| t.l3x[1][i(ta)] &= !(1 << 53));
        edit("nG dropped on A text, owner", &|t| t.l3x[1][i(ta)] &= !NGB);
        edit("nG dropped on A text, other root", &|t| {
            t.l3x[2][i(ta)] &= !NGB
        });
        edit("nG dropped on B data, kernel root", &|t| {
            t.l3x[0][i(sb)] &= !NGB
        });
        edit("nG on kernel text", &|t| t.l3x[1][i(kt)] |= NGB);
        edit("nG on shared block", &|t| t.l2[0][3] |= NGB);
        edit("kernel text EL0", &|t| t.l3x[1][i(kt)] |= 1 << 6);
        edit("canvas exec", &|t| {
            t.l3x[1][i(ug(&l) + 0xa000)] &= !(1 << 54)
        });
        edit("root 2 uses root 1 image L3", &|t| {
            t.l2x[2][ib] = t.l2x[1][ib];
        });
        edit("root 2 uses root 1 image L2", &|t| {
            t.root[2][ig] = t.root[1][ig]
        });
        edit("UXNTable cleared in kernel root", &|t| {
            t.root[0][ig] &= !(1 << 60)
        });
        edit("UXNTable cleared on kernel root L2", &|t| {
            t.l2x[0][ib] &= !(1 << 60)
        });
        edit("UXNTable cleared on other GiB", &|t| {
            t.root[1][(ig + 1) & 3] &= !(1 << 60)
        });
        edit("UXNTable set on own text path", &|t| {
            t.root[1][ig] |= 1 << 60
        });
        edit("UXNTable set on own L2 entry", &|t| t.l2x[2][ib] |= 1 << 60);
        edit("unshared image GiB entry", &|t| {
            t.l2x[1][(ib + 1) & 511] ^= 1 << 6
        });
        edit("root entry 4 set", &|t| t.root[1][4] = t.root[1][0]);
        for bit in 59..64 {
            edit("table bits on root", &|t| t.root[2][ig] ^= 1 << bit);
            edit("table bits on l2", &|t| t.l2x[1][ib] ^= 1 << bit);
        }
        edit("device block made EL0", &|t| t.l2[0][0] |= 1 << 6);
    }
}

#[test]
fn corruption_detected() {
    for l in [qemu(0x4020_0000), homestar()] {
        let mut t = built(l);
        let used = t.used;
        // every single-bit flip of every descriptor in each root's image L3 and roots' L1
        for asid in 0..3 {
            for p in 0..512 {
                for bit in 0..64 {
                    t.l3x[asid][p] ^= 1 << bit;
                    assert!(!t.audit(l), "l3x[{asid}][{p}] bit {bit}");
                    t.l3x[asid][p] ^= 1 << bit;
                }
            }
            for gi in 0..5 {
                for bit in 0..64 {
                    t.root[asid][gi] ^= 1 << bit;
                    assert!(!t.audit(l), "root[{asid}][{gi}] bit {bit}");
                    t.root[asid][gi] ^= 1 << bit;
                }
            }
        }
        // representative shared descriptors and pool tables
        for (s, bi) in [(0, 0), (0, 300), (2, 511)] {
            for bit in 0..64 {
                t.l2[s][bi] ^= 1 << bit;
                assert!(!t.audit(l), "l2[{s}][{bi}] bit {bit}");
                t.l2[s][bi] ^= 1 << bit;
            }
        }
        for kk in 0..mmu::NL3 {
            for p in [0usize, 9, 511] {
                t.l3[kk][p] ^= 1 << 6;
                assert!(!t.audit(l), "pool {kk} p {p}");
                t.l3[kk][p] ^= 1 << 6;
            }
        }
        assert!(t.audit(l));
        // used count tampering
        for u in [used + 1, used - 1, usize::MAX] {
            t.used = u;
            assert!(!t.audit(l));
        }
        t.used = used;
        assert!(t.audit(l));
        // pool table referenced twice
        assert!(t.build(l));
        let (mut first, mut second) = (None, None);
        for s in 0..3 {
            for bi in 0..512 {
                if t.l2[s][bi] & 3 == 3 {
                    if first.is_none() {
                        first = Some((s, bi));
                    } else if second.is_none() {
                        second = Some((s, bi));
                    }
                }
            }
        }
        if let (Some(a), Some(b)) = (first, second) {
            t.l2[b.0][b.1] = t.l2[a.0][a.1];
            assert!(!t.audit(l));
        }
        // foreign table pointers
        assert!(t.build(l));
        t.l2[0][7] = 0x1234_5000 | (1 << 60) | 3;
        assert!(!t.audit(l));
        // a moved copy still points at the old storage
        assert!(t.build(l));
        let mut c = Box::new(Tables::new());
        c.root = t.root;
        c.l2 = t.l2;
        c.l2x = t.l2x;
        c.l3x = t.l3x;
        c.l3 = t.l3;
        c.used = t.used;
        assert!(!c.audit(l));
        assert!(c.build(l) && c.audit(l));
        // other layouts
        assert!(!t.audit(if l.qemu {
            homestar()
        } else {
            qemu(0x4020_0000)
        }));
        assert!(!t.audit(Layout {
            b: l.b + 0x1000,
            ..l
        }));
        assert!(!t.audit(Layout {
            a: l.a - 0x1000,
            ..l
        }));
    }
}
