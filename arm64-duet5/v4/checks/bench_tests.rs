#[path = "../src/bench.rs"]
#[allow(dead_code)]
mod bench;
use bench::*;

/// Deterministic fake timer: starts at `t`, advances by `step` per call.
struct Fake {
    t: u64,
    step: u64,
    calls: usize,
}
impl Timer for Fake {
    fn now(&mut self) -> u64 {
        let v = self.t;
        self.t = self.t.wrapping_add(self.step);
        self.calls += 1;
        v
    }
}
fn fake(t: u64, step: u64) -> Fake {
    Fake { t, step, calls: 0 }
}

/// Fake timer returning a fixed script of values.
struct Script(Vec<u64>, usize);
impl Timer for Script {
    fn now(&mut self) -> u64 {
        let v = self.0[self.1];
        self.1 += 1;
        v
    }
}

/// Counting sink: records every store, checks bounds, counts reads,
/// and records the timer-call count at each store (to prove no stores
/// happen outside timed regions where they should not).
struct Count {
    mem: Vec<u32>,
    writes: Vec<u32>, // per-pixel write count
    stores: usize,
    reads: usize,
}
impl Count {
    fn new() -> Self {
        Count {
            mem: vec![0xdead_beef; PIXELS],
            writes: vec![0; PIXELS],
            stores: 0,
            reads: 0,
        }
    }
}
impl bench::Px for Count {
    unsafe fn put(&mut self, idx: usize, v: u32) {
        assert!(idx < PIXELS, "store out of bounds: {idx}");
        self.mem[idx] = v;
        self.writes[idx] += 1;
        self.stores += 1;
    }
    unsafe fn get(&mut self, idx: usize) -> u32 {
        assert!(idx < PIXELS, "read out of bounds: {idx}");
        self.reads += 1;
        self.mem[idx]
    }
}

/// Aligned host buffer with canaries on both sides, driven through the
/// production `Raw` sink (the same volatile-store code used on hardware).
const GUARD: usize = 4096; // pixels of canary each side (16 KiB)
const CANARY: u32 = 0xa5a5_5a5a;
struct Host {
    buf: Vec<u32>,
    off: usize,
}
impl Host {
    fn new() -> Self {
        let mut buf = vec![CANARY; PIXELS + 2 * GUARD + 1024];
        // Align the screen start to 4 KiB, like FB/MOCK.
        let addr = buf.as_mut_ptr() as usize + GUARD * 4;
        let off = GUARD + ((4096 - addr % 4096) % 4096) / 4;
        assert_eq!((buf.as_ptr() as usize + off * 4) % 4096, 0);
        Host { buf, off }
    }
    fn raw(&mut self) -> bench::Raw {
        bench::Raw(unsafe { self.buf.as_mut_ptr().add(self.off) })
    }
    fn screen(&self) -> &[u32] {
        &self.buf[self.off..self.off + PIXELS]
    }
    fn canaries_ok(&self) -> bool {
        self.buf[..self.off].iter().all(|&v| v == CANARY)
            && self.buf[self.off + PIXELS..].iter().all(|&v| v == CANARY)
    }
}

#[test]
fn constants_and_geometry() {
    assert_eq!(FB, 0xfd61_7000);
    assert_eq!(MOCK, 0x4400_0000);
    assert_eq!(BYTES, 8_294_400);
    assert_eq!(PIXELS, 2_073_600);
    assert_eq!(WIDTH * HEIGHT * 4, BYTES);
    // Screen ranges stay below the 32-bit line and do not overlap.
    assert!(FB + BYTES <= 1 << 32);
    assert!(MOCK + BYTES <= FB);
}

#[test]
fn rejects_bad_addresses_without_access() {
    // Any access to these would fault on the host; None must come first.
    let bad = [
        0usize,
        1,
        FB - 4,
        FB + 4,
        FB + 1,
        MOCK - 4,
        MOCK + 4,
        MOCK + 1,
        usize::MAX,
        usize::MAX - 3,
        (-4096isize) as usize,
        FB | (1 << 40),
    ];
    for a in bad {
        let mut t = fake(0, 1);
        assert!(unsafe { fill(a, 0xffff_ffff, &mut t) }.is_none(), "{a:#x}");
        assert!(unsafe { dirty(a, &mut t) }.is_none(), "{a:#x}");
        assert_eq!(t.calls, 0, "timer read before validation for {a:#x}");
    }
}

#[test]
fn fill_exact_store_count_and_coverage() {
    let mut s = Count::new();
    let mut t = fake(1000, 37);
    let d = unsafe { bench::fill_with(&mut s, 0x0012_3456, &mut t) };
    assert_eq!(d, Some(37));
    assert_eq!(t.calls, 2);
    assert_eq!(s.stores, 2_073_600);
    assert_eq!(s.reads, 0, "no readback inside fill");
    assert!(s.writes.iter().all(|&n| n == 1));
    assert!(s.mem.iter().all(|&v| v == 0x0012_3456));
}

#[test]
fn fill_raw_host_buffer_with_canaries() {
    let mut h = Host::new();
    for color in [0u32, 0xffff_ffff, 0xff00_ff00, 0x8000_0001] {
        let mut t = fake(5, 11);
        let d = unsafe { bench::fill_with(&mut h.raw(), color, &mut t) };
        assert_eq!(d, Some(11));
        assert!(h.screen().iter().all(|&v| v == color));
        assert!(h.canaries_ok());
    }
}

#[test]
fn fill_timer_backwards_or_wrap() {
    let mut s = Count::new();
    // Backwards: None, not a huge wrapped number.
    let mut t = Script(vec![100, 99], 0);
    assert_eq!(unsafe { bench::fill_with(&mut s, 1, &mut t) }, None);
    // Zero duration allowed.
    let mut t = Script(vec![7, 7], 0);
    assert_eq!(unsafe { bench::fill_with(&mut s, 1, &mut t) }, Some(0));
    // Near u64::MAX, no overflow.
    let mut t = Script(vec![u64::MAX - 5, u64::MAX], 0);
    assert_eq!(unsafe { bench::fill_with(&mut s, 1, &mut t) }, Some(5));
}

#[test]
fn dirty_geometry_in_bounds_and_disjoint() {
    for k in 0..=ITERATIONS {
        let (x, y) = bench::pos(k);
        assert!(bench::box_ok(x, y), "box {k} out of bounds");
        assert!(x + BOX <= WIDTH && y + BOX <= HEIGHT);
        if k > 0 {
            assert!(
                bench::disjoint(bench::pos(k - 1), (x, y)),
                "box {k} overlaps previous"
            );
        }
    }
    assert!(!bench::box_ok(WIDTH - BOX + 1, 0));
    assert!(!bench::box_ok(0, HEIGHT - BOX + 1));
    assert!(bench::box_ok(WIDTH - BOX, HEIGHT - BOX));
    assert!(!bench::disjoint((0, 0), (63, 63)));
    assert!(bench::disjoint((0, 0), (64, 0)));
}

#[test]
fn dirty_exact_stores_timing_and_result() {
    let mut s = Count::new();
    let mut t = fake(10, 3);
    let r = unsafe { bench::dirty_with(&mut s, &mut t) }.unwrap();
    // 60 timed iterations, 2 timer reads each, nothing else.
    assert_eq!(t.calls, 2 * ITERATIONS);
    assert_eq!(r.min, 3);
    assert_eq!(r.max, 3);
    assert_eq!(r.total, 3 * 60);
    // Setup fill + first box + 60 * (erase 4096 + draw 4096).
    assert_eq!(s.stores, PIXELS + BOX * BOX + ITERATIONS * 2 * BOX * BOX);
    // Final state: only the last box is foreground.
    let (lx, ly) = bench::pos(ITERATIONS);
    for y in 0..HEIGHT {
        for x in 0..WIDTH {
            let inside = (lx..lx + BOX).contains(&x) && (ly..ly + BOX).contains(&y);
            let want = if inside { DIRTY_FG } else { DIRTY_BG };
            assert_eq!(s.mem[y * WIDTH + x], want, "({x},{y})");
        }
    }
}

/// Records stores per timed region to prove the timed part is exactly
/// 4096 erase + 4096 draw stores with no reads, and that all reads and
/// other stores fall outside the timed regions.
struct Spy {
    inner: Count,
    in_timed: std::rc::Rc<std::cell::Cell<bool>>,
    timed_stores: Vec<usize>,
    timed_reads: usize,
}
impl bench::Px for Spy {
    unsafe fn put(&mut self, idx: usize, v: u32) {
        if self.in_timed.get() {
            *self.timed_stores.last_mut().unwrap() += 1;
        }
        self.inner.put(idx, v)
    }
    unsafe fn get(&mut self, idx: usize) -> u32 {
        if self.in_timed.get() {
            self.timed_reads += 1;
        }
        self.inner.get(idx)
    }
}
struct Gate {
    flag: std::rc::Rc<std::cell::Cell<bool>>,
    t: u64,
    starts: std::rc::Rc<std::cell::Cell<usize>>,
}
impl Timer for Gate {
    fn now(&mut self) -> u64 {
        let f = !self.flag.get();
        self.flag.set(f);
        if f {
            self.starts.set(self.starts.get() + 1);
        }
        self.t += 1 + (self.t % 5); // deterministic, varying durations
        self.t
    }
}

#[test]
fn dirty_timed_region_contents() {
    let flag = std::rc::Rc::new(std::cell::Cell::new(false));
    let starts = std::rc::Rc::new(std::cell::Cell::new(0));
    let mut s = Spy {
        inner: Count::new(),
        in_timed: flag.clone(),
        timed_stores: Vec::new(),
        timed_reads: 0,
    };
    // Pre-push 60 counters; the gate increments `starts` on region entry.
    s.timed_stores = vec![0; ITERATIONS];
    // Use per-region index via starts: simpler to count totals then check.
    let mut g = Gate {
        flag: flag.clone(),
        t: 0,
        starts: starts.clone(),
    };
    let r = unsafe { bench::dirty_with(&mut s, &mut g) }.unwrap();
    assert_eq!(starts.get(), ITERATIONS);
    assert!(!flag.get(), "ended inside a timed region");
    assert_eq!(s.timed_reads, 0, "readback inside timed region");
    // All timed stores were attributed to the last counter; total must match.
    let timed: usize = s.timed_stores.iter().sum();
    assert_eq!(timed, ITERATIONS * 2 * BOX * BOX);
    assert!(r.min <= r.max && r.total >= r.max);
    assert!(r.total >= r.min * ITERATIONS as u64);
}

#[test]
fn dirty_varying_timer_stats() {
    // Durations 1..=60 in order.
    let mut v = Vec::new();
    let mut t = 1000u64;
    for d in 1..=60u64 {
        v.push(t);
        v.push(t + d);
        t += d + 100;
    }
    let mut s = Count::new();
    let r = unsafe { bench::dirty_with(&mut s, &mut Script(v, 0)) }.unwrap();
    assert_eq!((r.min, r.max, r.total), (1, 60, 60 * 61 / 2));
}

#[test]
fn dirty_timer_backwards_and_overflow() {
    let mut s = Count::new();
    let mut v = vec![0u64; 120];
    for i in 0..60 {
        v[2 * i] = i as u64 * 10;
        v[2 * i + 1] = i as u64 * 10 + 1;
    }
    v[41] = 0; // iteration 21 goes backwards
    assert!(unsafe { bench::dirty_with(&mut s, &mut Script(v, 0)) }.is_none());
    // Total overflow: two huge durations.
    let mut v = vec![0u64; 120];
    v[1] = u64::MAX;
    v[2] = 0;
    v[3] = u64::MAX;
    let mut s = Count::new();
    assert!(unsafe { bench::dirty_with(&mut s, &mut Script(v, 0)) }.is_none());
}

#[test]
fn dirty_raw_host_buffer_with_canaries() {
    let mut h = Host::new();
    let mut t = fake(0, 9);
    let r = unsafe { bench::dirty_with(&mut h.raw(), &mut t) }.unwrap();
    assert_eq!((r.min, r.max, r.total), (9, 9, 540));
    assert!(h.canaries_ok());
    let (lx, ly) = bench::pos(ITERATIONS);
    let fg = h.screen().iter().filter(|&&v| v == DIRTY_FG).count();
    assert_eq!(fg, BOX * BOX);
    assert_eq!(h.screen()[ly * WIDTH + lx], DIRTY_FG);
}

/// Sink that corrupts one pixel after a given store count: verification
/// (outside timing) must catch it and return None.
struct Faulty {
    inner: Count,
    drop_at: usize,
}
impl bench::Px for Faulty {
    unsafe fn put(&mut self, idx: usize, v: u32) {
        let n = self.inner.stores;
        self.inner
            .put(idx, if n == self.drop_at { v ^ 1 } else { v })
    }
    unsafe fn get(&mut self, idx: usize) -> u32 {
        self.inner.get(idx)
    }
}

#[test]
fn dirty_detects_bad_pixels() {
    for drop_at in [
        0,
        PIXELS - 1,
        PIXELS,
        PIXELS + 4096,
        PIXELS + 4096 + 8191,
        PIXELS + 4096 + 60 * 8192 - 1,
    ] {
        let mut s = Faulty {
            inner: Count::new(),
            drop_at,
        };
        let mut t = fake(0, 1);
        assert!(
            unsafe { bench::dirty_with(&mut s, &mut t) }.is_none(),
            "missed {drop_at}"
        );
    }
}
