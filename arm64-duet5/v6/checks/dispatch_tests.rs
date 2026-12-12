// Real release/acquire code, mock pixels. Exercise sparse teams and stale acknowledgements.
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
static CLOCK: AtomicU64 = AtomicU64::new(0);
fn read_cntpct_el0() -> u64 {
    CLOCK.fetch_add(1, Relaxed)
}
#[derive(Default)]
struct LogBuf(Vec<(Vec<u8>, u64)>);
impl LogBuf {
    fn value(&mut self, s: &[u8], v: u64) {
        self.0.push((s.to_vec(), v));
    }
}
mod anim {
    use super::*;
    pub const FB: usize = 0xfd617000;
    pub const MOCK: usize = 0x44000000;
    pub static LAST: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];
    pub unsafe fn fill(_: usize, i: usize, m: u32) -> bool {
        m & (1 << i) != 0
    }
    pub unsafe fn verify_fill(_: usize, _: u32) -> bool {
        true
    }
    pub unsafe fn step(_: usize, n: u32, i: usize, m: u32) -> bool {
        assert_ne!(m & (1 << i), 0);
        assert_eq!(LAST[i].swap(n as u64, Relaxed) + 1, n as u64);
        true
    }
}
#[path = "../src/dispatch.rs"]
mod dispatch;
#[test]
fn sparse_generation_barrier_and_stalled_worker() {
    let mut log = LogBuf::default();
    let quit = AtomicBool::new(false);
    let mut t = dispatch::Team::new(anim::MOCK, 0xa5, 62_500_000);
    std::thread::scope(|s| {
        for slot in 1..8 {
            let q = &quit;
            s.spawn(move || {
                while !q.load(Relaxed) {
                    dispatch::poll(slot);
                    std::thread::yield_now();
                }
            });
        }
        let ok = t.benchmark(&mut log) && !t.frame(2) && (1..=360).all(|n| t.frame(n));
        quit.store(true, Relaxed);
        assert!(ok && t.report(&mut log));
    });
    assert_eq!(
        anim::LAST.each_ref().map(|a| a.load(Relaxed)),
        [360, 0, 360, 0, 0, 360, 0, 360]
    );
    assert!(log.0.contains(&(b"anim_lane_updates".to_vec(), 1440)));
    // No worker now. A stale completion must never satisfy a different command.
    for a in &anim::LAST {
        a.store(0, Relaxed)
    }
    let mut bad = dispatch::Team::new(anim::FB, 3, 100);
    assert!(!bad.frame(1));
    assert!(!bad.frame(1));
    assert_eq!(bad.frames, 0);
    for mask in [0, 2, 0x101] {
        assert!(!dispatch::Team::new(anim::FB, mask, 100).frame(1))
    }
}
