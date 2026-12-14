//! Host witness linked to the kernel's proved huge_pool artifact.
use huge_pool::{ChunkState::*, ExclusionTable, HugePool, PhysRange, PoolZone::*};
use std::sync::Mutex;

static A: Mutex<HugePool> = Mutex::new(HugePool::EMPTY);
static B: Mutex<HugePool> = Mutex::new(HugePool::EMPTY);
const PAGE: u64 = 2 * 1024 * 1024;
const END: u64 = 36 << 30;

fn scrub(p: &mut HugePool, i: usize, base: u64) {
    assert!(p.step_scrub(i, 0).is_none());
    assert_eq!(p.step_scrub(i, 1), Some((base, 1)));
    // 1 + 31*16 + 15. The penultimate call must still leave a pending scrub.
    for j in 0..31 {
        assert_eq!(
            p.step_scrub(i, u16::MAX),
            Some((base + (1 + j * 16) * 4096, 16))
        );
    }
    assert!(matches!(
        p.inspect(i).unwrap().2,
        Scrubbing { done_4k: 497 }
    ));
    assert_eq!(p.step_scrub(i, 16), Some((base + 497 * 4096, 15)));
    assert!(matches!(p.inspect(i).unwrap().2, Free));
    assert!(p.step_scrub(i, 16).is_none());
}

mod airlock_cases;
mod nvme_cases;
fn main() {
    airlock_cases::check();
    nvme_cases::check();
    let mut p = A.lock().unwrap();
    let mut other = B.lock().unwrap();
    let mut ex = ExclusionTable::new();
    for (base, len) in [(0, 0), (u64::MAX, 2), (1 << 39, 1)] {
        assert!(!ex.add_exclusion(PhysRange { base, len }));
    }
    assert!(ex.add_exclusion(PhysRange {
        base: (1 << 39) - 1,
        len: 1
    }));
    for j in 0..22 {
        assert!(ex.add_exclusion(PhysRange {
            base: j * 4096,
            len: 4096
        }));
    }
    assert!(ex.add_exclusion(PhysRange {
        base: 2 * PAGE - 1,
        len: 1
    }));
    assert!(!ex.add_exclusion(PhysRange {
        base: 2 * PAGE,
        len: 1
    }));
    assert!(!p.register(2 * PAGE, ProtectedPool));
    assert!(!p.init_in_place(END + 1, ExclusionTable::new()));
    assert!(p.init_in_place(END, ex));
    assert!(!p.init_in_place(END, ExclusionTable::new()));
    for bad in [0, PAGE - 1, PAGE, 2 * PAGE + 1, END, u64::MAX - 0x1fffff] {
        assert!(!p.register(bad, DmaStaging));
    }
    assert!(p.register(2 * PAGE, DmaStaging));
    assert!(!p.register(2 * PAGE, ProtectedPool));
    assert!(p.register(3 * PAGE, DmaStaging));
    assert!(p.register(END - PAGE, ProtectedPool));
    assert!(!p.begin_check(0) && !p.grant(2, 1));
    assert!(p.grant(0, 7) && !p.grant(1, 7) && !p.publish_builtin(0));
    assert!(p.retire(0) && p.grant(1, 7));
    scrub(&mut p, 0, 2 * PAGE);
    assert!(p.retire(1));
    scrub(&mut p, 1, 3 * PAGE);
    assert!(p.begin_check(2) && !p.publish_builtin(2));
    assert!(!p.advance_check(2, PAGE as u32 + 1));
    assert!(p.advance_check(2, 100) && !p.advance_check(2, 99));
    assert!(p.retire(2));
    scrub(&mut p, 2, END - PAGE);

    // Same index, generation and pin count in two different pools.
    assert!(other.init_in_place(END, ExclusionTable::new()));
    for j in 4..7 {
        assert!(other.register(j * PAGE, ProtectedPool));
    }
    for a in [&mut *p, &mut *other] {
        assert!(a.begin_check(2) && a.advance_check(2, PAGE as u32) && a.publish_builtin(2));
    }
    let keep = other.pin(2).unwrap();
    let pin = p.pin(2).unwrap();
    assert!(other.pinned_range(&pin).is_none());
    let pin = other.unpin(pin).err().unwrap();
    assert!(!other.begin_reclaim(2) && other.unpin(keep).is_ok());
    assert!(
        p.pinned_range(&pin).unwrap()
            == PhysRange {
                base: END - PAGE,
                len: PAGE
            }
    );
    let pins: Vec<_> = (1..64).map(|_| p.pin(2).unwrap()).collect();
    assert!(p.pin(2).is_none());
    for h in pins {
        assert!(p.unpin(h).is_ok());
    }
    assert!(!p.begin_reclaim(2) && p.unpin(pin).is_ok());
    assert!(p.begin_reclaim(2) && p.pin(2).is_none());
    scrub(&mut p, 2, END - PAGE);
    assert!(p.begin_check(2) && p.advance_check(2, 1) && p.publish_builtin(2));
    assert!(matches!(
        p.inspect(2).unwrap().2,
        PublishedRO {
            gen: 2,
            pins: 0,
            valid_bytes: 1
        }
    ));
    for j in 4..257 {
        assert!(p.register(j * PAGE, ProtectedPool));
    }
    assert!(!p.register(257 * PAGE, ProtectedPool) && p.inspect(256).is_none());
    println!("PASS HugePool runtime: 24 exclusions, 256 chunks, 64 pins, boundary/alias, foreign pin, slot collision, abort, reclaim, exact scrub, republish");
}
