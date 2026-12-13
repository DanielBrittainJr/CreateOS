#[path = "../src/live.rs"]
mod live;
use live::{Call::*, *};
#[test]
fn fresh_sgi_only() {
    assert_eq!(receiver(1), 0);
    assert_eq!(receiver(15), 1);
    assert_eq!(receiver(255), 6);
    assert_eq!(receiver(0x81), 7);
    for f in 1..=360 {
        assert!(ticket(6, 6, f, f - 1));
        assert!(!ticket(6, 6, f, f));
        assert!(!ticket(1, 6, f, f - 1));
        assert!(!ticket(0, 0, f, f - 1));
        if f > 1 {
            assert!(!ticket(6, 6, f, f - 2))
        }
    }
    assert!(!ticket(6, 6, 361, 360));
    assert!(!ticket(6, 6, 0, u64::MAX));
}
#[test]
fn exact_role_sequence_frame_and_tag() {
    for f in [1, 42, 360] {
        for (peer, cpu, root, grant) in [
            (6, 0, 1, f),
            (6, 6, 2, WHO + f),
            (1, 1, 2, WHO + f),
            (0, 0, 2, WHO + f),
        ] {
            assert_eq!(permit(cpu, root, grant, peer, f, 9, f), Begin);
            assert_eq!(permit(cpu, root, grant + COMMIT, peer, f, 10, f), Commit);
            for (n, phase) in [(9, grant), (10, grant + COMMIT)] {
                for bad in [0, phase - 1, phase + 1] {
                    assert_eq!(permit(cpu, root, bad, peer, f, n, f), Deny);
                }
                assert_eq!(permit(cpu, root, phase, peer, f, n, f + 1), Deny);
                assert_eq!(permit(cpu, 3 - root, phase, peer, f, n, f), Deny);
                assert_eq!(permit(7, root, phase, peer, f, n, f), Deny);
                assert_eq!(permit(cpu, root, phase, peer, f, 19 - n, f), Deny);
            }
        }
    }
    assert_eq!(payload(42), 0x0000_002a_0000_5a70);
}
#[test]
fn no_control_capability_after_display_start() {
    assert_eq!(permit(0, 1, CONTROL, 0, 0, 9, 1), Begin);
    assert_eq!(permit(0, 1, CONTROL + COMMIT, 0, 0, 10, 1), Commit);
    assert_eq!(permit(0, 1, CONTROL, 0, 1, 9, 1), Deny);
    assert_eq!(permit(1, 2, CONTROL, 1, 0, 9, 1), Deny);
}
#[test]
fn no_replay_identity_capability() {
    for i in 0..8 {
        let id = i % 2 + 1;
        assert_eq!(permit(i, id, WHO, 0, 0, 8, 0), Identify);
        assert_eq!(permit(i, id, 0, 0, 0, 8, 0), Deny);
        assert_eq!(permit(i, 3 - id, WHO, 0, 0, 8, 0), Deny);
        assert_eq!(permit(i, id, WHO, 0, 0, 8, 1), Deny);
    }
    assert_eq!(permit(8, 1, WHO, 0, 0, 8, 0), Deny);
}
