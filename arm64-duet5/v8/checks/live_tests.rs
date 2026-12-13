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
fn live_capabilities_require_exact_ipc_role_slot_and_payload() {
    let token = 0x0000_002a_0000_5a70;
    assert_eq!(permit(0, 1, 42, 6, 42, 6, token), Post);
    assert_eq!(permit(6, 2, 403, 6, 42, 7, 0), Consume);
    assert_eq!(permit(0, 2, 403, 0, 42, 7, 0), Consume);
    for cpu in 0..8 {
        for id in 0..=2 {
            for grant in [0, 41, 42, 43, 361, 402, 403, 404] {
                assert_eq!(
                    permit(cpu, id, grant, 6, 42, 6, token) == Post,
                    cpu == 0 && id == 1 && grant == 42
                );
                assert_eq!(
                    permit(cpu, id, grant, 6, 42, 7, 0) == Consume,
                    cpu == 6 && id == 2 && grant == 403
                );
                assert_eq!(permit(cpu, id, grant, 6, 42, 6, token ^ 1), Deny);
                assert_eq!(permit(cpu, id, grant, 6, 42, 7, 1), Deny);
                assert_eq!(permit(cpu, id, grant, 6, 42, 1, 0), Deny);
            }
        }
    }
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
