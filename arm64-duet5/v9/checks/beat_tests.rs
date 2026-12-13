// Host tests for src/beat.rs (incremental SHA-256 + double-buffered beat publisher).
// rustc --edition 2021 --test -O checks/beat_tests.rs -o work/vm-beat-test.exe
// Golden 360-frame digests were computed independently with Python hashlib.

#[path = "../src/beat.rs"]
#[allow(dead_code)]
mod beat;

use beat::{Publisher, Sha256, Snapshot, COLS, LAST_FRAME, ROWS};

fn hex(d: &[u8; 32]) -> String {
    d.iter().map(|b| format!("{:02x}", b)).collect()
}

fn sha(data: &[u8]) -> [u8; 32] {
    let mut s = Sha256::new();
    s.update(data);
    s.finish()
}

#[test]
fn sha256_fips_vectors() {
    assert_eq!(
        hex(&sha(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(&sha(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        hex(&sha(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
        )),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        hex(&sha(
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
        )),
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
    );
    let mut s = Sha256::new();
    let chunk = [b'a'; 1000];
    for _ in 0..1000 {
        s.update(&chunk);
    }
    assert_eq!(
        hex(&s.finish()),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

#[test]
fn sha256_incremental_matches_one_shot_at_every_split() {
    // Lengths around every padding boundary (55/56/63/64/119/120/128...).
    let data: Vec<u8> = (0..300u32).map(|i| (i * 131 + 7) as u8).collect();
    for len in 0..=200usize {
        let whole = sha(&data[..len]);
        for split in 0..=len {
            let mut s = Sha256::new();
            s.update(&data[..split]);
            s.update(&[]);
            s.update(&data[split..len]);
            assert_eq!(s.finish(), whole, "len {} split {}", len, split);
        }
        // byte at a time
        let mut s = Sha256::new();
        for b in &data[..len] {
            s.update(core::slice::from_ref(b));
        }
        assert_eq!(s.finish(), whole);
    }
}

#[test]
fn sha256_finish_does_not_disturb_running_state() {
    let mut s = Sha256::new();
    s.update(b"ab");
    let mid = s.finish();
    assert_eq!(mid, sha(b"ab"));
    s.update(b"c");
    assert_eq!(s.finish(), sha(b"abc"));
}

fn cand(f: u64, c: usize, r: usize) -> i64 {
    let mut v = ((f as i64) << 20) ^ ((c as i64) << 8) ^ (r as i64);
    if (f as usize + r) % 3 == 0 {
        v = -v - 12345;
    }
    v
}

fn frame(f: u64) -> Snapshot {
    let mut s = [[0i64; ROWS]; COLS];
    for c in 0..COLS {
        for r in 0..ROWS {
            s[c][r] = cand(f, c, r);
        }
    }
    s
}

fn masked(mut s: Snapshot, width: usize) -> Snapshot {
    for c in width..COLS {
        s[c] = [0; ROWS];
    }
    s
}

fn initial() -> Snapshot {
    let mut s = [[0i64; ROWS]; COLS];
    for c in 0..COLS {
        for r in 0..ROWS {
            s[c][r] = (c * 8 + r) as i64 * 65536 - 7;
        }
    }
    s
}

type State = (Snapshot, u64, u64, [u8; 32]);

fn state(p: &Publisher) -> State {
    (*p.active(), p.version(), p.cursor(), p.digest())
}

fn fresh(width: usize) -> Publisher {
    let mut p = Publisher::empty();
    p.reset(initial(), width);
    p
}

fn dirty() -> Snapshot {
    [[0x7eadbeef_0000_0000; ROWS]; COLS]
}

#[test]
fn instance_is_small() {
    let n = core::mem::size_of::<Publisher>();
    assert!(n <= 4096, "{} bytes", n);
    assert!(n <= 1024, "{} bytes", n);
}

#[test]
fn empty_is_inert_and_zero() {
    let mut p = Publisher::empty();
    assert_eq!((p.version(), p.cursor(), p.width()), (0, 0, 0));
    assert_eq!(*p.active(), [[0; ROWS]; COLS]);
    assert_eq!(p.digest(), sha(b""));
    assert!(!p.attempt(1, frame(1), false, true, true));
    assert_eq!((p.version(), p.cursor()), (0, 0));
}

#[test]
fn reset_masks_and_bad_width_is_inert() {
    let p = fresh(3);
    assert_eq!(*p.active(), masked(initial(), 3));
    assert_eq!((p.version(), p.cursor(), p.width()), (0, 0, 3));
    for w in [0usize, 5, usize::MAX] {
        let mut p = fresh(w);
        assert_eq!(p.width(), 0);
        assert!(!p.attempt(1, frame(1), false, true, true));
        assert_eq!((p.version(), p.cursor()), (0, 0));
    }
}

fn run_full(width: usize) -> Publisher {
    let mut p = fresh(width);
    let mut manual = Sha256::new();
    for f in 1..=LAST_FRAME {
        assert!(p.attempt(f, frame(f), false, true, true), "frame {}", f);
        assert_eq!((p.version(), p.cursor()), (f, f));
        assert_eq!(*p.active(), masked(frame(f), width));
        for c in 0..width {
            for r in 0..ROWS {
                manual.update(&cand(f, c, r).to_le_bytes());
            }
        }
        assert_eq!(p.digest(), manual.finish());
    }
    p
}

#[test]
fn full_run_width4_matches_hashlib_golden() {
    let mut p = run_full(4);
    assert_eq!(
        hex(&p.digest()),
        "0cf107eab6f047c2062b16f80f6ae2d71b7407cbe5d227f2bcfa3d18cb0eb7a8"
    );
    let before = state(&p);
    for f in [LAST_FRAME, LAST_FRAME + 1, 1, 0] {
        assert!(!p.attempt(f, frame(f), false, true, true));
    }
    assert_eq!(state(&p), before);
}

#[test]
fn full_run_width3_has_no_padding_column() {
    let p = run_full(3);
    assert_eq!(
        hex(&p.digest()),
        "d58bae233e56340ca43f5d037c06e95ec035d7511ba0cb8796c10ae5890c282d"
    );
    // garbage in column 3 is neither published nor hashed
    let mut q = fresh(3);
    for f in 1..=10 {
        let mut s = frame(f);
        s[3] = [-1; ROWS];
        assert!(q.attempt(f, s, false, true, true));
        assert_eq!(q.active()[3], [0; ROWS]);
    }
    assert_eq!(
        hex(&q.digest()),
        "10f4434a76d80a5a2d6e4380a606e64e901d05fdd5c7611f57c7baf421f23fb3"
    );
}

#[test]
fn wrong_frames_change_nothing() {
    let mut p = fresh(4);
    for f in 1..=5 {
        assert!(p.attempt(f, frame(f), false, true, true));
    }
    let before = state(&p);
    for f in [0u64, 1, 4, 5, 7, 100, 360, 361, u64::MAX] {
        assert!(!p.attempt(f, dirty(), false, true, true), "frame {}", f);
        assert_eq!(state(&p), before);
    }
    assert_eq!(p.withheld(), 0);
    assert!(p.attempt(6, frame(6), false, true, true));
}

#[test]
fn fuel_dirty_candidate_is_withheld_then_retry_commits() {
    let mut p = fresh(4);
    assert!(p.attempt(1, frame(1), false, true, true));
    let before = state(&p);
    assert!(!p.attempt(2, dirty(), true, true, true));
    assert_eq!(state(&p), before);
    assert_eq!(p.withheld(), 1);
    // the dirty candidate must not leak in through the inactive slot either
    assert!(p.attempt(2, frame(2), false, true, true));
    assert_eq!(*p.active(), frame(2));
    assert_eq!((p.version(), p.cursor()), (2, 2));
}

#[test]
fn out_of_bounds_and_bad_output_are_withheld() {
    let mut p = fresh(3);
    let before = state(&p);
    assert!(!p.attempt(1, dirty(), false, false, true)); // invalid region (e.g. region 16)
    assert!(!p.attempt(1, dirty(), false, true, false)); // bad exported output
    assert_eq!(state(&p), before);
    assert_eq!(p.withheld(), 2);
    assert!(p.attempt(1, frame(1), false, true, true));
}

#[test]
fn only_the_clean_flag_combination_publishes() {
    for bits in 0..8u8 {
        let (fuel, regions, outputs) = (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0);
        let mut p = fresh(4);
        let before = state(&p);
        let ok = p.attempt(1, frame(1), fuel, regions, outputs);
        assert_eq!(ok, !fuel && regions && outputs, "bits {}", bits);
        if !ok {
            assert_eq!(state(&p), before);
        }
    }
}

#[test]
fn withheld_frames_do_not_enter_the_digest() {
    let mut a = fresh(4);
    let mut b = fresh(4);
    for f in 1..=20 {
        if f % 3 == 0 {
            assert!(!a.attempt(f, dirty(), true, true, true));
            assert!(!a.attempt(f, dirty(), false, false, true));
        }
        assert!(a.attempt(f, frame(f), false, true, true));
        assert!(b.attempt(f, frame(f), false, true, true));
    }
    assert_eq!(state(&a), state(&b));
    assert_eq!(a.withheld(), 12);
}

#[test]
fn reset_restarts_everything() {
    let mut p = run_full(4);
    p.reset(initial(), 3);
    assert_eq!((p.version(), p.cursor(), p.withheld()), (0, 0, 0));
    assert_eq!(p.digest(), sha(b""));
    assert_eq!(*p.active(), masked(initial(), 3));
    assert!(!p.attempt(361, frame(1), false, true, true));
    assert!(p.attempt(1, frame(1), false, true, true));
}
