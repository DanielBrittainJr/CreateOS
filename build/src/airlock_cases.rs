//! Linked against the actual no_std proof artifacts.
use airlock_pack::*;
use huge_pool::{ChunkState::*, ExclusionTable, HugePool, PoolZone::*};

fn put(b: &mut [u8; 64], off: usize, x: u32) {
    b[off..off + 4].copy_from_slice(&x.to_le_bytes());
}
fn set64(b: &mut [u8; 64], off: usize, x: u64) {
    b[off..off + 8].copy_from_slice(&x.to_le_bytes());
}

pub fn check() {
    let mut b = [0u8; 64];
    b[..10].copy_from_slice(b"CREATEOS12");
    b[10] = 1;
    for (off, x) in [(12, 1024), (16, 69632), (24, 3840), (28, 2160), (32, 1)] {
        put(&mut b, off, x);
    }
    assert!(PackHeader::parse(&b).is_some());
    for (off, x) in [
        (0, 0),
        (10, 2),
        (12, 0),
        (12, 1025),
        (16, 65536),
        (16, 69633),
        (24, 0),
        (24, 3841),
        (28, 0),
        (28, 2161),
        (32, 0),
    ] {
        let mut bad = b;
        put(&mut bad, off, x);
        assert!(PackHeader::parse(&bad).is_none());
    }
    set64(&mut b, 16, 4294971392);
    assert!(PackHeader::parse(&b).is_none());
    set64(&mut b, 16, 4294967296);
    let h = PackHeader::parse(&b).unwrap();
    let mut tile = [0u8; 64];
    for (off, x) in [(0, 69632), (8, 16), (12, 3), (16, 1), (20, 1), (32, 1)] {
        put(&mut tile, off, x);
    }
    assert!(validate_tile_entry(&h, &tile, 69632).is_some());
    assert!(validate_tile_entry(&h, &tile, 69633).is_none());
    for (off, x) in [
        (0, 65536),
        (0, 69633),
        (8, 0),
        (8, 15),
        (8, 2097153),
        (12, 4),
        (12, 0),
        (16, 0),
        (20, 0),
        (16, 3841),
        (20, 2161),
        (24, 1),
        (28, 1),
        (32, 0),
    ] {
        let mut bad = tile;
        put(&mut bad, off, x);
        assert!(validate_tile_entry(&h, &bad, 0).is_none());
    }
    for (kind, w, hgt, size) in [(1, 960, 540, 1036800), (2, 1024, 512, 2097152)] {
        let mut t = tile;
        for (off, x) in [(8, size), (12, kind), (16, w), (20, hgt)] {
            put(&mut t, off, x);
        }
        assert!(validate_tile_entry(&h, &t, 0).is_some());
        put(&mut t, 8, size - 1);
        assert!(validate_tile_entry(&h, &t, 0).is_none());
    }
    let mut cfg = [0u8; 64];
    cfg[..10].copy_from_slice(b"CR12CFG001");
    cfg[10] = 1;
    set64(&mut cfg, 16, 4096);
    set64(&mut cfg, 24, 8192);
    assert!(Step12Cfg::parse(&cfg).is_none());
    cfg[63] = 1;
    let c = Step12Cfg::parse(&cfg).unwrap();
    assert_eq!(validate_cfg_lba(&c, 4096, 3), Some((1, 3)));
    assert_eq!(validate_cfg_lba(&c, 512, 24), Some((8, 24)));
    assert!(validate_cfg_lba(&c, 0, 24).is_none() && validate_cfg_lba(&c, 512, 23).is_none());
    for (start, len) in [(1, 4096), (0, 4097), (0, 0), (u64::MAX - 4095, 4096)] {
        let bad = Step12Cfg {
            byte_offset: start,
            pack_bytes: len,
            ..c
        };
        assert!(validate_cfg_lba(&bad, 4096, u64::MAX).is_none());
    }
    assert_eq!(read_address(4096, 8192, 4096, 4096), Some(8192));
    assert_eq!(read_address(4096, 8192, 4096, 4097), None);
    assert_eq!(read_address(u64::MAX - 15, 16, 0, 16), None);

    let mut pool = HugePool::EMPTY;
    assert!(pool.init_in_place(0x1000000, ExclusionTable::new()));
    assert!(pool.register(0x200000, DmaStaging) && pool.register(0x400000, ProtectedPool));
    // Known SHA-256 of "abc". Use a 1x1 RGB565 record with one padding byte.
    put(&mut tile, 8, 3);
    put(&mut tile, 12, 1);
    for (i, word) in [
        0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61,
        0xf20015ad,
    ]
    .into_iter()
    .enumerate()
    {
        put(&mut tile, 32 + 4 * i, word);
    }
    let t = validate_tile_entry(&h, &tile, 0).unwrap();
    for msg in [b"".as_slice(), b"ab", b"abd", b"abc"] {
        assert!(pool.begin_check(1));
        let mut session = AirlockSession::new(t, 1).unwrap();
        assert!(!session.feed_step(b"abcd"));
        for part in msg.chunks(2) {
            assert!(session.feed_step(part));
        }
        let pass = msg == b"abc";
        assert_eq!(session.finish_and_publish(&mut pool), Some(pass));
        if pass {
            assert!(matches!(
                pool.inspect(1).unwrap().2,
                PublishedRO {
                    pins: 0,
                    valid_bytes: 3,
                    ..
                }
            ));
            assert!(pool.begin_reclaim(1));
        } else {
            assert!(pool.pin(1).is_none());
        }
        assert!(matches!(
            pool.inspect(1).unwrap().2,
            Scrubbing { done_4k: 0 }
        ));
        for _ in 0..32 {
            assert!(pool.step_scrub(1, 16).is_some());
        }
    }
    let mut wrong = AirlockSession::new(t, 0).unwrap();
    assert!(wrong.feed_step(b"abc"));
    assert_eq!(wrong.finish_and_publish(&mut pool), None);
    assert!(matches!(pool.inspect(0).unwrap().2, Free));
    let mut big = AirlockSession::new(
        TileEntry {
            byte_len: 2097152,
            ..t
        },
        1,
    )
    .unwrap();
    let data = vec![0u8; 65537];
    assert!(!big.feed_step(&data));
    for _ in 0..32 {
        assert!(big.feed_step(&data[..65536]));
    }
    assert!(!big.feed_step(&[0]));
    println!("PASS Airlock wire bounds, 512/4096, exact pixel budgets, wrong zone, short/corrupt digest scrub, 64KiB and 2MiB limits");
}
