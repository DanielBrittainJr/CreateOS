//! Host exercises the same verified encoders, queue transitions and MMIO
//! allow-list as the HAL. Expected offsets are computed independently.
use huge_pool::PhysRange;
use nvme_ro::*;

pub fn check() {
    for stride in 0..=15 {
        for off in 0..=0x4000u64 {
            let legal = matches!(off, 0x14 | 0x24 | 0x28 | 0x30)
                || (stride <= 9 && (0..4u64).any(|n| off == 4096 + n * (4u64 << stride)));
            assert_eq!(is_allowed_mmio_write_offset(off, stride), legal);
        }
        assert!(!is_allowed_mmio_write_offset(0x20, stride));
    }
    assert!(!audit_advance(64, 1));
    for old in 0..64 {
        assert!(audit_advance(old, (old + 1) % 64));
        assert!(!audit_advance(old, (old + 2) % 64));
    }
    let slab = PhysRange {
        base: 0x800000,
        len: CHUNK,
    };
    let dma = PhysRange {
        base: slab.base + CHUNK,
        len: CHUNK,
    };
    let lists = PhysRange {
        base: slab.base + 4 * 4096,
        len: 65536,
    };
    let protected = slab.base + 5 * CHUNK;
    let cmd = |cid, p, n| build_read_cmd(cid, 1, 8192, 4096, 512, 0, n, p, dma, slab, lists.base);
    assert!(cmd(0, dma.base, 0).is_none() && cmd(0, dma.base, 513).is_none());
    assert!(cmd(0, dma.base + CHUNK - 4096, 2).is_none());
    assert!(cmd(0, protected, 1).is_none());
    for n in [1, 2, 3, 511, 512] {
        let (read, pages) = cmd(0, dma.base, n).unwrap();
        assert_eq!(pages, n);
        let mut w = *read.words();
        assert!(audit_io_sqe(&w, dma, lists) && audit_io_for_lba(&w, dma, lists, 4096));
        assert_eq!(w[12], n as u32 - 1);
        assert_eq!(
            w[8] as u64,
            match n {
                1 => 0,
                2 => dma.base + 4096,
                _ => lists.base,
            }
        );
        if n > 2 {
            for k in 0..n - 1 {
                assert_eq!(
                    prp_list_entry(dma.base, n, k),
                    Some(dma.base + 4096 * (k as u64 + 1))
                );
            }
            assert_eq!(prp_list_entry(dma.base, n, n - 1), None);
        }
        w[6] = protected as u32;
        assert!(!audit_io_sqe(&w, dma, lists));
        w[6] = dma.base as u32;
        w[8] = protected as u32;
        assert!(!audit_io_sqe(&w, dma, lists));
    }
    for op in [
        AdminCommand::IdentifyController,
        AdminCommand::IdentifyNamespace,
        AdminCommand::SmartHealth,
        AdminCommand::CreateIoCq,
        AdminCommand::CreateIoSq,
    ] {
        let mut w = *AdminSqe::new(0, op, slab).unwrap().words();
        assert!(audit_admin_sqe(&w, slab, slab.base + 81920));
        assert!(!audit_io_sqe(&w, dma, lists));
        w[15] = 1;
        assert!(!audit_admin_sqe(&w, slab, slab.base + 81920));
    }
    let mut q = IoRing::new(4).unwrap();
    let (read, _) = cmd(0, dma.base, 1).unwrap();
    for i in 0..130u32 {
        let slot = i % 64;
        let phase = if (i / 64) % 2 == 0 { 65536 } else { 0 };
        let dw2 = 65536 + (slot + 1) % 64;
        assert_eq!(q.submit_io(&read), Some(slot as u16));
        assert!(q.submit_io(&read).is_none());
        assert!(matches!(q.complete(0, dw2, phase ^ 65536), CqeStep::Empty));
        assert!(matches!(
            q.complete(0, dw2, phase | 4),
            CqeStep::ProtocolFault
        ));
        assert!(matches!(
            q.complete(0, 65536 + 64, phase),
            CqeStep::ProtocolFault
        ));
        assert!(matches!(
            q.complete(0, dw2, phase),
            CqeStep::Complete {
                cid: 0,
                status: 0,
                ..
            }
        ));
    }
    for (bus, dev, f) in [(0, 0, 0), (0, 2, 0), (0, 31, 0), (1, 32, 0), (1, 4, 8)] {
        assert!(vtd_nvme::NvmeBdf::new(bus, dev, f).is_none());
    }
    assert!(vtd_nvme::NvmeBdf::new(0, 4, 0).is_some());
    assert_eq!(compute_shutdown_timeout_ms(5_000_001), 5001);
    assert_eq!(compute_shutdown_timeout_ms(u32::MAX), 4294968);
    let mut h = sha256_stream::Sha256Hasher::new();
    let buf = vec![b'a'; 65537];
    assert!(!h.update_chunk(&buf));
    for _ in 0..256 {
        assert!(h.update_chunk(&buf[..65536]));
    }
    assert!(!h.update_chunk(b"a"));
    assert_eq!(
        h.finalize().words,
        [
            0x5b6ff2e1, 0x9d0da0fe, 0x32306101, 0x8fc38139, 0x3492884e, 0x74af8296, 0xc81ab9cb,
            0x2694783a
        ]
    );
    println!("PASS [C7] +2 tail rejected at all 64 slots, NSSR 0x20 rejected, ProtectedPool PRP1/PRP2 rejected, phase wrap and invalid completions checked, 16 MiB SHA bound");
}
