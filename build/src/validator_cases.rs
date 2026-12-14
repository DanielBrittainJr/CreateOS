// Compiled into the Gate 2b executable witness with the proved core ABI.
// Every sample includes a terminal UD2. An old-decoder rejection alone
// would not distinguish a bad fixture from a new instruction.
fn m41() {
    use validator::validate_block as old;
    use validator_v2::validate_block_v2 as new;
    fn denied(b: &[u8]) {
        assert!(
            validator_v2::validate_block_v2(b, 512).is_err(),
            "M41 accepted {b:02x?}"
        );
    }

    for op in [0xb6, 0x88, 0xc6, 0x42, 0x43, 0x4c, 0x4d, 0x4e, 0x4f] {
        let store = matches!(op, 0x88 | 0xc6);
        let cmov = !store && op != 0xb6;
        let (mut mem, mut reg, mut rejected) = (0, 0, 0);
        for rex in 0x40..=0x4f {
            for m in 0..=255u8 {
                let (mode, rm) = (m / 64, m % 8);
                let mut b = vec![rex];
                if !store {
                    b.push(0x0f);
                }
                b.extend([op, m]);
                // SIB without base under mod=0, ordinary extended index/base
                // under mod=1 and mod=2. Supply even the banned RIP displacement.
                if rm == 4 && mode != 3 {
                    b.push(if mode == 0 { 0x25 } else { 0x88 });
                }
                match (mode, rm) {
                    (0, 4 | 5) | (2, _) => b.extend([0x78, 0x56, 0x34, 0x12]),
                    (1, _) => b.push(0x80),
                    _ => {}
                }
                if op == 0xc6 {
                    b.push(0xe7);
                }
                b.extend([0x0f, 0x0b]);
                let forbidden = (mode == 0 && rm == 5)
                    || (store && mode == 3)
                    || (op == 0xc6 && (m / 8) % 8 != 0)
                    || (cmov && rex < 0x48);
                denied(&b[1..]);
                if forbidden {
                    denied(&b);
                    rejected += 1;
                } else {
                    assert!(old(&b, 512).is_err(), "M41 locked accepted {b:02x?}");
                    let r = new(&b, 512).unwrap_or_else(|_| panic!("M41 rejected {b:02x?}"));
                    assert!(r.insn_count == 2 && !r.uses_avx2 && r.byte_len == b.len());
                    if mode == 3 {
                        reg += 1;
                    } else {
                        mem += 1;
                    }
                }
            }
        }
        assert!(mem > 0 && (reg == 0) == store);
        let mut base = vec![0x48];
        if !store {
            base.push(0x0f);
        }
        base.extend([op, 0]);
        if op == 0xc6 {
            base.push(42);
        }
        base.extend([0x0f, 0x0b]);
        assert!(new(&base, 2).is_ok());
        for prefix in [
            0x66, 0x67, 0xf0, 0xf2, 0xf3, 0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65, 0x40, 0x4f,
        ] {
            denied(&[&[prefix][..], &base].concat());
        }
        println!("M41 {op:02x} mem={mem} reg={reg} old rejects all positives, no REX rejected for each, illegal fields={rejected}, 13 extra prefixes rejected");
    }
    denied(&[0xc6, 0xf8, 0x12, 0x0f, 0x0b]);
    for op in [
        0xb7, 0xbe, 0xbf, 0x40, 0x41, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b,
    ] {
        for m in [0, 0xc0] {
            denied(&[0x48, 0x0f, op, m, 0x0f, 0x0b]);
        }
    }
    let b = [0xeb, 0, 0x40, 0xc6, 0, 1, 0x0f, 0x0b];
    assert!(new(&b, 3).is_ok() && new(&b, 2).is_err());
    denied(&[0xeb, 1, 0x40, 0xc6, 0, 1, 0x0f, 0x0b]); // into the opcode
    denied(&[0x40, 0xc6, 0, 0x0f, 0x0b]); // missing immediate
    denied(&[0x40, 0x88, 0]);
    denied(&[0x40, 0x88, 0x04]); // missing SIB
    denied(&[0x48, 0x0f, 0x42, 0x84, 0x24, 0x0f, 0x0b]); // short disp32
    let back = [0x40, 0x88, 0, 0xeb, 0xfb, 0x0f, 0x0b];
    assert!(new(&back, 3).is_ok());
    denied(&[0x40, 0x88, 0, 0xeb, 0xfc, 0x0f, 0x0b]);
    denied(&[0x0f, 0x0b, 0x40, 0x88, 0, 0x0f, 0x0b]);
    let mut limit = [0x40, 0x88, 0].repeat(511);
    limit.extend([0x0f, 0x0b]);
    assert!(new(&limit, 512).is_ok() && new(&limit, 513).is_err());
    limit.insert(0, 0x90);
    denied(&limit);
    let mut full = [0x40, 0x88, 0x84, 0x24, 0, 0, 0, 0].repeat(509);
    full.extend([
        0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x0f, 0x0b,
    ]);
    // 509*8+20+2=4094. A SIB+disp32 C6 and MOVZX add one byte each.
    full.splice(
        0..16,
        [
            0x40, 0xc6, 0x84, 0x24, 0, 0, 0, 0, 1, 0x40, 0x0f, 0xb6, 0x84, 0x24, 0, 0, 0, 0,
        ],
    );
    assert_eq!(full.len(), 4096);
    assert!(new(&full, 512).is_ok());
    full.splice(0..9, [0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0]);
    assert!(matches!(
        new(&full, 512),
        Err(validator::ValidateErr::TooLarge)
    ));
    let mut slot = validator_v2::LiveSwapSlotV2::new();
    assert!(old(&WIDE, 512).is_err() && slot.try_admit_and_swap(&WIDE, 512, false).is_ok());
    let prior = slot;
    for rejected in [
        &[0x40, 0x88, 0xc0, 0x0f, 0x0b][..],
        &[0xc5, 0xf8, 0x77, 0x40, 0x88, 0, 0x0f, 0x0b],
    ] {
        assert!(slot.try_admit_and_swap(rejected, 512, false).is_err() && slot == prior);
    }
    println!("M41 XABORT, B7/BE/BF, unlisted CMOV, alignment, UD2, bounds and slot rollback PASS");
}

// Encode the logical fields only. Reading Rust struct padding would not be sound.
fn report_bytes(r: validator::BlockReport) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend(r.byte_len.to_le_bytes());
    out.extend(r.insn_count.to_le_bytes());
    out.push(r.uses_avx2 as u8);
    out.extend(r.digest.to_le_bytes());
    for w in r.sha256.words {
        out.extend(w.to_be_bytes());
    }
    out
}

fn m42() {
    for &(name, b) in LEGACY {
        let a =
            validator::validate_block(b, 512).unwrap_or_else(|_| panic!("bad M42 input {name}"));
        let z =
            validator_v2::validate_block_v2(b, 512).unwrap_or_else(|_| panic!("M42 lost {name}"));
        assert!(
            a == z && report_bytes(a) == report_bytes(z),
            "M42 report differs {name}"
        );
        let altered = validator::BlockReport {
            insn_count: z.insn_count + 1,
            ..z
        };
        assert!(a != altered && report_bytes(a) != report_bytes(altered));
        println!(
            "M42 {name} len={} insns={} equal, changed count rejected",
            a.byte_len, a.insn_count
        );
    }
    println!("M42 {0}/{0} reports PASS", LEGACY.len());
}
