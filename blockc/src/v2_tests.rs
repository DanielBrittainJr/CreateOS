//! Live differential tests of the one-operation DOM_V1L leaf ABI.
use block_emit_v2_ops::{branch_control, emit_v2, s1, s1_witness, Verdict};
use block_ir_v2::{
    eval_program_v2, BinOpV1 as Bin, CmpOp, LayoutV2, OpV1, OpV2, RedOp, UnOpV1 as Un,
};
use std::mem::{offset_of, size_of};

const ROWS: usize = 4096;
const HOSTILE: [i64; 6] = [-1, 256, 4096, 4608, -513, i64::MIN];
const EDGES: [i64; 16] = [
    i64::MIN,
    i64::MAX,
    -1,
    0,
    1,
    -2,
    32,
    63,
    64,
    65,
    -63,
    -64,
    0x7fff_ffff_ffff_0001,
    -65535,
    65536,
    0x7f70_0f80_009c_92ff,
];
const RED: [RedOp; 7] = [
    RedOp::Add,
    RedOp::Mul,
    RedOp::MinS,
    RedOp::MaxS,
    RedOp::And,
    RedOp::Or,
    RedOp::Xor,
];
const BIN: [Bin; 21] = [
    Bin::Add,
    Bin::Sub,
    Bin::Mul,
    Bin::And,
    Bin::Or,
    Bin::Xor,
    Bin::LtS,
    Bin::LeS,
    Bin::LtU,
    Bin::Eq,
    Bin::Ne,
    Bin::MinS,
    Bin::MaxS,
    Bin::Shl,
    Bin::ShrS,
    Bin::ShrU,
    Bin::DivS,
    Bin::DivU,
    Bin::RemS,
    Bin::RemU,
    Bin::Q16MulWide,
];

#[repr(C)]
pub(crate) struct AttemptCtxV1L {
    pub(crate) ptrs: [u64; 16],
    pub(crate) scalar: u64,
    pub(crate) lens: [u64; 16],
}

#[derive(Clone, PartialEq)]
#[repr(C, align(4096))]
pub(crate) struct ScalarOutPageV2 {
    pub(crate) export: i64,
    pub(crate) fuel: u64,
    pub(crate) regs: [i64; 32],
    pub(crate) active: [u64; 16],
    pub(crate) reserved: [u64; 462],
}
const _: () = {
    assert!(size_of::<AttemptCtxV1L>() == 264);
    assert!(offset_of!(AttemptCtxV1L, scalar) == 128);
    assert!(offset_of!(AttemptCtxV1L, lens) == 136);
    assert!(size_of::<ScalarOutPageV2>() == 4096);
    assert!(offset_of!(ScalarOutPageV2, fuel) == 8);
    assert!(offset_of!(ScalarOutPageV2, regs) == 16);
    assert!(offset_of!(ScalarOutPageV2, active) == 272);
    assert!(offset_of!(ScalarOutPageV2, reserved) == 400);
};

struct Fixture {
    layout: LayoutV2,
    arena: Vec<i64>,
    regs: [i64; 32],
}
impl Fixture {
    fn new(lens: &[usize]) -> Self {
        let mut region_lens = [0; 16];
        region_lens[..lens.len()].copy_from_slice(lens);
        let layout = LayoutV2 {
            offsets: std::array::from_fn(|r| r * ROWS),
            region_lens,
            ro_mask: 3,
            rw_mask: 0x80fc,
        };
        let arena = (0..ROWS * 16)
            .map(|i| (i as i64 + 17).wrapping_mul(-7046029254386353131))
            .collect();
        Self {
            layout,
            arena,
            regs: std::array::from_fn(|r| EDGES[r % 16]),
        }
    }
    fn r(&mut self, r: usize) -> &mut [i64] {
        &mut self.arena[r * ROWS..(r + 1) * ROWS]
    }
}

#[derive(Default)]
struct Counts {
    programs: usize,
    chunks: usize,
    indexed: usize,
    controls: usize,
    max_bytes: usize,
    max_insns: usize,
}

fn check(
    count: &mut Counts,
    label: &str,
    fixture: &Fixture,
    ops: &[OpV2],
    control: bool,
    forged: bool,
) -> Result<(), String> {
    let l = &fixture.layout;
    let mut arena = fixture.arena.clone();
    let mut spec = crate::v2::SpecBeatV2::new(l, &arena, fixture.regs);
    let mut page = Box::new(ScalarOutPageV2 {
        export: 0x7621,
        fuel: 0,
        regs: fixture.regs,
        active: l.region_lens.map(|x| x as u64),
        reserved: [0x8877_6655_aabb_ccdd; 462],
    });
    if forged {
        // Each op must re-clamp even if a previous chunk damaged a length.
        page.active.fill(u64::MAX);
    }
    let mut expect = page.clone();
    let ctx = AttemptCtxV1L {
        // Empty grants have a NULL base here. A read of element zero is fatal.
        ptrs: std::array::from_fn(|r| {
            if l.region_lens[r] == 0 {
                0
            } else {
                arena.as_mut_ptr().wrapping_add(l.offsets[r]) as u64
            }
        }),
        scalar: std::ptr::from_mut(page.as_mut()) as u64,
        lens: l.region_lens.map(|n| n as u64),
    };
    for (i, &op) in ops.iter().enumerate() {
        let mut reference = fixture.arena.clone();
        let mut regs = fixture.regs;
        let answer = eval_program_v2(&ops[..=i], l, &mut reference, &mut regs);
        if !answer.ok {
            return Err(format!("{label} step {i}: evaluator rejected input"));
        }
        spec.step_ir(op)?;
        spec.compare(label, i, &reference, &regs, answer.active_lens)?;
        expect.regs = regs;
        if forged {
            if let OpV2::Compact { dst, .. } = op {
                expect.active[dst as usize] = answer.active_lens[dst as usize] as u64;
            }
        } else {
            expect.active = answer.active_lens.map(|x| x as u64);
        }
        let export = if control || i % 3 == 1 {
            None
        } else {
            Some(31)
        };
        if let Some(r) = export {
            expect.export = regs[r as usize];
        }
        let chunk = if control {
            branch_control()
        } else {
            emit_v2(op, l.ro_mask, l.rw_mask, export)
        }
        .ok_or_else(|| format!("{label} step {i}: emitter rejected valid operation"))?;
        let report = chunk.report();
        count.max_bytes = count.max_bytes.max(report.byte_len);
        count.max_insns = count.max_insns.max(report.insn_count);
        let scatter = matches!(
            op,
            OpV2::ScatterCombine { .. }
                | OpV2::ScatterFetchAdd { .. }
                | OpV2::Legacy {
                    op: OpV1::Scatter { .. }
                }
        );
        if scatter
            || matches!(
                op,
                OpV2::Gather { .. }
                    | OpV2::Legacy {
                        op: OpV1::Gather { .. }
                    }
            )
        {
            let wanted = if control {
                Verdict::ConditionalJump
            } else {
                Verdict::Clean
            };
            if s1(&chunk, scatter) != wanted {
                return Err(format!("{label} step {i}: S1 unexpected verdict"));
            }
            if control {
                count.controls += 1;
            } else {
                count.indexed += 1;
            }
        }
        // SAFETY: checked host-only fixtures own all sixteen disjoint columns
        // and the scalar page. No live slice borrows overlap machine execution.
        unsafe {
            super::win_exec::execute_v2(&chunk, &ctx)?;
        }
        if arena != reference {
            let k = arena
                .iter()
                .zip(&reference)
                .position(|(a, b)| a != b)
                .unwrap();
            return Err(format!(
                "{label} step {i}: r{}[{}] actual {:#018x}, expected {:#018x}",
                k / ROWS,
                k % ROWS,
                arena[k],
                reference[k]
            ));
        }
        if page != expect {
            return Err(format!("{label} step {i}: scalar mismatch. export {} vs {}, fuel {} vs {}, first differing register {:?}, length {:?}, reserved {:?}",
                page.export,expect.export,page.fuel,expect.fuel,
                (0..32).find(|&r|page.regs[r]!=expect.regs[r]),
                (0..16).find(|&r|page.active[r]!=expect.active[r]),
                (0..462).find(|&r|page.reserved[r]!=expect.reserved[r])));
        }
        count.chunks += 1;
    }
    count.programs += 1;
    Ok(())
}

fn indexed(c: &mut Counts) -> Result<(), String> {
    use OpV2::*;
    let g = Gather {
        dst: 2,
        table: 1,
        idx: 0,
    };
    for (len, n, m) in [
        (256, 4096, 4096),
        (0, 4096, 4096),
        (1, 6, 17),
        (256, 6, 17),
        (4096, 4096, 513),
        (256, 0, 513),
    ] {
        let mut f = Fixture::new(&[n, len, m]);
        for (i, x) in f.r(0).iter_mut().enumerate() {
            *x = (i % 256) as i64;
        }
        if n != ROWS || len == ROWS {
            f.r(0)[..6].copy_from_slice(&HOSTILE);
        }
        for control in [false, true] {
            check(
                c,
                &format!("Gather {len}/{n}/{m} control={control}"),
                &f,
                &[g],
                control,
                false,
            )?;
        }
        check(c, "Gather forged length", &f, &[g], false, true)?;
    }
    let fetch = ScatterFetchAdd {
        dst: 2,
        idx: 0,
        val: 1,
        prev_dst: 3,
    };
    for (n, v, d, prev) in [
        (6, 6, 256, 19),
        (6, 1, 0, 17),
        (4096, 513, 256, 27),
        (0, 0, 256, 4096),
        (513, 0, 1, 512),
        (511, 0, 256, 513),
        (4096, 4096, 256, 4096),
        (33, 7, 4096, 0),
    ] {
        let mut f = Fixture::new(&[n, v, d, prev]);
        for (i, x) in f.r(0).iter_mut().enumerate() {
            *x = (i % 256) as i64;
        }
        f.r(0)[..6].copy_from_slice(&HOSTILE);
        f.r(2)[0] = 0x4321_dead_0213_1256;
        let label = format!("scatter n={n} v={v} dst={d} prev={prev}");
        for (j, op) in RED.into_iter().enumerate() {
            check(
                c,
                &format!("{label} combine {j}"),
                &f,
                &[ScatterCombine {
                    dst: 2,
                    idx: 0,
                    val: 1,
                    op,
                }],
                false,
                false,
            )?;
        }
        check(c, &label, &f, &[fetch], false, false)?;
        check(c, &format!("{label} forged"), &f, &[fetch], false, true)?;
        check(
            c,
            "Legacy Scatter",
            &f,
            &[Legacy {
                op: OpV1::Scatter {
                    dst: 2,
                    idx: 0,
                    val: 1,
                },
            }],
            false,
            false,
        )?;
    }
    for clustered in [false, true] {
        let mut f = Fixture::new(&[ROWS, ROWS, 256, ROWS, 256, 256]);
        for (i, x) in f.r(0).iter_mut().enumerate() {
            *x = if clustered { 0 } else { (i % 256) as i64 };
        }
        f.r(1).fill(1);
        f.r(4).fill(0);
        let program = [
            ScatterCombine {
                dst: 4,
                idx: 0,
                val: 1,
                op: RedOp::Add,
            },
            Scan {
                dst: 2,
                src: 4,
                op: RedOp::Add,
            },
            fetch,
            Reduce {
                dst_reg: 31,
                src: 3,
                op: RedOp::Add,
            },
        ];
        check(
            c,
            if clustered {
                "count pileup"
            } else {
                "count uniform"
            },
            &f,
            &program,
            false,
            false,
        )?;
    }
    println!("[PASS] V2 indexed ops, 7 combines, short values, hostile rows, zero target, fetch tail, 4096-row uniform and clustered counts. S1 {} clean, {} validator-accepted cmp/jae controls rejected and executed",c.indexed,c.controls);
    Ok(())
}

fn prefixes(c: &mut Counts) -> Result<(), String> {
    use OpV2::*;
    let compact = Compact {
        dst: 2,
        src: 0,
        pred: 1,
        dst_len_reg: 31,
    };
    for (n, m, cap, spacing) in [
        (33, 33, 36, 0),
        (4096, 4096, 4096, 3),
        (1024, 510, 512, 2),
        (512, 512, 3, 1),
        (9, 9, 0, 1),
        (0, 7, 10, 1),
        (7, 0, 4096, 2),
        (513, 513, 513, 1),
    ] {
        let mut f = Fixture::new(&[n, m, cap, cap, 17]);
        for (i, x) in f.r(1).iter_mut().enumerate() {
            *x = if spacing > 0 && i % spacing == 0 {
                i64::MIN
            } else {
                0
            };
        }
        let program = [
            compact,
            Legacy {
                op: OpV1::SetRegionLen { dst: 30, region: 2 },
            },
            Legacy {
                op: OpV1::SetBin {
                    dst: 29,
                    op: Bin::Sub,
                    a: 31,
                    b: 30,
                },
            },
            Legacy {
                op: OpV1::Fill {
                    dst: 4,
                    val_reg: 31,
                },
            },
            Copy { dst: 3, src: 2 },
            Scan {
                dst: 2,
                src: 2,
                op: RedOp::Add,
            },
            Reduce {
                dst_reg: 31,
                src: 2,
                op: RedOp::Xor,
            },
        ];
        check(c, "Compact and handoff", &f, &program, false, false)?;
        check(c, "Compact forged length", &f, &program, false, true)?;
    }
    for (a, d) in [(0, 513), (1, 7), (7, 3), (513, 4096), (4096, 4096), (37, 0)] {
        let f = Fixture::new(&[a, 0, d]);
        for (j, op) in RED.into_iter().enumerate() {
            let program = [
                Scan { dst: 2, src: 0, op },
                Reduce {
                    dst_reg: 31,
                    src: 0,
                    op,
                },
            ];
            check(
                c,
                &format!("Scan/Reduce {j} {a}:{d}"),
                &f,
                &program,
                false,
                false,
            )?;
        }
    }
    println!("[PASS] V2 Compact exact tails, empty, truncated, dynamic state across 7 chunks, 7 scans and reductions");
    Ok(())
}
fn elementwise(c: &mut Counts) -> Result<(), String> {
    use OpV2::*;
    let mut f = Fixture::new(&[4095, 4089, 4096, 513, 17]);
    for i in 0..256 {
        f.r(0)[i] = EDGES[i / 16];
        f.r(1)[i] = EDGES[i % 16];
    }
    for (j, op) in BIN.into_iter().enumerate() {
        check(
            c,
            &format!("binary {j}"),
            &f,
            &[
                MapBin {
                    dst: 2,
                    a: 0,
                    b: 1,
                    op,
                },
                MapBinImm {
                    dst: 2,
                    src: 2,
                    op,
                    imm: -1,
                },
                Legacy {
                    op: OpV1::SetBin {
                        dst: 31,
                        op,
                        a: 0,
                        b: 2,
                    },
                },
                Legacy {
                    op: OpV1::SetBinImm {
                        dst: 31,
                        op,
                        a: 1,
                        imm: 0,
                    },
                },
            ],
            false,
            false,
        )?;
    }
    for (j, op) in [
        Un::Copy,
        Un::Neg,
        Un::Abs,
        Un::LogNot,
        Un::BitNot,
        Un::Popcnt,
        Un::BitRev32,
    ]
    .into_iter()
    .enumerate()
    {
        check(
            c,
            &format!("unary {j}"),
            &f,
            &[
                MapUn { dst: 2, src: 0, op },
                Legacy {
                    op: OpV1::SetUn {
                        dst: 31,
                        op,
                        src: 0,
                    },
                },
            ],
            false,
            false,
        )?;
    }
    for shift in [0, 1, 16, 63] {
        check(
            c,
            "shifts",
            &f,
            &[
                ShlImm {
                    dst: 2,
                    src: 0,
                    shift,
                },
                SarImm {
                    dst: 2,
                    src: 0,
                    shift,
                },
                ShrImm {
                    dst: 2,
                    src: 0,
                    shift,
                },
            ],
            false,
            false,
        )?;
    }
    for op in [CmpOp::Eq, CmpOp::Ne, CmpOp::LtS, CmpOp::LtU, CmpOp::LeS] {
        check(
            c,
            "select",
            &f,
            &[
                MapCmp {
                    dst: 3,
                    a: 0,
                    b: 1,
                    op,
                },
                Select {
                    dst: 2,
                    cond: 3,
                    t: 0,
                    f: 1,
                },
                Select {
                    dst: 2,
                    cond: 0,
                    t: 2,
                    f: 4,
                },
            ],
            false,
            false,
        )?;
    }
    f.layout.region_lens[15] = 4096;
    check(
        c,
        "edge regions",
        &f,
        &[
            Iota { dst: 15 },
            MapConst {
                dst: 2,
                val: i64::MIN,
            },
            Q16Mul {
                dst: 15,
                a: 0,
                b: 1,
            },
            Q16Mul {
                dst: 2,
                a: 2,
                b: 15,
            },
            Copy { dst: 2, src: 3 },
        ],
        false,
        true,
    )?;
    for k in [0, 7, 16, 17, i64::MIN, -1] {
        let program = [
            OpV1::SetConst { dst: 31, val: k },
            OpV1::Store {
                region: 4,
                idx_reg: 31,
                val_reg: 1,
            },
            OpV1::Load {
                dst: 29,
                region: 4,
                idx_reg: 31,
            },
            OpV1::Swap {
                region: 4,
                idx_a_reg: 31,
                idx_b_reg: 4,
            },
            OpV1::SetSelect {
                dst: 30,
                cond: 31,
                t: 29,
                f: 1,
            },
            OpV1::Load {
                dst: 31,
                region: 4,
                idx_reg: 31,
            },
        ];
        check(
            c,
            "scalar",
            &f,
            &program.map(|op| Legacy { op }),
            false,
            false,
        )?;
    }
    let mut f = Fixture::new(&[17, 17, 17, 17, 17]);
    f.r(2)[..17].copy_from_slice(&[
        5,
        -3,
        5,
        2,
        2,
        2,
        1,
        1,
        i64::MIN,
        i64::MAX,
        9,
        -5,
        0,
        0,
        3,
        7,
        7,
    ]);
    for has_payload in [false, true] {
        check(
            c,
            "legacy sort",
            &f,
            &[Legacy {
                op: OpV1::SortBy {
                    key: 2,
                    payload: 3,
                    tag: 4,
                    has_payload,
                },
            }],
            false,
            false,
        )?;
    }
    for (inclusive, reverse) in [(false, true), (true, true), (true, false)] {
        check(
            c,
            "legacy scan",
            &f,
            &[Legacy {
                op: OpV1::Scan {
                    dst: 2,
                    src: 0,
                    op: RedOp::Add,
                    inclusive,
                    reverse,
                },
            }],
            false,
            false,
        )?;
    }
    println!("[PASS] V2 shifts 0/1/16/63, all 21 binary and 7 unary operators, compare/select, Q16, Iota, scalar, legacy");
    Ok(())
}
// Check the decoder boundary explicitly. This is also a regression test
// for the choice to synthesize the three unavailable conditional moves.
fn admission() -> Result<(), String> {
    use block_emit_v2_isa::{assemble, encode, Alu, Cond, MachInst::*};
    for (op, expected) in [
        (0x42, false),
        (0x44, true),
        (0x45, true),
        (0x4c, false),
        (0x4f, false),
    ] {
        let bytes = [0x48, 0x0f, op, 0xc2, 0x0f, 0x0b];
        if validator::validate_block(&bytes, 512).is_ok() != expected {
            return Err(format!("CMOV 0x{op:02x} admission changed"));
        }
    }
    for (inst, cc) in [(SetB, 0x92), (SetL, 0x9c)] {
        let encoded = encode(inst, 0);
        if encoded.n != 4
            || encoded.data[..4] != [0x40, 0x0f, cc, 0xc1]
            || validator::validate_block(&[0x40, 15, cc, 0xc1, 15, 11], 512).is_err()
            || validator::validate_block(&[15, cc, 0xc1, 15, 11], 512).is_ok()
        {
            return Err("SETcc must be admitted only with REX".into());
        }
    }
    // A near JAE between the load and the RMW store must also be caught.
    // This static-only plant targets the next instruction and is never called.
    let mut rmw = vec![
        At(false, 0, 8, 12),
        ClearC,
        Rr(Alu::Cmp, 0, 10),
        SetB,
        Imm(Alu::Sub, 1, 1),
        Rr(Alu::Mov, 3, 1),
        Imm(Alu::Xor, 1, -1),
        Rr(Alu::And, 0, 1),
        At(false, 5, 11, 0),
        Lit(2, 0x7f70_0f80_0072_7371),
        At(true, 2, 11, 0),
        Ud2,
    ];
    let clean = assemble(&rmw).ok_or("clean RMW decoder fixture")?;
    if s1(&clean, true) != Verdict::Clean {
        return Err("S1 parsed immediate bytes as opcodes".into());
    }
    rmw[9] = Near(Cond::AboveEq, 10);
    let near = assemble(&rmw).ok_or("near JAE plant")?;
    if s1(&near, true) != Verdict::ConditionalJump {
        return Err("S1 missed near JAE between load and store".into());
    }
    rmw[0] = Lit(0, 0);
    let missing = assemble(&rmw).ok_or("missing-load plant")?;
    if s1(&missing, true) != Verdict::Malformed {
        return Err("S1 accepted missing index load".into());
    }
    if assemble(&[At(false, 0, 5, 1), Ud2]).is_some()
        || assemble(&[Short(Cond::Always, 2), Ud2]).is_some()
        || assemble(&[Ud2, Ud2]).is_some()
        || assemble(&[ClearC]).is_some()
        || assemble(&[Ud2; 513]).is_some()
    {
        return Err("invalid instruction layout accepted".into());
    }
    println!("[PASS] Locked decoder CMOVE/NE admitted, CMOVB/L/G rejected, REX SETB/L admitted, bare SETB/L rejected. S1 near JAE, embedded opcode and missing load controls");
    Ok(())
}

fn dynamic_tables(c: &mut Counts) -> Result<(), String> {
    use OpV2::*;
    for step in [0usize, 1, 3, 7, 257] {
        let mut f = Fixture::new(&[513, 513, 255, 513, 519, 513, 512, 513]);
        for (i, v) in f.r(1).iter_mut().enumerate() {
            *v = if step > 0 && i % step == 0 { 1 } else { 0 };
        }
        for (i, v) in f.r(5).iter_mut().enumerate() {
            *v = if i % 11 == 0 {
                i64::MAX
            } else {
                (i % 256) as i64
            };
        }
        for op in RED {
            let program = [
                Compact {
                    dst: 2,
                    src: 0,
                    pred: 1,
                    dst_len_reg: 31,
                },
                Gather {
                    dst: 3,
                    table: 2,
                    idx: 5,
                },
                ScatterCombine {
                    dst: 2,
                    idx: 5,
                    val: 6,
                    op,
                },
                ScatterFetchAdd {
                    dst: 2,
                    idx: 5,
                    val: 6,
                    prev_dst: 4,
                },
                Gather {
                    dst: 7,
                    table: 2,
                    idx: 4,
                },
                Reduce {
                    dst_reg: 31,
                    src: 2,
                    op,
                },
            ];
            check(c, "dynamic table and count", &f, &program, false, false)?;
        }
    }
    println!("[PASS] V2 compacted targets reused across Gather, both scatters and Reduce for every RedOp including a zero-length prefix of nonempty storage");
    Ok(())
}
pub fn run() -> Result<(), String> {
    admission()?;
    if !s1_witness() {
        return Err("V2 S1 witness failed".into());
    }
    for op in [
        OpV2::Iota { dst: 0 },
        OpV2::ShlImm {
            dst: 2,
            src: 0,
            shift: 64,
        },
        OpV2::Compact {
            dst: 2,
            src: 2,
            pred: 1,
            dst_len_reg: 3,
        },
        OpV2::ScatterFetchAdd {
            dst: 2,
            idx: 0,
            val: 1,
            prev_dst: 2,
        },
        OpV2::Legacy {
            op: OpV1::SetConst { dst: 32, val: 0 },
        },
        OpV2::Copy { dst: 2, src: 16 },
    ] {
        if emit_v2(op, 3, 4, None).is_some() {
            return Err("V2 accepted invalid operands".into());
        }
    }
    let mut c = Counts::default();
    indexed(&mut c)?;
    prefixes(&mut c)?;
    dynamic_tables(&mut c)?;
    elementwise(&mut c)?;
    println!("[PASS] V2 Win64 RW -> RX {} programs, {} chunks including {} controls, {} arena words and {} scalar bytes compared after EACH chunk. Max {} bytes / {} instructions. Independent SpecBeatV2 + IR + x86-64",
        c.programs,c.chunks,c.controls,16*ROWS,4096,c.max_bytes,c.max_insns);
    Ok(())
}
