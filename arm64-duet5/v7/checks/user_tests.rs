// Host tests for src/user_rt.rs: syscall dispatcher, fault recording, IRQ accounting, frame
// layout and static checks on the hand-written assembly. Run:
//   rustc --test --edition=2021 -O checks/user_tests.rs -o work/user_tests.exe ; work/user_tests.exe
#[path = "../src/user_rt.rs"]
mod user_rt;
use std::sync::Mutex;
use user_rt::*;

// Mocks for the crate-root hooks that user_rt calls (crate::service / crate::exit_stamp).
static CALLS: Mutex<Vec<(u64, u64)>> = Mutex::new(Vec::new());
static STAMPS: Mutex<Vec<u64>> = Mutex::new(Vec::new());
static SERIAL: Mutex<()> = Mutex::new(());
pub fn service(n: u64, arg: u64) -> u64 {
    CALLS.lock().unwrap().push((n, arg));
    0xA000 + n * 0x100 + arg
}
pub fn exit_stamp(code: u64) {
    STAMPS.lock().unwrap().push(code);
}

const SVC0: u64 = 0x5600_0000;

fn frame(n: u64, arg: u64) -> Frame {
    let mut x = [0u64; 31];
    for (i, r) in x.iter_mut().enumerate() {
        *r = 0x1111_0000_0000_0000 | (i as u64) << 8 | i as u64;
    }
    x[0] = arg;
    x[8] = n;
    Frame {
        x,
        sp: 0x4037_8000,
        elr: 0x4021_0044,
        spsr: 0x6000_0000, // EL0t, Z and C set: must survive unchanged
    }
}

fn run_dispatch(
    f: &mut Frame,
    esr: u64,
    far: u64,
) -> (Option<UserOutcome>, Vec<(u64, u64)>, Vec<u64>) {
    let mut calls = Vec::new();
    let mut stamps = Vec::new();
    let mut svc = |n, a| {
        calls.push((n, a));
        n * 1000 + a
    };
    let mut st = |c| stamps.push(c);
    let r = dispatch(f, esr, far, &mut svc, &mut st);
    (r, calls, stamps)
}

#[test]
fn frame_layout_matches_asm() {
    assert_eq!(std::mem::size_of::<Frame>(), 272);
    assert_eq!(std::mem::offset_of!(Frame, x), 0);
    assert_eq!(std::mem::offset_of!(Frame, sp), FRAME_SP);
    assert_eq!(std::mem::offset_of!(Frame, elr), FRAME_ELR);
    assert_eq!(std::mem::offset_of!(Frame, spsr), FRAME_SPSR);
    assert_eq!(FRAME_SIZE % 16, 0);
    assert_eq!(ESR_SVC0, SVC0);
    assert_eq!(ENOSYS as i64, -38);
}

#[test]
fn services_resume_with_only_x0_changed() {
    for n in [1u64, 2, 3, 5] {
        for arg in [0u64, 1, 64, 65, u64::MAX] {
            let mut f = frame(n, arg);
            let before = f;
            let (r, calls, stamps) = run_dispatch(&mut f, SVC0, 0xdead);
            assert_eq!(r, None);
            assert_eq!(calls, vec![(n, arg)], "service gets n and x0 verbatim");
            assert!(stamps.is_empty());
            assert_eq!(f.x[0], n * 1000 + arg);
            assert_eq!(f.x[1..], before.x[1..]);
            assert_eq!((f.sp, f.elr, f.spsr), (before.sp, before.elr, before.spsr));
        }
    }
}

#[test]
fn exit_stamps_then_unwinds() {
    for code in [0u64, 0x5a, 1, u64::MAX] {
        let mut f = frame(4, code);
        let before = f;
        let (r, calls, stamps) = run_dispatch(&mut f, SVC0, 0);
        assert_eq!(r, Some(UserOutcome::Exited(code)));
        assert!(calls.is_empty());
        assert_eq!(stamps, vec![code]);
        assert_eq!(f, before);
    }
}

#[test]
fn unknown_syscalls_get_enosys() {
    for n in [
        0u64,
        6,
        7,
        8,
        63,
        64,
        0x104,
        1 << 32 | 1,
        1 << 32 | 4,
        u64::MAX,
    ] {
        let mut f = frame(n, 7);
        let before = f;
        let (r, calls, stamps) = run_dispatch(&mut f, SVC0, 0);
        assert_eq!(r, None);
        assert!(
            calls.is_empty() && stamps.is_empty(),
            "n={n:#x} must not reach service"
        );
        assert_eq!(f.x[0], (-38i64) as u64);
        assert_eq!(f.x[1..], before.x[1..]);
        assert_eq!((f.sp, f.elr, f.spsr), (before.sp, before.elr, before.spsr));
    }
}

#[test]
fn non_svc0_exceptions_fault() {
    // (esr, far, expected far): svc #1, svc #0xffff, ISS2 bit set, IL clear, hvc/smc-from-EL0
    // (undefined), data abort, instruction abort, sysreg trap, PC/SP alignment, brk, wfx.
    let cases: &[(u64, u64, u64)] = &[
        (0x5600_0001, 0x99, 0),
        (0x5600_ffff, 0x99, 0),
        (SVC0 | 1 << 32, 0x99, 0),
        (0x5400_0000, 0x99, 0),
        (0x0200_0000, 0x99, 0),
        (0x9200_0047, 0x4020_0000, 0x4020_0000), // EC 0x24 data abort, translation/permission
        (0x8200_000f, 0x4027_9000, 0x4027_9000), // EC 0x20 instruction abort (W^X canvas)
        (0x6232_0c00, 0x1234, 0),                // EC 0x18 mrs sctlr_el1 trap
        (0x8a00_0000, 0x4021_0002, 0x4021_0002), // EC 0x22 PC alignment
        (0x9e00_0000, 0x77, 0),                  // EC 0x26 SP alignment
        (0xf200_0000, 0x77, 0),                  // EC 0x3c brk #0
        (0x0600_0001, 0x77, 0),                  // EC 0x01 wfx trap
    ];
    for &(esr, far, want_far) in cases {
        for n in [1u64, 4, 5] {
            let mut f = frame(n, 3);
            let before = f;
            let (r, calls, stamps) = run_dispatch(&mut f, esr, far);
            assert_eq!(
                r,
                Some(UserOutcome::Faulted {
                    ec: (esr >> 26) & 0x3f,
                    iss: esr & 0x1ff_ffff,
                    esr,
                    elr: before.elr,
                    far: want_far
                }),
                "esr {esr:#x}"
            );
            assert!(calls.is_empty() && stamps.is_empty());
            assert_eq!(f, before, "fault leaves frame untouched");
        }
    }
}

#[test]
fn non_el0_spsr_never_resumed() {
    for spsr in [0x4u64, 0x5, 0x10, 0x3c5, 0x1f] {
        let mut f = frame(5, 1);
        f.spsr = spsr;
        let (r, calls, _) = run_dispatch(&mut f, SVC0, 0);
        assert!(matches!(r, Some(UserOutcome::Faulted { ec: 0x15, .. })));
        assert!(calls.is_empty());
    }
}

#[test]
fn sync_entry_uses_crate_hooks() {
    let _g = SERIAL.lock().unwrap();
    CALLS.lock().unwrap().clear();
    STAMPS.lock().unwrap().clear();
    let mut f = frame(5, 9);
    assert_eq!(sync_entry(&mut f, SVC0, 0), 0);
    assert_eq!(f.x[0], 0xA000 + 0x500 + 9);
    let mut f = frame(4, 0x5a);
    assert_eq!(sync_entry(&mut f, SVC0, 0), 1);
    assert_eq!(*STAMPS.lock().unwrap(), vec![0x5a]);
    assert_eq!(*CALLS.lock().unwrap(), vec![(5, 9)]);
    let mut f = frame(5, 1);
    assert_eq!(sync_entry(&mut f, 0x9200_0047, 0x4020_0000), 1);
    // run() on the host never enters EL0 and reports a refused launch (esr 0)
    let r = unsafe { run(0x4021_0000, 0x4037_8000, 1) };
    assert_eq!(
        r,
        UserOutcome::Faulted {
            ec: 0,
            iss: 0,
            esr: 0,
            elr: 0x4021_0000,
            far: 0
        }
    );
}

#[test]
fn irq_accounting_and_storm_guard() {
    let _g = SERIAL.lock().unwrap();
    let c0 = irq_count();
    let mut f = frame(0, 0);
    let before = f;
    let mut hits = 0;
    irq_entry(&mut f, &mut || {
        hits += 1;
        0
    });
    assert_eq!((hits, irq_count()), (1, c0 + 1));
    assert_eq!(f, before, "handled IRQ: frame unchanged");
    irq_entry(&mut f, &mut || 1);
    assert_eq!(irq_count(), c0 + 2);
    assert_eq!(f.spsr, before.spsr | 0x80, "storm: I set, other bits kept");
    assert_eq!(f.x, before.x);
    irq_entry(&mut f, &mut || u64::MAX);
    assert_eq!(f.spsr, before.spsr | 0x80);
    for _ in 0..1000 {
        irq_entry(&mut f, &mut || 0);
    }
    assert_eq!(irq_count(), c0 + 1003);
    // a syscall after IRQ masking still works and keeps the I bit
    f.x[8] = 5;
    f.x[0] = 2;
    let (r, _, _) = run_dispatch(&mut f, SVC0, 0);
    assert_eq!(r, None);
    assert_eq!(f.spsr & 0x80, 0x80);
}

// ---------------------------------------------------------- static checks on the assembly

fn asm_src() -> String {
    let s = include_str!("../src/user_rt.rs");
    let a = s.find("global_asm!(").unwrap();
    s[a..].to_string()
}

/// Lines of one asm routine: from its label (or `.macro` line) up to the next label, `.size`,
/// `.endm` or the end of the asm string. Local label `9:` is kept.
fn block<'a>(s: &'a str, label: &str) -> Vec<&'a str> {
    let mut out = Vec::new();
    let mut on = false;
    for l in s.lines().map(|l| l.trim()) {
        if !on {
            on = l == label || l == format!("{label}:");
            continue;
        }
        let is_label = l.ends_with(':') && l != "9:";
        if is_label || l.starts_with(".size") || l == ".endm" || l.starts_with("\"#") {
            break;
        }
        if !l.is_empty() && !l.starts_with(".balign") {
            out.push(l);
        }
    }
    assert!(on && !out.is_empty(), "{label}");
    out
}

#[test]
fn asm_entry_scrubs_and_masks_first() {
    let s = asm_src();
    let b = block(&s, "el0_enter");
    assert_eq!(b[0], "mrs x9, daif");
    assert_eq!(
        b[1], "msr daifset, #0xf",
        "IRQs masked before anything is saved"
    );
    let eret = b.iter().position(|l| *l == "eret").unwrap();
    let pre = &b[..eret];
    for r in 1..=30 {
        assert!(
            pre.contains(&format!("mov x{r}, xzr").as_str()),
            "x{r} not cleared"
        );
    }
    for l in [
        "mov x0, x2",
        "msr sp_el0, x1",
        "msr elr_el1, x0",
        "msr spsr_el1, xzr",
        "msr tpidr_el0, xzr",
        "msr tpidrro_el0, xzr",
        "clrex",
    ] {
        assert!(pre.contains(&l), "missing {l}");
    }
    assert_eq!(pre[eret - 1], "clrex");
    // x0 = arg must happen after elr/sp_el0 are set from x0/x1 and before x1.. are cleared
    let p = |l: &str| pre.iter().position(|x| *x == l).unwrap();
    assert!(p("msr elr_el1, x0") < p("mov x0, x2") && p("msr sp_el0, x1") < p("mov x1, xzr"));
    assert!(p("mov x0, x2") < p("mov x2, xzr"));
    // SPSel and alignment refused before touching the stack
    assert!(p("mrs x10, spsel") < p("sub sp, sp, #112"));
    assert_eq!(&b[eret + 1..eret + 3], &["dsb nsh", "isb"]);
}

#[test]
fn asm_every_eret_has_clrex_and_sls_barrier() {
    let s = asm_src();
    let lines: Vec<&str> = s.lines().map(|l| l.trim()).collect();
    let mut n = 0;
    for (i, l) in lines.iter().enumerate() {
        if *l == "eret" {
            n += 1;
            assert_eq!(lines[i - 1], "clrex");
            assert_eq!((lines[i + 1], lines[i + 2]), ("dsb nsh", "isb"));
        }
    }
    assert_eq!(n, 2);
}

#[test]
fn asm_save_restore_symmetry() {
    let s = asm_src();
    let save = block(&s, ".macro USER_RT_SAVE");
    let ret = block(&s, "_user_rt_return");
    // every stp x{a},x{b},[sp,#o] in the save has the matching ldp in the restore
    let mut pairs = 0;
    for l in save.iter().filter(|l| l.starts_with("stp x")) {
        let ld = l.replacen("stp", "ldp", 1);
        assert!(ret.contains(&ld.as_str()), "no restore for {l}");
        pairs += 1;
    }
    assert_eq!(pairs, 17); // 15 GPR pairs + (x30, sp_el0) + (elr, spsr)
    assert_eq!(save[0], "sub sp, sp, #272");
    assert!(ret.contains(&"add sp, sp, #272"));
    for l in ["mrs x9, sp_el0", "mrs x10, elr_el1", "mrs x11, spsr_el1"] {
        assert!(save.contains(&l));
    }
    // system registers are written before the GPRs that carried them are reloaded
    let p = |l: &str| ret.iter().position(|x| *x == l).unwrap();
    assert!(p("msr elr_el1, x10") < p("ldp x10, x11, [sp, #80]"));
    assert!(p("msr spsr_el1, x11") < p("ldp x10, x11, [sp, #80]"));
    assert!(p("msr sp_el0, x9") < p("ldp x8, x9, [sp, #64]"));
    // DAIF masked again after every Rust call, before the frame is reloaded
    for e in ["_user_sync", "_user_irq"] {
        let b = block(&s, e);
        let bl = b.iter().position(|l| l.starts_with("bl ")).unwrap();
        assert_eq!(b[bl + 1], "msr daifset, #0xf", "{e}");
        assert_eq!(b[0], "USER_RT_SAVE");
    }
}

#[test]
fn asm_unwind_restores_daif_last() {
    let s = asm_src();
    let b = block(&s, "_user_rt_unwind");
    let n = b.len();
    assert_eq!(&b[n - 3..], &["mov x0, xzr", "msr daif, x9", "ret"]);
    for r in [18, 20, 22, 24, 26, 28] {
        assert!(b
            .iter()
            .any(|l| l.starts_with(&format!("ldp x{r}, x{}", r + 1))));
    }
    assert!(b.contains(&"ldp x30, x9, [sp, #96]"));
    assert!(b.contains(&"add sp, sp, #112"));
}

#[test]
fn asm_position_independent() {
    let s = asm_src();
    let body = &s[..s.find("\"#").unwrap()];
    for bad in [
        "ldr x9, =",
        "=_",
        ".quad",
        ".xword",
        ".8byte",
        "movz",
        "movk",
        "blr",
        "br x",
    ] {
        assert!(!body.contains(bad), "found {bad}");
    }
    // the only symbol address formation is adrp + :lo12: (PC relative)
    assert_eq!(body.matches("adrp ").count(), 2);
    assert_eq!(body.matches(":lo12:").count(), 2);
    for g in [
        ".global el0_enter",
        ".global _user_sync",
        ".global _user_irq",
    ] {
        assert!(body.contains(g));
    }
}
