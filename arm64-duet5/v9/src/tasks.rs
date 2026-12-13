//! CPU0-only tests before PSCI startup. Each entry is a fixed linked symbol.
use crate::{
    arch, pace, read_cntfrq_el0, read_cntpct_el0,
    user_rt::{self, UserOutcome},
    LogBuf,
};
use core::ptr::{read_volatile, write_volatile};
macro_rules! entry {
 ($symbol:literal)=>{{
 let p:usize;
 unsafe {core::arch::asm!(concat!("adrp {0}, ",$symbol),concat!("add {0}, {0}, :lo12:",$symbol),out(reg)p,options(nostack,nomem,preserves_flags))}
 p
 }}
}
pub(crate) use entry;

pub fn invoke(asid: usize, pc: usize, arg: u64) -> UserOutcome {
    let sp = arch::secret(asid) - 4096 * crate::slot();
    arch::switch_root(asid);
    let result = unsafe { user_rt::run(pc, sp, arg) };
    arch::switch_root(0);
    result
}
pub fn surface(virt: bool) -> usize {
    if virt {
        0x44000000
    } else {
        crate::screen::FB
    }
}

fn probe(log: &mut LogBuf, label: &[u8], kind: usize, asid: usize, pc: usize, target: u64) -> bool {
    let result = invoke(asid, pc, target);
    log.push_bytes(b"probe=");
    log.push_bytes(label);
    log.push_bytes(b"\n");
    log.value(b"fault_asid", asid as u64);
    let ok = if let UserOutcome::Faulted {
        ec,
        iss,
        esr,
        elr,
        far,
    } = result
    {
        log.value(b"ec", ec);
        log.value(b"iss", iss);
        log.value(b"esr", esr);
        log.value(b"elr", elr);
        log.value(b"far", far);
        esr & (1 << 25) != 0
            && (kind == 2 || elr == pc as u64)
            && pace::expected(kind, ec, iss, far, target, elr)
    } else {
        false
    };
    log.value(b"contained", ok as u64);
    ok
}
pub fn proof(log: &mut LogBuf, base: u64, virt: bool) -> bool {
    let a = arch::secret(1);
    let b = arch::secret(2);
    const VA: u64 = 0x6a97_503f_2741_8c3e;
    const VB: u64 = 0xa5fe_190d_43aa_56b0;
    unsafe {
        write_volatile(a as *mut u64, VA);
        write_volatile(b as *mut u64, VB)
    }
    let mut mask = 0u32;
    let mut count = 0u64;
    macro_rules! badge {
        ($i:literal,$label:literal,$kind:literal,$pc:literal,$arg:expr) => {
            if probe(log, $label, $kind, 1, entry!($pc), $arg) {
                mask |= 1 << $i;
                count += 1;
            }
        };
    }
    badge!(0, b"rogue_a_kread", 0, "rogue_a_kread", base);
    badge!(1, b"rogue_a_fb", 1, "rogue_a_fb", surface(virt) as u64);
    badge!(2, b"rogue_a_wx", 2, "rogue_a_wx", arch::canvas(1) as u64);
    badge!(3, b"rogue_a_sysreg", 3, "rogue_a_sysreg", 0);
    // Warm the owner's actual EL0 translation, not just a software walk.
    // Use direct ASID 2 -> 1 and 1 -> 2 switches for the negative access.
    let warm_b = warm_and_probe(
        log,
        2,
        b,
        VB,
        entry!("user_b_secret"),
        entry!("rogue_a_read_proc_b"),
        b"rogue_a_read_proc_b",
    );
    let warm_a = warm_and_probe(
        log,
        1,
        a,
        VA,
        entry!("user_a_secret"),
        entry!("rogue_b_write_proc_a"),
        b"rogue_b_write_proc_a",
    );
    let unchanged =
        unsafe { read_volatile(a as *const u64) == VA && read_volatile(b as *const u64) == VB };
    log.value(b"secret_a", a as u64);
    log.value(b"secret_b", b as u64);
    log.value(b"sentinels_ok", unchanged as u64);
    count += warm_a as u64 + warm_b as u64;
    if warm_a && warm_b && unchanged {
        mask |= 16
    }
    log.value(b"faults_contained", count);
    log.value(b"isolation_mask", mask as u64);
    log.value(b"isolation_ok", (mask == 31) as u64);
    if mask != 31 {
        return false;
    }
    if !crate::program::negative(log) {
        return false;
    }
    let before = user_rt::irq_count();
    let t0 = read_cntpct_el0();
    arch::switch_root(1);
    let (entry_a, entry_b) = (entry!("user_a_ipc_main"), entry!("user_b_ipc_main"));
    let (ca, cb, n, switches) =
        unsafe { user_rt::pair(entry_a, a, entry_b, b, t0 + 4 * read_cntfrq_el0()) };
    arch::switch_root(0);
    let lower = user_rt::irq_count().wrapping_sub(before);
    let valid = n == 64 && ca == 0x11 && cb == 0x22;
    let ok = valid && switches >= 4 && switches <= lower && arch::ttbr() == arch::tag(0);
    log.value(b"ipc_count", n);
    log.value(b"ipc_ok", valid as u64);
    log.value(b"preempt_switches", switches);
    log.value(b"sched_irqs", lower);
    log.value(b"proc_a_exit", ca);
    log.value(b"proc_b_exit", cb);
    log.value(b"sched_ticks", read_cntpct_el0().wrapping_sub(t0));
    log.value(b"sched_ok", ok as u64);
    ok
}
fn warm_and_probe(
    log: &mut LogBuf,
    owner: usize,
    page: usize,
    value: u64,
    read: usize,
    denied: usize,
    label: &[u8],
) -> bool {
    arch::switch_root(owner);
    let r = unsafe { user_rt::run(read, page, page as u64) };
    let warmed = matches!(r,UserOutcome::Exited(n) if n==value);
    let blocked = probe(
        log,
        label,
        if owner == 1 { 1 } else { 0 },
        3 - owner,
        denied,
        page as u64,
    );
    log.value(b"owner_read_ok", warmed as u64);
    warmed && blocked
}
