//! One-use capabilities for the fixed EL0 entries. The caller derives the role
//! from the complete active TTBR, never from a process-supplied identity.
pub const WHO: u64 = 361;
pub fn payload(f: u64) -> u64 {
    (f << 32) | (f ^ 0x5a5a)
}
pub fn receiver(mask: u32) -> usize {
    if mask & (1 << 6) != 0 {
        6
    } else if mask & !1 != 0 {
        (mask & !1).trailing_zeros() as usize
    } else {
        0
    }
}
pub fn ticket(cpu: usize, peer: u64, f: u64, ack: u64) -> bool {
    (1..8).contains(&cpu) && cpu as u64 == peer && (1..=360).contains(&f) && ack == f - 1
}
#[derive(PartialEq, Eq, Debug)]
pub enum Call {
    Identify,
    Begin,
    Commit,
    Deny,
}
pub fn permit(
    cpu: usize,
    root: usize,
    grant: u64,
    peer: u64,
    frame: u64,
    n: u64,
    arg: u64,
) -> Call {
    if cpu >= 8 {
        return Call::Deny;
    }
    if grant == WHO && root == cpu % 2 + 1 && n == 8 && arg == 0 {
        return Call::Identify;
    }
    let expected = if frame == 0 && arg == 1 && cpu == 0 && root == 1 {
        CONTROL
    } else if arg != frame || !(1..=360).contains(&frame) {
        return Call::Deny;
    } else if root == 1 && cpu == 0 {
        frame
    } else if root == 2 && cpu as u64 == peer {
        WHO + frame
    } else {
        return Call::Deny;
    };
    match n {
        9 if grant == expected => Call::Begin,
        10 if grant == COMMIT + expected => Call::Commit,
        _ => Call::Deny,
    }
}
pub const CONTROL: u64 = 800;
pub const COMMIT: u64 = 1024;
