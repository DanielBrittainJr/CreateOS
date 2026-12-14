//! Pure parts of the resident code patrol. Shared by the HAL and host M44.
use beat_pub_v2::V1L_CODE_SLOTS;
use validator::BlockReport;

pub const V1L_PATROL_STRIDE: usize = 32;
const _: () = assert!(V1L_CODE_SLOTS * V1L_PATROL_STRIDE == 256);

pub(crate) fn slot(tick: u8) -> Option<usize> {
    if tick & 31 == 0 { Some((tick >> 5) as usize) } else { None }
}

pub(crate) fn slow(tick: u8, hypervisor: bool, first: bool, revoke: bool) -> bool {
    hypervisor || first || tick == if revoke { 144 } else { 16 }
}

// The caller has checked that the kernel mapping is supervisor read-only.
// Check SHA before the short digest so a legal byte substitution and a
// failed decode have distinct fatal diagnostics. Compare every other field too.
pub(crate) fn check(page: &[u8], expected: BlockReport) -> Result<(), &'static str> {
    let len = expected.byte_len;
    let (code, tail) = match page.split_at_checked(len) {
        Some(parts) if page.len() == 4096 && len != 0 => parts,
        _ => return Err("FATAL: V1L patrol length\n"),
    };
    if tail.iter().any(|&b| b != 0xcc) {
        return Err("FATAL: V1L patrol padding\n");
    }
    let actual = match validator_v2::validate_block_v2(code, 512) {
        Ok(r) => r,
        Err(_) => return Err("FATAL: V1L patrol validator\n"),
    };
    if !actual.sha256.eq_digest(&expected.sha256) {
        return Err("FATAL: V1L patrol SHA-256\n");
    }
    if expected.uses_avx2 || !(actual == expected) {
        return Err("FATAL: V1L resident identity changed\n");
    }
    Ok(())
}
