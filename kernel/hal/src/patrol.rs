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
// Compare the entire report, including SHA-256, even for a legal replacement.
pub(crate) fn matches(page: &[u8], expected: BlockReport) -> bool {
    let len = expected.byte_len;
    page.len() == 4096 && len != 0 && len <= page.len()
        && page[len..].iter().all(|&b| b == 0xcc)
        && !expected.uses_avx2
        && validator::validate_block(&page[..len], 512).ok() == Some(expected)
}
