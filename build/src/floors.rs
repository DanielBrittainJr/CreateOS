//! Single canonical verified-count floor table for CreateOS v2.
//!
//! Sorted strictly ascending by crate name (checked once per process via `OnceLock`
//! in `validate_table`) so duplicate names and zero floors fail closed and lookup is O(log f).
//! Every consumer (`prove`, `blockc`, `seed-check`, and `self-test` Suite 9a) reads from
//! this table so no path can silently accept a lower proof floor than another.

use std::sync::OnceLock;

pub const FLOORS: [(&str, usize); 75] = [
    ("aead_chacha20", 85),
    ("airlock_pack", 21),
    ("app_edit_v1", 72),
    ("app_foundation_v1", 51),
    ("argon2id_mem", 87),
    ("auth_fsm", 36),
    ("aux_ps2", 19),
    ("beat_pub", 103),
    ("beat_pub_v2", 122),
    ("beat_pub_v2_geom", 46),
    ("block_algebra_v1", 30),
    ("block_emit", 334),
    ("block_emit_v1", 338),
    ("block_emit_v2_isa", 46),
    ("block_emit_v2_ops", 130),
    ("block_emit_v3_ctrl", 11),
    ("block_emit_v3_isa", 58),
    ("block_emit_v3_ops", 84),
    ("block_emit_v3_sem", 39),
    ("block_ir", 213),
    ("block_ir_v1", 426),
    ("block_ir_v2", 79),
    ("block_ir_v3", 77),
    ("block_q16_v2", 38),
    ("block_rewrite_v1", 50),
    ("block_rewrite_v2", 58),
    ("boot_guards", 157),
    ("boot_parse_v2", 57),
    ("build/cost_gate", 11),
    ("build/ecs_graph", 30),
    ("build/release_gate", 39),
    ("build/release_gate_v2", 7),
    ("cap_pt", 59),
    ("cfnt_cov", 137),
    ("huge_pool", 41),
    ("hw_seal_v2", 337),
    ("kbd_ps2", 52),
    ("lba_wall", 38),
    ("membrane_cap", 29),
    ("noninterference_lock", 17),
    ("nuc_cspace_v2", 23),
    ("nuc_if_v2", 6),
    ("nuc_init_v2", 14),
    ("nuc_ipc_sched_v2", 20),
    ("nuc_policy_v2", 65),
    ("nuc_syscall_v2", 25),
    ("nuc_vspace_v2", 16),
    ("nvme_ro", 49),
    ("nvme_rw_walled", 170),
    ("pci_seal_v2", 53),
    ("prod_display_v2", 50),
    ("ptable", 62),
    ("sched", 38),
    ("session_v2", 108),
    ("sha256", 53),
    ("sha256_stream", 26),
    ("shadow_fb", 29),
    ("slots", 7),
    ("sys_gov", 27),
    ("sys_theorem_v2", 16),
    ("system_isolation", 80),
    ("system_isolation_v1", 59),
    ("system_isolation_v2", 62),
    ("term_dirty", 34),
    ("term_fb", 27),
    ("term_grid", 34),
    ("tpm2_aem", 68),
    ("ui_view_proj", 75),
    ("v1l_cache_audit_v2", 47),
    ("validator", 89),
    ("validator_v2", 67),
    ("vault_fs_v5", 39),
    ("vtd", 152),
    ("vtd_nvme", 36),
    ("vtd_nvme_rw", 20),
];

/// Validate strict ascending order (no duplicates) and non-zero floors in O(f).
pub fn validate_table(table: &[(&str, usize)]) -> Result<(), String> {
    let mut prev: Option<&str> = None;
    for &(k, v) in table {
        if v == 0 {
            return Err(format!("invalid zero verified floor for `{k}`"));
        }
        if let Some(p) = prev {
            if k <= p {
                return Err(format!(
                    "floors table unsorted or duplicate entry: `{k}` after `{p}`"
                ));
            }
        }
        prev = Some(k);
    }
    Ok(())
}

static TABLE_VALID: OnceLock<Result<(), String>> = OnceLock::new();

pub fn floor(name: &str) -> Result<usize, String> {
    if let Err(e) = TABLE_VALID.get_or_init(|| validate_table(&FLOORS)) {
        return Err(e.clone());
    }
    match FLOORS.binary_search_by_key(&name, |&(k, _)| k) {
        Ok(idx) => {
            let v = FLOORS[idx].1;
            if v == 0 {
                return Err(format!("invalid zero verified floor for `{name}`"));
            }
            Ok(v)
        }
        Err(_) => Err(format!("unknown crate `{name}` in verified floor table")),
    }
}
