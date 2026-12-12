//! Single canonical verified-count floor table for CreateOS v2.
//!
//! Sorted strictly ascending by crate name (checked once per process via `OnceLock`
//! in `validate_table`) so duplicate names and zero floors fail closed and lookup is O(log f).
//! Every consumer (`prove`, `blockc`, `seed-check`, and `self-test` Suite 9a) reads from
//! this table so no path can silently accept a lower proof floor than another.

use std::sync::OnceLock;

pub const FLOORS: [(&str, usize); 18] = [
    ("beat_pub", 103),
    ("block_emit", 334),
    ("block_emit_v1", 336),
    ("block_ir", 213),
    ("block_ir_v1", 426),
    ("boot_guards", 155),
    ("build/cost_gate", 8),
    ("build/ecs_graph", 30),
    ("build/release_gate", 15),
    ("cap_pt", 53),
    ("ptable", 62),
    ("sched", 35),
    ("sha256", 30),
    ("slots", 7),
    ("sys_gov", 10),
    ("system_isolation", 70),
    ("validator", 88),
    ("vtd", 130),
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
