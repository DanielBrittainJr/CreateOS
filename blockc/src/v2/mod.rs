//! Explicit V2 source mode. Only the host compiler knows about the IR and emitter.
mod blobs;
mod checks;
mod lower;
mod oracle;
mod spec;
mod syntax;
mod workloads;

pub use blobs::{compile_file, emit};
use block_emit_v2_isa::Chunk;
use block_emit_v2_ops::{emit_v2, s1, Verdict};
use block_ir_v2::{OpV1, OpV2};
use lower::{lower_v2, resolve_v2, Resolved};
use oracle::SpecTypeOracle;
pub(crate) use spec::SpecBeatV2;
use syntax::Program;
use validator::{validate_block, BlockReport};

type Result<T> = std::result::Result<T, String>;
const ENGINE: &str = include_str!("../../examples/create_engine_v2.block");
const TIMELINE: &str = include_str!("../../examples/fastcut_timeline_v2.block");

struct Image {
    bytes: Vec<u8>,
    report: BlockReport,
    end: usize, // exclusive source op index, for prefix differential checks
    indexed: usize,
}
struct Compiled<'s> {
    program: Program<'s>,
    resolved: Resolved<'s>,
    ops: Vec<OpV2>,
    images: Vec<Image>,
    digest: [u8; 32],
}

// Check the exact packed bytes. A leaf's jumps target its own validated
// listing. Retain the stack/context restore and the next leaf's setup.
// Only an interior terminal UD2 is removed. No jump displacement changes.
// S1 is a single-index-window recognizer, so run it on every matching
// sealed listing and bind that listing to the corresponding image slice.
fn check_image(bytes: &[u8], leaves: &[Chunk], ops: &[OpV2]) -> Result<(BlockReport, usize)> {
    if leaves.is_empty() || ops.len() != leaves.len() {
        return Err("missing packed operation".into());
    }
    let mut offset = 0;
    let mut insns = 1;
    let mut indexed = 0;
    for (leaf, op) in leaves.iter().zip(ops) {
        let body = leaf
            .as_bytes()
            .strip_suffix(&[15, 11])
            .ok_or("missing leaf terminator")?;
        if bytes.get(offset..offset + body.len()) != Some(body) {
            return Err("packed leaf differs from S1 input".into());
        }
        offset += body.len();
        insns += leaf.count() - 1;
        let scatter = match op {
            OpV2::Gather { .. } => false,
            OpV2::ScatterCombine { .. }
            | OpV2::ScatterFetchAdd { .. }
            | OpV2::Legacy {
                op: OpV1::Scatter { .. },
            } => true,
            _ => continue,
        };
        if s1(leaf, scatter) != Verdict::Clean {
            return Err("S1 rejected indexed operation".into());
        }
        indexed += 1;
    }
    if bytes.get(offset..) != Some(&[15, 11][..]) {
        return Err("wrong packed suffix".into());
    }
    let report = validate_block(bytes, 512)
        .map_err(|e| format!("packed validation: {}", crate::fmt_val_err(e)))?;
    if report.uses_avx2
        || report.byte_len != bytes.len()
        || report.insn_count != insns
        || report.sha256 != sha256::sha256_bytes(bytes)
    {
        return Err("packed report disagrees with listing or SHA-256".into());
    }
    Ok((report, indexed))
}
fn pack(ops: &[OpV2], r: &Resolved<'_>, end: usize, export: Option<u8>) -> Result<Image> {
    let mut bytes = Vec::with_capacity(4096);
    let mut leaves = Vec::with_capacity(ops.len().min(32));
    let mut count = 1;
    for (i, &op) in ops.iter().enumerate() {
        let last = if i + 1 == ops.len() { export } else { None };
        let leaf = emit_v2(op, r.layout.ro_mask, r.layout.rw_mask, last)
            .ok_or_else(|| format!("V2 emitter rejected operation {}", end - ops.len() + i))?;
        count += leaf.count() - 1;
        if count > 512 || bytes.len() + leaf.as_bytes().len() > 4096 {
            return Err(format!(
                "chunk exceeds 512 instructions or 4096 bytes at operation {}",
                end - ops.len() + i
            ));
        }
        bytes.extend_from_slice(
            leaf.as_bytes()
                .strip_suffix(&[15, 11])
                .ok_or("bad terminal")?,
        );
        leaves.push(leaf);
    }
    bytes.extend_from_slice(&[15, 11]);
    let (report, indexed) = check_image(&bytes, &leaves, ops)?;
    Ok(Image {
        bytes,
        report,
        end,
        indexed,
    })
}
fn compile(source: &str) -> Result<Compiled<'_>> {
    let program = syntax::parse(source)?;
    let resolved = resolve_v2(&program)?;
    SpecTypeOracle::check(&program)?;
    let ops = lower_v2(&program, &resolved)?;
    let mut images = Vec::with_capacity(program.chunks.len());
    let mut start = 0;
    for (slot, group) in program.chunks.iter().enumerate() {
        let end = start + group.len();
        let export = if end == ops.len() {
            resolved.export
        } else {
            None
        };
        let image = pack(&ops[start..end], &resolved, end, export)
            .map_err(|e| format!("{} slot {slot}: {e}", program.name))?;
        images.push(image);
        start = end;
    }
    let digest = blobs::digest(&resolved, &images);
    Ok(Compiled {
        program,
        resolved,
        ops,
        images,
        digest,
    })
}

pub fn verify() -> Result<()> {
    checks::controls()?;
    let ce = compile(ENGINE)?;
    let fc = compile(TIMELINE)?;
    workloads::flagships(&ce, &fc)?;
    blobs::fresh(&ce, &fc)?;
    checks::timings(&ce, &fc)
}
