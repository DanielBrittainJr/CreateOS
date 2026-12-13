//! Windows host adapter. A single publisher attempt spans all chunks.
//! Page frame numbers model disjoint grants. Windows enforces the real
//! read-only pages and the existing validated, executable host trampoline.
use crate::ast::ProgramAst;
use crate::lower_v1::{regions, CompiledSourceBeatV1, EXPORT_REG};
use crate::{AttemptCtxV1, ExecV1Block, RoCtxPage, RoPageBuf};
use beat_pub::{
    AttemptDescriptor, AttemptPageGrant, BeatPublisher, BeginOutcome, PublishOutcome, PublisherAuthority,
    SnapView, KERNEL_RESERVED_TOP_PFN, MAX_ATTEMPT_RO_PAGES, MAX_ATTEMPT_RW_PAGES, MAX_PUB_COLS,
    MAX_PUB_ROWS,
};
use block_ir_v1::{exec_prog_v1, MAX_REGIONS, MAX_REGS};
use std::sync::Mutex;

pub type Table = [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS];
pub type Publisher = Mutex<BeatPublisher>;

pub fn make_disjoint_grant(
    ro_count: usize,
    rw_count: usize,
    declared_out_count: usize,
    pfn_base: u64,
) -> AttemptPageGrant {
    let mut ro_pfns = [0u64; MAX_ATTEMPT_RO_PAGES];
    for i in 0..ro_count {
        ro_pfns[i] = pfn_base + 10 + (i as u64);
    }
    let mut rw_pfns = [0u64; MAX_ATTEMPT_RW_PAGES];
    for i in 0..rw_count {
        rw_pfns[i] = pfn_base + 30 + (i as u64);
    }
    AttemptPageGrant {
        dom_id: 0,
        ctx_pfn: pfn_base,
        code_pfn: pfn_base + 1,
        stack_pfn: pfn_base + 2,
        scalar_out_pfn: pfn_base + 3,
        ro_in_pfns: ro_pfns,
        ro_in_count: ro_count,
        rw_out_pfns: rw_pfns,
        rw_out_count: rw_count,
        declared_out_count,
    }
}

pub fn publisher(cols: Table, n: usize, width: usize, scalar: i64) -> Result<Publisher, String> {
    PublisherAuthority::new()
        .map_err(|_| "publisher authority unavailable")?
        .create_publisher(0, cols, n, width, scalar)
        .map(Mutex::new)
        .map_err(|_| "invalid initial snapshot".into())
}

pub fn locked<T>(
    p: &Publisher,
    f: impl FnOnce(&mut BeatPublisher) -> Result<T, String>,
) -> Result<T, String> {
    let mut state = p.lock().map_err(|_| "publisher mutex poisoned")?;
    state.acquire_lock().map_err(|_| "publisher lock unavailable")?;
    let res = f(&mut state);
    state.release_lock().map_err(|_| "publisher unlock failed")?;
    res
}

pub fn active(p: &Publisher) -> Result<SnapView, String> {
    locked(p, |s| s.read_active().map_err(|_| "cannot read active snapshot".into()))
}

pub struct Runner<'a> {
    ast: &'a ProgramAst,
    program: &'a CompiledSourceBeatV1,
    code: Vec<ExecV1Block>,
    inputs: Vec<(usize, usize, RoPageBuf)>,
    ctx: RoCtxPage,
}

pub fn orbit_inputs() -> Table {
    let mut input = [[0; 8]; 8];
    input[0] = [16384, 65536, -65536, 131072, -131072, 196608, -1, 49152];
    input[1] = [0, 0, 32768, 0, 65536, 65536, 32768, 0];
    input[2] = [16384, 0, 16384, -8192, 12288, -4096, 9999, -131072];
    input[3] = [-16384, 49152, -32768, 32768, -24576, 16384, -9999, 0];
    input
}

impl<'a> Runner<'a> {
    pub fn new(ast: &'a ProgramAst, program: &'a CompiledSourceBeatV1) -> Result<Self, String> {
        let code =
            program.chunks.iter().map(|c| ExecV1Block::from_emitted(&c.emitted)).collect::<Result<_, _>>()?;
        let mut inputs = Vec::new();
        for (i, col) in program.cols.iter().enumerate() {
            if let Some(id) = col.ro_region {
                inputs.push((i, id as usize, RoPageBuf::from_i64_slice(&[0; MAX_PUB_ROWS])?));
            }
        }
        let ctx = RoCtxPage::from_ctx(&AttemptCtxV1 {
            region_ptrs: [0; MAX_REGIONS],
            scalar_out_ptr: 0,
        })?;
        Ok(Self { ast, program, code, inputs, ctx })
    }

    pub fn attempt(&mut self, p: &Publisher, interrupt: bool) -> Result<(PublishOutcome, SnapView), String> {
        let base = active(p)?;
        let prog = self.program;
        if base.ncols != prog.cols.len() || base.nrows > MAX_PUB_ROWS {
            return Err("publisher shape differs from the source table".into());
        }
        if interrupt && self.code.len() < 2 {
            return Err("interruption requires a nonempty prefix".into());
        }
        let desc = AttemptDescriptor {
            beat_id: base.version.checked_add(1).ok_or("version exhausted")?,
            program_ver: 1,
            program_digest: prog.program_digest,
            base_version: base.version,
            base_cursor: base.cursor,
            target_cursor: base.cursor.checked_add(1).ok_or("cursor exhausted")?,
            expected_nrows: base.nrows,
            // One candidate page per logical column plus a private scratch page.
            grant: make_disjoint_grant(
                prog.ro_input_mask.count_ones() as usize,
                base.ncols + 1,
                base.ncols,
                KERNEL_RESERVED_TOP_PFN + 0x100,
            ),
        };
        let mut cap = locked(p, |s| match s.begin_attempt(&desc) {
            Ok(BeginOutcome::Started { cap, .. }) => Ok(cap),
            _ => Err("publisher refused attempt".into()),
        })?;
        cap.start_dispatch().map_err(|_| "dispatch failed")?;
        let result = self.execute(&base, interrupt);
        // A parity or host failure must also revoke the cap and withhold the attempt.
        let (cols, scalar) = result.as_ref().copied().unwrap_or((base.cols, base.scalar_export));
        let mut receipt = cap
            .complete_and_revoke(false, interrupt || result.is_err(), cols, base.nrows, base.ncols, scalar)
            .map_err(|_| "cannot retire attempt")?;
        let (outcome, view) = locked(p, |s| {
            let outcome = s.publish_or_withhold_attempt(&mut receipt).map_err(|_| "publication failed")?;
            Ok((outcome, s.read_active().map_err(|_| "active snapshot unavailable")?))
        })?;
        if let Err(error) = result {
            if outcome != PublishOutcome::WithheldInterrupted || view != base {
                return Err("failed execution was not withheld".into());
            }
            return Err(error);
        }
        match outcome {
            PublishOutcome::Published { slot, version, cursor }
                if !interrupt
                    && slot == view.slot
                    && version == desc.beat_id
                    && cursor == desc.target_cursor
                    && view.version == version
                    && view.cursor == cursor
                    && view.beat_id == desc.beat_id
                    && view.program_ver == desc.program_ver
                    && view.ncols == base.ncols
                    && view.nrows == base.nrows
                    && view.cols == cols
                    && view.scalar_export == scalar => {}
            PublishOutcome::WithheldInterrupted if interrupt && view == base => {}
            _ => return Err("publisher snapshot or cursor mismatch".into()),
        }
        Ok((outcome, view))
    }

    pub fn time_raw_orbit(&self, input: &Table, expected: &SnapView, count: usize) -> Result<u128, String> {
        let p = self.program;
        let code = &self.code;
        let mut mem = [[0x5a5a_5a5a_5a5a_5a5ai64; MAX_PUB_ROWS]; MAX_REGIONS];
        let mut scalar = -7i64;
        let mut pages = Vec::new();
        let mut ptrs = std::array::from_fn(|r| mem[r].as_mut_ptr() as u64);
        for (i, col) in p.cols.iter().enumerate() {
            if let Some(r) = col.ro_region {
                let page = RoPageBuf::from_i64_slice(&input[i])?;
                ptrs[r as usize] = page.as_ptr() as u64;
                pages.push(page);
            }
        }
        let ctx = RoCtxPage::from_ctx(&AttemptCtxV1 {
            region_ptrs: ptrs,
            scalar_out_ptr: std::ptr::addr_of_mut!(scalar) as u64,
        })?;
        let start = std::time::Instant::now();
        for _ in 0..count {
            for block in code {
                // SAFETY: from_emitted checked bytes, digest and ABI. All disjoint
                // 8-row buffers, read-only mappings and scalar live through the calls.
                unsafe {
                    block.call_raw(ctx.as_ref(), MAX_PUB_ROWS);
                }
            }
        }
        let elapsed = start.elapsed().as_nanos();
        if scalar != expected.scalar_export
            || p.cols
                .iter()
                .enumerate()
                .any(|(i, col)| mem[col.out_region as usize] != expected.cols[i])
        {
            return Err("raw timing batch parity".into());
        }
        Ok(elapsed)
    }

    fn execute(&mut self, base: &SnapView, interrupt: bool) -> Result<(Table, i64), String> {
        let p = self.program;
        let n = base.nrows;
        let count = self.code.len() - usize::from(interrupt);
        let mut regions_hw = [[0x5a5a_5a5a_5a5a_5a5ai64; MAX_PUB_ROWS]; MAX_REGIONS];
        for (i, region, page) in &mut self.inputs {
            regions_hw[*region] = base.cols[*i];
            page.replace(&base.cols[*i])?;
        }
        let initial = regions_hw;
        let mut ptrs = std::array::from_fn(|i| regions_hw[i].as_mut_ptr() as u64);
        for (_, i, page) in &self.inputs {
            ptrs[*i] = page.as_ptr() as u64;
        }
        let mut scalar = base.scalar_export;
        // Private scratch and the scalar are fresh for each attempt. Rewrite
        // their pointers even on retry, before any call can read this page.
        self.ctx.refresh(&AttemptCtxV1 {
            region_ptrs: ptrs,
            scalar_out_ptr: std::ptr::addr_of_mut!(scalar) as u64,
        })?;
        for (i, code) in self.code[..count].iter().enumerate() {
            // SAFETY: the validator checked the code and ABI. Each pointer above
            // lives through the last call, has n accessible rows and is disjoint.
            unsafe {
                code.call_raw(self.ctx.as_ref(), n);
            }
            if !p.chunks[i].emitted.has_scalar_export() && scalar != base.scalar_export {
                return Err(format!("chunk {i} wrote scalar before final export"));
            }
        }
        for (_, id, page) in &self.inputs {
            if page.as_slice() != initial[*id] {
                return Err("read-only input changed".into());
            }
        }

        // Execute the same prefix as one IR program, without chunk resets.
        let mut mem: Vec<_> = initial.iter().flat_map(|col| col[..n].iter().copied()).collect();
        let mut regs = [0x1234i64; MAX_REGS];
        let hi = p.chunks[count - 1].range.end;
        let ir = exec_prog_v1(&p.whole_ops[..hi], &regions(n), &mut mem, &mut regs);
        if !ir.ok || ir.fuel_exhausted || ir.steps > p.work_bound {
            return Err("IR v1 rejected or exceeded its certified bound".into());
        }
        for (i, col) in regions_hw.iter().enumerate() {
            if col[..n] != mem[i * n..(i + 1) * n] || col[n..] != initial[i][n..] {
                return Err(format!("IR/silicon mismatch in region {i} after {count} chunks"));
            }
        }
        let mut cols = base.cols;
        for (i, col) in p.cols.iter().enumerate() {
            cols[i][..n].copy_from_slice(&regions_hw[col.out_region as usize][..n]);
        }
        if !interrupt {
            let input = p
                .cols
                .iter()
                .enumerate()
                .map(|(i, c)| (c.name.clone(), base.cols[i][..n].to_vec()))
                .collect();
            let ast = self.ast.eval_beat_v1_table(&p.name, &input, n)?;
            for (i, c) in p.cols.iter().enumerate() {
                if ast.cols[&c.name] != cols[i][..n] {
                    return Err(format!("AST/IR/silicon mismatch in column {}", c.name));
                }
            }
            if ast.scalar_export != p.scalar_export.as_ref().map(|name| (name.clone(), scalar))
                || (p.scalar_export.is_some() && regs[EXPORT_REG as usize] != scalar)
            {
                return Err("AST/IR/silicon scalar mismatch".into());
            }
        }
        Ok((cols, scalar))
    }
}
