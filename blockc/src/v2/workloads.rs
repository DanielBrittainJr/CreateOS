//! Live host runs use the same packed bytes as the data-only kernel handoff.
//! A new candidate owns its output columns. Read pointers on later beats
//! borrow the preceding publication directly, including the original capacity.
use super::{blobs, compile, Compiled, Result, SpecBeatV2};
use crate::v2_tests::{AttemptCtxV1L, ScalarOutPageV2};
use block_ir_v2::eval_program_v2;
const ROWS: usize = 4096;
const POISON: i64 = 0x6361_6e61_7279_aa55;
#[derive(Clone, PartialEq)]
struct Frame {
    cols: [Vec<i64>; 16],
    lens: [usize; 16],
    revision: u64,
}
impl Frame {
    fn blank(c: &Compiled<'_>) -> Self {
        Self {
            cols: std::array::from_fn(|_| vec![POISON; ROWS]),
            lens: c.resolved.layout.region_lens,
            revision: 0,
        }
    }
    fn input(&self, c: &Compiled<'_>, r: usize) -> usize {
        if self.revision == 0 {
            r
        } else {
            c.resolved.feedback[r] as usize
        }
    }
    fn get(&self, c: &Compiled<'_>, r: usize) -> &[i64] {
        let id = self.input(c, r);
        &self.cols[id][..self.lens[id]]
    }
    fn publish(&mut self, c: &Compiled<'_>, expected: u64, mut candidate: Self) -> bool {
        if self.revision != expected || candidate.revision != expected + 1 {
            return false;
        }
        for i in 0..16 {
            if (c.resolved.out_mask >> i) & 1 == 0 {
                candidate.cols[i] = Vec::new();
                candidate.lens[i] = 0;
            }
        }
        *self = candidate;
        true
    }
}
fn require(b: bool, msg: &str) -> Result<()> {
    if b {
        Ok(())
    } else {
        Err(msg.to_string())
    }
}

fn beat(c: &Compiled<'_>, prev: &mut Frame) -> Result<Frame> {
    let l = &c.resolved.layout;
    let name = c.program.name;
    let mut dst = Frame::blank(c);
    dst.revision = prev.revision + 1;
    let mut page = Box::new(ScalarOutPageV2 {
        export: 0,
        fuel: 0,
        regs: [0; 32],
        active: l.region_lens.map(|x| x as u64),
        reserved: [0; 462],
    });
    let mut before = Vec::with_capacity(16 * ROWS);
    let mut ptrs = [0; 16];
    if prev.revision > 0 {
        require(c.program.steady, "one-shot program cannot be repeated")?;
    }
    for (r, ptr) in ptrs.iter_mut().enumerate() {
        let col = if (l.ro_mask >> r) & 1 == 1 {
            let from = prev.input(c, r);
            require(
                prev.lens[from] == l.region_lens[r] && prev.cols[from].len() == ROWS,
                "unpublished or shortened input",
            )?;
            &mut prev.cols[from]
        } else {
            &mut dst.cols[r]
        };
        before.extend_from_slice(col);
        if l.region_lens[r] != 0 {
            *ptr = col.as_mut_ptr() as u64;
        }
    }
    let ctx = AttemptCtxV1L {
        ptrs,
        scalar: std::ptr::from_mut(page.as_mut()) as u64,
        lens: page.active,
    };
    let mut spec = SpecBeatV2::source(&c.program, &before);
    for (slot, img) in c.images.iter().enumerate() {
        for stmt in &c.program.chunks[slot] {
            spec.statement(&c.program, stmt);
        }
        // Restart the verified evaluator at the initial state for each prefix.
        let mut reference = before.clone();
        let mut regs = [0; 32];
        let result = eval_program_v2(&c.ops[..img.end], l, &mut reference, &mut regs);
        if !result.ok {
            return Err(format!("{name} slot {slot}: verified IR refused prefix"));
        }
        spec.compare(name, slot, &reference, &regs, result.active_lens)?;
        // SAFETY: only locally compiled, admitted fixtures reach this call.
        // Each nonempty region owns ROWS words with a disjoint allocation.
        // No slice or page reference is held live during machine execution.
        unsafe {
            crate::win_exec::execute_v2_bytes(&img.bytes, &img.report, &ctx)?;
        }
        for r in 0..16 {
            let actual = if (l.ro_mask >> r) & 1 == 1 {
                &prev.cols[prev.input(c, r)]
            } else {
                &dst.cols[r]
            };
            let target = &reference[r * ROWS..(r + 1) * ROWS];
            if let Some(i) = actual.iter().zip(target).position(|(x, y)| x != y) {
                return Err(format!(
                    "{name} slot {slot}: r{r}[{i}] native={} expected={}",
                    actual[i], target[i]
                ));
            }
        }
        let exported = if slot + 1 == c.images.len() {
            spec.exported(&c.program)
        } else {
            0
        };
        if page.export != exported
            || page.regs != regs
            || page.active != result.active_lens.map(|n| n as u64)
            || page.fuel != 0
            || page.reserved != [0; 462]
        {
            return Err(format!(
                "{name} slot {slot}: scalar page disagrees with reference"
            ));
        }
        dst.lens = result.active_lens;
    }
    Ok(dst)
}

fn stable(keys: &[usize], bins: usize, slots: &[i64], offsets: Option<&[i64]>) -> Result<()> {
    // Check a permutation, key order, original ID tie breaks, and each start.
    // This reference never uses the fetch-add cursor algorithm.
    let mut used = vec![false; keys.len()];
    let mut previous = None;
    let mut histogram = vec![0usize; bins];
    for &value in &slots[..keys.len()] {
        let id = value as usize;
        require(
            id < keys.len() && !used[id],
            "missing or duplicate sorted slot",
        )?;
        let key = keys[id];
        require(
            key < bins && previous.is_none_or(|pair| pair < (key, id)),
            "unstable index order",
        )?;
        used[id] = true;
        previous = Some((key, id));
        histogram[key] += 1;
    }
    if let Some(offsets) = offsets {
        let mut base = 0;
        for (i, n) in histogram.into_iter().enumerate() {
            require(offsets[i] == base as i64, "incorrect exclusive cell offset")?;
            base += n;
        }
    }
    Ok(())
}
fn compacted(f: &Frame, d: usize, expected: &[i64]) -> Result<()> {
    require(
        f.lens[d] == expected.len()
            && &f.cols[d][..expected.len()] == expected
            && f.cols[d][expected.len()..].iter().all(|&x| x == POISON),
        "wrong compact prefix, count or tail",
    )
}

fn engine(c: &Compiled<'_>, case: &str, beats: usize) -> Result<()> {
    let mut prev = Frame::blank(c);
    let uniform = matches!(case, "uniform" | "sustained");
    for i in 0..ROWS {
        let k = i as i64;
        let (x, y) = match case {
            "clustered" => (k % 8, k % 11),
            "empty-frustum" => (224 + k % 16, 200 + k % 32),
            "wrap" => (
                if i % 2 == 0 { 0 } else { 255 },
                if i % 2 == 1 { 0 } else { 255 },
            ),
            _ => ((k % 16) * 16 + 8, (k / 16 % 16) * 16 + 8),
        };
        prev.cols[0][i] = x << 16;
        prev.cols[1][i] = y << 16;
        prev.cols[2][i] = match case {
            "clustered" => 0,
            "sustained" => (k % 17 - 8) * 256,
            "wrap" => {
                if x == 0 {
                    -131072
                } else {
                    131072
                }
            }
            _ => (k % 17 - 8) * 2048,
        };
        prev.cols[3][i] = match case {
            "clustered" => 0,
            "sustained" => (k % 13 - 6) * 512,
            "wrap" => {
                if y == 0 {
                    -131072
                } else {
                    131072
                }
            }
            _ => (k % 13 - 6) * 4096,
        };
        prev.cols[4][i] = if case == "sustained" {
            if k % 13 < 3 {
                0
            } else {
                100
            }
        } else if matches!(case, "empty-frustum" | "clustered") {
            100
        } else {
            k % 13 - 1
        };
    }
    let mut draws = Vec::new();
    for rev in 0..beats {
        let next = beat(c, &mut prev)?;
        let mut cells = Vec::with_capacity(ROWS);
        let mut visible = Vec::new();
        for i in 0..ROWS {
            let state = |r| prev.get(c, r)[i];
            let x = (state(0) + state(2)).rem_euclid(256 * 65536);
            let y = (state(1) + state(3)).rem_euclid(256 * 65536);
            let hp = (state(4) - 1).max(0);
            let damp = |v: i64| (v * 255).div_euclid(256);
            for (r, v) in [x, y, damp(state(2)), damp(state(3)), hp]
                .into_iter()
                .enumerate()
            {
                require(
                    next.cols[5 + r][i] == v,
                    "integration, damping or decay mismatch",
                )?;
            }
            cells.push((x / 1048576 + 16 * (y / 1048576)) as usize);
            if x < 192 * 65536 && y < 160 * 65536 && hp > 0 {
                visible.push(i as i64);
            }
        }
        if uniform {
            require(
                cells.iter().enumerate().all(|(i, &k)| k == i % 256),
                "distribution is not uniform",
            )?;
        }
        if case == "sustained" {
            require(visible.len() == 1477, "sustained draw work drifted")?;
        }
        if case == "clustered" {
            require(cells.iter().all(|&k| k == 0), "pileup escaped cell zero")?;
            require(visible.len() == ROWS, "pileup failed to fill draw list")?;
        }
        if case == "empty-frustum" {
            require(visible.is_empty(), "frustum was not empty")?;
        }
        stable(&cells, 256, &next.cols[11], Some(&next.cols[10]))?;
        compacted(&next, 12, &visible)?;
        draws.push(visible.len());
        require(
            prev.publish(c, rev as u64, next),
            "CreateEngine publication failed",
        )?;
    }
    println!("[PASS] CreateEngine {case} N=4096 beats={beats} initial installs=1 re-installs=0 draws={draws:?}, 3-way parity, stable bijection, offsets and tails");
    Ok(())
}

fn timeline(c: &Compiled<'_>, sustained: bool) -> Result<()> {
    let mut prev = Frame::blank(c);
    for i in 0..1024 {
        prev.cols[0][i] = if sustained {
            // 24 starts/frame for 40 frames, then one per frame for SMI retries.
            if i < 960 {
                (i / 24) as i64
            } else {
                (i - 920) as i64
            }
        } else {
            ((i / 64) % 8) as i64
        };
        prev.cols[1][i] = ((i * 37 + 11) % 64) as i64;
    }
    for k in 0..4096 {
        prev.cols[2][k] = ((k * 7919) % 65536 + 1) as i64;
    }
    prev.cols[3][0] = 0;
    let mut sampled = [false; 4096];
    let mut counts = Vec::new();
    let beats = if sustained { 108 } else { 12 };
    for tick in 0..beats {
        if tick == 1 {
            // Run a candidate and lose a revision race at publication.
            let saved = prev.clone();
            let stale = beat(c, &mut prev)?;
            require(
                !prev.publish(c, 0, stale) && prev == saved,
                "stale revision changed the active snapshot",
            )?;
        }
        let next = beat(c, &mut prev)?;
        require(
            prev.get(c, 3) == [tick] && next.cols[7][0] == tick + 1,
            "playhead failed to advance",
        )?;
        for r in 0..3 {
            let old = prev.get(c, r);
            require(&next.cols[r + 4][..old.len()] == old, "lost timeline input")?;
        }
        let mut audio = [0i64; 64];
        let mut opacity = [0i64; 64];
        let mut active = Vec::new();
        let mut lanes = Vec::new();
        for i in 0..1024 {
            let track = prev.get(c, 1)[i] as usize;
            let local = tick - prev.get(c, 0)[i];
            lanes.push(track % 32);
            if (0..4).contains(&local) {
                let k = 4 * i + local as usize;
                sampled[k] = true;
                let gain = prev.get(c, 2)[k];
                active.push(i as i64);
                audio[track] += gain;
                opacity[track] += gain * gain / 65536;
            }
        }
        require(
            next.cols[10][..64] == audio && next.cols[11][..64] == opacity,
            "wrong 64-track mix",
        )?;
        stable(&lanes, 32, &next.cols[8], None)?;
        compacted(&next, 9, &active)?;
        counts.push(active.len());
        require(
            prev.publish(c, tick as u64, next),
            "timeline publication failed",
        )?;
    }
    if sustained {
        require(
            counts[..94].iter().all(|&n| n > 0),
            "inactive timed playhead",
        )?;
    }
    require(
        counts.last() == Some(&0) && sampled.iter().all(|&x| x),
        "missing empty playhead or unsampled key",
    )?;
    println!("[PASS] FastCut 64 tracks, 1024 clips, 32 lanes, 4096/4096 keys sampled, audio and opacity, {beats} beats active={counts:?}, no re-install, stale revision rejected, 3-way parity");
    Ok(())
}
// This exact input also feeds the generated Ring-3 control program.
pub(super) const HOSTILE: &str = "v2 Hostile once {
    ro bad i64 6; ro seed i64 256;
    out table i64 256; out old i64 9; out values i64 6; out slots i64 4096;
    scratch inc i64 6;
    chunk { table = copy seed; inc = const 1; table = scatter_fetch_add bad inc old; }
    chunk { values = gather table bad; slots = const -41; slots = scatter old inc; }
}";

fn hostile() -> Result<()> {
    let c = compile(HOSTILE)?;
    let mut f = Frame::blank(&c);
    f.cols[0][..6].copy_from_slice(&[-1, 256, 4096, 4608, -513, i64::MIN]);
    for (i, n) in f.cols[1][..256].iter_mut().enumerate() {
        *n = i as i64 + 37;
    }
    let out = beat(&c, &mut f)?;
    require(
        out.cols[2][..256] == f.cols[1][..256]
            && out.cols[3][..9] == [-1; 9]
            && out.cols[4][..6] == [0; 6]
            && out.cols[5].iter().all(|&v| v == -41),
        "hostile index corruption",
    )?;
    println!("[PASS] Hostile indices -1,256,4096,4608,-513,i64::MIN, 3 S1 windows, untouched table and slots, zero gathers, -1 fetch and tail");
    Ok(())
}
pub(super) fn flagships(ce: &Compiled<'_>, fc: &Compiled<'_>) -> Result<()> {
    for c in [ce, fc] {
        blobs::describe(c);
    }
    require(
        ce.resolved.layout.ro_mask == 31
            && ce.resolved.out_mask == 0x1fe0
            && ce.resolved.layout.rw_mask == 0xffe0
            && ce.resolved.feedback == [5, 6, 7, 8, 9]
            && ce.resolved.layout.region_lens
                == std::array::from_fn(|i| if matches!(i, 10 | 14) { 256 } else { 4096 }),
        "CreateEngine ABI mismatch",
    )?;
    require(
        fc.resolved.layout.ro_mask == 15
            && fc.resolved.out_mask == 0xff0
            && fc.resolved.layout.rw_mask == 0xfff0
            && fc.resolved.feedback == [4, 5, 6, 7]
            && fc.resolved.layout.region_lens
                == [
                    1024, 1024, 4096, 1, 1024, 1024, 4096, 1, 1024, 1024, 64, 64, 1024, 32, 1024,
                    1024,
                ],
        "FastCut ABI mismatch",
    )?;
    for (c, windows) in [(ce, 3), (fc, 7)] {
        require(
            c.resolved.export == Some(0)
                && c.images.len() <= 8
                && c.images.iter().map(|img| img.indexed).sum::<usize>() == windows,
            "missing export, slot or indexed workload",
        )?;
    }
    engine(ce, "uniform", 3)?;
    engine(ce, "clustered", 3)?;
    engine(ce, "wrap", 1)?;
    hostile()?;
    engine(ce, "empty-frustum", 1)?;
    timeline(fc, false)?;
    // One warm-up + 31 samples + up to 62 excluded attempts on the laptop.
    engine(ce, "sustained", 94)?;
    engine(ce, "clustered", 94)?;
    timeline(fc, true)
}
pub(super) fn exercise(source: &str) -> Result<()> {
    let c = compile(source)?;
    let mut f = Frame::blank(&c);
    for (r, col) in f.cols.iter_mut().enumerate() {
        for (i, x) in col.iter_mut().enumerate() {
            *x = [i64::MIN, i64::MAX, 0, -1, 1, 2, 65537, -65537, 3, 5, 7, 9][(r + i) % 12];
        }
    }
    beat(&c, &mut f)?;
    Ok(())
}

// Use two independently valid outputs with identical layouts. First
// substitute only the lowered operation, then only the admitted image.
// This identifies which of the two comparisons caught each disagreement.
pub(super) fn disagreement_controls() -> Result<()> {
    let mut a = compile("v2 A once { out y i64 7; chunk { y = const 53; } }")?;
    let mut b = compile("v2 B once { out y i64 7; chunk { y = const 71; } }")?;
    for c in [&a, &b] {
        beat(c, &mut Frame::blank(c))?;
    }
    std::mem::swap(&mut a.ops, &mut b.ops);
    let wrong_ir = beat(&a, &mut Frame::blank(&a)).err();
    require(
        wrong_ir.is_some_and(|e| e.contains("SpecBeatV2 memory mismatch")),
        "lowering control escaped",
    )?;
    std::mem::swap(&mut a.ops, &mut b.ops);
    std::mem::swap(&mut a.images, &mut b.images);
    let wrong_code = beat(&a, &mut Frame::blank(&a)).err();
    require(
        wrong_code.is_some_and(|e| e.contains("native=71 expected=53")),
        "machine-code control escaped",
    )?;
    println!("[PASS] SpecBeatV2 caught the wrong IR and the host comparison caught a different admitted image");
    Ok(())
}
