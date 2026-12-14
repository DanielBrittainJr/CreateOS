//! Host answers in ordinary Rust. No IR evaluation or guest data.
use super::*;
pub(super) const NAMES: [&str; 15] = [
    "uniform",
    "clustered",
    "hostile-empty",
    "playback",
    "revision-mismatch",
    "edit",
    "empty",
    "single",
    "tail31",
    "alphabet32",
    "alphabet1",
    "fuel33",
    "ascending",
    "reverse",
    "equal",
];
pub(super) fn app(g: usize) -> usize {
    match g {
        0..=2 => 0,
        3 => 1,
        4 | 5 => 2,
        6..=11 => 3,
        _ => 4,
    }
}
pub(super) fn search(g: usize) -> (usize, usize, usize) {
    [
        (0, 1, 0),
        (1, 1, 1),
        (4093, 31, 31),
        (4096, 32, 32),
        (4095, 1, 32),
        (4096, 32, 33),
    ][g - 6]
}
pub(super) type Columns = [Vec<i64>; 32];
pub(super) fn inputs(g: usize, caps: &[u16; 32]) -> Columns {
    std::array::from_fn(|r| {
        (0..caps[r] as usize)
            .map(|i| {
                if r >= 16 {
                    return 0;
                }
                let j = i as i64;
                match g {
                    0..=2 => match r {
                        0..=2 if g == 1 => [2, 1, 7][r],
                        0..=2 => [j % 16, j / 16 % 16, j / 256 * 4][r],
                        3..=5 => ((j + r as i64) % 2) * i64::from(g != 1),
                        6 => {
                            if g == 2 {
                                0
                            } else {
                                1 + j % 13
                            }
                        }
                        7 => {
                            if i % 29 == 0 {
                                u32::MAX as i64
                            } else {
                                (j * 7) % 3072
                            }
                        }
                        _ => 1 + j % 3,
                    },
                    3..=5 => match r {
                        0 => {
                            if g == 3 {
                                4
                            } else {
                                5
                            }
                        }
                        1 => j % 2,
                        2 => i64::from(i % 7 != 0),
                        3 => 65536 + (j % 4) * 16384,
                        4 => j % 9,
                        5 => j % 5,
                        6 => [1, 11, 31][i],
                        7 => [5, 7, 4][i],
                        8 => [2, 1, 2][i],
                        _ => {
                            if g == 4 {
                                1
                            } else {
                                3
                            }
                        }
                    },
                    6..=11 => {
                        let (_, q, limit) = search(g);
                        match r {
                            0 => j % 256,
                            1 => {
                                j + if g == 7 {
                                    0
                                } else if g == 10 {
                                    254
                                } else {
                                    224
                                }
                            }
                            _ => [q as i64, limit as i64][i],
                        }
                    }
                    12 => j,
                    13 => 4095 - j,
                    _ => 1,
                }
            })
            .collect()
    })
}
struct Reference<'a> {
    p: &'a Program,
    cols: Columns,
    active: [u16; 32],
}
impl Reference<'_> {
    fn write(&mut self, name: &str, values: Vec<i64>) {
        let i = (16..32)
            .find(|&i| self.p.names[i] == name)
            .unwrap_or_else(|| panic!("missing {name}"));
        assert!(values.len() <= self.cols[i].len());
        self.active[i] = values.len() as u16;
        self.cols[i][..values.len()].copy_from_slice(&values);
    }
    // Filter leaves the old suffix in place until the guest collects outputs.
    fn prefill(&mut self, name: &str, values: Vec<i64>) {
        self.write(name, values);
    }
    fn engine(&mut self, x: &Columns) -> i64 {
        let mut hp = x[6].clone();
        for (&id, &loss) in x[7].iter().zip(&x[8]) {
            if let Some(h) = hp.get_mut(id as usize) {
                *h = (*h - loss).max(0);
            }
        }
        let [a, b, c] = std::array::from_fn(|r| {
            x[r].iter()
                .zip(&x[r + 3])
                .map(|(p, v)| p + v)
                .collect::<Vec<_>>()
        });
        let mut bins = vec![Vec::new(); 1024];
        let mut visible = vec![];
        for i in 0..4096 {
            let cell = a[i] % 16 + 16 * (b[i] % 16) + 256 * (c[i] % 4);
            bins[cell as usize].push(i as i64);
            if hp[i] > 0 && a[i] < 12 && b[i] < 10 && c[i] < 48 {
                visible.push((c[i], i as i64));
            }
        }
        let mut ids = vec![];
        let mut offsets = vec![];
        for bin in bins {
            offsets.push(ids.len() as i64);
            ids.extend(bin);
        }
        let mut slots = vec![0; 4096];
        for (position, &id) in ids.iter().enumerate() {
            slots[id as usize] = position as i64;
        }
        let mut mask = vec![0; 4096];
        for &(_, id) in &visible {
            mask[id as usize] = 1;
        }
        self.write("slot", slots);
        self.write(
            "cursor",
            offsets[1..].iter().copied().chain([4096]).collect(),
        );
        self.write("visible", mask);
        self.write("ids", (0..4096).collect());
        self.write("cell_offsets", offsets);
        self.write("sorted_slots", ids);
        self.prefill("cell", c.clone());
        self.prefill("draw_list", c.iter().map(|&z| i64::from(z < 48)).collect());
        let mut ranks: Vec<_> = (0..visible.len()).collect();
        ranks.sort_by_key(|&i| visible[i].0);
        self.write("cell", ranks.into_iter().map(|i| i as i64).collect());
        visible.sort_by_key(|v| v.0);
        self.write("draw_list", visible.iter().map(|v| v.1).collect());
        self.write("depth", visible.iter().map(|v| v.0).collect());
        for (n, v) in [
            ("px", a),
            ("py", b),
            ("pz", c),
            ("hp", hp),
            ("vx", x[3].clone()),
            ("vy", x[4].clone()),
            ("vz", x[5].clone()),
        ] {
            self.write(n, v);
        }
        visible.len() as i64
    }
    fn timeline(&mut self, x: &Columns, edit: bool) -> i64 {
        let time = x[0][0];
        let mut start = x[4].clone();
        let mut z = x[5].clone();
        if edit {
            for i in 0..3 {
                let id = x[6][i] as usize;
                start[id] = x[7][i];
                z[id] = x[8][i];
            }
            self.write("start", start.clone());
            self.write("z", z.clone());
        }
        let mut ids: Vec<_> = (0..1024)
            .filter(|&i| x[2][i] != 0 && (start[i]..start[i] + 4).contains(&time))
            .collect();
        let mut ranks: Vec<_> = (0..ids.len()).collect();
        ranks.sort_by_key(|&i| z[ids[i]]);
        self.write("tags", ranks.into_iter().map(|i| i as i64).collect());
        let mut mask = vec![0; 1024];
        let mut scaled = vec![0; 1024];
        for &i in &ids {
            mask[i] = 1;
            scaled[i] = x[3][i] / 2;
        }
        self.write("ids", (0..1024).collect());
        self.write("since", start.iter().map(|v| v - time).collect());
        self.write(
            "recent",
            start.iter().map(|v| i64::from(v - time > -4)).collect(),
        );
        self.write("live", mask);
        self.write("quiet", vec![0; 1024]);
        self.write("scaled", scaled);
        ids.sort_by_key(|&i| z[i]);
        assert!(ids.windows(2).any(|p| z[p[0]] == z[p[1]]));
        let mut buses = vec![0; 2];
        for &i in &ids {
            buses[x[1][i] as usize] += x[3][i] / 2;
        }
        self.write("tick", vec![time + 1]);
        self.write("buses", buses);
        self.write("layer", ids.iter().map(|&i| z[i]).collect());
        self.write("clip_ids", ids.iter().map(|&i| i as i64).collect());
        if edit {
            x[9][0]
        } else {
            ids.len() as i64
        }
    }
    fn bitap(&mut self, x: &Columns) -> i64 {
        let q = &x[1];
        let mut hits = vec![];
        for (id, name) in x[0].chunks(32).enumerate() {
            let end = name.len().min(x[2][1] as usize);
            if let Some(pos) = name[..end].windows(q.len()).position(|s| s == q) {
                hits.push(((pos + q.len() - 1) as i64, id as i64));
            }
        }
        // Direct prefix/suffix comparison, independent of Shift-And's recurrence.
        let steps = x[2][1].min(32) as usize;
        let mut best = vec![99; 128];
        let mut live = vec![0; 128];
        for &(end, id) in &hits {
            best[id as usize] = end;
            live[id as usize] = 1;
        }
        let mut state = vec![0; 128];
        let mut last = vec![0; 128];
        let mut code = vec![0; 128];
        let mut valid = vec![0; 128];
        if steps > 0 {
            for i in 0..128 {
                let name: Vec<i64> = (0..steps)
                    .map(|j| x[0].get(i * 32 + j).copied().unwrap_or(0))
                    .collect();
                for m in 1..=q.len().min(steps) {
                    if q[..m] == name[steps - m..] {
                        state[i] += 1i64 << (m - 1);
                    }
                }
                last[i] = name[steps - 1];
                code[i] = best[i].min(steps as i64 - 1);
                valid[i] = i64::from(32 * i + steps <= x[0].len());
            }
        }
        self.write(
            "peq",
            (0..256)
                .map(|b| {
                    q.iter()
                        .enumerate()
                        .filter(|(_, x)| **x == b)
                        .map(|(i, _)| 1i64 << i)
                        .sum()
                })
                .collect(),
        );
        self.write("ids", (0..128).collect());
        self.write("base", (0..128).map(|i| 32 * i).collect());
        self.write("best", best);
        self.write("live", live);
        self.write("state", state);
        self.write("code", code);
        self.write("byte", last);
        self.prefill("tags", valid);
        let mut ranks: Vec<_> = (0..hits.len()).collect();
        ranks.sort_by_key(|&i| hits[i].0);
        self.write("tags", ranks.into_iter().map(|i| i as i64).collect());
        hits.sort_by_key(|v| v.0);
        self.write("matches", hits.iter().map(|v| v.1).collect());
        self.write("score", hits.iter().map(|v| v.0).collect());
        hits.len() as i64
    }
}
pub(super) fn expected(g: usize, p: &Program, x: &Columns) -> (Columns, [u16; 32], i64, bool) {
    let mut ans = Reference {
        p,
        cols: x.clone(),
        active: x.each_ref().map(|a| a.len() as u16),
    };
    let scalar = match app(g) {
        0 => ans.engine(x),
        1 | 2 => ans.timeline(x, g != 3),
        3 => ans.bitap(x),
        _ => {
            let mut order: Vec<_> = (0..4096).collect();
            order.sort_by_key(|&i| x[0][i]);
            ans.write("sorted", order.iter().map(|&i| x[0][i]).collect());
            ans.write("order", order.into_iter().map(|i| i as i64).collect());
            4096
        }
    };
    (ans.cols, ans.active, scalar, g == 11)
}
