//! The sums that the quantum field lab spends its time on, with the same meaning as in demos/parts/field-work.js: a table times a list,
//! the height of every ball of a sheet that has been poked, and the trail of a packet.

use crate::{read, write};

/// Σₘ table[i, m]·by[m] for each row i. Eight sums at a time, which SIMD takes two by two.
fn times(table: &[f64], by: &[f64], out: &mut [f64]) {
    const LANES: usize = 8;
    for (row, out) in table.chunks_exact(by.len()).zip(out) {
        let (rows, factors) = (row.chunks_exact(LANES), by.chunks_exact(LANES));
        let rest: f64 = rows
            .remainder()
            .iter()
            .zip(factors.remainder())
            .map(|(a, b)| a * b)
            .sum();
        let mut sums = [0.0; LANES];
        for (a, b) in rows.zip(factors) {
            for k in 0..LANES {
                sums[k] += a[k] * b[k];
            }
        }
        *out = rest + sums.iter().sum::<f64>();
    }
}

/// How a list of heights at even radii is read: `step` apart, by Catmull and Rom's cubic.
struct Poke<'a> {
    x: f64,
    y: f64,
    end: f64,
    fade: f64,
    list: &'a [f64],
}

/// The cubic between one radius and the next, for each: nothing here is allocated, so that the page's own arrays stay where they are.
type Pieces = [[f64; 4]; 256];

/// Adds a poke to the n by n heights of a sheet of `size`. Each piece of the cubic is worked out once, and then read by all that lies there.
fn add(poke: &Poke, step: f64, out: &mut [f32], n: usize, size: f64, pieces: &mut Pieces) {
    let (list, last) = (poke.list, poke.list.len() - 3);
    for (k, piece) in pieces[..=last].iter_mut().enumerate() {
        let (p, q, s, v) = (
            list[if k == 0 { 1 } else { k - 1 }],
            list[k],
            list[k + 1],
            list[k + 2],
        );
        *piece = [
            q,
            0.5 * (s - p),
            0.5 * (2.0 * p - 5.0 * q + 4.0 * s - v),
            0.5 * (3.0 * (q - s) + v - p),
        ];
    }
    let (apart, start) = (size / (n - 1) as f64, -size / 2.0);
    let reach = poke.end.min((last + 1) as f64 * step);
    let to = reach * reach;
    let by = 1.0 / step;
    for (j, row) in out.chunks_exact_mut(n).enumerate() {
        let dy = start + j as f64 * apart - poke.y;
        let left = to - dy * dy;
        if left <= 0.0 {
            continue;
        }
        let half = left.sqrt();
        let place = |x: f64| ((x - start) / apart).clamp(0.0, (n - 1) as f64);
        let (from, end) = (place(poke.x - half) as usize, place(poke.x + half) as usize);
        for (i, h) in row.iter_mut().enumerate().take(end + 1).skip(from) {
            let dx = start + i as f64 * apart - poke.x;
            let r = (dx * dx + dy * dy).sqrt();
            if r >= reach {
                continue;
            }
            let u = r * by;
            let k = (u as usize).min(last);
            let f = u - k as f64;
            let [a, b, c, d] = pieces[k];
            *h += (poke.fade * (a + f * (b + f * (c + f * d)))) as f32;
        }
    }
}

/// A table of `rows` by `count` numbers times a list of `count`.
///
/// # Safety
/// `table` is rows·count numbers, `by` count and `out` rows: see `read`.
#[no_mangle]
pub unsafe extern "C" fn times_rows(
    table: *const f64,
    by: *const f64,
    out: *mut f64,
    rows: usize,
    count: usize,
) {
    times(read(table, rows * count), read(by, count), write(out, rows));
}

/// The heights of n by n balls after `count` pokes. Each poke is x, y, where it ends, how strong it is, and then its height at `radii` radii.
///
/// # Safety
/// `pokes` is count·(4 + radii) numbers, with 4 to 258 radii, and `out` n·n in single precision, with n above 1: see `read`.
#[no_mangle]
pub unsafe extern "C" fn poked_sheet(
    pokes: *const f64,
    count: usize,
    radii: usize,
    step: f64,
    out: *mut f32,
    n: usize,
    size: f64,
) {
    let out = core::slice::from_raw_parts_mut(out, n * n);
    out.fill(0.0);
    let mut pieces: Pieces = [[0.0; 4]; 256];
    for it in read(pokes, count * (4 + radii)).chunks_exact(4 + radii) {
        let poke = Poke {
            x: it[0],
            y: it[1],
            end: it[2],
            fade: it[3],
            list: &it[4..],
        };
        add(&poke, step, out, n, size, &mut pieces);
    }
}

/// Σₘ waveₘ·(cₘ − i sₘ) for each row of `turns`, as pairs of numbers. Each of the `count` waves is `wide` numbers long, pairs too.
///
/// # Safety
/// `waves` is count·wide numbers, `turns` 2·rows·count, `line` wide and `out` rows·wide in single precision: see `read`.
#[no_mangle]
pub unsafe extern "C" fn trail_rows(
    waves: *const f64,
    turns: *const f64,
    line: *mut f64,
    out: *mut f32,
    rows: usize,
    count: usize,
    wide: usize,
) {
    let (waves, turns, line) = (
        read(waves, count * wide),
        read(turns, 2 * rows * count),
        write(line, wide),
    );
    let out = core::slice::from_raw_parts_mut(out, rows * wide);
    for (out, turns) in out
        .chunks_exact_mut(wide)
        .zip(turns.chunks_exact(2 * count))
    {
        line.fill(0.0);
        for (wave, turn) in waves.chunks_exact(wide).zip(turns.chunks_exact(2)) {
            let (c, s) = (turn[0], turn[1]);
            for (to, z) in line.chunks_exact_mut(2).zip(wave.chunks_exact(2)) {
                (to[0], to[1]) = (to[0] + (z[0] * c + z[1] * s), to[1] + (z[1] * c - z[0] * s));
            }
        }
        for (to, v) in out.iter_mut().zip(line.iter()) {
            *to = *v as f32;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_table_times_a_list() {
        let (rows, count) = (5, 19);
        let table: Vec<f64> = (0..rows * count).map(|q| (q as f64 * 0.7).sin()).collect();
        let by: Vec<f64> = (0..count).map(|q| (q as f64 * 1.3).cos()).collect();
        let mut out = vec![0.0; rows];
        times(&table, &by, &mut out);
        for i in 0..rows {
            let want: f64 = (0..count).map(|m| table[i * count + m] * by[m]).sum();
            assert!((out[i] - want).abs() < 1e-13);
        }
    }

    /// A parabola is one that the cubic gives back exactly, and nothing shows from the ring on.
    #[test]
    fn a_poke_ends_at_its_ring() {
        let (step, n, size, end) = (0.2, 41, 18.0, 6.1);
        let list: Vec<f64> = (0..130)
            .map(|i| 1.0 - (i as f64 * step).powi(2) / 100.0)
            .collect();
        let (x, y, fade) = (1.5, -2.0, 0.5);
        let given: Vec<f64> = [x, y, end, fade].into_iter().chain(list).collect();
        let mut out = vec![7.0f32; n * n];
        unsafe { poked_sheet(given.as_ptr(), 1, 130, step, out.as_mut_ptr(), n, size) };
        let at = |i: usize| i as f64 * size / (n - 1) as f64 - size / 2.0;
        for j in 0..n {
            for i in 0..n {
                let r = (at(i) - x).hypot(at(j) - y);
                let want = if r < end {
                    fade * (1.0 - r * r / 100.0)
                } else {
                    0.0
                };
                assert!((f64::from(out[j * n + i]) - want).abs() < 1e-6, "{i} {j}");
            }
        }
    }

    #[test]
    fn a_trail_is_the_sum_of_its_waves() {
        let (rows, count, wide) = (3, 4, 10);
        let waves: Vec<f64> = (0..count * wide).map(|q| (q as f64 * 0.9).sin()).collect();
        let angles: Vec<f64> = (0..rows * count).map(|q| q as f64 * 0.37).collect();
        let turns: Vec<f64> = angles.iter().flat_map(|a| [a.cos(), a.sin()]).collect();
        let (mut line, mut out) = (vec![0.0; wide], vec![0.0f32; rows * wide]);
        unsafe {
            trail_rows(
                waves.as_ptr(),
                turns.as_ptr(),
                line.as_mut_ptr(),
                out.as_mut_ptr(),
                rows,
                count,
                wide,
            )
        };
        for row in 0..rows {
            for j in (0..wide).step_by(2) {
                let (mut re, mut im) = (0.0, 0.0);
                for m in 0..count {
                    let (s, c) = angles[row * count + m].sin_cos();
                    let (a, b) = (waves[m * wide + j], waves[m * wide + j + 1]);
                    re += a * c + b * s;
                    im += b * c - a * s;
                }
                assert!((f64::from(out[row * wide + j]) - re).abs() < 1e-6);
                assert!((f64::from(out[row * wide + j + 1]) - im).abs() < 1e-6);
            }
        }
    }
}
