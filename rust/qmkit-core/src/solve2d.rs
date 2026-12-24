//! Eigenstates of one particle on a 2D grid, between walls of any shape (spec/api.md, `solve2d`).
//!
//! The five-point stencil on the points inside, piece by piece. A small piece is solved whole and a large one by
//! Lanczos on the inverse, four vectors at a time so that states of one energy are not missed, as the JS track does.

use crate::solve1d::{fix_sign, Eigen};
use crate::{invalid, positive, positive_int, Grid2D, Result};

/// A point counts as at least this share of a step away from a wall.
const NEAR_WALL: f64 = 1e-4;

/// Eigenvalues, ascending, and their eigenvectors, of a symmetric matrix `z`, by rows: Householder, then QL.
#[allow(clippy::needless_range_loop)] // the indices are the algorithm
pub(crate) fn symmetric_eigen(mut z: Vec<f64>, n: usize) -> (Vec<f64>, Vec<Vec<f64>>) {
    let mut d = vec![0.0; n];
    let mut e = vec![0.0; n];
    for i in (1..n).rev() {
        let zi = i * n;
        let scale: f64 = z[zi..zi + i].iter().map(|v| v.abs()).sum();
        let mut h = 0.0;
        if i == 1 || scale == 0.0 {
            e[i] = z[zi + i - 1];
        } else {
            for k in 0..i {
                z[zi + k] /= scale;
                h += z[zi + k] * z[zi + k];
            }
            let f = z[zi + i - 1];
            let g = if f >= 0.0 { -h.sqrt() } else { h.sqrt() };
            e[i] = scale * g;
            h -= f * g;
            z[zi + i - 1] = f - g;
            let mut ff = 0.0;
            for j in 0..i {
                z[j * n + i] = z[zi + j] / h;
                let mut s = 0.0;
                for k in 0..=j {
                    s += z[j * n + k] * z[zi + k];
                }
                for k in j + 1..i {
                    s += z[k * n + j] * z[zi + k];
                }
                e[j] = s / h;
                ff += e[j] * z[zi + j];
            }
            let hh = ff / (h + h);
            for j in 0..i {
                let u = z[zi + j];
                e[j] -= hh * u;
                for k in 0..=j {
                    z[j * n + k] -= u * e[k] + e[j] * z[zi + k];
                }
            }
        }
        d[i] = h;
    }
    for i in 0..n {
        if i > 0 && d[i] != 0.0 {
            for j in 0..i {
                let g: f64 = (0..i).map(|k| z[i * n + k] * z[k * n + j]).sum();
                for k in 0..i {
                    z[k * n + j] -= g * z[k * n + i];
                }
            }
        }
        d[i] = z[i * n + i];
        z[i * n + i] = 1.0;
        for j in 0..i {
            z[j * n + i] = 0.0;
            z[i * n + j] = 0.0;
        }
    }
    e.rotate_left(1);
    e[n - 1] = 0.0;
    tridiagonal_eigen(d, e, z)
}

/// The same of a matrix with `d` on its diagonal and `e` beside it, whose vectors `z` turns into those asked for.
pub(crate) fn tridiagonal_eigen(
    mut d: Vec<f64>,
    mut e: Vec<f64>,
    mut z: Vec<f64>,
) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = d.len();
    for l in 0..n {
        'again: loop {
            let mut m = l;
            while m < n - 1 {
                let dd = d[m].abs() + d[m + 1].abs();
                if e[m].abs() + dd == dd {
                    break;
                }
                m += 1;
            }
            if m == l {
                break;
            }
            let mut g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            let mut r = g.hypot(1.0);
            g = d[m] - d[l] + e[l] / (g + if g >= 0.0 { r } else { -r });
            let (mut s, mut c, mut p) = (1.0, 1.0, 0.0);
            for i in (l..m).rev() {
                let f = s * e[i];
                let b = c * e[i];
                r = f.hypot(g);
                e[i + 1] = r;
                if r == 0.0 {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    continue 'again;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p;
                r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r;
                d[i + 1] = g + p;
                g = c * r - b;
                for row in z.chunks_exact_mut(n) {
                    let f = row[i + 1];
                    row[i + 1] = s * row[i] + c * f;
                    row[i] = c * row[i] - s * f;
                }
            }
            d[l] -= p;
            e[l] = g;
            e[m] = 0.0;
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| d[i].total_cmp(&d[j]));
    let vectors = order
        .iter()
        .map(|&k| z.iter().skip(k).step_by(n).copied().collect())
        .collect();
    (order.iter().map(|&k| d[k]).collect(), vectors)
}

/// One connected piece of the inside: its points, with those along its short side next to each other, and its matrix.
/// `down` and `left` are the places of the two neighbours that come before a point; `far` and `near` are what links it to them.
struct Piece {
    points: Vec<usize>,
    diagonal: Vec<f64>,
    down: Vec<Option<usize>>,
    left: Vec<Option<usize>>,
    far: f64,
    near: f64,
}

fn pieces(nx: usize, ny: usize, v: &[f64], region: Option<&[f64]>, t: [f64; 2]) -> Vec<Piece> {
    let free = |q: usize| match region {
        Some(r) => r[q] > 0.0,
        None => true,
    };
    let inside = |q: usize| q >= ny && q % ny != 0 && free(q);
    let mut seen = vec![false; nx * ny];
    let mut place = vec![0; nx * ny];
    let mut out = Vec::new();
    for first in 0..nx * ny {
        if seen[first] || !inside(first) {
            continue;
        }
        let mut points = vec![first];
        seen[first] = true;
        let (mut i0, mut i1, mut j0, mut j1) = (nx, 0, ny, 0);
        let mut p = 0;
        while p < points.len() {
            let q = points[p];
            let (i, j) = (q / ny, q % ny);
            (i0, i1, j0, j1) = (i0.min(i), i1.max(i), j0.min(j), j1.max(j));
            for (to, there) in [
                (q - ny, true),
                (q - 1, true),
                (q + ny, i < nx - 1),
                (q + 1, j < ny - 1),
            ] {
                if there && !seen[to] && inside(to) {
                    seen[to] = true;
                    points.push(to);
                }
            }
            p += 1;
        }
        let upright = j1 - j0 > i1 - i0;
        points.sort_by_key(|&q| {
            if upright {
                (q % ny, q / ny)
            } else {
                (q / ny, q % ny)
            }
        });
        for (p, &q) in points.iter().enumerate() {
            place[q] = p;
        }
        let diagonal = points
            .iter()
            .map(|&q| {
                let (i, j) = (q / ny, q % ny);
                // Past its last point the grid closes on its first, which is a wall.
                let ways = [
                    (q - ny, t[0]),
                    (if i < nx - 1 { q + ny } else { j }, t[0]),
                    (q - 1, t[1]),
                    (if j < ny - 1 { q + 1 } else { q + 1 - ny }, t[1]),
                ];
                ways.iter().fold(v[q], |sum, &(to, t)| match region {
                    Some(r) if !(r[to] > 0.0) => sum + t / (r[q] / (r[q] - r[to])).max(NEAR_WALL),
                    _ => sum + t,
                })
            })
            .collect();
        let before = |step: usize| -> Vec<Option<usize>> {
            let it = points.iter().map(|&q| q - step);
            it.map(|to| inside(to).then(|| place[to])).collect()
        };
        let (down, left) = if upright {
            (before(1), before(ny))
        } else {
            (before(ny), before(1))
        };
        let [far, near] = if upright { [t[1], t[0]] } else { t };
        out.push(Piece {
            points,
            diagonal,
            down,
            left,
            far,
            near,
        });
    }
    out
}

/// Four vectors that lie side by side.
type Four = Vec<[f64; 4]>;
/// Four by four, by columns.
type Block = [[f64; 4]; 4];

/// Cholesky's factor of one piece's matrix less `shift`, which must lie below its lowest eigenvalue. Each row starts at its first entry,
/// in column `from`, and ends with the inverse of its diagonal.
struct Factor {
    from: Vec<usize>,
    rows: Vec<Vec<f64>>,
}

impl Factor {
    fn new(piece: &Piece, shift: f64) -> Factor {
        let n = piece.points.len();
        let mut from: Vec<usize> = Vec::with_capacity(n);
        let mut rows: Vec<Vec<f64>> = Vec::with_capacity(n);
        for p in 0..n {
            let (down, left) = (piece.down[p], piece.left[p]);
            let first = down.or(left).unwrap_or(p);
            let mut row = vec![0.0; p - first + 1];
            if let Some(k) = down {
                row[k - first] = -piece.far;
            }
            if let Some(k) = left {
                row[k - first] = -piece.near;
            }
            let mut rest = piece.diagonal[p] - shift;
            for k in first..p {
                let other = &rows[k];
                let start = first.max(from[k]);
                let sum: f64 = row[start - first..k - first]
                    .iter()
                    .zip(&other[start - from[k]..])
                    .map(|(a, b)| a * b)
                    .sum();
                let s = (row[k - first] - sum) * other[k - from[k]];
                row[k - first] = s;
                rest -= s * s;
            }
            row[p - first] = 1.0 / rest.sqrt();
            from.push(first);
            rows.push(row);
        }
        Factor { from, rows }
    }

    fn solve(&self, b: &mut Four) {
        for (p, row) in self.rows.iter().enumerate() {
            let (last, before) = row.split_last().expect("a row has its diagonal");
            let mut s = b[p];
            for (l, x) in before.iter().zip(&b[self.from[p]..p]) {
                for c in 0..4 {
                    s[c] -= l * x[c];
                }
            }
            b[p] = s.map(|v| v * last);
        }
        for (p, row) in self.rows.iter().enumerate().rev() {
            let (last, before) = row.split_last().expect("a row has its diagonal");
            let s = b[p].map(|v| v * last);
            b[p] = s;
            for (l, x) in before.iter().zip(&mut b[self.from[p]..p]) {
                for c in 0..4 {
                    x[c] -= l * s[c];
                }
            }
        }
    }
}

/// Takes the vectors of `q` out of those of `w`. Returns how much of each there was, by columns of `w`.
fn take_out(q: &Four, w: &mut Four) -> Block {
    let mut much = [[0.0; 4]; 4];
    for (a, b) in q.iter().zip(w.iter()) {
        for (row, b) in much.iter_mut().zip(b) {
            row.iter_mut().zip(a).for_each(|(s, a)| *s += a * b);
        }
    }
    for (a, b) in q.iter().zip(w.iter_mut()) {
        for (row, b) in much.iter().zip(b) {
            *b -= row.iter().zip(a).map(|(s, a)| s * a).sum::<f64>();
        }
    }
    much
}

/// Makes the vectors of `w` orthonormal, one after the other, twice for the sake of rounding. Returns the triangle R of W = QR, by columns.
fn straighten(w: &mut Four) -> Block {
    let mut r = [[0.0; 4]; 4];
    for c in 0..4 {
        for _ in 0..2 {
            for b in 0..c {
                let s: f64 = w.iter().map(|v| v[b] * v[c]).sum();
                w.iter_mut().for_each(|v| v[c] -= s * v[b]);
                r[c][b] += s;
            }
        }
        let s = w.iter().map(|v| v[c] * v[c]).sum::<f64>().sqrt();
        r[c][c] = s;
        if s > 0.0 {
            w.iter_mut().for_each(|v| v[c] /= s);
        }
    }
    r
}

/// The lowest `count` energies of one piece, each with its state at the piece's points.
fn lowest_of(piece: &Piece, count: usize, shift: f64) -> Vec<(f64, Vec<f64>)> {
    let n = piece.points.len();
    if n <= 32 + 3 * count {
        let mut a = vec![0.0; n * n];
        for p in 0..n {
            a[p * n + p] = piece.diagonal[p];
            for (to, link) in [(piece.down[p], piece.far), (piece.left[p], piece.near)] {
                if let Some(k) = to {
                    a[p * n + k] = -link;
                    a[k * n + p] = -link;
                }
            }
        }
        let (values, vectors) = symmetric_eigen(a, n);
        return values.into_iter().zip(vectors).take(count).collect();
    }
    let factor = Factor::new(piece, shift);
    // Any start will do that has something of every state in it.
    let mut start: Four = (0..n)
        .map(|p| {
            let x = p as f64;
            std::array::from_fn(|c| {
                let c = c as f64;
                1.0 + ((1.7 + c) * x + 0.3 * (c + 1.0) * x * x / n as f64 + c).sin()
            })
        })
        .collect();
    straighten(&mut start);
    let mut basis = vec![start];
    // The inverse on the basis is T, with 4 by 4 blocks on its diagonal and below it: (middle, below).
    let mut links: Vec<(Block, Block)> = Vec::new();
    loop {
        let b = links.len();
        let mut w = basis[b].clone();
        factor.solve(&mut w);
        let middle = take_out(&basis[b], &mut w);
        // Only the last two blocks have a share worth naming in w. The rest is rounding, but it would grow.
        for q in &basis {
            take_out(q, &mut w);
        }
        let below = straighten(&mut w);
        links.push((middle, below));
        let m = 4 * (b + 1);
        let last = m + 8 > n;
        if last || (m >= 2 * count + 16 && b % 2 == 1) {
            let mut t = vec![0.0; m * m];
            for (k, (mid, low)) in links.iter().enumerate() {
                for i in 0..4 {
                    for j in 0..4 {
                        t[(4 * k + i) * m + 4 * k + j] = (mid[i][j] + mid[j][i]) / 2.0;
                        if k < b {
                            t[(4 * k + 4 + i) * m + 4 * k + j] = low[j][i];
                            t[(4 * k + j) * m + 4 * k + 4 + i] = low[j][i];
                        }
                    }
                }
            }
            let (values, vectors) = symmetric_eigen(t, m);
            let found: Vec<_> = values.into_iter().zip(vectors).rev().take(count).collect();
            // How far each is from being a state: what the last block hands on to the next.
            let near = found.iter().all(|(value, mix)| {
                let miss: f64 = (0..4)
                    .map(|i| (0..4).map(|j| below[j][i] * mix[m - 4 + j]).sum::<f64>())
                    .map(|s| s * s)
                    .sum();
                miss.sqrt() / value < 1e-9
            });
            if last || near {
                return found
                    .into_iter()
                    .map(|(value, mix)| {
                        let mut state = vec![0.0; n];
                        for (q, mix) in basis.iter().zip(mix.chunks_exact(4)) {
                            for (s, a) in state.iter_mut().zip(q) {
                                *s += (0..4).map(|c| mix[c] * a[c]).sum::<f64>();
                            }
                        }
                        (shift + 1.0 / value, state)
                    })
                    .collect();
            }
        }
        basis.push(w);
    }
}

/// Lowest `count` eigenpairs of −(ħ²/2m)∇² + V with the five-point stencil, where `region` is positive, or on the whole grid.
pub fn eigen(
    v: &[f64],
    grid: &Grid2D,
    region: Option<&[f64]>,
    m: f64,
    hbar: f64,
    count: usize,
) -> Result<Eigen> {
    grid.check("V", v.len())?;
    if let Some(r) = region {
        grid.check("region", r.len())?;
    }
    if region.is_some_and(|r| r.iter().any(|x| x.is_nan())) {
        return invalid("region must hold numbers");
    }
    positive(&[("m", m), ("hbar", hbar)])?;
    positive_int("count", count as i64)?;
    let t = [grid.gx.dx, grid.gy.dx].map(|d| hbar * hbar / (2.0 * m * d * d));
    let all = pieces(grid.gx.n, grid.gy.n, v, region, t);
    if !all
        .iter()
        .all(|it| it.diagonal.iter().all(|x| x.is_finite()))
    {
        return invalid("V and region must be finite inside the walls");
    }
    if count > all.iter().map(|it| it.points.len()).sum() {
        return invalid("count is larger than the number of grid points inside");
    }
    let mut found: Vec<(f64, &Piece, Vec<f64>)> = Vec::new();
    for piece in &all {
        let floor = piece.points.iter().fold(f64::INFINITY, |a, &q| a.min(v[q]));
        for (energy, state) in lowest_of(piece, count.min(piece.points.len()), floor) {
            found.push((energy, piece, state));
        }
    }
    found.sort_by(|a, b| a.0.total_cmp(&b.0));
    found.truncate(count);
    let states = found
        .iter()
        .map(|(_, piece, state)| {
            let scale = 1.0 / (state.iter().map(|x| x * x).sum::<f64>() * grid.da()).sqrt();
            let mut psi = vec![0.0; grid.size()];
            for (&q, x) in piece.points.iter().zip(state) {
                psi[q] = scale * x;
            }
            fix_sign(&mut psi);
            psi
        })
        .collect();
    Ok(Eigen {
        energies: found.iter().map(|it| it.0).collect(),
        states,
    })
}
