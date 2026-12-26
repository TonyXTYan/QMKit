//! Perturbation theory to any order for a small Hermitian matrix H0 + strength·V (spec/api.md, `perturb`).

use crate::matrix::{dagger, eigh, fix_phase, hermitian, multiply};
use crate::{count_of, invalid, Result, C64};

/// Levels closer than this share of the largest distance between two count as equal.
const SAME: f64 = 1e-9;
/// The highest order.
const MOST: usize = 200;
/// The lowest order that says how far a series reaches.
const LEAST: usize = 8;
const ZERO: C64 = C64::new(0.0, 0.0);
const ONE: C64 = C64::new(1.0, 0.0);

/// `a·b` for a matrix with `inner` columns and one with `cols`, both row by row, times `by` and added to `out`.
fn add_product(out: &mut [C64], a: &[C64], b: &[C64], inner: usize, cols: usize, by: f64) {
    for (row, to) in a.chunks_exact(inner).zip(out.chunks_exact_mut(cols)) {
        for (x, from) in row.iter().zip(b.chunks_exact(cols)) {
            if *x != ZERO {
                to.iter_mut().zip(from).for_each(|(o, y)| *o += by * x * y);
            }
        }
    }
}

/// The adjoint of a matrix with `cols` columns.
fn turned_over(a: &[C64], cols: usize) -> Vec<C64> {
    (0..cols)
        .flat_map(|j| a.iter().skip(j).step_by(cols).map(|z| z.conj()))
        .collect()
}

/// The coefficients of a product of two series of matrices, as far as both go.
fn product(a: &[Vec<C64>], b: &[Vec<C64>], inner: usize, cols: usize) -> Vec<Vec<C64>> {
    (0..a.len())
        .map(|k| {
            let mut out = vec![ZERO; a[0].len() / inner * cols];
            for j in 0..=k {
                add_product(&mut out, &a[j], &b[k - j], inner, cols, 1.0);
            }
            out
        })
        .collect()
}

fn unit(n: usize) -> Vec<C64> {
    (0..n * n)
        .map(|q| if q % (n + 1) == 0 { ONE } else { ZERO })
        .collect()
}

/// The levels of H0, ascending, its states as the columns of a matrix, V between them, and how far apart equal levels may be.
struct Between {
    n: usize,
    values: Vec<f64>,
    states: Vec<C64>,
    v: Vec<C64>,
    same: f64,
}

fn between(h0: &[C64], v: &[C64], level: i64) -> Result<Between> {
    let (n, a) = hermitian(h0, "H0")?;
    let (m, b) = hermitian(v, "V")?;
    if m != n {
        return invalid(format!("V must have {n} rows, got {m}"));
    }
    count_of("level", level, 0, n as i64 - 1)?;
    let it = eigh(&a)?;
    let states: Vec<C64> = (0..n * n).map(|q| it.vectors[q % n][q / n]).collect();
    let v = multiply(&dagger(&states)?, &multiply(&b, &states)?)?;
    let same = SAME * (it.values[n - 1] - it.values[0]);
    Ok(Between {
        n,
        values: it.values,
        states,
        v,
        same,
    })
}

/// What [`expand`] gives: the coefficients of the powers of the strength. `h[k]` is a matrix among the `levels`, and `states[k]` has a row for
/// each entry of a state and a column for each of the `levels`.
#[derive(Debug, Clone)]
pub struct Series {
    pub levels: Vec<usize>,
    pub h: Vec<Vec<C64>>,
    pub states: Vec<Vec<C64>>,
}

/// Levels and states of a sum: the values, ascending, and a matrix by rows whose columns are the states.
#[derive(Debug, Clone)]
pub struct Sum {
    pub values: Vec<f64>,
    pub vectors: Vec<C64>,
}

impl Series {
    pub fn order(&self) -> usize {
        self.h.len() - 1
    }

    /// The coefficients of the energy, or of the sum of the energies of several levels.
    pub fn energies(&self) -> Vec<f64> {
        let size = self.levels.len();
        self.h
            .iter()
            .map(|h| h.iter().step_by(size + 1).map(|z| z.re).sum())
            .collect()
    }

    /// The sum up to an order at one strength.
    pub fn at(&self, strength: f64, order: usize) -> Result<Sum> {
        count_of("order", order as i64, 0, self.order() as i64)?;
        if !strength.is_finite() {
            return invalid("strength must be finite");
        }
        let summed = |list: &[Vec<C64>]| {
            let mut out = list[order].clone();
            for a in list[..order].iter().rev() {
                out.iter_mut()
                    .zip(a)
                    .for_each(|(o, z)| *o = z + strength * *o);
            }
            out
        };
        let size = self.levels.len();
        let (_, h) = hermitian(&summed(&self.h), "the sum")?;
        let it = eigh(&h)?;
        let turn: Vec<C64> = (0..size * size)
            .map(|q| it.vectors[q % size][q / size])
            .collect();
        let states = summed(&self.states);
        let mut vectors = vec![ZERO; states.len()];
        add_product(&mut vectors, &states, &turn, size, size, 1.0);
        for j in 0..size {
            let mut column: Vec<C64> = vectors.iter().skip(j).step_by(size).copied().collect();
            fix_phase(&mut column);
            let long = column.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
            for (to, z) in vectors.iter_mut().skip(j).step_by(size).zip(&column) {
                *to = z / long;
            }
        }
        Ok(Sum {
            values: it.values,
            vectors,
        })
    }
}

/// The series of a level of H0, counted from 0, together with those that are equal to it or no further away than `within`.
pub fn expand(h0: &[C64], v: &[C64], level: i64, order: i64, within: f64) -> Result<Series> {
    let it = between(h0, v, level)?;
    count_of("order", order, 0, MOST as i64)?;
    if !(within >= 0.0) {
        return invalid(format!("within must not be negative, got {within}"));
    }
    let (n, order, level, e) = (it.n, order as usize, level as usize, &it.values);
    let (mut first, mut last) = (level, level);
    while first > 0 && (e[level] - e[first - 1] <= within || e[first] - e[first - 1] <= it.same) {
        first -= 1;
    }
    while last < n - 1 && (e[last + 1] - e[level] <= within || e[last + 1] - e[last] <= it.same) {
        last += 1;
    }
    let size = last - first + 1;
    // Bloch's way: (H0 + sV)Ω = Ωa, where Ω is 1 among the levels themselves. What Ω has of the others goes order by order.
    let mut omega = vec![vec![ZERO; n * size]];
    let mut a = vec![vec![ZERO; size * size]];
    for i in 0..size {
        omega[0][(first + i) * size + i] = ONE;
        a[0][i * (size + 1)] = C64::new(e[first + i], 0.0);
    }
    for k in 1..=order {
        let mut pushed = vec![ZERO; n * size];
        add_product(&mut pushed, &it.v, &omega[k - 1], n, size, 1.0);
        a.push(pushed[first * size..(last + 1) * size].to_vec());
        for j in 1..k {
            add_product(&mut pushed, &omega[j], &a[k - j], size, size, -1.0);
        }
        for (i, row) in pushed.chunks_exact_mut(size).enumerate() {
            let own = (first..=last).contains(&i);
            for (z, of) in row.iter_mut().zip(&e[first..]) {
                *z *= if own { 0.0 } else { 1.0 / (of - e[i]) };
            }
        }
        omega.push(pushed);
    }
    // Ω†Ω = x² with x Hermitian. Then Ωx⁻¹ has orthonormal columns, and x a x⁻¹ is Hermitian, in every order.
    let over: Vec<Vec<C64>> = omega.iter().map(|w| turned_over(w, size)).collect();
    let overlap = product(&over, &omega, n, size);
    let (mut x, mut y) = (vec![unit(size)], vec![unit(size)]);
    for (k, next) in overlap.into_iter().enumerate().skip(1) {
        let mut next = next;
        for j in 1..k {
            add_product(&mut next, &x[j], &x[k - j], size, size, -1.0);
        }
        next.iter_mut().for_each(|z| *z /= 2.0);
        x.push(next);
        let mut back = vec![ZERO; size * size];
        for j in 1..=k {
            add_product(&mut back, &x[j], &y[k - j], size, size, -1.0);
        }
        y.push(back);
    }
    let h: Vec<Vec<C64>> = product(&product(&x, &a, size, size), &y, size, size)
        .iter()
        .map(|m| {
            let over = turned_over(m, size);
            m.iter().zip(&over).map(|(z, w)| (z + w) / 2.0).collect()
        })
        .collect();
    let states: Vec<Vec<C64>> = product(&omega, &y, size, size)
        .iter()
        .map(|w| {
            let mut out = vec![ZERO; n * size];
            add_product(&mut out, &it.states, w, n, size, 1.0);
            out
        })
        .collect();
    if !h.iter().chain(&states).flatten().all(|z| z.is_finite()) {
        return invalid(
            "the coefficients are too large for numbers: take a lower order or a smaller V",
        );
    }
    Ok(Series {
        levels: (first..=last).collect(),
        h,
        states,
    })
}

/// What each of the other levels brings in: how much of its state to first order, and its part of the energy to second.
#[derive(Debug, Clone)]
pub struct Mixing {
    pub levels: Vec<usize>,
    pub amplitudes: Vec<C64>,
    pub parts: Vec<f64>,
}

pub fn mixing(h0: &[C64], v: &[C64], level: i64) -> Result<Mixing> {
    let it = between(h0, v, level)?;
    let level = level as usize;
    let levels: Vec<usize> = (0..it.n).filter(|&i| i != level).collect();
    let gap = |i: usize| it.values[level] - it.values[i];
    if levels.iter().any(|&i| gap(i).abs() <= it.same) {
        return invalid("another level has the same energy: `expand` takes them together");
    }
    let amplitudes: Vec<C64> = levels
        .iter()
        .map(|&i| it.v[i * it.n + level] / gap(i))
        .collect();
    let parts = levels
        .iter()
        .zip(&amplitudes)
        .map(|(&i, z)| gap(i) * z.norm_sqr())
        .collect();
    Ok(Mixing {
        levels,
        amplitudes,
        parts,
    })
}

/// The nearest singular points, r·e^{±iφ}, of a series whose coefficients c_k go as k^{−3/2}·cos(kφ + …)/r^k, as they do near a square root.
/// Then a_k = c_k·k^{3/2} has a_k = s·a_{k−1} − q·a_{k−2}, and s and q come from the last orders by least squares.
fn nearest(c: &[f64]) -> (f64, f64) {
    let last = c.len() - 1;
    let h = (last / 4).max(3);
    let most = |part: &[f64]| part.iter().fold(0.0, |m: f64, v| m.max(v.abs()));
    let before = most(&c[last - 2 * h + 1..=last - h]);
    let after = most(&c[last - h + 1..]);
    if after == 0.0 {
        return (f64::INFINITY, 0.0);
    }
    // The power goes out first, so that the numbers left are of one size.
    let grows = if before > 0.0 {
        (after.ln() - before.ln()) / h as f64
    } else {
        0.0
    };
    let a: Vec<f64> = (last - 2 * h..=last)
        .map(|k| {
            let way = k as f64 - last as f64;
            (k.max(1) as f64).powf(1.5) * (c[k] / after) * (-grows * way).exp()
        })
        .collect();
    let [mut aa, mut ab, mut bb, mut ay, mut by] = [0.0; 5];
    for w in a.windows(3) {
        aa += w[1] * w[1];
        ab -= w[1] * w[0];
        bb += w[0] * w[0];
        ay += w[1] * w[2];
        by -= w[0] * w[2];
    }
    let det = aa * bb - ab * ab;
    let (s, q) = if det > 1e-12 * (aa + bb) * (aa + bb) {
        ((ay * bb - by * ab) / det, (aa * by - ab * ay) / det)
    } else {
        (if aa > 0.0 { ay / aa } else { 0.0 }, 0.0)
    };
    let under = s * s / 4.0 - q;
    let (root, angle) = if under < 0.0 {
        (q.sqrt(), (-under).sqrt().atan2(s / 2.0))
    } else {
        let angle = if s >= 0.0 { 0.0 } else { std::f64::consts::PI };
        (s.abs() / 2.0 + under.sqrt(), angle)
    };
    let radius = if root > 0.0 {
        (-grows).exp() / root
    } else {
        f64::INFINITY
    };
    (radius, angle)
}

/// How far a series reaches, by its coefficients.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Reach {
    pub radius: f64,
    pub angle: f64,
    pub error: f64,
}

pub fn radius(coefficients: &[f64]) -> Result<Reach> {
    let c = coefficients;
    if c.len() <= LEAST || !c.iter().all(|v| v.is_finite()) {
        return invalid(format!(
            "coefficients must be a list of finite numbers, those of the orders 0 to {LEAST} at least"
        ));
    }
    let top = c[1..].iter().fold(0.0, |m: f64, v| m.max(v.abs()));
    // A series in the square of the strength: two pairs of points, so take the square for the variable.
    let even = c.len() > 2 * LEAST && c.iter().skip(1).step_by(2).all(|v| v.abs() <= 1e-12 * top);
    let part = |c: &[f64]| -> Vec<f64> {
        c.iter()
            .step_by(if even { 2 } else { 1 })
            .copied()
            .collect()
    };
    let (mut radius, mut angle) = nearest(&part(c));
    let (mut other, _) = nearest(&part(&c[..c.len() - c.len() / 6]));
    if even {
        (radius, other, angle) = (radius.sqrt(), other.sqrt(), angle / 2.0);
    }
    let error = if radius == other {
        0.0
    } else {
        (radius - other).abs()
    };
    Ok(Reach {
        radius,
        angle,
        error,
    })
}
