//! Small Hermitian matrices: levels and states, evolution, and products of systems (spec/api.md, `matrix`).
//!
//! A matrix is a slice, row by row, and says its own size.

use crate::solve2d::{symmetric_eigen, tridiagonal_eigen};
use crate::{invalid, positive, Result, C64};

/// How far a matrix may be from its adjoint, as a share of its largest entry.
const HERMITIAN: f64 = 1e-10;
const ZERO: C64 = C64::new(0.0, 0.0);
const ONE: C64 = C64::new(1.0, 0.0);

fn finite(a: &[C64], name: &str) -> Result<()> {
    if !a.iter().all(|z| z.re.is_finite() && z.im.is_finite()) {
        return invalid(format!("{name} must hold finite numbers"));
    }
    Ok(())
}

/// The number of rows of a square matrix of finite numbers, which must be `size` where that is given.
pub(crate) fn square(a: &[C64], name: &str, size: Option<usize>) -> Result<usize> {
    let n = (a.len() as f64).sqrt().round() as usize;
    if n == 0 || n * n != a.len() {
        return invalid(format!(
            "{name} must be a square matrix, got {} numbers",
            a.len()
        ));
    }
    if size.is_some_and(|s| s != n) {
        return invalid(format!(
            "{name} must have {} rows, got {n}",
            size.unwrap_or(0)
        ));
    }
    finite(a, name)?;
    Ok(n)
}

/// The size of a Hermitian matrix, and the matrix freed of round-off.
pub(crate) fn hermitian(a: &[C64], name: &str) -> Result<(usize, Vec<C64>)> {
    let n = square(a, name, None)?;
    let most = a.iter().fold(0.0, |m: f64, z| m.max(z.norm()));
    let flipped = dagger(a)?;
    if a.iter()
        .zip(&flipped)
        .any(|(x, y)| (x - y).norm() > HERMITIAN * most)
    {
        return invalid(format!("{name} must be Hermitian"));
    }
    Ok((
        n,
        a.iter().zip(&flipped).map(|(x, y)| (x + y) / 2.0).collect(),
    ))
}

/// Checks a state: finite, not zero, and with `size` amplitudes where that is given.
pub(crate) fn state(psi: &[C64], name: &str, size: Option<usize>) -> Result<()> {
    if psi.is_empty() {
        return invalid(format!("{name} must be a list of amplitudes"));
    }
    if size.is_some_and(|s| s != psi.len()) {
        return invalid(format!(
            "{name} must have {} amplitudes, got {}",
            size.unwrap_or(0),
            psi.len()
        ));
    }
    finite(psi, name)?;
    if psi.iter().all(|z| z.norm_sqr() == 0.0) {
        return invalid(format!("{name} must not be zero"));
    }
    Ok(())
}

/// Turns a vector until the first of its largest entries is real and positive. Sizes that differ by round-off count as equal.
pub(crate) fn fix_phase(v: &mut [C64]) {
    let top = v.iter().fold(0.0, |m: f64, z| m.max(z.norm()));
    if let Some(lead) = v.iter().find(|z| z.norm() > (1.0 - 1e-6) * top).copied() {
        v.iter_mut().for_each(|z| *z *= lead.conj() / lead.norm());
    }
}

/// Eigenvalues, ascending, and the eigenvectors, one after the other. Each has the first of its largest entries real and positive.
#[derive(Debug, Clone)]
pub struct Eigh {
    pub values: Vec<f64>,
    pub vectors: Vec<Vec<C64>>,
}

pub fn eigh(h: &[C64]) -> Result<Eigh> {
    let (n, a) = hermitian(h, "H")?;
    Ok(eigen(n, a))
}

/// Reflections make the matrix real with three diagonals, and then QL.
#[allow(clippy::needless_range_loop)] // the indices are the algorithm
fn eigen(n: usize, mut a: Vec<C64>) -> Eigh {
    let most = a
        .iter()
        .fold(0.0, |m: f64, z| m.max(z.re.abs()).max(z.im.abs()));
    let most = if most > 0.0 { most } else { 1.0 };
    a.iter_mut().for_each(|z| *z /= most);
    let (values, mut vectors): (Vec<f64>, Vec<Vec<C64>>);
    if a.iter().all(|z| z.im == 0.0) {
        let (w, v) = symmetric_eigen(a.iter().map(|z| z.re).collect(), n);
        values = w;
        vectors = v
            .iter()
            .map(|v| v.iter().map(|&x| C64::new(x, 0.0)).collect())
            .collect();
    } else {
        let mut reflections = Vec::new();
        let mut e = vec![0.0; n];
        let mut turn = vec![ONE; n]; // the phases that make the entries beside the diagonal real
        for k in 0..n - 1 {
            let mut v: Vec<C64> = (k + 1..n).map(|i| a[i * n + k]).collect();
            let rest: f64 = v[1..].iter().map(|z| z.norm_sqr()).sum();
            let lead = v[0].norm();
            let mut phase = if lead > 0.0 { v[0] / lead } else { ONE };
            e[k] = lead;
            if rest > 0.0 {
                let length = (lead * lead + rest).sqrt();
                e[k] = length;
                v[0] = phase * (lead + length);
                phase = -phase;
                let beta = 1.0 / (length * (length + lead));
                // The matrix less v w† + w v†, with w = βAv − ½β(v†βAv)v.
                let mut w: Vec<C64> = (k + 1..n)
                    .map(|i| {
                        beta * (0..v.len())
                            .map(|j| a[i * n + k + 1 + j] * v[j])
                            .sum::<C64>()
                    })
                    .collect();
                let along: f64 = v.iter().zip(&w).map(|(v, w)| (v.conj() * w).re).sum();
                w.iter_mut()
                    .zip(&v)
                    .for_each(|(w, v)| *w -= 0.5 * beta * along * v);
                for i in 0..v.len() {
                    let row = (k + 1 + i) * n + k + 1;
                    for j in 0..v.len() {
                        a[row + j] -= v[i] * w[j].conj() + w[i] * v[j].conj();
                    }
                }
                reflections.push((k + 1, beta, v));
            }
            turn[k + 1] = turn[k] * phase;
        }
        let mut z = vec![0.0; n * n];
        (0..n).for_each(|i| z[i * n + i] = 1.0);
        let (w, v) = tridiagonal_eigen((0..n).map(|i| a[i * n + i].re).collect(), e, z);
        values = w;
        vectors = v
            .iter()
            .map(|v| v.iter().zip(&turn).map(|(&x, t)| t * x).collect())
            .collect();
        for (first, beta, v) in reflections.iter().rev() {
            for x in &mut vectors {
                let along: C64 = v.iter().zip(&x[*first..]).map(|(v, x)| v.conj() * x).sum();
                x[*first..]
                    .iter_mut()
                    .zip(v)
                    .for_each(|(x, v)| *x -= beta * along * v);
            }
        }
    }
    vectors.iter_mut().for_each(|v| fix_phase(v));
    Eigh {
        values: values.iter().map(|w| w * most).collect(),
        vectors,
    }
}

/// `e^{−iHt/ħ}` on a state, at each of the times.
pub fn evolve(h: &[C64], psi: &[C64], times: &[f64], hbar: f64) -> Result<Vec<Vec<C64>>> {
    let (n, a) = hermitian(h, "H")?;
    state(psi, "psi", Some(n))?;
    positive(&[("hbar", hbar)])?;
    let Eigh { values, vectors } = eigen(n, a);
    let shares: Vec<C64> = vectors
        .iter()
        .map(|v| v.iter().zip(psi).map(|(v, p)| v.conj() * p).sum())
        .collect();
    let at = |&t: &f64| {
        let mut out = vec![ZERO; n];
        for ((v, w), c) in vectors.iter().zip(&values).zip(&shares) {
            let c = c * C64::from_polar(1.0, -w * t / hbar);
            out.iter_mut().zip(v).for_each(|(o, v)| *o += c * v);
        }
        out
    };
    Ok(times.iter().map(at).collect())
}

/// The product of two systems, the second one's index running fastest.
pub fn kron(a: &[C64], b: &[C64]) -> Result<Vec<C64>> {
    let (p, q) = (square(a, "A", None)?, square(b, "B", None)?);
    let n = p * q;
    Ok((0..n * n)
        .map(|at| (at / n, at % n))
        .map(|(i, j)| a[i / q * p + j / q] * b[i % q * q + j % q])
        .collect())
}

pub fn multiply(a: &[C64], b: &[C64]) -> Result<Vec<C64>> {
    let n = square(a, "A", None)?;
    square(b, "B", Some(n))?;
    let mut out = vec![ZERO; n * n];
    for (row, to) in a.chunks_exact(n).zip(out.chunks_exact_mut(n)) {
        for (x, from) in row.iter().zip(b.chunks_exact(n)) {
            if *x != ZERO {
                to.iter_mut().zip(from).for_each(|(o, y)| *o += x * y);
            }
        }
    }
    Ok(out)
}

pub fn dagger(a: &[C64]) -> Result<Vec<C64>> {
    let n = square(a, "A", None)?;
    Ok((0..n * n).map(|q| a[q % n * n + q / n].conj()).collect())
}

/// `Σ factor·A`.
pub fn sum(terms: &[(C64, Vec<C64>)]) -> Result<Vec<C64>> {
    let Some((_, first)) = terms.first() else {
        return invalid("a sum needs at least one term");
    };
    let n = square(first, "a matrix", None)?;
    let mut out = vec![ZERO; n * n];
    for (factor, a) in terms {
        square(a, "a matrix", Some(n))?;
        out.iter_mut().zip(a).for_each(|(o, z)| *o += factor * z);
    }
    Ok(out)
}
