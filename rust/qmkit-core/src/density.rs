//! Density matrices, and one part of a state (spec/api.md, `density`). Matrices are row by row.

use crate::matrix::{eigh, hermitian, square, state};
use crate::{invalid, Result, C64};

pub(crate) fn outer(psi: &[C64]) -> Vec<C64> {
    psi.iter()
        .flat_map(|a| psi.iter().map(move |b| a * b.conj()))
        .collect()
}

pub fn pure(psi: &[C64]) -> Result<Vec<C64>> {
    state(psi, "psi", None)?;
    Ok(outer(psi))
}

/// Where the states of the kept parts, and those of the others, stand in the whole: a place is one of each, added.
fn split(size: usize, dims: &[usize], keep: &[usize]) -> Result<(Vec<usize>, Vec<usize>)> {
    if dims.contains(&0) {
        return invalid("dims must be a positive integer, got 0");
    }
    let states = dims.iter().try_fold(1usize, |p, &d| p.checked_mul(d));
    if states != Some(size) {
        return invalid(format!("dims {dims:?} do not make {size} states"));
    }
    let once = keep
        .iter()
        .enumerate()
        .all(|(i, k)| *k < dims.len() && !keep[..i].contains(k));
    if keep.is_empty() || !once {
        return invalid(format!(
            "keep must name parts from 0 to {}, each once, got {keep:?}",
            dims.len() as i64 - 1
        ));
    }
    let places = |parts: Vec<usize>| {
        parts.iter().fold(vec![0], |all, &k| {
            let step: usize = dims[k + 1..].iter().product();
            all.iter()
                .flat_map(|at| (0..dims[k]).map(move |i| at + i * step))
                .collect()
        })
    };
    let rest = (0..dims.len()).filter(|k| !keep.contains(k)).collect();
    Ok((places(keep.to_vec()), places(rest)))
}

fn traced(
    rows: &[usize],
    others: &[usize],
    entry: impl Fn(usize, usize) -> C64 + Copy,
) -> Vec<C64> {
    rows.iter()
        .flat_map(|i| {
            rows.iter()
                .map(move |j| others.iter().map(|o| entry(i + o, j + o)).sum())
        })
        .collect()
}

/// The density matrix of the parts named in `keep`, for a state of the whole.
pub fn reduce(psi: &[C64], dims: &[usize], keep: &[usize]) -> Result<Vec<C64>> {
    state(psi, "psi", None)?;
    let (rows, others) = split(psi.len(), dims, keep)?;
    Ok(traced(&rows, &others, |p, q| psi[p] * psi[q].conj()))
}

pub fn partial_trace(rho: &[C64], dims: &[usize], keep: &[usize]) -> Result<Vec<C64>> {
    let n = square(rho, "rho", None)?;
    let (rows, others) = split(n, dims, keep)?;
    Ok(traced(&rows, &others, |p, q| rho[p * n + q]))
}

/// Of a matrix `rho`, or of a state.
pub fn expect(rho: &[C64], a: &[C64]) -> Result<C64> {
    let n = square(a, "A", None)?;
    if rho.len() == n && n > 1 {
        state(rho, "rho", None)?;
        let rows = a.chunks_exact(n).zip(rho);
        return Ok(rows
            .map(|(row, c)| c.conj() * row.iter().zip(rho).map(|(a, p)| a * p).sum::<C64>())
            .sum());
    }
    square(rho, "rho", Some(n))?;
    Ok((0..n * n).map(|q| rho[q] * a[q % n * n + q / n]).sum())
}

/// A density matrix over its trace, which must be above zero.
fn with_unit_trace(rho: &[C64]) -> Result<Vec<C64>> {
    let (n, mut rho) = hermitian(rho, "rho")?;
    let total: f64 = rho.iter().step_by(n + 1).map(|z| z.re).sum();
    if !(total > 0.0) {
        return invalid("rho must have a positive trace");
    }
    rho.iter_mut().for_each(|z| *z /= total);
    Ok(rho)
}

pub fn purity(rho: &[C64]) -> Result<f64> {
    Ok(with_unit_trace(rho)?.iter().map(|z| z.norm_sqr()).sum())
}

pub fn entropy(rho: &[C64], base: f64) -> Result<f64> {
    if !(base > 0.0 && base != 1.0) {
        return invalid(format!("base must be positive and not 1, got {base}"));
    }
    let shares = eigh(&with_unit_trace(rho)?)?.values;
    let sum: f64 = shares
        .iter()
        .filter(|p| **p > 0.0)
        .map(|p| p * p.ln())
        .sum();
    Ok(sum.abs() / base.ln())
}

/// Of a pure state of two qubits.
pub fn concurrence(psi: &[C64]) -> Result<f64> {
    state(psi, "psi", Some(4))?;
    let total: f64 = psi.iter().map(|z| z.norm_sqr()).sum();
    Ok(2.0 * (psi[0] * psi[3] - psi[1] * psi[2]).norm() / total)
}
