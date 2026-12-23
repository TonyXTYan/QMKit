//! Numerical 1D eigenstates on a Dirichlet grid (spec/api.md, `solve1d`).
//!
//! `eigen` finds each eigenvalue by Sturm-count bisection and its vector by inverse iteration with a pivoting
//! tridiagonal solve, exactly as the JS track does, so the two agree to round-off.

use crate::grid::{Grid, GridKind};
use crate::{invalid, positive, positive_int, Result};

fn check(grid: &Grid, v: &[f64]) -> Result<()> {
    if grid.kind != GridKind::Dirichlet {
        return invalid("solve1d needs a Dirichlet grid");
    }
    if v.len() != grid.n {
        return invalid(format!("V must have one value per grid point ({})", grid.n));
    }
    Ok(())
}

const TINY: f64 = 1e-300;

/// Eigenvalues below `lam` of the tridiagonal matrix with diagonal `d` and constant off-diagonal −t.
fn sturm_count(d: &[f64], t: f64, lam: f64) -> usize {
    let t2 = t * t;
    let mut count = 0;
    let mut q = d[0] - lam;
    let mut i = 0;
    loop {
        if q < 0.0 {
            count += 1;
        }
        i += 1;
        if i >= d.len() {
            break;
        }
        q = d[i] - lam - t2 / if q == 0.0 { TINY } else { q };
    }
    count
}

/// Solve a tridiagonal system with partial pivoting (LAPACK dgtsv); zero pivots become tiny.
fn solve_tridiagonal(dl: &mut [f64], d: &mut [f64], du: &mut [f64], b: &mut [f64]) {
    let n = d.len();
    if n > 1 {
        for i in 0..n - 1 {
            if d[i].abs() >= dl[i].abs() {
                if d[i] == 0.0 {
                    d[i] = TINY;
                }
                let fact = dl[i] / d[i];
                d[i + 1] -= fact * du[i];
                b[i + 1] -= fact * b[i];
                dl[i] = 0.0;
            } else {
                let fact = d[i] / dl[i];
                d[i] = dl[i];
                let temp = d[i + 1];
                d[i + 1] = du[i] - fact * temp;
                if i + 2 < n {
                    dl[i] = du[i + 1];
                    du[i + 1] = -fact * dl[i];
                }
                du[i] = temp;
                let tb = b[i];
                b[i] = b[i + 1];
                b[i + 1] = tb - fact * b[i + 1];
            }
        }
    }
    if d[n - 1] == 0.0 {
        d[n - 1] = TINY;
    }
    b[n - 1] /= d[n - 1];
    if n > 1 {
        b[n - 2] = (b[n - 2] - du[n - 2] * b[n - 1]) / d[n - 2];
    }
    for i in (0..n.saturating_sub(2)).rev() {
        b[i] = (b[i] - du[i] * b[i + 1] - dl[i] * b[i + 2]) / d[i];
    }
}

pub(crate) fn fix_sign(v: &mut [f64]) {
    let max = v.iter().fold(0.0f64, |a, x| a.max(x.abs()));
    if let Some(first) = v.iter().find(|x| x.abs() > 1e-6 * max) {
        if *first < 0.0 {
            v.iter_mut().for_each(|x| *x = -*x);
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Eigen {
    pub energies: Vec<f64>,
    pub states: Vec<Vec<f64>>,
}

/// The lowest `count` eigenpairs of the tridiagonal matrix with diagonal `d` and constant off-diagonal −t, with Σv²·step = 1.
pub(crate) fn lowest(d: &[f64], t: f64, count: usize, step: f64) -> Eigen {
    let n = d.len();
    let lo0 = d.iter().fold(f64::INFINITY, |a, x| a.min(x - 2.0 * t));
    let hi0 = d.iter().fold(f64::NEG_INFINITY, |a, x| a.max(x + 2.0 * t));
    let mut energies: Vec<f64> = Vec::with_capacity(count);
    let mut states = Vec::with_capacity(count);
    for i in 0..count {
        // The (i+1)-th eigenvalue: the smallest lam with more than i eigenvalues below it.
        let mut lo = if i > 0 { energies[i - 1] } else { lo0 };
        let mut hi = hi0;
        for _ in 0..2000 {
            let mid = 0.5 * (lo + hi);
            if mid <= lo || mid >= hi {
                break;
            }
            if sturm_count(d, t, mid) > i {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        let lam = 0.5 * (lo + hi);
        energies.push(lam);
        // Inverse iteration from a fixed, non-symmetric start vector.
        let mut vec: Vec<f64> = (0..n)
            .map(|j| 1.0 + 0.5 * (1.7 * j as f64 + 0.3).sin())
            .collect();
        for _ in 0..3 {
            let mut dl = vec![-t; n.saturating_sub(1)];
            let mut du = vec![-t; n.saturating_sub(1)];
            let mut dd: Vec<f64> = d.iter().map(|x| x - lam).collect();
            solve_tridiagonal(&mut dl, &mut dd, &mut du, &mut vec);
            let s: f64 = vec.iter().map(|x| x * x).sum();
            let inv = 1.0 / (s * step).sqrt();
            vec.iter_mut().for_each(|x| *x *= inv);
        }
        fix_sign(&mut vec);
        states.push(vec);
    }
    Eigen { energies, states }
}

/// Lowest `count` eigenpairs of −(ħ²/2m) d²/dx² + V with the three-point stencil.
pub fn eigen(v: &[f64], grid: &Grid, m: f64, hbar: f64, count: usize) -> Result<Eigen> {
    check(grid, v)?;
    positive(&[("m", m), ("hbar", hbar)])?;
    positive_int("count", count as i64)?;
    let n = grid.n;
    if count > n {
        return invalid("count is larger than the number of grid points");
    }
    let t = hbar * hbar / (2.0 * m * grid.dx * grid.dx);
    let d: Vec<f64> = v.iter().map(|x| x + 2.0 * t).collect();
    Ok(lowest(&d, t, count, grid.dx))
}

#[derive(Debug, Clone, PartialEq)]
pub struct Shot {
    pub psi: Vec<f64>,
    pub mismatch: f64,
}

/// Numerov from the left wall with ψ = 0 and unit slope; V at the walls is taken as its nearest interior value.
pub fn shoot(v: &[f64], grid: &Grid, e: f64, m: f64, hbar: f64) -> Result<Shot> {
    check(grid, v)?;
    positive(&[("m", m), ("hbar", hbar)])?;
    let n = grid.n;
    let h2 = grid.dx * grid.dx / 12.0;
    let g = |j: usize| 2.0 * m * (v[j.saturating_sub(1).min(n - 1)] - e) / (hbar * hbar);
    let mut psi = vec![0.0; n + 2];
    psi[1] = grid.dx;
    for j in 1..=n {
        psi[j + 1] = (2.0 * (1.0 + 5.0 * h2 * g(j)) * psi[j] - (1.0 - h2 * g(j - 1)) * psi[j - 1])
            / (1.0 - h2 * g(j + 1));
    }
    Ok(Shot {
        mismatch: psi[n + 1],
        psi: psi[1..=n].to_vec(),
    })
}
