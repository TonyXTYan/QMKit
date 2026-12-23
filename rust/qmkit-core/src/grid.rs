//! Uniform 1D grids with measure-aware transforms (spec/conventions.md, sections 2 and 3).

use std::f64::consts::PI;
use std::sync::Arc;

use rustfft::{Fft, FftPlanner};

use crate::{invalid, positive, positive_int, Result, C64};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GridKind {
    Periodic,
    Dirichlet,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Moments {
    pub norm: f64,
    pub mean: f64,
    pub sigma: f64,
}

#[derive(Clone)]
pub struct Grid {
    pub kind: GridKind,
    pub n: usize,
    pub dx: f64,
    pub x: Vec<f64>,
    /// Periodic grids: ascending momentum axis with k = 0 at index n/2. Empty on a Dirichlet grid.
    pub k: Vec<f64>,
    /// Periodic grids: 2π/length. Zero on a Dirichlet grid.
    pub dk: f64,
    pub length: f64,
    /// Dirichlet grids: the walls. On a periodic grid, x_min is x[0] and x_max is x[0] + length.
    pub x_min: f64,
    pub x_max: f64,
    fwd: Option<Arc<dyn Fft<f64>>>,
}

impl std::fmt::Debug for Grid {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Grid {{ kind: {:?}, n: {}, dx: {} }}",
            self.kind, self.n, self.dx
        )
    }
}

const SQRT_2PI: f64 = 2.5066282746310002;

impl Grid {
    pub fn periodic(n: usize, length: f64, center: f64) -> Result<Grid> {
        positive_int("n", n as i64)?;
        positive(&[("length", length)])?;
        let dx = length / n as f64;
        let x: Vec<f64> = (0..n)
            .map(|j| center - length / 2.0 + dx * j as f64)
            .collect();
        let dk = 2.0 * PI / length;
        let h = (n / 2) as f64;
        let k = (0..n).map(|m| (m as f64 - h) * dk).collect();
        let fwd = FftPlanner::new().plan_fft_forward(n);
        Ok(Grid {
            kind: GridKind::Periodic,
            n,
            dx,
            x_min: x[0],
            x_max: x[0] + length,
            x,
            k,
            dk,
            length,
            fwd: Some(fwd),
        })
    }

    pub fn dirichlet(n: usize, x_min: f64, x_max: f64) -> Result<Grid> {
        positive_int("n", n as i64)?;
        positive(&[("width", x_max - x_min)])?;
        let dx = (x_max - x_min) / (n as f64 + 1.0);
        let x = (0..n).map(|j| x_min + dx * (j as f64 + 1.0)).collect();
        Ok(Grid {
            kind: GridKind::Dirichlet,
            n,
            dx,
            x,
            k: Vec::new(),
            dk: 0.0,
            length: x_max - x_min,
            x_min,
            x_max,
            fwd: None,
        })
    }

    fn plan(&self) -> Result<&Arc<dyn Fft<f64>>> {
        match &self.fwd {
            Some(p) => Ok(p),
            None => invalid("transforms need a periodic grid"),
        }
    }

    fn check_len(&self, len: usize) -> Result<()> {
        if len != self.n {
            return invalid(format!("expected {} values, got {len}", self.n));
        }
        Ok(())
    }

    /// φ(k_m) = (dx/√2π) Σ_j ψ_j e^{−ik_m x_j}, on the ascending axis `k`.
    pub fn to_k(&self, psi: &[C64]) -> Result<Vec<C64>> {
        let plan = self.plan()?;
        self.check_len(psi.len())?;
        let mut buf = psi.to_vec();
        plan.process(&mut buf);
        let n = self.n;
        let h = n / 2;
        let s = self.dx / SQRT_2PI;
        Ok((0..n)
            .map(|m| {
                let src = (m + n - h) % n;
                buf[src] * C64::from_polar(s, -self.k[m] * self.x[0])
            })
            .collect())
    }

    /// Inverse of `to_k`: ψ_j = (dk/√2π) Σ_m φ_m e^{ik_m x_j}.
    pub fn from_k(&self, phi: &[C64]) -> Result<Vec<C64>> {
        let plan = self.plan()?;
        self.check_len(phi.len())?;
        let n = self.n;
        let h = n / 2;
        let mut buf = vec![C64::new(0.0, 0.0); n];
        for m in 0..n {
            // Conjugate, forward transform, conjugate: the inverse without a second plan.
            buf[(m + n - h) % n] = (phi[m] * C64::from_polar(1.0, self.k[m] * self.x[0])).conj();
        }
        plan.process(&mut buf);
        let s = self.dk / SQRT_2PI;
        Ok(buf.into_iter().map(|v| v.conj() * s).collect())
    }

    /// The indicator function of [a, b], sampled so that sums against it are ∫_a^b to third order in dx.
    pub fn coverage(&self, a: f64, b: f64) -> Result<Vec<f64>> {
        positive(&[("width", b - a)])?;
        let ramp = |u: f64| {
            if u <= -1.0 {
                0.0
            } else if u < 0.0 {
                0.5 * (1.0 + u) * (1.0 + u)
            } else if u < 1.0 {
                1.0 - 0.5 * (1.0 - u) * (1.0 - u)
            } else {
                1.0
            }
        };
        // Hat-function weights are exact for linear integrands; the second difference removes their next error, in dx².
        Ok(self
            .x
            .iter()
            .map(|x| {
                let hat = |s: f64| ramp((b - x) / self.dx - s) - ramp((a - x) / self.dx - s);
                (14.0 * hat(0.0) - hat(-1.0) - hat(1.0)) / 12.0
            })
            .collect())
    }

    pub fn integrate(&self, f: &[f64]) -> Result<f64> {
        self.check_len(f.len())?;
        Ok(f.iter().sum::<f64>() * self.dx)
    }

    pub fn norm(&self, psi: &[C64]) -> f64 {
        (psi.iter().map(|v| v.norm_sqr()).sum::<f64>() * self.dx).sqrt()
    }

    pub fn normalize(&self, psi: &[C64]) -> Result<Vec<C64>> {
        let nrm = self.norm(psi);
        if nrm == 0.0 {
            return invalid("cannot normalise a zero wavefunction");
        }
        Ok(psi.iter().map(|v| v / nrm).collect())
    }

    pub fn overlap(&self, a: &[C64], b: &[C64]) -> C64 {
        a.iter().zip(b).map(|(p, q)| p.conj() * q).sum::<C64>() * self.dx
    }

    pub(crate) fn moments_on(axis: &[f64], psi: &[C64], step: f64) -> Result<Moments> {
        let total: f64 = psi.iter().map(|v| v.norm_sqr()).sum();
        if total == 0.0 {
            return invalid("zero density");
        }
        let mean = axis
            .iter()
            .zip(psi)
            .map(|(x, v)| x * v.norm_sqr())
            .sum::<f64>()
            / total;
        let var = axis
            .iter()
            .zip(psi)
            .map(|(x, v)| (x - mean) * (x - mean) * v.norm_sqr())
            .sum::<f64>()
            / total;
        Ok(Moments {
            norm: (total * step).sqrt(),
            mean,
            sigma: var.max(0.0).sqrt(),
        })
    }

    pub fn moments(&self, psi: &[C64]) -> Result<Moments> {
        self.check_len(psi.len())?;
        Self::moments_on(&self.x, psi, self.dx)
    }

    pub fn moments_k(&self, phi: &[C64]) -> Result<Moments> {
        self.plan()?;
        self.check_len(phi.len())?;
        Self::moments_on(&self.k, phi, self.dk)
    }
}

/// Real samples as complex.
pub fn complex(re: &[f64]) -> Vec<C64> {
    re.iter().map(|&v| C64::new(v, 0.0)).collect()
}
