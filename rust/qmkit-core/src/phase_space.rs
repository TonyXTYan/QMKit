//! Wigner functions, and a damped oscillator cat state in closed form (spec/api.md, `phase_space`).

use std::f64::consts::{PI, SQRT_2};

use crate::{invalid, positive, Grid, GridKind, Result, C64};

/// W(x_i, p_j) on the grid's points and the momenta `p`: element `i * p.len() + j`.
pub fn wigner(psi: &[C64], grid: &Grid, p: &[f64], hbar: f64) -> Result<Vec<f64>> {
    if grid.kind != GridKind::Periodic {
        return invalid("wigner needs a periodic grid");
    }
    positive(&[("hbar", hbar)])?;
    let (n, dx) = (grid.n, grid.dx);
    if psi.len() != n {
        return invalid(format!("expected {n} values, got {}", psi.len()));
    }
    let most = PI * hbar / (2.0 * dx) * (1.0 + 1e-12);
    if p.iter().any(|v| !(v.abs() <= most)) {
        return invalid("|p| must not exceed pi hbar / (2 dx)");
    }
    let scale = dx / (PI * hbar);
    let mut out = Vec::with_capacity(n * p.len());
    for i in 0..n {
        let reach = i.min(n - 1 - i);
        for v in p {
            // The terms at y and −y are conjugates, so the sum is real.
            let sum: f64 = (1..=reach)
                .map(|s| {
                    let turn = C64::from_polar(1.0, 2.0 * v * s as f64 * dx / hbar);
                    2.0 * (psi[i + s].conj() * psi[i - s] * turn).re
                })
                .sum();
            out.push(scale * (psi[i].norm_sqr() + sum));
        }
    }
    Ok(out)
}

/// N(|α⟩ + e^{iφ}|−α⟩), losing quanta at rate κ into a bath at zero temperature.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Cat {
    pub alpha: C64,
    pub phase: f64,
    pub kappa: f64,
    pub omega: f64,
    pub hbar: f64,
    pub x0: f64,
    /// ⟨−α|α⟩ cos φ, which sets the norm.
    c: f64,
}

impl Cat {
    pub fn new(alpha: C64, phase: f64, kappa: f64, omega: f64, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("omega", omega), ("m", m), ("hbar", hbar)])?;
        if !(kappa >= 0.0) {
            return invalid(format!("kappa must not be negative, got {kappa}"));
        }
        let c = (-2.0 * alpha.norm_sqr()).exp() * phase.cos();
        if !(1.0 + c > 0.0) {
            return invalid("an odd cat needs a non-zero alpha");
        }
        let x0 = (hbar / (m * omega)).sqrt();
        Ok(Cat {
            alpha,
            phase,
            kappa,
            omega,
            hbar,
            x0,
            c,
        })
    }

    pub fn amplitude(&self, t: f64) -> C64 {
        self.alpha * C64::new(-self.kappa * t / 2.0, -self.omega * t).exp()
    }

    pub fn coherence(&self, t: f64) -> f64 {
        (2.0 * self.alpha.norm_sqr() * (-self.kappa * t).exp_m1()).exp()
    }

    /// W on the points (x_i, p_j): element `i * p.len() + j`.
    pub fn wigner(&self, x: &[f64], p: &[f64], t: f64) -> Vec<f64> {
        let b = self.amplitude(t) * SQRT_2;
        let f = 2.0 * self.coherence(t);
        let scale = 1.0 / (2.0 * (1.0 + self.c) * PI * self.hbar);
        let g = |v: f64| (-v * v).exp();
        x.iter()
            .flat_map(|x| {
                let xi = x / self.x0;
                p.iter().map(move |p| {
                    let eta = p * self.x0 / self.hbar;
                    let hills = g(xi - b.re) * g(eta - b.im) + g(xi + b.re) * g(eta + b.im);
                    let between = (self.phase + 2.0 * (eta * b.re - xi * b.im)).cos();
                    scale * (hills + f * g(xi) * g(eta) * between)
                })
            })
            .collect()
    }

    pub fn density(&self, x: f64, t: f64) -> f64 {
        let xi = x / self.x0;
        let b = self.amplitude(t) * SQRT_2;
        let hills = (-(xi - b.re).powi(2)).exp() + (-(xi + b.re).powi(2)).exp();
        let between = (-xi * xi - b.re * b.re).exp() * (self.phase - 2.0 * xi * b.im).cos();
        (hills + 2.0 * self.coherence(t) * between) / (2.0 * (1.0 + self.c) * PI.sqrt() * self.x0)
    }

    pub fn mean_n(&self, t: f64) -> f64 {
        (-self.kappa * t).exp() * self.alpha.norm_sqr() * (1.0 - self.c) / (1.0 + self.c)
    }

    pub fn purity(&self, t: f64) -> f64 {
        let s = (-2.0 * self.amplitude(t).norm_sqr()).exp();
        let g = C64::from_polar(self.coherence(t), self.phase);
        let one = g * s + 1.0;
        (2.0 * (one * one).re + 2.0 * (g + s).norm_sqr()) / (4.0 * (1.0 + self.c).powi(2))
    }
}
