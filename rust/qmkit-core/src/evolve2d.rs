//! Strang split-step evolution on a periodic 2D grid (spec/api.md, `evolve2d`).

use std::sync::Arc;

use rustfft::{Fft, FftPlanner};

use crate::{evolve1d, invalid, positive, positive_int, Grid, Grid2D, Result, C64};

pub struct SplitStep {
    nx: usize,
    ny: usize,
    half_v: Vec<C64>,
    /// Between two steps: both half steps of the potential and the mask, in one factor.
    full_v: Vec<C64>,
    /// After the last step: half a step of the potential and the mask.
    last_v: Vec<C64>,
    /// 1 − mask², the share of the density each step absorbs. Empty without a mask.
    loss: Vec<f64>,
    kx: Vec<C64>,
    ky: Vec<C64>,
    fx: [Arc<dyn Fft<f64>>; 2],
    fy: [Arc<dyn Fft<f64>>; 2],
}

/// e^{−iħk²dt/2m}/n on one axis, in FFT order.
fn kinetic(g: &Grid, dt: f64, m: f64, hbar: f64) -> Vec<C64> {
    let n = g.n as f64;
    (0..g.n)
        .map(|j| {
            let j = j as f64;
            let k = if j < n / 2.0 { j } else { j - n } * g.dk;
            C64::from_polar(1.0 / n, -hbar * k * k * dt / (2.0 * m))
        })
        .collect()
}

/// `out[j * n + i] = a[i * b + j]`, in blocks so that both sides stay in cache.
fn transpose(a: &[C64], out: &mut [C64], n: usize, b: usize) {
    const B: usize = 16;
    for i0 in (0..n).step_by(B) {
        for j0 in (0..b).step_by(B) {
            for i in i0..(i0 + B).min(n) {
                for j in j0..(j0 + B).min(b) {
                    out[j * n + i] = a[i * b + j];
                }
            }
        }
    }
}

fn multiply(psi: &mut [C64], f: &[C64]) {
    psi.iter_mut().zip(f).for_each(|(p, w)| *p *= w);
}

impl SplitStep {
    pub fn new(
        grid: &Grid2D,
        v: &[f64],
        dt: f64,
        m: f64,
        hbar: f64,
        mask: Option<&[f64]>,
    ) -> Result<Self> {
        positive(&[("m", m), ("hbar", hbar)])?;
        let (nx, ny) = (grid.gx.n, grid.gy.n);
        for n in [nx, ny] {
            if n < 2 || !n.is_power_of_two() {
                return invalid(format!(
                    "evolve2d needs a power of two along each axis, got {n}"
                ));
            }
        }
        grid.check("V", v.len())?;
        if let Some(mk) = mask {
            grid.check("mask", mk.len())?;
        }
        let phase = |share: f64| -> Vec<C64> {
            v.iter()
                .map(|x| C64::from_polar(1.0, -share * x * dt / hbar))
                .collect()
        };
        let masked = |mut f: Vec<C64>| {
            if let Some(mk) = mask {
                f.iter_mut().zip(mk).for_each(|(p, w)| *p *= w);
            }
            f
        };
        let mut planner = FftPlanner::new();
        Ok(SplitStep {
            nx,
            ny,
            half_v: phase(0.5),
            full_v: masked(phase(1.0)),
            last_v: masked(phase(0.5)),
            loss: mask.map_or(Vec::new(), |mk| mk.iter().map(|w| 1.0 - w * w).collect()),
            kx: kinetic(&grid.gx, dt, m, hbar),
            ky: kinetic(&grid.gy, dt, m, hbar),
            fx: [planner.plan_fft_forward(nx), planner.plan_fft_inverse(nx)],
            fy: [planner.plan_fft_forward(ny), planner.plan_fft_inverse(ny)],
        })
    }

    /// `steps` steps. `absorbed`, if given, gains the density the mask removes: |ψ|²(1 − mask²) at every step.
    pub fn step(
        &self,
        psi: &[C64],
        steps: usize,
        mut absorbed: Option<&mut [f64]>,
    ) -> Result<Vec<C64>> {
        positive_int("steps", steps as i64)?;
        let size = self.nx * self.ny;
        for len in [psi.len(), absorbed.as_ref().map_or(size, |a| a.len())] {
            if len != size {
                return invalid(format!("expected {size} values, got {len}"));
            }
        }
        let mut a = psi.to_vec();
        let mut b = vec![C64::new(0.0, 0.0); size];
        multiply(&mut a, &self.half_v);
        for s in 1..=steps {
            // rustfft transforms every contiguous row of the buffer; x is contiguous only in the transposed one.
            self.fy[0].process(&mut a);
            transpose(&a, &mut b, self.nx, self.ny);
            self.fx[0].process(&mut b);
            for (row, w) in b.chunks_exact_mut(self.nx).zip(&self.ky) {
                row.iter_mut().zip(&self.kx).for_each(|(p, u)| *p *= u * w);
            }
            self.fx[1].process(&mut b);
            transpose(&b, &mut a, self.ny, self.nx);
            self.fy[1].process(&mut a);
            // The potential only turns phases, so |ψ|² here is already its value at the end of the step.
            if let Some(out) = absorbed.as_deref_mut() {
                for ((o, l), p) in out.iter_mut().zip(&self.loss).zip(&a) {
                    *o += l * p.norm_sqr();
                }
            }
            multiply(
                &mut a,
                if s < steps {
                    &self.full_v
                } else {
                    &self.last_v
                },
            );
        }
        Ok(a)
    }
}

/// The product of the 1D masks of the two axes.
pub fn absorbing_mask(grid: &Grid2D, width: [f64; 2]) -> Result<Vec<f64>> {
    let x = evolve1d::absorbing_mask(&grid.gx, width[0])?;
    let y = evolve1d::absorbing_mask(&grid.gy, width[1])?;
    Ok(x.iter()
        .flat_map(|a| y.iter().map(move |b| a * b))
        .collect())
}
