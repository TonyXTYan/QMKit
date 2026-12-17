//! Strang split-step evolution on a periodic 1D grid (spec/api.md, `evolve1d`).

use std::f64::consts::PI;
use std::sync::Arc;

use rustfft::{Fft, FftPlanner};

use crate::grid::{Grid, GridKind};
use crate::{invalid, positive, positive_int, Result, C64};

pub struct SplitStep {
    pub n: usize,
    pub dt: f64,
    half_v: Vec<C64>,
    kin: Vec<C64>,
    mask: Option<Vec<f64>>,
    fwd: Arc<dyn Fft<f64>>,
    inv: Arc<dyn Fft<f64>>,
}

impl SplitStep {
    pub fn new(
        grid: &Grid,
        v: &[f64],
        dt: f64,
        m: f64,
        hbar: f64,
        mask: Option<&[f64]>,
    ) -> Result<Self> {
        if grid.kind != GridKind::Periodic {
            return invalid("split_step needs a periodic grid");
        }
        positive(&[("m", m), ("hbar", hbar)])?;
        let n = grid.n;
        if v.len() != n {
            return invalid(format!("V must have one value per grid point ({n})"));
        }
        if let Some(mk) = mask {
            if mk.len() != n {
                return invalid(format!("mask must have one value per grid point ({n})"));
            }
        }
        let half_v = v
            .iter()
            .map(|&x| C64::from_polar(1.0, -0.5 * x * dt / hbar))
            .collect();
        // FFT-ordered k: 0, 1, …, then the negatives; the 1/n of the inverse transform folded in.
        let kin = (0..n)
            .map(|j| {
                let s = if j < n - n / 2 {
                    j as f64
                } else {
                    j as f64 - n as f64
                };
                let k = s * 2.0 * PI / (n as f64 * grid.dx);
                C64::from_polar(1.0 / n as f64, -hbar * k * k * dt / (2.0 * m))
            })
            .collect();
        let mut planner = FftPlanner::new();
        Ok(SplitStep {
            n,
            dt,
            half_v,
            kin,
            mask: mask.map(|m| m.to_vec()),
            fwd: planner.plan_fft_forward(n),
            inv: planner.plan_fft_inverse(n),
        })
    }

    pub fn step(&self, psi: &[C64], steps: usize) -> Result<Vec<C64>> {
        positive_int("steps", steps as i64)?;
        if psi.len() != self.n {
            return invalid(format!("expected {} values, got {}", self.n, psi.len()));
        }
        let mut buf = psi.to_vec();
        for _ in 0..steps {
            buf.iter_mut().zip(&self.half_v).for_each(|(p, h)| *p *= h);
            self.fwd.process(&mut buf);
            buf.iter_mut().zip(&self.kin).for_each(|(p, h)| *p *= h);
            self.inv.process(&mut buf);
            buf.iter_mut().zip(&self.half_v).for_each(|(p, h)| *p *= h);
            if let Some(mk) = &self.mask {
                buf.iter_mut().zip(mk).for_each(|(p, w)| *p *= w);
            }
        }
        Ok(buf)
    }
}

pub fn absorbing_mask(grid: &Grid, width: f64) -> Result<Vec<f64>> {
    positive(&[("width", width)])?;
    let left = grid.x[0];
    let right = left + grid.n as f64 * grid.dx;
    Ok(grid
        .x
        .iter()
        .map(|&x| {
            let d = (x - left).min(right - x);
            let s = (1.0 - d / width).clamp(0.0, 1.0);
            (0.5 * PI * s).cos().powf(0.125)
        })
        .collect())
}
