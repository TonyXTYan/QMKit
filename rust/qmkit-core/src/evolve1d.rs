//! Strang split-step evolution on a periodic 1D grid (spec/api.md, `evolve1d`).

use std::f64::consts::PI;
use std::sync::Arc;

use rustfft::{Fft, FftPlanner};

use crate::grid::{Grid, GridKind};
use crate::matrix::{eigh, Eigh};
use crate::{invalid, positive, positive_int, Result, C64};

pub struct SplitStep {
    pub n: usize,
    pub dt: f64,
    pub g: f64,
    /// −g dt/2ħ: what half a step of g|ψ|² turns the phase by, for each unit of |ψ|².
    push: f64,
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
        g: f64,
    ) -> Result<Self> {
        if !g.is_finite() {
            return invalid(format!("g must be finite, got {g}"));
        }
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
            g,
            push: -0.5 * g * dt / hbar,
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
            self.half(&mut buf);
            self.kinetic(&mut buf);
            self.half(&mut buf);
            self.absorb(&mut buf);
        }
        Ok(buf)
    }

    /// Half a step of V + g|ψ|². It turns phases only, so |ψ|² is the same all along it.
    fn half(&self, psi: &mut [C64]) {
        if self.g == 0.0 {
            psi.iter_mut().zip(&self.half_v).for_each(|(p, h)| *p *= h);
        } else {
            for (p, h) in psi.iter_mut().zip(&self.half_v) {
                *p *= h * C64::from_polar(1.0, self.push * p.norm_sqr());
            }
        }
    }

    fn kinetic(&self, psi: &mut [C64]) {
        self.fwd.process(psi);
        psi.iter_mut().zip(&self.kin).for_each(|(p, h)| *p *= h);
        self.inv.process(psi);
    }

    fn absorb(&self, psi: &mut [C64]) {
        if let Some(mk) = &self.mask {
            psi.iter_mut().zip(mk).for_each(|(p, w)| *p *= w);
        }
    }
}

/// One wave for each of a few levels, which V mixes at every place.
pub struct Coupled {
    pub levels: usize,
    free: SplitStep,
    /// e^{−iV dt/2ħ} at each place, one matrix after the other.
    half_v: Vec<C64>,
}

impl Coupled {
    /// `v` holds the entries of V row by row, each with one value per grid point.
    #[allow(clippy::too_many_arguments)] // as many as the API has
    pub fn new(
        grid: &Grid,
        v: &[C64],
        levels: usize,
        dt: f64,
        g: f64,
        m: f64,
        hbar: f64,
        mask: Option<&[f64]>,
    ) -> Result<Self> {
        let n = grid.n;
        let free = SplitStep::new(grid, &vec![0.0; n], dt, m, hbar, mask, g)?;
        if levels == 0 || v.len() != levels * levels * n {
            return invalid(format!(
                "V must be square, with one value per grid point ({n}) in each entry"
            ));
        }
        let mut half_v = Vec::with_capacity(v.len());
        for j in 0..n {
            let here: Vec<C64> = v[j..].iter().step_by(n).copied().collect();
            let Eigh { values, vectors } =
                eigh(&here).map_err(|e| crate::Error(e.0.replace("H must", "V must")))?;
            for a in 0..levels {
                for b in 0..levels {
                    half_v.push(
                        vectors
                            .iter()
                            .zip(&values)
                            .map(|(u, w)| {
                                u[a] * C64::from_polar(1.0, -0.5 * w * dt / hbar) * u[b].conj()
                            })
                            .sum(),
                    );
                }
            }
        }
        Ok(Coupled {
            levels,
            free,
            half_v,
        })
    }

    /// `psi` holds one wave after the other.
    pub fn step(&self, psi: &[C64], steps: usize) -> Result<Vec<C64>> {
        positive_int("steps", steps as i64)?;
        let n = self.free.n;
        if psi.len() != self.levels * n {
            return invalid(format!("psi must hold {} waves of {n} values", self.levels));
        }
        let mut buf = psi.to_vec();
        for _ in 0..steps {
            self.half(&mut buf);
            for wave in buf.chunks_exact_mut(n) {
                self.free.kinetic(wave);
            }
            self.half(&mut buf);
            for wave in buf.chunks_exact_mut(n) {
                self.free.absorb(wave);
            }
        }
        Ok(buf)
    }

    fn half(&self, psi: &mut [C64]) {
        let (n, levels) = (self.free.n, self.levels);
        let mut here = vec![C64::new(0.0, 0.0); levels];
        for (j, by) in self.half_v.chunks_exact(levels * levels).enumerate() {
            let all: f64 = (0..levels).map(|a| psi[a * n + j].norm_sqr()).sum();
            let turn = C64::from_polar(1.0, self.free.push * all);
            for (x, row) in here.iter_mut().zip(by.chunks_exact(levels)) {
                *x = turn
                    * row
                        .iter()
                        .enumerate()
                        .map(|(b, e)| e * psi[b * n + j])
                        .sum::<C64>();
            }
            here.iter()
                .enumerate()
                .for_each(|(a, x)| psi[a * n + j] = *x);
        }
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
