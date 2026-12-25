//! A particle in a sine-squared lattice: its bands, and what a constant force does (spec/api.md, `lattice`).

use std::f64::consts::PI;

use crate::grid::{Grid, GridKind};
use crate::solve1d::{lowest, Eigen};
use crate::{invalid, positive, Result, C64};

/// Plane waves k + 2πj/d with |j| up to this.
const WAVES: usize = 12;
/// As a share of the zone: rounding must not put −π/d at the other edge, where its plane waves are numbered one further on.
const EDGE: f64 = 1e-9;

#[derive(Debug, Clone, Copy)]
pub struct Optical {
    pub depth: f64,
    pub d: f64,
    pub m: f64,
    pub hbar: f64,
    pub recoil: f64,
    pub width: f64,
    pub gap: f64,
}

/// One crystal momentum of a grid: its value, and pairs of a plane wave's index and its place on the grid's k axis.
type Cell = (f64, Vec<(usize, usize)>);

impl Optical {
    pub fn new(depth: f64, d: f64, m: f64, hbar: f64) -> Result<Optical> {
        positive(&[("d", d), ("m", m), ("hbar", hbar)])?;
        if !(depth >= 0.0) {
            return invalid(format!("depth must not be negative, got {depth}"));
        }
        let recoil = (PI * hbar / d).powi(2) / (2.0 * m);
        let mut it = Optical {
            depth,
            d,
            m,
            hbar,
            recoil,
            width: 0.0,
            gap: 0.0,
        };
        let edge = it.solve(PI / d, 2).1.energies;
        it.width = edge[0] - it.energy(0.0, 0)?;
        it.gap = edge[1] - edge[0];
        Ok(it)
    }

    pub fn potential(&self, x: f64) -> f64 {
        self.depth * (PI * x / self.d).sin().powi(2)
    }

    /// Wavenumbers of the plane waves, with the lowest `count` energies and amplitudes at one crystal momentum.
    fn solve(&self, k: f64, count: usize) -> (Vec<f64>, Eigen) {
        let g = 2.0 * PI / self.d;
        let k = k - g * (k / g + 0.5 + EDGE).floor(); // into −π/d ≤ k < π/d
        let q: Vec<f64> = (0..=2 * WAVES)
            .map(|j| k + g * (j as f64 - WAVES as f64))
            .collect();
        let diagonal: Vec<f64> = q
            .iter()
            .map(|q| (self.hbar * q).powi(2) / (2.0 * self.m) + self.depth / 2.0)
            .collect();
        (q, lowest(&diagonal, self.depth / 4.0, count, 1.0))
    }

    fn band(band: i64) -> Result<usize> {
        if !(0..=WAVES as i64).contains(&band) {
            return invalid(format!(
                "band must be a whole number from 0 to {WAVES}, got {band}"
            ));
        }
        Ok(band as usize)
    }

    pub fn energy(&self, k: f64, band: i64) -> Result<f64> {
        let n = Self::band(band)?;
        Ok(self.solve(k, n + 1).1.energies[n])
    }

    pub fn velocity(&self, k: f64, band: i64) -> Result<f64> {
        let n = Self::band(band)?;
        let (q, e) = self.solve(k, n + 1);
        let mean: f64 = q.iter().zip(&e.states[n]).map(|(q, c)| q * c * c).sum();
        Ok(self.hbar / self.m * mean)
    }

    pub fn bloch_period(&self, force: f64) -> Result<f64> {
        positive(&[("force", force.abs())])?;
        Ok(2.0 * PI * self.hbar / (force.abs() * self.d))
    }

    pub fn swing(&self, force: f64) -> Result<f64> {
        positive(&[("force", force.abs())])?;
        Ok(self.width / force.abs())
    }

    pub fn zener(&self, force: f64) -> Result<f64> {
        positive(&[("force", force.abs())])?;
        let e = self.gap.powi(2) * self.m * self.d / (4.0 * self.hbar.powi(2) * force.abs());
        Ok((-e).exp())
    }

    fn cells(&self, grid: &Grid) -> Result<Vec<Cell>> {
        if grid.kind != GridKind::Periodic {
            return invalid("lattice states need a periodic grid");
        }
        let periods = grid.n as f64 * grid.dx / self.d;
        let whole = periods.round();
        if whole < 1.0 || (periods - whole).abs() > 1e-9 * whole {
            return invalid("the grid must hold a whole number of lattice periods");
        }
        let (cells, half, n) = (whole as i64, (grid.n / 2) as i64, grid.n as i64);
        let first = -(cells / 2);
        Ok((first..first + cells)
            .map(|r| {
                let on = (0..=2 * WAVES)
                    .map(|j| (j, r + half + cells * (j as i64 - WAVES as i64)))
                    .filter(|(_, at)| (0..n).contains(at))
                    .map(|(j, at)| (j, at as usize))
                    .collect();
                (r as f64 * 2.0 * PI / (whole * self.d), on)
            })
            .collect())
    }

    pub fn packet(&self, grid: &Grid, x0: f64, sigma: f64, k0: f64, band: i64) -> Result<Vec<C64>> {
        positive(&[("sigma", sigma)])?;
        let n = Self::band(band)?;
        let g = 2.0 * PI / self.d;
        let mut phi = vec![C64::new(0.0, 0.0); grid.n];
        for (k, on) in self.cells(grid)? {
            let u = k - k0 - g * ((k - k0) / g + 0.5).floor();
            let weight = C64::from_polar((-(sigma * u).powi(2)).exp(), -k * x0);
            let c = &self.solve(k, n + 1).1.states[n];
            for (j, at) in on {
                phi[at] = weight * c[j];
            }
        }
        grid.normalize(&grid.from_k(&phi)?)
    }

    pub fn populations(&self, psi: &[C64], grid: &Grid, count: i64) -> Result<Vec<f64>> {
        if !(1..=WAVES as i64 + 1).contains(&count) {
            return invalid(format!(
                "count must be a whole number from 1 to {}, got {count}",
                WAVES + 1
            ));
        }
        let cells = self.cells(grid)?;
        let phi = grid.to_k(psi)?;
        let mut out = vec![0.0; count as usize];
        let dk = 2.0 * PI / (grid.n as f64 * grid.dx);
        for (k, on) in cells {
            let states = self.solve(k, count as usize).1.states;
            for (total, c) in out.iter_mut().zip(&states) {
                let v: C64 = on.iter().map(|&(j, at)| phi[at] * c[j]).sum();
                *total += v.norm_sqr() * dk;
            }
        }
        Ok(out)
    }
}
