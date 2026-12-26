//! A free real scalar field on a line: its waves, its particles and its vacuum (spec/api.md, `field`).

use std::f64::consts::PI;

use crate::{invalid, positive, Grid, GridKind, Result, C64};

#[derive(Debug, Clone, Copy)]
pub struct Scalar {
    pub mass: f64,
    pub c: f64,
    pub hbar: f64,
    /// The angular frequency mc²/ħ of a particle at rest.
    pub gap: f64,
}

/// φ and π = ∂φ/∂t at each point.
#[derive(Debug, Clone)]
pub struct State {
    pub phi: Vec<f64>,
    pub pi: Vec<f64>,
}

/// A particle's wavefunction, and the energy density above that of the vacuum.
#[derive(Debug, Clone)]
pub struct Particle {
    pub psi: Vec<C64>,
    pub energy: Vec<f64>,
}

const I: C64 = C64::new(0.0, 1.0);

fn periodic(grid: &Grid) -> Result<()> {
    if grid.kind != GridKind::Periodic {
        return invalid("a field needs a periodic grid");
    }
    Ok(())
}

fn waves(name: &str, f: &[f64], grid: &Grid) -> Result<Vec<C64>> {
    if f.len() != grid.n {
        return invalid(format!(
            "{name} must have one value per grid point ({}), got {}",
            grid.n,
            f.len()
        ));
    }
    grid.to_k(&f.iter().map(|&v| C64::new(v, 0.0)).collect::<Vec<_>>())
}

fn real(values: Vec<C64>, by: f64) -> Vec<f64> {
    values.into_iter().map(|v| v.re * by).collect()
}

impl Scalar {
    pub fn new(mass: f64, c: f64, hbar: f64) -> Result<Scalar> {
        positive(&[("c", c), ("hbar", hbar)])?;
        if !(mass >= 0.0 && mass.is_finite()) {
            return invalid(format!("mass must be zero or positive, got {mass}"));
        }
        Ok(Scalar {
            mass,
            c,
            hbar,
            gap: mass * c * c / hbar,
        })
    }

    pub fn frequency(&self, k: f64) -> f64 {
        (self.c * k).hypot(self.gap)
    }

    /// The group velocity c²k/ω, and 0 for a massless field at k = 0, where it has two.
    pub fn velocity(&self, k: f64) -> f64 {
        let w = self.frequency(k);
        if w > 0.0 {
            self.c * self.c * k / w
        } else {
            0.0
        }
    }

    /// √(ħ/2ω) for a wave. A massless field has none at k = 0, and that one is left out.
    fn root(&self, k: f64) -> f64 {
        let w = self.frequency(k);
        if w > 0.0 {
            (self.hbar / (2.0 * w)).sqrt()
        } else {
            0.0
        }
    }

    /// φ and π a time `t` later, exactly: every wave turns at its own ω.
    pub fn evolve(&self, phi: &[f64], pi: &[f64], grid: &Grid, t: f64) -> Result<State> {
        periodic(grid)?;
        let mut a = waves("phi", phi, grid)?;
        let mut b = waves("pi", pi, grid)?;
        for ((&k, u), v) in grid.k.iter().zip(&mut a).zip(&mut b) {
            let w = self.frequency(k);
            let (sin, cos) = (w * t).sin_cos();
            let over = if w > 0.0 { sin / w } else { t };
            (*u, *v) = (*u * cos + *v * over, *v * cos - *u * (w * sin));
        }
        Ok(State {
            phi: real(grid.from_k(&a)?, 1.0),
            pi: real(grid.from_k(&b)?, 1.0),
        })
    }

    /// The energy density ½(π² + c²(∂φ/∂x)² + ω₀²φ²).
    pub fn energy(&self, phi: &[f64], pi: &[f64], grid: &Grid) -> Result<Vec<f64>> {
        periodic(grid)?;
        let mut a = waves("phi", phi, grid)?;
        waves("pi", pi, grid)?;
        for (&k, u) in grid.k.iter().zip(&mut a) {
            *u *= I * k;
        }
        let slope = grid.from_k(&a)?;
        Ok(slope
            .iter()
            .zip(phi.iter().zip(pi))
            .map(|(s, (f, p))| {
                0.5 * (p * p + self.c * self.c * s.norm_sqr() + self.gap * self.gap * f * f)
            })
            .collect())
    }

    fn turned(&self, psi: &[C64], grid: &Grid, t: f64) -> Result<Vec<C64>> {
        periodic(grid)?;
        let mut a = grid.to_k(psi)?;
        for (&k, u) in grid.k.iter().zip(&mut a) {
            let w = self.frequency(k);
            // a massless field has no particles without a momentum
            *u *= C64::from_polar(if w > 0.0 { 1.0 } else { 0.0 }, -w * t);
        }
        Ok(a)
    }

    fn weighed(&self, a: &[C64], grid: &Grid, by: impl Fn(f64) -> C64) -> Result<Vec<C64>> {
        let parts: Vec<C64> = grid.k.iter().zip(a).map(|(&k, u)| u * by(k)).collect();
        grid.from_k(&parts)
    }

    /// The mean field of the coherent state whose particles all have the wavefunction `psi`, Σ|ψ|² dx of them on average.
    pub fn ripple(&self, psi: &[C64], grid: &Grid, t: f64) -> Result<State> {
        let a = self.turned(psi, grid, t)?;
        let phi = self.weighed(&a, grid, |k| self.root(k).into())?;
        let pi = self.weighed(&a, grid, |k| -I * self.frequency(k) * self.root(k))?;
        Ok(State {
            phi: real(phi, 2.0),
            pi: real(pi, 2.0),
        })
    }

    pub fn particle(&self, psi: &[C64], grid: &Grid, t: f64) -> Result<Particle> {
        let a = self.turned(psi, grid, t)?;
        let mut energy = vec![0.0; grid.n];
        for part in 0..3 {
            let share = self.weighed(&a, grid, |k| {
                (self.root(k) * [self.frequency(k), self.c * k, self.gap][part]).into()
            })?;
            for (e, v) in energy.iter_mut().zip(share) {
                *e += v.norm_sqr();
            }
        }
        Ok(Particle {
            psi: grid.from_k(&a)?,
            energy,
        })
    }

    /// The mean number of particles in each wave of `grid.k`.
    pub fn quanta(&self, phi: &[f64], pi: &[f64], grid: &Grid) -> Result<Vec<f64>> {
        periodic(grid)?;
        let (a, b) = (waves("phi", phi, grid)?, waves("pi", pi, grid)?);
        Ok(grid
            .k
            .iter()
            .zip(a.iter().zip(&b))
            .map(|(&k, (u, v))| {
                let whole = (u * self.frequency(k) + I * v) * (self.root(k) / self.hbar);
                whole.norm_sqr() * grid.dk
            })
            .collect())
    }

    /// ⟨φ(x)φ(x + j dx)⟩ in the vacuum, for each j.
    pub fn correlation(&self, grid: &Grid) -> Result<Vec<f64>> {
        periodic(grid)?;
        let parts: Vec<C64> = grid
            .k
            .iter()
            .map(|&k| C64::from_polar(self.root(k).powi(2), -k * grid.x[0]))
            .collect();
        Ok(real(grid.from_k(&parts)?, 1.0 / (2.0 * PI).sqrt()))
    }

    /// Σ ½ħω over the waves of the grid.
    pub fn zero_point(&self, grid: &Grid) -> Result<f64> {
        periodic(grid)?;
        Ok(0.5 * self.hbar * grid.k.iter().map(|&k| self.frequency(k)).sum::<f64>())
    }

    /// A field drawn from the vacuum, made of one standard normal number for each point.
    pub fn sample(&self, normals: &[f64], grid: &Grid) -> Result<Vec<f64>> {
        periodic(grid)?;
        let a = waves("normals", normals, grid)?;
        let drawn = self.weighed(&a, grid, |k| self.root(k).into())?;
        Ok(real(drawn, 1.0 / grid.dx.sqrt()))
    }
}
