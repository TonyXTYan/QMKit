//! Superpositions of energy eigenstates (spec/api.md, `superpose`).

use std::f64::consts::PI;

use crate::wells::{FiniteWell, Harmonic, InfiniteWell};
use crate::{invalid, Result, C64};

/// What a superposition needs from its basis: energies, eigenfunctions and ħ; `x_matrix` where known.
pub trait Basis {
    /// The number of the lowest state: 1 for the wells, 0 for the oscillator. `coeffs[j]` is c_{n_min + j}.
    fn n_min(&self) -> usize {
        1
    }
    fn hbar(&self) -> f64;
    fn energy(&self, n: usize) -> Result<f64>;
    fn psi(&self, n: usize, x: f64) -> Result<f64>;
    fn x_matrix(&self, _i: usize, _j: usize) -> Option<Result<f64>> {
        None
    }
}

impl Basis for InfiniteWell {
    fn hbar(&self) -> f64 {
        self.hbar
    }
    fn energy(&self, n: usize) -> Result<f64> {
        InfiniteWell::energy(self, n)
    }
    fn psi(&self, n: usize, x: f64) -> Result<f64> {
        InfiniteWell::psi(self, n, x)
    }
    fn x_matrix(&self, i: usize, j: usize) -> Option<Result<f64>> {
        Some(InfiniteWell::x_matrix(self, i, j))
    }
}

impl Basis for Harmonic {
    fn n_min(&self) -> usize {
        0
    }
    fn hbar(&self) -> f64 {
        self.hbar
    }
    fn energy(&self, n: usize) -> Result<f64> {
        Ok(Harmonic::energy(self, n))
    }
    fn psi(&self, n: usize, x: f64) -> Result<f64> {
        Ok(Harmonic::psi(self, n, x))
    }
    fn x_matrix(&self, i: usize, j: usize) -> Option<Result<f64>> {
        Some(Ok(Harmonic::x_matrix(self, i, j)))
    }
}

impl Basis for FiniteWell {
    fn hbar(&self) -> f64 {
        self.hbar
    }
    fn energy(&self, n: usize) -> Result<f64> {
        FiniteWell::energy(self, n)
    }
    fn psi(&self, n: usize, x: f64) -> Result<f64> {
        FiniteWell::psi(self, n, x)
    }
}

pub struct Superposition<B: Basis> {
    pub basis: B,
    pub coeffs: Vec<C64>,
    pub probabilities: Vec<f64>,
    pub energies: Vec<f64>,
    pub mean_energy: f64,
    pub delta_energy: f64,
}

impl<B: Basis> Superposition<B> {
    pub fn new(basis: B, coeffs: &[C64], normalize: bool) -> Result<Self> {
        let total: f64 = coeffs.iter().map(|c| c.norm_sqr()).sum();
        if coeffs.is_empty() || total == 0.0 {
            return invalid("need at least one non-zero coefficient");
        }
        let s = if normalize { 1.0 / total.sqrt() } else { 1.0 };
        let coeffs: Vec<C64> = coeffs.iter().map(|c| c * s).collect();
        let probabilities: Vec<f64> = coeffs.iter().map(|c| c.norm_sqr()).collect();
        let n0 = basis.n_min();
        let energies = (n0..n0 + coeffs.len())
            .map(|n| basis.energy(n))
            .collect::<Result<Vec<f64>>>()?;
        let mean_energy: f64 = probabilities
            .iter()
            .zip(&energies)
            .map(|(p, e)| p * e)
            .sum();
        let var: f64 = probabilities
            .iter()
            .zip(&energies)
            .map(|(p, e)| p * (e - mean_energy) * (e - mean_energy))
            .sum();
        Ok(Superposition {
            basis,
            coeffs,
            probabilities,
            energies,
            mean_energy,
            delta_energy: var.max(0.0).sqrt(),
        })
    }

    pub fn psi(&self, x: f64, t: f64) -> Result<C64> {
        let hb = self.basis.hbar();
        let mut out = C64::new(0.0, 0.0);
        for (i, (c, e)) in self.coeffs.iter().zip(&self.energies).enumerate() {
            if *c != C64::new(0.0, 0.0) {
                out += c
                    * self.basis.psi(i + self.basis.n_min(), x)?
                    * C64::from_polar(1.0, -e * t / hb);
            }
        }
        Ok(out)
    }

    pub fn density(&self, x: f64, t: f64) -> Result<f64> {
        Ok(self.psi(x, t)?.norm_sqr())
    }

    /// Ψ(x_i, t_r), one row of `x.len()` values per time.
    pub fn psi_map(&self, x: &[f64], t: &[f64]) -> Result<Vec<C64>> {
        let zero = C64::new(0.0, 0.0);
        let mut out = vec![zero; x.len() * t.len()];
        if x.is_empty() {
            return Ok(out);
        }
        for (i, (c, e)) in self.coeffs.iter().zip(&self.energies).enumerate() {
            if *c == zero {
                continue;
            }
            let n = i + self.basis.n_min();
            let f = x
                .iter()
                .map(|&v| self.basis.psi(n, v))
                .collect::<Result<Vec<f64>>>()?;
            for (row, tr) in out.chunks_exact_mut(x.len()).zip(t) {
                let w = c * C64::from_polar(1.0, -e * tr / self.basis.hbar());
                row.iter_mut().zip(&f).for_each(|(p, v)| *p += w * v);
            }
        }
        Ok(out)
    }

    pub fn mean_x(&self, t: f64) -> Result<f64> {
        let hb = self.basis.hbar();
        let c = &self.coeffs;
        let e = &self.energies;
        let zero = C64::new(0.0, 0.0);
        let n0 = self.basis.n_min();
        let mut total = zero;
        for i in 0..c.len() {
            for j in 0..c.len() {
                if c[i] != zero && c[j] != zero {
                    let xm = match self.basis.x_matrix(i + n0, j + n0) {
                        Some(v) => v?,
                        None => return invalid("mean_x needs a basis with x_matrix"),
                    };
                    total += c[i].conj() * c[j] * xm * C64::from_polar(1.0, (e[i] - e[j]) * t / hb);
                }
            }
        }
        Ok(total.re)
    }

    pub fn beat_period(&self, i: usize, j: usize) -> Result<f64> {
        let de = (self.basis.energy(i)? - self.basis.energy(j)?).abs();
        if de == 0.0 {
            return invalid("equal energies have no beat");
        }
        Ok(2.0 * PI * self.basis.hbar() / de)
    }
}

/// Either well, for bindings that pick the basis at run time.
#[derive(Debug, Clone, PartialEq)]
pub enum AnyWell {
    Infinite(InfiniteWell),
    Finite(FiniteWell),
    Harmonic(Harmonic),
}

impl Basis for AnyWell {
    fn n_min(&self) -> usize {
        match self {
            AnyWell::Harmonic(_) => 0,
            _ => 1,
        }
    }
    fn hbar(&self) -> f64 {
        match self {
            AnyWell::Infinite(w) => w.hbar,
            AnyWell::Finite(w) => w.hbar,
            AnyWell::Harmonic(w) => w.hbar,
        }
    }
    fn energy(&self, n: usize) -> Result<f64> {
        match self {
            AnyWell::Infinite(w) => w.energy(n),
            AnyWell::Finite(w) => w.energy(n),
            AnyWell::Harmonic(w) => Ok(w.energy(n)),
        }
    }
    fn psi(&self, n: usize, x: f64) -> Result<f64> {
        match self {
            AnyWell::Infinite(w) => w.psi(n, x),
            AnyWell::Finite(w) => w.psi(n, x),
            AnyWell::Harmonic(w) => Ok(w.psi(n, x)),
        }
    }
    fn x_matrix(&self, i: usize, j: usize) -> Option<Result<f64>> {
        match self {
            AnyWell::Infinite(w) => Some(w.x_matrix(i, j)),
            AnyWell::Finite(_) => None,
            AnyWell::Harmonic(w) => Some(Ok(w.x_matrix(i, j))),
        }
    }
}
