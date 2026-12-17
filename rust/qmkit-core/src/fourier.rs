//! Fourier pairs for the course (spec/api.md, `fourier`).

use std::f64::consts::PI;

use crate::{invalid, positive, Result};

/// ψ = 1/√(2a) on −a < x < a.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Box {
    pub a: f64,
}

impl Box {
    pub fn new(a: f64) -> Result<Self> {
        positive(&[("a", a)])?;
        Ok(Box { a })
    }

    pub fn psi(&self, x: f64) -> f64 {
        if x.abs() < self.a {
            1.0 / (2.0 * self.a).sqrt()
        } else {
            0.0
        }
    }

    pub fn phi(&self, k: f64) -> f64 {
        let z = k * self.a;
        let s = if z.abs() < 1e-6 {
            1.0 - z * z / 6.0
        } else {
            z.sin() / z
        };
        (self.a / PI).sqrt() * s
    }

    pub fn series_coeff(&self, n: i64, l: f64) -> Result<f64> {
        if !(l >= 2.0 * self.a) {
            return invalid("the period L must cover the box, L >= 2a");
        }
        Ok((2.0 * PI / l).sqrt() * self.phi(2.0 * PI * n as f64 / l))
    }
}
