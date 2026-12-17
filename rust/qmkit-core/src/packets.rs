//! The free Gaussian packet in closed form (spec/conventions.md, section 5).

use std::f64::consts::PI;

use crate::{positive, Result, C64};

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct FreeGaussian {
    pub sigma0: f64,
    pub x0: f64,
    pub k0: f64,
    pub m: f64,
    pub hbar: f64,
    pub sigma_k: f64,
}

impl FreeGaussian {
    pub fn new(sigma0: f64, x0: f64, k0: f64, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("sigma0", sigma0), ("m", m), ("hbar", hbar)])?;
        Ok(FreeGaussian {
            sigma0,
            x0,
            k0,
            m,
            hbar,
            sigma_k: 1.0 / (2.0 * sigma0),
        })
    }

    pub fn psi(&self, x: f64, t: f64) -> C64 {
        let (s0, x0, k0, m, hb) = (self.sigma0, self.x0, self.k0, self.m, self.hbar);
        let i = C64::new(0.0, 1.0);
        let s2 = C64::new(s0 * s0, hb * t / (2.0 * m));
        let pref = (2.0 * PI).powf(-0.25) * s0.sqrt() / s2.sqrt();
        let v = hb * k0 / m;
        let u = x - x0 - v * t;
        pref * (i * (k0 * (x - x0) - hb * k0 * k0 * t / (2.0 * m)) - u * u / (s2 * 4.0)).exp()
    }

    pub fn density(&self, x: f64, t: f64) -> f64 {
        self.psi(x, t).norm_sqr()
    }

    pub fn phi(&self, k: f64, t: f64) -> C64 {
        let (s0, x0, k0, m, hb) = (self.sigma0, self.x0, self.k0, self.m, self.hbar);
        let pref = (2.0 * s0 * s0 / PI).powf(0.25);
        let dk = k - k0;
        pref * C64::new(-s0 * s0 * dk * dk, -k * x0 - hb * k * k * t / (2.0 * m)).exp()
    }

    pub fn sigma(&self, t: f64) -> f64 {
        let tau = self.hbar * t / (2.0 * self.m * self.sigma0 * self.sigma0);
        self.sigma0 * (1.0 + tau * tau).sqrt()
    }

    pub fn mean_x(&self, t: f64) -> f64 {
        self.x0 + self.hbar * self.k0 * t / self.m
    }
}
