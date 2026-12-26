//! A trapped Fermi gas of one spin state, at any temperature, and how it looks after a flight (spec/api.md, `fermi`).

use crate::condensate::{flown, li, Pair, ZETA2};
use crate::{bisect, invalid, positive, Result};
use std::f64::consts::PI;

/// Below this share of the Fermi temperature the gas is drawn at absolute zero: the difference is of the order t².
const COLD: f64 = 1e-9;

/// −Li_s(−z) for z from 0 to 1. The odd terms of Li_s keep their sign and the even ones change it.
fn below(order: i32, z: f64) -> f64 {
    li(order, z) - 2f64.powi(1 - order) * li(order, z * z)
}

fn fd(order: i32, u: f64) -> f64 {
    if u <= 0.0 {
        return below(order, u.exp());
    }
    let rest = below(order, (-u).exp());
    match order {
        2 => ZETA2 + u * u / 2.0 - rest,
        3 => u * (ZETA2 + u * u / 6.0) + rest,
        _ => 0.7 * ZETA2 * ZETA2 + u * u / 2.0 * (ZETA2 + u * u / 12.0) - rest,
    }
}

/// ∫ xˢ⁻¹/(e^{x−u} + 1) dx over (s − 1)!, from 0 on, which is −Li_s(−eᵘ).
pub fn integral(order: i64, u: f64) -> Result<f64> {
    if !(2..=4).contains(&order) {
        return invalid(format!("order must be 2, 3 or 4, got {order}"));
    }
    if !u.is_finite() {
        return invalid(format!("u must be a number, got {u}"));
    }
    Ok(fd(order as i32, u))
}

#[derive(Debug, Clone, Copy)]
pub struct Trap {
    pub atoms: f64,
    pub axial: f64,
    pub radial: f64,
    pub m: f64,
    pub hbar: f64,
    pub omega: f64,
    pub ef: f64,
}

impl Trap {
    pub fn new(atoms: f64, axial: f64, radial: f64, m: f64, hbar: f64) -> Result<Trap> {
        positive(&[
            ("atoms", atoms),
            ("axial", axial),
            ("radial", radial),
            ("m", m),
            ("hbar", hbar),
        ])?;
        let omega = (axial * radial * radial).powf(1.0 / 3.0);
        Ok(Trap {
            atoms,
            axial,
            radial,
            m,
            hbar,
            omega,
            ef: hbar * omega * (6.0 * atoms).powf(1.0 / 3.0),
        })
    }

    /// The chemical potential over the Fermi energy. It lies between that of a classical gas and 1.
    fn level(&self, t: f64) -> Result<f64> {
        if !(0.0..f64::INFINITY).contains(&t) {
            return invalid(format!("t must not be negative, got {t}"));
        }
        if t < COLD {
            return Ok(1.0);
        }
        let cube = 6.0 * t.powi(3);
        Ok(bisect(|x| cube * fd(3, x / t) - 1.0, -t * cube.ln(), 1.0))
    }

    pub fn chemical(&self, t: f64) -> Result<f64> {
        Ok(self.ef * self.level(t)?)
    }

    /// The share of a level of the energy `e` that is filled.
    pub fn occupation(&self, e: &[f64], t: f64) -> Result<Vec<f64>> {
        let level = self.level(t)?;
        Ok(e.iter()
            .map(|e| {
                let above = e / self.ef - level;
                let step = if t > 0.0 {
                    (above / (2.0 * t)).tanh()
                } else if above == 0.0 {
                    0.0
                } else {
                    above.signum()
                };
                0.5 * (1.0 - step)
            })
            .collect())
    }

    /// The mean energy of an atom, half of it in the trap's pull.
    pub fn energy(&self, t: f64) -> Result<f64> {
        let level = self.level(t)?;
        Ok(self.ef
            * if t < COLD {
                0.75
            } else {
                18.0 * t.powi(4) * fd(4, level / t)
            })
    }

    fn grown(&self, flight: f64) -> Result<Pair> {
        flown(flight)?;
        Ok([self.axial, self.radial].map(|w| (w * flight).hypot(1.0) / w))
    }

    /// The Fermi radii, where the cloud ends at t = 0.
    pub fn edge(&self, flight: f64) -> Result<Pair> {
        let speed = (2.0 * self.ef / self.m).sqrt();
        Ok(self.grown(flight)?.map(|b| speed * b))
    }

    /// The cloud's two widths, as standard deviations.
    pub fn cloud(&self, t: f64, flight: f64) -> Result<Pair> {
        let speed = (self.energy(t)? / (3.0 * self.m)).sqrt();
        Ok(self.grown(flight)?.map(|b| speed * b))
    }

    /// Atoms per area seen from the side, with a row for each x.
    pub fn column(&self, x: &[f64], y: &[f64], t: f64, flight: f64) -> Result<Vec<f64>> {
        let level = self.level(t)?;
        let [ra, rr] = self.edge(flight)?;
        let most = 3.0 * self.atoms / (PI * ra * rr);
        let mut out = Vec::with_capacity(x.len() * y.len());
        for &u in x {
            for &v in y {
                let r2 = (u / ra).powi(2) + (v / rr).powi(2);
                out.push(
                    most * if t < COLD {
                        (1.0 - r2).max(0.0).powi(2)
                    } else {
                        2.0 * t * t * fd(2, (level - r2) / t)
                    },
                );
            }
        }
        Ok(out)
    }
}
