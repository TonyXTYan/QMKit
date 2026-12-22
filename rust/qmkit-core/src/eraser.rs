//! A quantum eraser: a double slit whose partner particle carries a record of the path (spec/api.md, `eraser`).

use std::f64::consts::PI;

use crate::{invalid, positive, Result};

pub fn visibility(theta: f64, coherence: f64) -> Result<f64> {
    if !(0.0..=1.0).contains(&coherence) {
        return invalid(format!("coherence must lie in [0, 1], got {coherence}"));
    }
    Ok(coherence * theta.sin().abs())
}

pub fn distinguishability(theta: f64) -> f64 {
    theta.cos().abs()
}

#[derive(Debug, Clone, Copy)]
pub struct Slits {
    pub fringe: f64,
    /// a/(λL), the inverse width of the pattern of one slit.
    scale: f64,
}

impl Slits {
    pub fn new(separation: f64, width: f64, wavelength: f64, distance: f64) -> Result<Slits> {
        positive(&[
            ("separation", separation),
            ("width", width),
            ("wavelength", wavelength),
            ("distance", distance),
        ])?;
        if width > separation {
            return invalid("the slits overlap: width must not exceed separation");
        }
        Ok(Slits {
            fringe: wavelength * distance / separation,
            scale: width / (wavelength * distance),
        })
    }

    pub fn total(&self, x: f64) -> f64 {
        let u = PI * self.scale * x;
        if u == 0.0 {
            self.scale
        } else {
            self.scale * (u.sin() / u).powi(2)
        }
    }

    /// The densities at `x` with the partner found in + and in −.
    pub fn joint(&self, x: f64, theta: f64, phase: f64, coherence: f64) -> Result<[f64; 2]> {
        visibility(theta, coherence)?;
        let half = self.total(x) / 2.0;
        let turn = 2.0 * PI * x / self.fringe - phase;
        let wave = half * coherence * theta.sin() * turn.cos();
        Ok([half + wave, half - wave])
    }
}
