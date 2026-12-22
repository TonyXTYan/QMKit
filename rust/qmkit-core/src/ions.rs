//! Two trapped ions entangled through the motion they share, after Mølmer and Sørensen (spec/api.md, `ions`).

use std::f64::consts::PI;

use crate::{invalid, positive, positive_int, Result, C64};

#[derive(Debug, Clone, Copy)]
pub struct Gate {
    pub coupling: f64,
    pub detuning: f64,
    pub nbar: f64,
    pub heating: f64,
    pub radius: f64,
    pub loop_time: f64,
}

impl Gate {
    pub fn new(coupling: f64, detuning: f64, nbar: f64, heating: f64) -> Result<Gate> {
        positive(&[("coupling", coupling), ("detuning", detuning.abs())])?;
        for (name, v) in [("nbar", nbar), ("heating", heating)] {
            if !(v >= 0.0) {
                return invalid(format!("{name} must not be negative, got {v}"));
            }
        }
        Ok(Gate {
            coupling,
            detuning,
            nbar,
            heating,
            radius: coupling / detuning.abs(),
            loop_time: 2.0 * PI / detuning.abs(),
        })
    }

    pub fn displacement(&self, t: f64) -> C64 {
        (C64::from_polar(1.0, self.detuning * t) - 1.0) * (-self.coupling / self.detuning)
    }

    pub fn phase(&self, t: f64) -> f64 {
        let turn = self.detuning * t;
        self.radius.powi(2) * (turn - turn.sin())
    }

    pub fn blur(&self, t: f64) -> f64 {
        let turn = self.detuning * t;
        let size = 4.0 * (self.radius * (turn / 2.0).sin()).powi(2);
        let kicks = 2.0 * self.heating * self.radius.powi(2) * (t - turn.sin() / self.detuning);
        size * (self.nbar + 0.5) + kicks
    }

    /// Both in 0, one in each, both in 1.
    pub fn populations(&self, t: f64) -> [f64; 3] {
        let b = self.blur(t);
        let even = (3.0 + (-4.0 * b).exp()) / 8.0;
        let swing = (-b).exp() * self.phase(t).cos() / 2.0;
        [even + swing, (1.0 - (-4.0 * b).exp()) / 4.0, even - swing]
    }

    pub fn fidelity(&self, t: f64) -> f64 {
        let b = self.blur(t);
        (3.0 + (-4.0 * b).exp() + 4.0 * (-b).exp() * self.phase(t).abs().sin()) / 8.0
    }
}

/// The detuning and the time that close so many loops with the two ions fully entangled.
pub fn design(coupling: f64, loops: i64) -> Result<[f64; 2]> {
    positive(&[("coupling", coupling)])?;
    positive_int("loops", loops)?;
    let detuning = 2.0 * coupling * (loops as f64).sqrt();
    Ok([detuning, 2.0 * PI * loops as f64 / detuning])
}
