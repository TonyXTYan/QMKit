//! Atoms that arrive together or apart, after Hanbury Brown and Twiss (spec/api.md, `hbt`).

use crate::{invalid, positive, positive_int, Result};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    Bosons,
    Fermions,
    Coherent,
}

pub fn length(size: f64, t: f64, m: f64, hbar: f64) -> Result<f64> {
    positive(&[("size", size), ("t", t), ("m", m), ("hbar", hbar)])?;
    Ok(hbar * t / (m * size))
}

pub fn g2(distance: f64, length: f64, source: Source, blur: f64, axes: i64) -> Result<f64> {
    positive(&[("length", length)])?;
    positive_int("axes", axes)?;
    if !(blur >= 0.0) {
        return invalid(format!("blur must not be negative, got {blur}"));
    }
    let sign = match source {
        Source::Bosons => 1.0,
        Source::Fermions => -1.0,
        Source::Coherent => 0.0,
    };
    let wide = length * length + 4.0 * blur * blur;
    Ok(1.0 + sign * (length / wide.sqrt()).powi(axes as i32) * (-distance * distance / wide).exp())
}

pub fn filling(density: f64, length: f64, axes: i64) -> Result<f64> {
    positive(&[("density", density), ("length", length)])?;
    positive_int("axes", axes)?;
    Ok(density * ((2.0 * std::f64::consts::PI).sqrt() * length).powi(axes as i32))
}
