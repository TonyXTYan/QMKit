//! The CHSH test on a spin singlet (spec/api.md, `bell`).

use std::f64::consts::PI;

use crate::{invalid, Result};

pub fn correlation(a: f64, b: f64, visibility: f64) -> Result<f64> {
    if !(0.0..=1.0).contains(&visibility) {
        return invalid(format!("visibility must lie in [0, 1], got {visibility}"));
    }
    Ok(-visibility * (a - b).cos())
}

/// The chances of ++, +−, −+ and −−.
pub fn probabilities(a: f64, b: f64, visibility: f64) -> Result<[f64; 4]> {
    let e = correlation(a, b, visibility)?;
    let (same, different) = ((1.0 + e) / 4.0, (1.0 - e) / 4.0);
    Ok([same, different, different, same])
}

pub fn local_correlation(a: f64, b: f64) -> f64 {
    let d = (a - b).abs() % (2.0 * PI);
    -1.0 + 2.0 * d.min(2.0 * PI - d) / PI
}

pub fn chsh(e: [f64; 4]) -> f64 {
    (e[0] - e[1] + e[2] + e[3]).abs()
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Estimate {
    pub e: [f64; 4],
    pub sigma_e: [f64; 4],
    pub s: f64,
    pub sigma_s: f64,
}

/// From counts of ++, +−, −+ and −− at (a, b), (a, b′), (a′, b) and (a′, b′).
pub fn estimate(counts: [[f64; 4]; 4]) -> Result<Estimate> {
    let (mut e, mut sigma_e) = ([0.0; 4], [0.0; 4]);
    for (i, row) in counts.iter().enumerate() {
        if row.iter().any(|v| !(*v >= 0.0)) {
            return invalid("counts must not be negative");
        }
        let n: f64 = row.iter().sum();
        let d = row[0] + row[3] - row[1] - row[2];
        e[i] = if n > 0.0 { d / n } else { 0.0 };
        sigma_e[i] = ((1.0 - (d / (n + 2.0)).powi(2)) / (n + 3.0)).sqrt();
    }
    Ok(Estimate {
        e,
        sigma_e,
        s: chsh(e),
        sigma_s: sigma_e.iter().map(|s| s * s).sum::<f64>().sqrt(),
    })
}
