//! Two particles meeting at a beam splitter, after Hong, Ou and Mandel (spec/api.md, `hom`).

use crate::{invalid, positive, Result};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Statistics {
    Bosons,
    Fermions,
}

fn share(pairs: &[(&str, f64)]) -> Result<()> {
    for (name, v) in pairs {
        if !(0.0..=1.0).contains(v) {
            return invalid(format!("{name} must lie in [0, 1], got {v}"));
        }
    }
    Ok(())
}

pub fn overlap(delay: f64, sigma: f64, detuning: f64, angle: f64, purity: f64) -> Result<f64> {
    positive(&[("sigma", sigma), ("purity", purity)])?;
    share(&[("purity", purity)])?;
    let e = -(purity * sigma * delay).powi(2) - (detuning / sigma).powi(2) / 4.0;
    Ok(purity * angle.cos().powi(2) * e.exp())
}

/// One particle in each output, both in the first, both in the second.
pub fn probabilities(overlap: f64, reflectivity: f64, statistics: Statistics) -> Result<[f64; 3]> {
    share(&[("overlap", overlap), ("reflectivity", reflectivity)])?;
    let s = match statistics {
        Statistics::Bosons => overlap,
        Statistics::Fermions => -overlap,
    };
    let (r, t) = (reflectivity, 1.0 - reflectivity);
    let both = r * t * (1.0 + s);
    Ok([r * r + t * t - 2.0 * r * t * s, both, both])
}

pub fn visibility(overlap: f64, reflectivity: f64) -> Result<f64> {
    share(&[("overlap", overlap), ("reflectivity", reflectivity)])?;
    let (r, t) = (reflectivity, 1.0 - reflectivity);
    Ok(2.0 * r * t * overlap / (r * r + t * t))
}

pub fn classical(overlap: f64, reflectivity: f64) -> Result<f64> {
    share(&[("overlap", overlap), ("reflectivity", reflectivity)])?;
    Ok(1.0 - 2.0 * reflectivity * (1.0 - reflectivity) * overlap)
}
