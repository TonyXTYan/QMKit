//! Ghost imaging with pairs of particles: entangled, sharing a place only, or thermal light (spec/api.md, `ghost`).

use std::f64::consts::PI;

use crate::{invalid, positive, Result};

fn erf(x: f64) -> f64 {
    let a = x.abs();
    if a >= 6.0 {
        return x.signum();
    }
    // Every term of this series is positive, so none cancel.
    let (mut term, mut sum, mut n) = (a, a, 1.0);
    while term > 1e-17 * sum {
        term *= 2.0 * a * a / (2.0 * n + 1.0);
        sum += term;
        n += 1.0;
    }
    x.signum() * (2.0 / PI.sqrt() * (-a * a).exp() * sum).min(1.0)
}

fn gauss(x: f64, var: f64) -> f64 {
    (-x * x / (2.0 * var)).exp() / (2.0 * PI * var).sqrt()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Plane {
    Position,
    Momentum,
}

/// A Gaussian part of the joint density of the two particles, the same along x and y.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Part {
    pub weight: f64,
    pub var: f64,
    pub cov: f64,
}

/// `[x0, x1, y0, y1]`: one opening of the object.
pub type Rect = [f64; 4];

#[derive(Debug, Clone)]
pub struct Source {
    position: Vec<Part>,
    momentum: Vec<Part>,
}

impl Source {
    /// Pure and entangled, except at delta = 2 spread.
    pub fn entangled(delta: f64, spread: f64) -> Result<Source> {
        positive(&[("delta", delta), ("spread", spread)])?;
        let (d, s) = (delta * delta, spread * spread);
        let (near, far) = (1.0 / (16.0 * s), 1.0 / (4.0 * d));
        Ok(Source {
            position: vec![part(1.0, s + d / 4.0, s - d / 4.0)],
            momentum: vec![part(1.0, near + far, near - far)],
        })
    }

    pub fn classical(delta: f64, spread: f64) -> Result<Source> {
        positive(&[("delta", delta), ("spread", spread)])?;
        let (d, s) = (delta * delta, spread * spread);
        if d > 4.0 * s {
            return invalid("classical pairs need delta <= 2 spread");
        }
        Ok(Source {
            position: vec![part(1.0, s + d / 4.0, s - d / 4.0)],
            momentum: vec![part(1.0, 1.0 / (2.0 * d), 0.0)],
        })
    }

    pub fn thermal(delta: f64, spread: f64) -> Result<Source> {
        positive(&[("delta", delta), ("spread", spread)])?;
        let parts = |var: f64, grain: f64| {
            // Of the bunched pairs: the variances of x₁ − x₂ and (x₁ + x₂)/2.
            let (minus, plus) = (2.0 * var * grain / (2.0 * var + grain), var / 2.0);
            let r = minus / (2.0 * var);
            vec![
                part(1.0 / (1.0 + r), var, 0.0),
                part(r / (1.0 + r), plus + minus / 4.0, plus - minus / 4.0),
            ]
        };
        let (d, var) = (delta * delta, spread * spread);
        let k = 1.0 / (4.0 * var) + 1.0 / (2.0 * d);
        Ok(Source {
            position: parts(var, d),
            momentum: parts(k, d * k / var),
        })
    }

    pub fn parts(&self, plane: Plane) -> &[Part] {
        match plane {
            Plane::Position => &self.position,
            Plane::Momentum => &self.momentum,
        }
    }

    /// Δ(x₁ − x₂)·Δ(k₁ + k₂), which is 1 or more unless the pairs are entangled.
    pub fn product(&self) -> f64 {
        let sum = |parts: &[Part], sign: f64| -> f64 {
            parts
                .iter()
                .map(|p| p.weight * 2.0 * (p.var + sign * p.cov))
                .sum()
        };
        (sum(&self.position, -1.0) * sum(&self.momentum, 1.0)).sqrt()
    }

    pub fn joint(&self, plane: Plane, first: [f64; 2], second: [f64; 2]) -> f64 {
        self.parts(plane)
            .iter()
            .map(|p| {
                let along = |i: usize| {
                    gauss(first[i], p.var)
                        * gauss(
                            second[i] - p.cov / p.var * first[i],
                            p.var - p.cov * p.cov / p.var,
                        )
                };
                p.weight * along(0) * along(1)
            })
            .sum()
    }

    /// The density of either particle on its own, at every `(x_i, y_j)` in element `i·len(y) + j`.
    pub fn beam(&self, plane: Plane, x: &[f64], y: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0; x.len() * y.len()];
        for p in self.parts(plane) {
            let across: Vec<f64> = y.iter().map(|&q| gauss(q, p.var)).collect();
            add_product(
                &mut out,
                p.weight,
                x.iter().map(|&q| gauss(q, p.var)),
                &across,
            );
        }
        out
    }

    /// The probability that the first particle passes the object.
    pub fn click(&self, plane: Plane, object: &[Rect]) -> Result<f64> {
        check(object)?;
        Ok(self
            .parts(plane)
            .iter()
            .map(|p| {
                let w = (2.0 * p.var).sqrt();
                let share = |a: f64, b: f64| (erf(b / w) - erf(a / w)) / 2.0;
                p.weight
                    * object
                        .iter()
                        .map(|r| share(r[0], r[1]) * share(r[2], r[3]))
                        .sum::<f64>()
            })
            .sum())
    }

    /// The density of the second particle where the first has passed the object, laid out like `beam`.
    pub fn image(&self, plane: Plane, object: &[Rect], x: &[f64], y: &[f64]) -> Result<Vec<f64>> {
        check(object)?;
        let mut out = vec![0.0; x.len() * y.len()];
        for p in self.parts(plane) {
            let slope = p.cov / p.var;
            let w = (2.0 * (p.var - p.cov * slope)).sqrt();
            let side = |q: f64, a: f64, b: f64| {
                gauss(q, p.var) * (erf((b - slope * q) / w) - erf((a - slope * q) / w)) / 2.0
            };
            for r in object {
                let across: Vec<f64> = y.iter().map(|&q| side(q, r[2], r[3])).collect();
                add_product(
                    &mut out,
                    p.weight,
                    x.iter().map(|&q| side(q, r[0], r[1])),
                    &across,
                );
            }
        }
        Ok(out)
    }
}

fn part(weight: f64, var: f64, cov: f64) -> Part {
    Part { weight, var, cov }
}

fn add_product(out: &mut [f64], weight: f64, along: impl Iterator<Item = f64>, across: &[f64]) {
    if across.is_empty() {
        return;
    }
    for (row, a) in out.chunks_exact_mut(across.len()).zip(along) {
        for (v, b) in row.iter_mut().zip(across) {
            *v += weight * a * b;
        }
    }
}

fn check(object: &[Rect]) -> Result<()> {
    if object.is_empty() || !object.iter().all(|r| r[0] < r[1] && r[2] < r[3]) {
        return invalid(
            "an object is a list of rectangles [x0, x1, y0, y1] with x0 < x1 and y0 < y1",
        );
    }
    Ok(())
}
