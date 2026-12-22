//! A driven two-level system on the Bloch sphere (spec/api.md, `qubit`).

use std::f64::consts::PI;

use crate::{invalid, positive, Result, C64};

pub fn bloch(c0: C64, c1: C64) -> Result<[f64; 3]> {
    let total = c0.norm_sqr() + c1.norm_sqr();
    if total == 0.0 {
        return invalid("the zero state has no Bloch vector");
    }
    let w = c0.conj() * c1;
    Ok([
        2.0 * w.re / total,
        2.0 * w.im / total,
        (c0.norm_sqr() - c1.norm_sqr()) / total,
    ])
}

/// `v` after a time `t`: a turn about (Ω cos φ, Ω sin φ, Δ).
pub fn rotate(v: [f64; 3], omega: f64, delta: f64, phase: f64, t: f64) -> [f64; 3] {
    let w = omega.hypot(delta);
    if w == 0.0 {
        return v;
    }
    let a = [omega * phase.cos() / w, omega * phase.sin() / w, delta / w];
    let (s, c) = (w * t).sin_cos();
    let d = (a[0] * v[0] + a[1] * v[1] + a[2] * v[2]) * (1.0 - c);
    let cross = |i: usize, j: usize| a[i] * v[j] - a[j] * v[i];
    [
        v[0] * c + cross(1, 2) * s + a[0] * d,
        v[1] * c + cross(2, 0) * s + a[1] * d,
        v[2] * c + cross(0, 1) * s + a[2] * d,
    ]
}

pub fn p1(v: [f64; 3]) -> f64 {
    (1.0 - v[2]) / 2.0
}

pub fn rabi(omega: f64, delta: f64, t: f64) -> f64 {
    let w = omega.hypot(delta);
    if w == 0.0 {
        0.0
    } else {
        (omega / w * (w * t / 2.0).sin()).powi(2)
    }
}

pub fn ramsey(omega: f64, delta: f64, wait: f64) -> Result<f64> {
    positive(&[("omega", omega)])?;
    let w = omega.hypot(delta);
    let half = w * PI / (4.0 * omega);
    let turn = delta * wait / 2.0;
    let inner = turn.cos() * half.cos() - delta / w * turn.sin() * half.sin();
    Ok((2.0 * omega / w * half.sin() * inner).powi(2))
}
