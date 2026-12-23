//! An atom of two levels in a cavity, after Jaynes and Cummings (spec/api.md, `cavity`).

use crate::matrix::state;
use crate::{count_of, positive, Result, C64};

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct JaynesCummings {
    pub g: f64,
    pub delta: f64,
    pub hbar: f64,
}

impl JaynesCummings {
    pub fn new(g: f64, delta: f64, hbar: f64) -> Result<Self> {
        positive(&[("g", g), ("hbar", hbar)])?;
        Ok(JaynesCummings { g, delta, hbar })
    }

    /// The rate at which the atom and n + 1 photons trade a quantum.
    pub fn rabi(&self, n: i64) -> Result<f64> {
        count_of("n", n, 0, i64::MAX)?;
        Ok(self.delta.hypot(2.0 * self.g * (n as f64 + 1.0).sqrt()))
    }

    pub fn levels(&self, n: i64) -> Result<[f64; 2]> {
        let half = self.hbar * self.rabi(n)? / 2.0;
        Ok([-half, half])
    }

    /// The chance to find the atom excited at each of the times, if it started so with light of these amplitudes.
    pub fn excited(&self, amplitudes: &[C64], times: &[f64]) -> Result<Vec<f64>> {
        state(amplitudes, "amplitudes", None)?;
        let pairs = (0..amplitudes.len() as i64)
            .map(|n| Ok((amplitudes[n as usize].norm_sqr(), self.rabi(n)?, n as f64)))
            .collect::<Result<Vec<_>>>()?;
        let at = |t: &f64| {
            pairs
                .iter()
                .map(|(weight, rate, n)| {
                    let strong = 4.0 * self.g * self.g * (n + 1.0) / (rate * rate);
                    weight * (1.0 - strong * (rate * t / 2.0).sin().powi(2))
                })
                .sum()
        };
        Ok(times.iter().map(at).collect())
    }
}
