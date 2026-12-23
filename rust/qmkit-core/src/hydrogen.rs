//! Hydrogen-like bound states (spec/api.md, `hydrogen`).

use std::f64::consts::PI;

use crate::{invalid, positive, tame, whole, Result, C64};

/// n, l and m of a bound state.
pub type State = [i64; 3];

fn numbers([n, l, m]: State) -> Result<()> {
    if n < 1 || l < 0 || l >= n || m.abs() > l {
        return invalid(format!(
            "need n >= 1, 0 <= l < n and |m| <= l, got {n}, {l}, {m}"
        ));
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Hydrogen {
    /// ħ²/(mkZ)
    pub a: f64,
    /// kZ, the strength of the attraction
    strength: f64,
}

impl Hydrogen {
    pub fn new(z: f64, m: f64, k: f64, hbar: f64) -> Result<Self> {
        positive(&[("Z", z), ("m", m), ("k", k), ("hbar", hbar)])?;
        Ok(Hydrogen {
            a: hbar * hbar / (m * k * z),
            strength: k * z,
        })
    }

    pub fn energy(&self, n: i64) -> Result<f64> {
        numbers([n, 0, 0])?;
        Ok(-self.strength / (2.0 * self.a * (n * n) as f64))
    }

    pub fn radial(&self, n: i64, l: i64, r: &[f64]) -> Result<Vec<f64>> {
        numbers([n, l, 0])?;
        let (nf, lf) = (n as f64, l as f64);
        let norm = ((2.0 / (nf * self.a)).powi(3) / 2.0).sqrt() / nf;
        Ok(r.iter()
            .map(|r| {
                let rho = 2.0 * r / (nf * self.a);
                let (mut prev, mut now, mut power) = (0.0, 1.0, -rho / 2.0);
                // rho^l √(n(n−l−1)!/(n+l)!), a factor at a time.
                for j in 1..=l {
                    let next = now * rho / ((n * n - j * j) as f64).sqrt();
                    (prev, now, power) = tame(prev, next, power);
                }
                // Times the associated Laguerre polynomial L_q^{2l+1}, by its recurrence in q.
                for q in 0..n - l - 1 {
                    let q = q as f64;
                    let next = ((2.0 * q + 2.0 * lf + 2.0 - rho) * now
                        - (q + 2.0 * lf + 1.0) * prev)
                        / (q + 1.0);
                    (prev, now, power) = tame(now, next, power);
                }
                norm * whole(now, power)
            })
            .collect())
    }

    /// Y_lm = polar(l, m, cos θ) e^{imφ}.
    pub fn polar(&self, l: i64, m: i64, u: &[f64]) -> Result<Vec<f64>> {
        numbers([l + 1, l, m])?;
        let q = m.abs();
        let sign = if m < 0 && q % 2 == 1 { -1.0 } else { 1.0 };
        let norm = sign / (4.0 * PI).sqrt();
        let q2 = (q * q) as f64;
        Ok(u.iter()
            .map(|c| {
                let s = (1.0 - c * c).max(0.0).sqrt();
                let (mut prev, mut now, mut power) = (0.0, 1.0, 0.0);
                for j in 1..=q {
                    let next = -now * s * ((2 * j + 1) as f64 / (2 * j) as f64).sqrt();
                    (prev, now, power) = tame(prev, next, power);
                }
                for j in q + 1..=l {
                    let (j2, k2) = ((j * j) as f64, ((j - 1) * (j - 1)) as f64);
                    let back = ((k2 - q2) / (4.0 * k2 - 1.0)).sqrt();
                    let next = ((4.0 * j2 - 1.0) / (j2 - q2)).sqrt() * (c * now - back * prev);
                    (prev, now, power) = tame(now, next, power);
                }
                norm * whole(now, power)
            })
            .collect())
    }

    pub fn psi(&self, state: State, x: &[f64], y: &[f64], z: &[f64]) -> Result<Vec<C64>> {
        numbers(state)?;
        if y.len() != x.len() || z.len() != x.len() {
            return invalid("x, y and z must have the same length");
        }
        let [n, l, m] = state;
        let r: Vec<f64> = (0..x.len())
            .map(|i| (x[i] * x[i] + y[i] * y[i] + z[i] * z[i]).sqrt())
            .collect();
        let u: Vec<f64> = r
            .iter()
            .zip(z)
            .map(|(&r, z)| if r > 0.0 { z / r } else { 1.0 })
            .collect();
        let (radial, polar) = (self.radial(n, l, &r)?, self.polar(l, m, &u)?);
        Ok((0..x.len())
            .map(|i| C64::from_polar(1.0, m as f64 * y[i].atan2(x[i])) * (radial[i] * polar[i]))
            .collect())
    }

    pub fn mean_r(&self, n: i64, l: i64) -> Result<f64> {
        numbers([n, l, 0])?;
        Ok(self.a * (3 * n * n - l * (l + 1)) as f64 / 2.0)
    }

    /// ∫ R₁ r³ R₂ dr by the trapezoid rule in ln r, where the integrand dies off at both ends.
    pub fn r_matrix(&self, n1: i64, l1: i64, n2: i64, l2: i64) -> Result<f64> {
        numbers([n1, l1, 0])?;
        numbers([n2, l2, 0])?;
        // In ln r the product swings with up to n1 + n2, and the points have to be closer than one swing. Here at least three fall into each.
        let per = n1.max(n2).max(64);
        let n = n1.max(n2) as f64;
        let last = (per as f64 * (n * (4.0 * n + 80.0)).ln()).ceil() as i64;
        let r: Vec<f64> = (-10 * per..=last)
            .map(|i| self.a * (i as f64 / per as f64).exp())
            .collect();
        let (f, g) = (self.radial(n1, l1, &r)?, self.radial(n2, l2, &r)?);
        let sum: f64 = (0..r.len()).map(|i| f[i] * g[i] * r[i].powi(4)).sum();
        Ok(sum / per as f64)
    }

    /// ⟨s1|(x, y, z)|s2⟩.
    pub fn position_matrix(&self, s1: State, s2: State) -> Result<[C64; 3]> {
        numbers(s1)?;
        numbers(s2)?;
        let ([n1, l1, m1], [n2, l, m]) = (s1, s2);
        let zero = C64::new(0.0, 0.0);
        if (l1 - l).abs() != 1 || (m1 - m).abs() > 1 {
            return Ok([zero; 3]);
        }
        let up = l1 == l + 1;
        let den = if up {
            (2 * l + 1) * (2 * l + 3)
        } else {
            (2 * l - 1) * (2 * l + 1)
        } as f64;
        let r = self.r_matrix(n1, l1, n2, l)?;
        if m1 == m {
            let top = if up {
                (l + 1) * (l + 1) - m * m
            } else {
                l * l - m * m
            };
            return Ok([zero, zero, C64::new(r * (top as f64 / den).sqrt(), 0.0)]);
        }
        // From (x ± iy)/r, which raises or lowers m by one.
        let s = m1 - m;
        let top = if up {
            (l + s * m + 1) * (l + s * m + 2)
        } else {
            (l - s * m) * (l - s * m - 1)
        };
        let sign = if up { -s } else { s } as f64;
        let w = r * sign * (top as f64 / den).sqrt() / 2.0;
        Ok([C64::new(w, 0.0), C64::new(0.0, -s as f64 * w), zero])
    }
}
