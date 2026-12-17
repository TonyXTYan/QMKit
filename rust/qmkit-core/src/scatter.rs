//! Transmission and reflection in 1D (spec/api.md, `scatter`). Incidence from the left with unit amplitude.

use crate::{invalid, positive, Result, C64};

fn check_energy(e: f64) -> Result<()> {
    if !(e > 0.0) {
        return invalid(format!("E must be positive, got {e}"));
    }
    Ok(())
}

/// V = +V0 on 0 < x < a.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Barrier {
    pub v0: f64,
    pub a: f64,
    pub m: f64,
    pub hbar: f64,
}

impl Barrier {
    pub fn new(v0: f64, a: f64, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("V0", v0), ("a", a), ("m", m), ("hbar", hbar)])?;
        Ok(Barrier { v0, a, m, hbar })
    }

    #[allow(non_snake_case)]
    pub fn T(&self, e: f64) -> Result<f64> {
        check_energy(e)?;
        let (v0, a, m, hb) = (self.v0, self.a, self.m, self.hbar);
        Ok(if e < v0 {
            let s = ((2.0 * m * (v0 - e)).sqrt() / hb * a).sinh();
            1.0 / (1.0 + v0 * v0 * s * s / (4.0 * e * (v0 - e)))
        } else if e > v0 {
            let s = ((2.0 * m * (e - v0)).sqrt() / hb * a).sin();
            1.0 / (1.0 + v0 * v0 * s * s / (4.0 * e * (e - v0)))
        } else {
            1.0 / (1.0 + m * v0 * a * a / (2.0 * hb * hb))
        })
    }

    #[allow(non_snake_case)]
    pub fn R(&self, e: f64) -> Result<f64> {
        Ok(1.0 - self.T(e)?)
    }

    #[allow(non_snake_case)]
    pub fn T_wide(&self, e: f64) -> Result<f64> {
        check_energy(e)?;
        if e >= self.v0 {
            return invalid("T_wide needs E < V0");
        }
        let beta = (2.0 * self.m * (self.v0 - e)).sqrt() / self.hbar;
        Ok(16.0 * e * (self.v0 - e) / (self.v0 * self.v0) * (-2.0 * beta * self.a).exp())
    }
}

/// V = −V0 on −a < x < a, for E > 0.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Well {
    pub v0: f64,
    pub a: f64,
    pub m: f64,
    pub hbar: f64,
}

impl Well {
    pub fn new(v0: f64, a: f64, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("V0", v0), ("a", a), ("m", m), ("hbar", hbar)])?;
        Ok(Well { v0, a, m, hbar })
    }

    #[allow(non_snake_case)]
    pub fn T(&self, e: f64) -> Result<f64> {
        check_energy(e)?;
        let s = (2.0 * self.a * (2.0 * self.m * (e + self.v0)).sqrt() / self.hbar).sin();
        Ok(1.0 / (1.0 + self.v0 * self.v0 * s * s / (4.0 * e * (e + self.v0))))
    }

    #[allow(non_snake_case)]
    pub fn R(&self, e: f64) -> Result<f64> {
        Ok(1.0 - self.T(e)?)
    }
}

/// V = V0 for x > 0 (V0 may be negative, a step down).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Step {
    pub v0: f64,
    pub m: f64,
    pub hbar: f64,
}

impl Step {
    pub fn new(v0: f64, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("m", m), ("hbar", hbar)])?;
        if !v0.is_finite() {
            return invalid(format!("V0 must be finite, got {v0}"));
        }
        Ok(Step { v0, m, hbar })
    }

    #[allow(non_snake_case)]
    pub fn T(&self, e: f64) -> Result<f64> {
        check_energy(e)?;
        if e <= self.v0 {
            return Ok(0.0);
        }
        // The common factor √(2m)/ħ cancels.
        let (k1, k2) = (e.sqrt(), (e - self.v0).sqrt());
        Ok(4.0 * k1 * k2 / ((k1 + k2) * (k1 + k2)))
    }

    #[allow(non_snake_case)]
    pub fn R(&self, e: f64) -> Result<f64> {
        Ok(1.0 - self.T(e)?)
    }
}

/// sin(qd)/q, smooth through q = 0.
fn sinc_d(q: C64, d: f64) -> C64 {
    let z = q * d;
    if z.norm() < 1e-4 {
        let z2 = z * z;
        return (C64::new(1.0, 0.0) - z2 / 6.0 + z2 * z2 / 120.0) * d;
    }
    z.sin() / q
}

fn propagate(q: C64, d: f64, psi: C64, dpsi: C64) -> (C64, C64) {
    let c = (q * d).cos();
    let s = sinc_d(q, d);
    (c * psi + s * dpsi, -q * q * s * psi + c * dpsi)
}

#[derive(Debug, Clone, PartialEq)]
#[allow(non_snake_case)]
pub struct Solution {
    pub r: C64,
    pub t: C64,
    pub T: f64,
    pub R: f64,
    k: f64,
    kout: C64,
    edges: Vec<f64>,
    qs: Vec<C64>,
    starts: Vec<(C64, C64)>,
}

impl Solution {
    pub fn psi(&self, x: f64) -> C64 {
        let e = &self.edges;
        let i = C64::new(0.0, 1.0);
        if x < e[0] {
            let u = x - e[0];
            (i * self.k * u).exp() + self.r * (-i * self.k * u).exp()
        } else if x >= e[e.len() - 1] {
            self.t * (i * self.kout * (x - e[e.len() - 1])).exp()
        } else {
            // Region j lies in [e[j−1], e[j]).
            let j = e.partition_point(|&v| v <= x);
            let (p0, d0) = self.starts[j - 1];
            propagate(self.qs[j], x - e[j - 1], p0, d0).0
        }
    }
}

/// V[j] on region j, regions split at `edges` (ascending); V.len() == edges.len() + 1.
#[derive(Debug, Clone, PartialEq)]
pub struct Piecewise {
    pub edges: Vec<f64>,
    pub v: Vec<f64>,
    pub m: f64,
    pub hbar: f64,
}

impl Piecewise {
    pub fn new(edges: Vec<f64>, v: Vec<f64>, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("m", m), ("hbar", hbar)])?;
        if edges.is_empty() || v.len() != edges.len() + 1 {
            return invalid("need at least one edge and len(V) == len(edges) + 1");
        }
        if edges.windows(2).any(|w| !(w[1] > w[0])) {
            return invalid("edges must be strictly increasing");
        }
        Ok(Piecewise { edges, v, m, hbar })
    }

    pub fn solve(&self, energy: f64) -> Result<Solution> {
        if !(energy > self.v[0]) {
            return invalid("E must be above the potential on the incident (left) side");
        }
        let (m, hb, e) = (self.m, self.hbar, &self.edges);
        let qs: Vec<C64> = self
            .v
            .iter()
            .map(|&v| C64::new(2.0 * m * (energy - v), 0.0).sqrt() / hb)
            .collect();
        let k = qs[0].re;
        let kout = qs[qs.len() - 1];
        let one = C64::new(1.0, 0.0);
        let zero = C64::new(0.0, 0.0);
        let mut mm = [[one, zero], [zero, one]];
        for j in 1..e.len() {
            let (q, d) = (qs[j], e[j] - e[j - 1]);
            let c = (q * d).cos();
            let s = sinc_d(q, d);
            let a = [[c, s], [-q * q * s, c]];
            mm = [
                [
                    a[0][0] * mm[0][0] + a[0][1] * mm[1][0],
                    a[0][0] * mm[0][1] + a[0][1] * mm[1][1],
                ],
                [
                    a[1][0] * mm[0][0] + a[1][1] * mm[1][0],
                    a[1][0] * mm[0][1] + a[1][1] * mm[1][1],
                ],
            ];
        }
        let i = C64::new(0.0, 1.0);
        let ik = i * k;
        let iq = i * kout;
        let num = mm[1][0] + ik * mm[1][1] - iq * mm[0][0] + kout * k * mm[0][1];
        let den = iq * mm[0][0] + kout * k * mm[0][1] - mm[1][0] + ik * mm[1][1];
        let r = num / den;
        let mut starts = vec![(one + r, ik * (one - r))];
        for j in 1..e.len() {
            let (p, dp) = starts[j - 1];
            starts.push(propagate(qs[j], e[j] - e[j - 1], p, dp));
        }
        // t straight from the matching conditions (det M = 1), not from the propagated state, whose growing and
        // decaying parts cancel under a barrier and would leave t accurate only to absolute round-off.
        let t = ik * 2.0 / den;
        let big_t = if energy > self.v[self.v.len() - 1] {
            kout.re / k * t.norm_sqr()
        } else {
            0.0
        };
        Ok(Solution {
            r,
            t,
            T: big_t,
            R: r.norm_sqr(),
            k,
            kout,
            edges: e.clone(),
            qs,
            starts,
        })
    }
}
