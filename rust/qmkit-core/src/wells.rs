//! Infinite and finite square wells (spec/api.md, `wells`).

use std::f64::consts::PI;

use crate::{bisect, invalid, positive, tame, whole, Result};

fn check_n(name: &str, n: usize) -> Result<()> {
    if n < 1 {
        return invalid(format!("{name} must be a positive integer, got {n}"));
    }
    Ok(())
}

/// V = 0 on 0 < x < L, infinite outside.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct InfiniteWell {
    pub l: f64,
    pub m: f64,
    pub hbar: f64,
}

impl InfiniteWell {
    pub fn new(l: f64, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("L", l), ("m", m), ("hbar", hbar)])?;
        Ok(InfiniteWell { l, m, hbar })
    }

    pub fn k(&self, n: usize) -> Result<f64> {
        check_n("n", n)?;
        Ok(n as f64 * PI / self.l)
    }

    pub fn energy(&self, n: usize) -> Result<f64> {
        let p = self.hbar * self.k(n)?;
        Ok(p * p / (2.0 * self.m))
    }

    pub fn psi(&self, n: usize, x: f64) -> Result<f64> {
        let kn = self.k(n)?;
        Ok(if x > 0.0 && x < self.l {
            (2.0 / self.l).sqrt() * (kn * x).sin()
        } else {
            0.0
        })
    }

    pub fn mean_x(&self, n: usize) -> Result<f64> {
        check_n("n", n)?;
        Ok(self.l / 2.0)
    }

    pub fn sigma_x(&self, n: usize) -> Result<f64> {
        check_n("n", n)?;
        let np = n as f64 * PI;
        Ok(self.l * (1.0 / 12.0 - 1.0 / (2.0 * np * np)).sqrt())
    }

    pub fn sigma_p(&self, n: usize) -> Result<f64> {
        Ok(self.hbar * self.k(n)?)
    }

    pub fn x_matrix(&self, i: usize, j: usize) -> Result<f64> {
        check_n("i", i)?;
        check_n("j", j)?;
        if i == j {
            return Ok(self.l / 2.0);
        }
        if (i + j) % 2 == 0 {
            return Ok(0.0);
        }
        let (fi, fj) = (i as f64, j as f64);
        let d = fi * fi - fj * fj;
        Ok(-8.0 * self.l * fi * fj / (PI * PI * d * d))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Parity {
    Even,
    Odd,
}

impl Parity {
    pub fn as_str(&self) -> &'static str {
        match self {
            Parity::Even => "even",
            Parity::Odd => "odd",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BoundState {
    pub n: usize,
    pub parity: Parity,
    pub e: f64,
    pub gamma: f64,
    pub l: f64,
    pub kappa: f64,
}

/// V = −V0 on −a < x < a, 0 outside; bound states have −V0 < E < 0.
#[derive(Debug, Clone, PartialEq)]
pub struct FiniteWell {
    pub v0: f64,
    pub a: f64,
    pub m: f64,
    pub hbar: f64,
    pub gamma0: f64,
    states: Vec<BoundState>,
}

impl FiniteWell {
    pub fn new(v0: f64, a: f64, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("V0", v0), ("a", a), ("m", m), ("hbar", hbar)])?;
        let g0 = a * (2.0 * m * v0).sqrt() / hbar;
        let root = move |g: f64| (g0 * g0 / (g * g) - 1.0).max(0.0).sqrt();
        let even = move |g: f64| g.tan() - root(g);
        let odd = move |g: f64| -1.0 / g.tan() - root(g);
        let mut gammas: Vec<(f64, Parity)> = Vec::new();
        let mut j = 0.0;
        while j * PI < g0 {
            gammas.push((
                bisect(even, j * PI, (j * PI + PI / 2.0).min(g0)),
                Parity::Even,
            ));
            if j * PI + PI / 2.0 < g0 {
                gammas.push((
                    bisect(odd, j * PI + PI / 2.0, ((j + 1.0) * PI).min(g0)),
                    Parity::Odd,
                ));
            }
            j += 1.0;
        }
        gammas.sort_by(|p, q| p.0.total_cmp(&q.0));
        let states = gammas
            .into_iter()
            .enumerate()
            .map(|(i, (g, parity))| {
                let l = g / a;
                let mut e = (hbar * l) * (hbar * l) / (2.0 * m) - v0;
                let mut kappa = (-2.0 * m * e).max(0.0).sqrt() / hbar;
                if kappa < l {
                    // Near the top of the well e is what is left of two numbers that nearly cancel. The slope at the wall says it to all digits.
                    kappa = match parity {
                        Parity::Even => (l * g.tan()).abs(),
                        Parity::Odd => (l / g.tan()).abs(),
                    };
                    e = -(hbar * kappa) * (hbar * kappa) / (2.0 * m);
                }
                BoundState {
                    n: i + 1,
                    parity,
                    e,
                    gamma: g,
                    l,
                    kappa,
                }
            })
            .collect();
        Ok(FiniteWell {
            v0,
            a,
            m,
            hbar,
            gamma0: g0,
            states,
        })
    }

    pub fn count(&self) -> usize {
        self.states.len()
    }

    pub fn bound_states(&self) -> &[BoundState] {
        &self.states
    }

    fn state(&self, n: usize) -> Result<&BoundState> {
        check_n("n", n)?;
        if n > self.count() {
            return invalid(format!(
                "the well has {} bound states, asked for n={n}",
                self.count()
            ));
        }
        Ok(&self.states[n - 1])
    }

    pub fn energy(&self, n: usize) -> Result<f64> {
        Ok(self.state(n)?.e)
    }

    pub fn psi(&self, n: usize, x: f64) -> Result<f64> {
        let s = self.state(n)?;
        let (a, l, kap) = (self.a, s.l, s.kappa);
        Ok(match s.parity {
            Parity::Even => {
                let c = (l * a).cos();
                let norm = 1.0 / (a + (2.0 * l * a).sin() / (2.0 * l) + c * c / kap).sqrt();
                norm * if x.abs() < a {
                    (l * x).cos()
                } else {
                    c * (-kap * (x.abs() - a)).exp()
                }
            }
            Parity::Odd => {
                let sn = (l * a).sin();
                let norm = 1.0 / (a - (2.0 * l * a).sin() / (2.0 * l) + sn * sn / kap).sqrt();
                norm * if x.abs() < a {
                    (l * x).sin()
                } else {
                    x.signum() * sn * (-kap * (x.abs() - a)).exp()
                }
            }
        })
    }
}

/// V = ½mω²x². States count from n = 0.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Harmonic {
    pub omega: f64,
    pub m: f64,
    pub hbar: f64,
    /// The oscillator length √(ħ/(mω)).
    pub x0: f64,
}

impl Harmonic {
    pub fn new(omega: f64, m: f64, hbar: f64) -> Result<Self> {
        positive(&[("omega", omega), ("m", m), ("hbar", hbar)])?;
        Ok(Harmonic {
            omega,
            m,
            hbar,
            x0: (hbar / (m * omega)).sqrt(),
        })
    }

    pub fn energy(&self, n: usize) -> f64 {
        self.hbar * self.omega * (n as f64 + 0.5)
    }

    pub fn psi(&self, n: usize, x: f64) -> f64 {
        let xi = x / self.x0;
        let (mut prev, mut cur, mut power) = (0.0, 1.0, -0.5 * xi * xi);
        for j in 1..=n {
            let jf = j as f64;
            let next = (2.0 / jf).sqrt() * xi * cur - ((jf - 1.0) / jf).sqrt() * prev;
            (prev, cur, power) = tame(cur, next, power);
        }
        (PI * self.x0 * self.x0).powf(-0.25) * whole(cur, power)
    }

    pub fn mean_x(&self, _n: usize) -> f64 {
        0.0
    }

    pub fn sigma_x(&self, n: usize) -> f64 {
        self.x0 * (n as f64 + 0.5).sqrt()
    }

    pub fn sigma_p(&self, n: usize) -> f64 {
        self.hbar / self.x0 * (n as f64 + 0.5).sqrt()
    }

    pub fn x_matrix(&self, i: usize, j: usize) -> f64 {
        if i.abs_diff(j) == 1 {
            self.x0 * (i.max(j) as f64 / 2.0).sqrt()
        } else {
            0.0
        }
    }
}
