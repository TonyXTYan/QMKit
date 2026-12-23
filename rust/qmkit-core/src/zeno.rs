//! Watching a state so often that it stays: the quantum Zeno effect (spec/api.md, `zeno`).

use crate::{positive, positive_int, Result, C64};

pub fn driven(n: i64, angle: f64) -> Result<f64> {
    positive_int("n", n)?;
    Ok((angle / (2 * n) as f64).cos().powf((2 * n) as f64))
}

pub fn population(n: i64, angle: f64) -> Result<f64> {
    positive_int("n", n)?;
    Ok((1.0 + (angle / n as f64).cos().powf(n as f64)) / 2.0)
}

/// (1 − e^{−x})/x, and the same less 1. Each keeps its digits, the one for large x and the other for small x.
fn fraction(x: C64) -> (C64, C64) {
    if x.norm() > 1.0 {
        let whole = (1.0 - (-x).exp()) / x;
        return (whole, whole - 1.0);
    }
    let mut term = -x / 2.0;
    let mut total = term;
    let mut k = 2.0;
    while term.norm() > 1e-17 * total.norm() {
        k += 1.0;
        term *= -x / k;
        total += term;
    }
    (1.0 + total, total)
}

/// log(1 + y) − y for y up to 0.3, to its last digits for small y too.
fn log_tail(y: C64) -> C64 {
    let mut power = -y * y;
    let mut term = power / 2.0;
    let mut total = term;
    let mut k = 2.0;
    while term.norm() > 1e-17 * total.norm() {
        k += 1.0;
        power *= -y;
        term = power / k;
        total += term;
    }
    total
}

#[derive(Debug, Clone, Copy)]
pub struct Decay {
    pub rate: f64,
    pub width: f64,
    pub detuning: f64,
    pub golden: f64,
    pub zeno_time: f64,
}

impl Decay {
    pub fn new(rate: f64, width: f64, detuning: f64) -> Result<Decay> {
        positive(&[("rate", rate), ("width", width)])?;
        Ok(Decay {
            rate,
            width,
            detuning,
            golden: rate / (1.0 + (detuning / width).powi(2)),
            zeno_time: (2.0 / (rate * width)).sqrt(),
        })
    }

    /// With a = (μ − D)/2 the amplitude is e^{−at}(1 + at·(1 − e^{−Dt})/(Dt)), which cannot overflow and has no trouble at D = 0. In a
    /// slow decay a is a small difference of large numbers, so it is written as rate·width/(μ + D). In one that swings fast it is not,
    /// and there its phase has to keep in step with D's. Returns at, that fraction, and it less 1.
    fn slow(&self, t: f64) -> (C64, C64, C64) {
        let mu = C64::new(self.width, -self.detuning);
        let pull = self.rate * self.width;
        let d = (mu * mu - 2.0 * pull).sqrt();
        let a = if 2.0 * pull < mu.norm_sqr() {
            pull / (mu + d)
        } else {
            (mu - d) / 2.0
        };
        let (whole, tail) = fraction(d * t);
        (a * t, whole, tail)
    }

    pub fn amplitude(&self, t: f64) -> C64 {
        let (at, whole, _) = self.slow(t);
        (-at).exp() * (1.0 + at * whole)
    }

    pub fn survival(&self, t: f64) -> f64 {
        self.amplitude(t).norm_sqr()
    }

    /// Not the logarithm of survival(t), which has no digits left once that rounds to 1.
    fn log_survival(&self, t: f64) -> f64 {
        let (at, whole, tail) = self.slow(t);
        let y = at * whole;
        if at.norm().max(y.norm()) > 0.3 {
            2.0 * ((1.0 + y).norm().ln() - at.re)
        } else {
            2.0 * (at * tail + log_tail(y)).re
        }
    }

    pub fn watched(&self, t: f64, n: i64) -> Result<f64> {
        positive_int("n", n)?;
        Ok((n as f64 * self.log_survival(t / n as f64)).exp())
    }

    pub fn watched_rate(&self, interval: f64) -> Result<f64> {
        positive(&[("interval", interval)])?;
        Ok(-self.log_survival(interval) / interval)
    }
}
