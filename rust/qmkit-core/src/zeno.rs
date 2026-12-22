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

    pub fn amplitude(&self, t: f64) -> C64 {
        let mu = C64::new(self.width, -self.detuning);
        let d = (mu * mu - 2.0 * self.rate * self.width).sqrt();
        let z = d * t / 2.0;
        // Written with e^{−(μ ∓ d)t/2}, which cannot overflow; near d = 0 the ratio sinh(z)/d goes over to t/2.
        let up = (-(mu - d) * t / 2.0).exp();
        let down = (-(mu + d) * t / 2.0).exp();
        let ratio = if z.norm() < 1e-2 {
            (-mu * t / 2.0).exp() * t / 2.0 * (1.0 + z * z / 6.0 * (1.0 + z * z / 20.0))
        } else {
            (up - down) / (2.0 * d)
        };
        (up + down) / 2.0 + mu * ratio
    }

    pub fn survival(&self, t: f64) -> f64 {
        self.amplitude(t).norm_sqr()
    }

    pub fn watched(&self, t: f64, n: i64) -> Result<f64> {
        positive_int("n", n)?;
        Ok(self.survival(t / n as f64).powf(n as f64))
    }

    pub fn watched_rate(&self, interval: f64) -> Result<f64> {
        positive(&[("interval", interval)])?;
        Ok(-self.survival(interval).ln() / interval)
    }
}
