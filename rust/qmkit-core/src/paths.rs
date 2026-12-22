//! The path integral of a free particle, one kink or many (spec/api.md, `paths`).

use std::f64::consts::PI;

use crate::{invalid, positive, Result, C64};

/// C(x) + iS(x), the integral of e^{iπu²/2} from 0 to x.
fn fresnel(x: f64) -> C64 {
    let a = x.abs();
    let out = if a == f64::INFINITY {
        C64::new(0.5, 0.5)
    } else if a < 1.6 {
        // The Taylor series, whose terms stay of order one here.
        let z = C64::new(0.0, PI * a * a / 2.0);
        let (mut term, mut sum, mut n) = (C64::new(1.0, 0.0), C64::new(1.0, 0.0), 0.0);
        while term.norm() > 1e-18 {
            n += 1.0;
            term *= z / n;
            sum += term / (2.0 * n + 1.0);
        }
        sum * a
    } else {
        // The continued fraction of the complementary error function.
        let one = C64::new(1.0, 0.0);
        let mut b = C64::new(1.0, -PI * a * a);
        let mut c = C64::new(1e300, 0.0);
        let mut d = one / b;
        let mut h = d;
        let mut n = 1.0;
        for _ in 0..200 {
            let step = -n * (n + 1.0);
            b += 4.0;
            d = one / (step * d + b);
            c = b + step / c;
            let turn = c * d;
            h *= turn;
            if (turn - one).norm() < 1e-16 {
                break;
            }
            n += 2.0;
        }
        C64::new(0.5, 0.5) * (one - C64::cis(PI * a * a / 2.0) * C64::new(a, -a) * h)
    };
    if x < 0.0 {
        -out
    } else {
        out
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Free {
    pub t: f64,
    pub m: f64,
    pub hbar: f64,
}

impl Free {
    pub fn new(t: f64, m: f64, hbar: f64) -> Result<Free> {
        positive(&[("t", t), ("m", m), ("hbar", hbar)])?;
        Ok(Free { t, m, hbar })
    }

    pub fn action(&self, a: f64, b: f64) -> f64 {
        self.m * (b - a).powi(2) / (2.0 * self.t)
    }

    pub fn kernel(&self, a: f64, b: f64) -> C64 {
        let size = (self.m / (2.0 * PI * self.hbar * self.t)).sqrt();
        C64::from_polar(size, self.action(a, b) / self.hbar - PI / 4.0)
    }
}

/// Straight from a at time 0 to y at t1, then straight to b at t1 + t2.
#[derive(Debug, Clone, Copy)]
pub struct Kinked {
    pub first: Free,
    pub second: Free,
    pub whole: Free,
    pub zone: f64,
}

impl Kinked {
    pub fn new(t1: f64, t2: f64, m: f64, hbar: f64) -> Result<Kinked> {
        positive(&[("t1", t1), ("t2", t2)])?;
        // S = S_straight + ½ stiff (y − y_straight)²
        let stiff = m * (t1 + t2) / (t1 * t2);
        Ok(Kinked {
            first: Free::new(t1, m, hbar)?,
            second: Free::new(t2, m, hbar)?,
            whole: Free::new(t1 + t2, m, hbar)?,
            zone: (2.0 * PI * hbar / stiff).sqrt(),
        })
    }

    pub fn straight(&self, a: f64, b: f64) -> f64 {
        (a * self.second.t + b * self.first.t) / self.whole.t
    }

    pub fn action(&self, a: f64, y: f64, b: f64) -> f64 {
        self.first.action(a, y) + self.second.action(y, b)
    }

    pub fn arrow(&self, a: f64, y: f64, b: f64) -> C64 {
        let Free { t: t1, m, hbar } = self.first;
        let size = m / (2.0 * PI * hbar * (t1 * self.second.t).sqrt());
        C64::from_polar(size, self.action(a, y, b) / hbar - PI / 2.0)
    }

    pub fn opening(&self, a: f64, b: f64, y0: f64, y1: f64) -> Result<C64> {
        if !(y0 < y1) {
            return invalid("an opening needs y0 < y1");
        }
        let (scale, at) = (2f64.sqrt() / self.zone, self.straight(a, b));
        let share = fresnel((y1 - at) * scale) - fresnel((y0 - at) * scale);
        Ok(self.whole.kernel(a, b) * share / C64::new(1.0, 1.0))
    }
}

/// The action of the zigzag through `x` at equal steps `dt`, with a potential at the same points if there is one.
pub fn action(x: &[f64], dt: f64, m: f64, v: Option<&[f64]>) -> Result<f64> {
    positive(&[("dt", dt), ("m", m)])?;
    if x.len() < 2 {
        return invalid("a path needs at least two points");
    }
    let kinetic: f64 = x.windows(2).map(|w| (w[1] - w[0]).powi(2)).sum();
    let mut out = m * kinetic / (2.0 * dt);
    if let Some(v) = v {
        if v.len() != x.len() {
            return invalid(format!(
                "V must have one value per point of the path ({})",
                x.len()
            ));
        }
        out -= dt * v.windows(2).map(|w| w[0] + w[1]).sum::<f64>() / 2.0;
    }
    Ok(out)
}

pub fn mean_arrow(kinks: i64, spread: f64) -> Result<C64> {
    if kinks < 0 {
        return invalid(format!("kinks must be a whole number from 0, got {kinks}"));
    }
    positive(&[("spread", spread)])?;
    let half = kinks as f64 / 2.0;
    Ok(C64::from_polar(
        spread.hypot(1.0).powf(-half),
        half * spread.atan(),
    ))
}
