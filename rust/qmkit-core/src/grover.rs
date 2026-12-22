//! Grover's search, step by step and between the steps (spec/api.md, `grover`).

use std::f64::consts::PI;

use crate::{count_of, invalid, Result, C64};

#[derive(Debug, Clone, Copy)]
pub struct Search {
    pub items: i64,
    pub marked: i64,
    pub angle: f64,
    pub best: i64,
}

impl Search {
    pub fn new(items: i64, marked: i64) -> Result<Search> {
        count_of("items", items, 1, i64::MAX)?;
        count_of("marked", marked, 1, items)?;
        let angle = (marked as f64 / items as f64).sqrt().asin();
        // The nearest whole step to the top of the first hump; of two that tie, the earlier.
        let best = (PI / (4.0 * angle) - 1.0 - 1e-9).ceil().max(0.0) as i64;
        Ok(Search {
            items,
            marked,
            angle,
            best,
        })
    }

    /// Of one marked item, and of one other.
    pub fn amplitudes(&self, steps: f64) -> Result<[C64; 2]> {
        if !(steps >= 0.0) {
            return invalid(format!("steps must not be negative, got {steps}"));
        }
        let part = steps - steps.floor();
        let (s, c) = self.angle.sin_cos();
        let a = (2.0 * steps.floor() + 1.0) * self.angle;
        // Along the even sum of the other items, and along that of the marked ones.
        let mut rest = C64::new(a.cos(), 0.0);
        let mut marked = C64::from_polar(1.0, 2.0 * PI * part.min(0.5)) * a.sin();
        if part > 0.5 {
            let along = rest * c + marked * s;
            let turn = C64::from_polar(1.0, -2.0 * PI * (part - 0.5));
            rest = along * c + turn * (rest - along * c);
            marked = along * s + turn * (marked - along * s);
        }
        let others = self.items - self.marked;
        let each = if others > 0 {
            rest / (others as f64).sqrt()
        } else {
            C64::new(0.0, 0.0)
        };
        Ok([marked / (self.marked as f64).sqrt(), each])
    }

    pub fn success(&self, steps: f64) -> Result<f64> {
        Ok(self.marked as f64 * self.amplitudes(steps)?[0].norm_sqr())
    }

    pub fn classical(&self, looks: i64) -> Result<f64> {
        count_of("looks", looks, 0, i64::MAX)?;
        let mut missed = 1.0;
        for i in 0..looks {
            if missed == 0.0 {
                break;
            }
            missed *= (self.items - self.marked - i).max(0) as f64 / (self.items - i) as f64;
        }
        Ok(1.0 - missed)
    }
}
