//! Atoms that take photons from one beam and give them to the other: Bragg diffraction (spec/api.md, `bragg`).

use std::f64::consts::PI;

use crate::{invalid, positive, positive_int, Result, C64};

/// A Gaussian pulse is followed this many widths to either side.
const CUT: f64 = 5.0;
// Six stages of fourth order (Blanes and Moan 2002): shares of a step for the free phases and, between them, for the light.
const A: [f64; 3] = [0.0792036964311957, 0.353172906049774, -0.0420650803577195];
const B: [f64; 2] = [0.209515106613362, -0.143851773179818];
const MID: f64 = 1.0 - 2.0 * (A[0] + A[1] + A[2]);
const FREE: [f64; 7] = [A[0], A[1], A[2], MID, A[2], A[1], A[0]];
const LAST: f64 = 0.5 - B[0] - B[1];
const LIGHT: [f64; 6] = [B[0], B[1], LAST, LAST, B[1], B[0]];

/// The reburp pulse of Geen and Freeman (1991): its cosines, whose sum is 6.24.
const REBURP: [f64; 16] = [
    0.48, 1.03, 1.09, 1.59, 0.86, 0.44, 0.27, 0.17, 0.1, 0.08, 0.04, 0.04, 0.01, 0.02, 0.0, 0.02,
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    Gaussian,
    Sine,
    Square,
    Sinc,
    Reburp,
}

/// Part of the light with a frequency and a phase of its own.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Tone {
    pub share: f64,
    pub rate: f64,
    pub phase: f64,
}

impl Tone {
    /// All of the light, on resonance.
    pub const WHOLE: Tone = Tone {
        share: 1.0,
        rate: 0.0,
        phase: 0.0,
    };
}

/// ∫ sin(u)/u du from 0 to x, by Simpson's rule.
fn sine_integral(x: f64) -> f64 {
    let n = 2 * (100.0 + 20.0 * x).ceil() as u64;
    let inner: f64 = (1..n)
        .map(|i| {
            let u = x * i as f64 / n as f64;
            (if i % 2 == 1 { 4.0 } else { 2.0 }) * u.sin() / u
        })
        .sum();
    (1.0 + x.sin() / x + inner) * x / (3 * n) as f64
}

#[derive(Debug, Clone)]
pub struct Pulse {
    pub order: i64,
    pub rabi: f64,
    pub width: f64,
    pub shape: Shape,
    pub step: f64,
    pub zeros: f64,
    pub tones: Vec<Tone>,
    pub start: f64,
    pub end: f64,
    pub area: f64,
}

/// A run at one offset: the states m, their free energies, their amplitudes, and which of them is wanted, and the longest
/// step that follows them.
struct Run {
    m: Vec<i64>,
    energy: Vec<f64>,
    c: Vec<C64>,
    into: usize,
    most: f64,
}

impl Pulse {
    pub fn new(
        order: i64,
        rabi: f64,
        width: f64,
        shape: Shape,
        step: f64,
        zeros: f64,
        tones: Vec<Tone>,
    ) -> Result<Pulse> {
        positive_int("order", order)?;
        positive(&[("width", width), ("step", step), ("zeros", zeros)])?;
        let finite = |t: &Tone| t.share.is_finite() && t.rate.is_finite() && t.phase.is_finite();
        if tones.is_empty() || !tones.iter().all(finite) {
            return invalid("tones must be one or more of (share, rate, phase)");
        }
        if !(rabi >= 0.0) {
            return invalid(format!("rabi must not be negative, got {rabi}"));
        }
        let (half, area) = match shape {
            Shape::Gaussian => (CUT * width, (2.0 * PI).sqrt() * width),
            Shape::Sine => (width / 2.0, width / 2.0),
            Shape::Square => (width / 2.0, width),
            Shape::Sinc => (
                width / 2.0,
                width * sine_integral(PI * zeros) / (PI * zeros),
            ),
            Shape::Reburp => (width / 2.0, width * REBURP[0] / 6.24),
        };
        Ok(Pulse {
            order,
            rabi,
            width,
            shape,
            step,
            zeros,
            tones,
            start: -half,
            end: half,
            area: rabi * area,
        })
    }

    fn rise(&self, t: f64) -> f64 {
        match self.shape {
            Shape::Gaussian => (-t * t / (2.0 * self.width * self.width)).exp(),
            Shape::Sine => (PI * t / self.width).cos().powi(2),
            Shape::Square => 1.0,
            Shape::Sinc => {
                let x = 2.0 * PI * self.zeros * t / self.width;
                if x == 0.0 {
                    1.0
                } else {
                    x.sin() / x
                }
            }
            Shape::Reburp => {
                let turn = 2.0 * PI * t / self.width;
                let part = |(n, a): (usize, &f64)| a / 6.24 * (n as f64 * turn).cos();
                REBURP.iter().enumerate().map(part).sum()
            }
        }
    }

    /// The sum of the tones at time t, without the envelope: what takes m to m + 2.
    fn sum(&self, t: f64) -> C64 {
        let part = |it: &Tone| C64::from_polar(it.share, -(it.rate * t + it.phase));
        self.tones.iter().map(part).sum()
    }

    pub fn drive(&self, t: f64) -> C64 {
        self.sum(t) * self.envelope(t)
    }

    pub fn envelope(&self, t: f64) -> f64 {
        if t.abs() <= self.end {
            self.rabi * self.rise(t)
        } else {
            0.0
        }
    }

    /// Enough states that none of the edge is ever reached, with every atom in −order.
    fn run(&self, offset: f64) -> Result<Run> {
        if !offset.is_finite() || !self.rabi.is_finite() {
            return invalid("offset and rabi must be finite");
        }
        let n = self.order as f64;
        // About the largest momentum that the light gives. Several tones can hand an atom on from one to the next, as far as any is
        // resonant: at rate/4 − offset, halfway between two states.
        let strongest = self.rabi * self.tones.iter().map(|it| it.share.abs()).sum::<f64>();
        let place = |it: &Tone| (it.rate / 4.0).abs().max((it.rate / 4.0 - offset).abs());
        let far = self.tones.iter().map(place).fold(offset.abs(), f64::max);
        let reach = (strongest + n * n).sqrt() + far;
        let more = 4 + ((reach - n).max(0.0) / 2.0).ceil() as i64;
        let m: Vec<i64> = (-more..=self.order + more)
            .map(|i| 2 * i - self.order)
            .collect();
        let mut c = vec![C64::new(0.0, 0.0); m.len()];
        c[more as usize] = C64::new(1.0, 0.0);
        // Shorter steps for strong light, for neighbours far apart in energy and for fast tones, whose phase must not come round
        // within one, and for short pulses.
        let smooth = match self.shape {
            Shape::Gaussian => self.width / 3.0,
            Shape::Sine => self.width / 12.0,
            Shape::Square => f64::INFINITY,
            Shape::Sinc => self.width / (12.0 * self.zeros.max(1.0)),
            Shape::Reburp => self.width / 180.0,
        };
        let strong = (40.0 * self.step).min(8.0) / strongest;
        let apart = (40.0 * self.step).min(4.0) / (4.0 * (reach + 1.0));
        Ok(Run {
            most: self.step.min(strong).min(apart).min(smooth),
            energy: m.iter().map(|&v| (v as f64 + offset).powi(2)).collect(),
            into: (more + self.order) as usize,
            m,
            c,
        })
    }

    /// Carries a run from t0 to t1, in equal steps no longer than `run.most`.
    fn carry(&self, run: &mut Run, t0: f64, t1: f64) {
        if !(t1 > t0) {
            return;
        }
        let n = run.c.len();
        let steps = ((t1 - t0) / run.most - 1e-9).ceil().max(1.0);
        let dt = (t1 - t0) / steps;
        let turn = FREE.map(|a| {
            let phase = |e: &f64| C64::from_polar(1.0, -a * dt * e);
            run.energy.iter().map(phase).collect::<Vec<_>>()
        });
        // A term of the series, with a zero at either end.
        let mut term = vec![C64::new(0.0, 0.0); n + 2];
        for k in 0..steps as u64 {
            let mut t = t0 + k as f64 * dt;
            for s in 0..7 {
                for (c, p) in run.c.iter_mut().zip(&turn[s]) {
                    *c *= p;
                }
                if s == 6 {
                    break;
                }
                t += FREE[s] * dt;
                // A phase of the light is a phase between neighbours: it is taken out of the states and put back after.
                let light = self.sum(t);
                let turned = light.im != 0.0;
                let whole = if turned { light.norm() } else { light.re };
                // e^{−iθX} with X the step to either neighbour, halved, which is never longer than 1: its power series, to
                // the last digit.
                let angle = self.rabi * self.rise(t) * LIGHT[s] * dt * whole;
                if angle.abs() < 1e-16 {
                    continue; // too faint to change a digit, and maybe to have a phase
                }
                if turned {
                    wind(&mut run.c, light.conj() / whole);
                }
                term[1..=n].copy_from_slice(&run.c);
                let mut size = 1.0;
                for j in 1.. {
                    size *= angle.abs() / j as f64;
                    if size < 1e-16 {
                        break;
                    }
                    let f = angle / (2 * j) as f64;
                    let mut below = C64::new(0.0, 0.0);
                    for i in 1..=n {
                        let both = below + term[i + 1];
                        below = term[i];
                        term[i] = C64::new(f * both.im, -f * both.re);
                        run.c[i - 1] += term[i];
                    }
                }
                if turned {
                    wind(&mut run.c, light / whole);
                }
            }
        }
    }

    pub fn amplitudes(&self, offset: f64, t: f64) -> Result<(Vec<i64>, Vec<C64>)> {
        let mut run = self.run(offset)?;
        self.carry(&mut run, self.start, t.min(self.end));
        Ok((run.m, run.c))
    }

    pub fn transfer(&self, offset: f64) -> Result<f64> {
        let mut run = self.run(offset)?;
        self.carry(&mut run, self.start, self.end);
        Ok(run.c[run.into].norm_sqr())
    }

    pub fn trace(&self, times: &[f64], offset: f64) -> Result<(Vec<i64>, Vec<Vec<f64>>)> {
        let mut run = self.run(offset)?;
        let mut at = self.start;
        let mut rows = Vec::with_capacity(times.len());
        for &t in times {
            let to = t.max(self.start).min(self.end);
            if to < at {
                return invalid("times must not go back");
            }
            self.carry(&mut run, at, to);
            at = to;
            rows.push(run.c.iter().map(|c| c.norm_sqr()).collect());
        }
        Ok((run.m, rows))
    }
}

/// Turns the i-th amplitude i times by `by`, a number of size 1.
fn wind(c: &mut [C64], by: C64) {
    let mut turn = C64::new(1.0, 0.0);
    for v in c {
        *v *= turn;
        turn *= by;
    }
}

pub fn effective_rabi(order: i64, rabi: f64) -> Result<f64> {
    positive_int("order", order)?;
    Ok((1..order).fold(rabi, |w, j| w * rabi / (8 * j * j) as f64))
}

pub fn two_level(order: i64, rabi: f64, time: f64, offset: f64) -> Result<f64> {
    let w = effective_rabi(order, rabi)?;
    let all = w * w + (4.0 * order as f64 * offset).powi(2);
    Ok(if all > 0.0 {
        w * w / all * (all.sqrt() * time / 2.0).sin().powi(2)
    } else {
        0.0
    })
}
