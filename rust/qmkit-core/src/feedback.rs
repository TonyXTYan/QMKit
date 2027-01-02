//! An oscillator whose position is watched all the time, and a force that answers (spec/api.md, `feedback`).

use crate::{invalid, positive, scaled_product, Result};

fn number(name: &str, v: f64) -> Result<()> {
    if v.is_finite() {
        Ok(())
    } else {
        invalid(format!("{name} must be a finite number, got {v}"))
    }
}

fn from_zero(name: &str, v: f64) -> Result<()> {
    if v.is_finite() && v >= 0.0 {
        Ok(())
    } else {
        invalid(format!("{name} must be a finite number from 0, got {v}"))
    }
}

/// a − sin a, without the loss of digits where a is small.
fn less_sine(a: f64) -> f64 {
    if a.abs() > 0.5 {
        return a - a.sin();
    }
    let mut term = a.powi(3) / 6.0;
    let mut total = term;
    let mut k = 4.0;
    while term.abs() > 1e-17 * total.abs() {
        term *= -a * a / (k * (k + 1.0));
        total += term;
        k += 2.0;
    }
    total
}

/// The variances of x and p, and their covariance.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Spread {
    pub xx: f64,
    pub pp: f64,
    pub xp: f64,
}

/// A Gaussian state: its means and its spread.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct State {
    pub x: f64,
    pub p: f64,
    pub spread: Spread,
}

/// The measurement is the jump √strength·x: it kicks p by ħ²·strength a unit of time, and its record is x with white noise of
/// density 1/(4·efficiency·strength). `heating` kicks p as so much more strength would, and nobody sees it.
#[derive(Debug, Clone, Copy)]
pub struct Oscillator {
    pub strength: f64,
    pub efficiency: f64,
    pub heating: f64,
    pub omega: f64,
    pub m: f64,
    pub hbar: f64,
    /// Where the filter settles.
    pub variances: Spread,
    pub purity: f64,
    /// The least energy that any force can hold.
    pub floor: f64,
}

impl Oscillator {
    pub fn new(
        strength: f64,
        efficiency: f64,
        heating: f64,
        omega: f64,
        m: f64,
        hbar: f64,
    ) -> Result<Self> {
        positive(&[
            ("strength", strength),
            ("omega", omega),
            ("m", m),
            ("hbar", hbar),
        ])?;
        if !(efficiency > 0.0 && efficiency <= 1.0) {
            return invalid(format!("efficiency must lie in (0, 1], got {efficiency}"));
        }
        from_zero("heating", heating)?;
        let kick = hbar.powi(2) * (strength + heating);
        let seen = 4.0 * efficiency * strength;
        let spring = m * omega.powi(2);
        // 4ηk·xp² + 2mω²·xp = ħ²(k + heating), written so that it keeps its digits when little is seen.
        let xp = kick / (spring + (spring.powi(2) + seen * kick).sqrt());
        let xx = (2.0 * xp / (seen * m)).sqrt();
        Ok(Oscillator {
            strength,
            efficiency,
            heating,
            omega,
            m,
            hbar,
            variances: Spread {
                xx,
                pp: m * xx * (spring + seen * xp),
                xp,
            },
            purity: (efficiency * strength / (strength + heating)).sqrt(),
            floor: spring * xx + seen * xx * xp / 2.0 + omega * xp,
        })
    }

    fn kick(&self) -> f64 {
        self.hbar.powi(2) * (self.strength + self.heating)
    }

    fn seen(&self) -> f64 {
        4.0 * self.efficiency * self.strength
    }

    /// The state in thermal balance with `nbar` quanta, at rest in the middle.
    pub fn thermal(&self, nbar: f64) -> Result<State> {
        from_zero("nbar", nbar)?;
        let n = nbar + 0.5;
        Ok(State {
            x: 0.0,
            p: 0.0,
            spread: Spread {
                xx: n * self.hbar / (self.m * self.omega),
                pp: n * self.hbar * self.m * self.omega,
                xp: 0.0,
            },
        })
    }

    pub fn energy(&self, state: &State) -> Result<f64> {
        self.check(state)?;
        let State { x, p, spread } = *state;
        Ok((p * p + spread.pp) / (2.0 * self.m)
            + self.m * self.omega.powi(2) * (x * x + spread.xx) / 2.0)
    }

    fn check(&self, state: &State) -> Result<()> {
        let State { x, p, spread } = *state;
        let Spread { xx, pp, xp } = spread;
        for (name, v) in [("x", x), ("p", p), ("xx", xx), ("pp", pp), ("xp", xp)] {
            number(name, v)?;
        }
        if !(xx > 0.0 && pp > 0.0 && xx * pp - xp * xp >= self.hbar.powi(2) / 4.0 * (1.0 - 1e-9)) {
            return invalid("no state has these variances: xx·pp − xp² must be at least ħ²/4");
        }
        Ok(())
    }
}

/// Steps of `dt`, each with a force that holds still. The record is the mean of a step, and the state is what follows from the
/// records so far.
#[derive(Debug, Clone, Copy)]
pub struct Stepper {
    atom: Oscillator,
    pub dt: f64,
    /// How x and p move, and how much of each at the start the area ∫x dt of the step holds.
    turn: [f64; 4],
    area: [f64; 2],
    /// What one unit of force adds to x, p and the area.
    push: [f64; 3],
    /// What kicks of p during the step add to the spread: xx, pp, xp, x with the area, p with it, and the area's own.
    stir: [f64; 6],
}

struct Ahead {
    x: f64,
    p: f64,
    spread: Spread,
    area: f64,
    vary: f64,
    with: [f64; 2],
}

impl Stepper {
    pub fn new(atom: Oscillator, dt: f64) -> Result<Self> {
        positive(&[("dt", dt)])?;
        let (w, m) = (atom.omega, atom.m);
        let a = w * dt;
        let (s, c) = a.sin_cos();
        let v = 2.0 * (a / 2.0).sin().powi(2); // 1 − cos
        let k = atom.kick() / w;
        let (one, two) = (less_sine(a), less_sine(2.0 * a) / 4.0);
        Ok(Stepper {
            atom,
            dt,
            turn: [c, s / (m * w), -m * w * s, c],
            area: [s / w, v / (m * w * w)],
            push: [v / (m * w * w), s / w, one / (m * w.powi(3))],
            stir: [
                k * two / (m * w).powi(2),
                k * (a - two),
                k * s * s / (2.0 * m * w),
                k * v * v / (2.0 * m * m * w.powi(3)),
                k * (two - one) / (m * w * w),
                k * (2.0 * one - two) / (m * w * w).powi(2),
            ],
        })
    }

    /// The state after the step if nobody looked, the area, its variance, and how it goes together with x and p.
    fn ahead(&self, state: &State, force: f64) -> Result<Ahead> {
        self.atom.check(state)?;
        number("force", force)?;
        let State { x, p, spread } = *state;
        let Spread { xx, pp, xp } = spread;
        let [a, b, c, d] = self.turn;
        let [e, f] = self.area;
        let [qxx, qpp, qxp, qxy, qpy, qyy] = self.stir;
        let [fx, fp, fy] = self.push;
        let (ux, up) = (xx * e + xp * f, xp * e + pp * f);
        Ok(Ahead {
            x: a * x + b * p + fx * force,
            p: c * x + d * p + fp * force,
            spread: Spread {
                xx: a * a * xx + 2.0 * a * b * xp + b * b * pp + qxx,
                pp: c * c * xx + 2.0 * c * d * xp + d * d * pp + qpp,
                xp: a * c * xx + (a * d + b * c) * xp + b * d * pp + qxp,
            },
            area: e * x + f * p + fy * force,
            vary: e * ux + f * up + qyy + self.dt / self.atom.seen(),
            with: [a * ux + b * up + qxy, c * ux + d * up + qpy],
        })
    }

    /// Once the area has turned out to be so far off what was expected.
    fn after(&self, at: &Ahead, off: f64) -> State {
        let [gx, gp] = at.with;
        State {
            x: at.x + gx / at.vary * off,
            p: at.p + gp / at.vary * off,
            spread: Spread {
                xx: at.spread.xx - gx * gx / at.vary,
                pp: at.spread.pp - gp * gp / at.vary,
                xp: at.spread.xp - gx * gp / at.vary,
            },
        }
    }

    /// The state after a step whose record was this.
    pub fn follow(&self, state: &State, record: f64, force: f64) -> Result<State> {
        number("record", record)?;
        let at = self.ahead(state, force)?;
        Ok(self.after(&at, record * self.dt - at.area))
    }

    /// The state after a step, and the record that this normal number makes.
    pub fn step(&self, state: &State, noise: f64, force: f64) -> Result<(State, f64)> {
        number("noise", noise)?;
        let at = self.ahead(state, force)?;
        let off = noise * at.vary.sqrt();
        Ok((self.after(&at, off), (at.area + off) / self.dt))
    }
}

/// The force −gain·p − m·stiffness·x at the expected place and momentum, and what it comes to in the long run.
#[derive(Debug, Clone, Copy)]
pub struct Control {
    pub gain: f64,
    pub stiffness: f64,
    /// How far the expected place and momentum still wander.
    pub wander: Spread,
    /// That and the state's own spread: the variances over many runs.
    pub spread: Spread,
    pub energy: f64,
    m: f64,
}

impl Control {
    /// Without a `stiffness` it is the one that goes with this gain where the energy is made least at a price on force.
    pub fn new(atom: &Oscillator, gain: f64, stiffness: Option<f64>) -> Result<Self> {
        number("gain", gain)?;
        positive(&[("gain", gain)])?;
        let (w, m, seen) = (atom.omega, atom.m, atom.seen());
        let stiffness =
            stiffness.unwrap_or(w * gain * gain / ((4.0 * w * w + gain * gain).sqrt() + 2.0 * w));
        number("stiffness", stiffness)?;
        let pull = w * w + stiffness;
        if !(pull > 0.0) {
            return invalid("stiffness must be above −omega²");
        }
        // Stirred by the record's noise: 0 = As + sAᵀ + bbᵀ. These are b², and the product of the two is seen·xx·xp.
        let own = atom.variances;
        let (bx, bp) = (seen * own.xx * own.xx, seen * own.xp * own.xp);
        let pp = (bp + m * m * pull * bx) / (2.0 * gain);
        let wander = Spread {
            xx: (pp / m + gain * m * bx / 2.0 + seen * own.xx * own.xp) / (m * pull),
            pp,
            xp: -m * bx / 2.0,
        };
        let spread = Spread {
            xx: own.xx + wander.xx,
            pp: own.pp + pp,
            xp: own.xp + wander.xp,
        };
        Ok(Control {
            gain,
            stiffness,
            wander,
            spread,
            energy: spread.pp / (2.0 * m) + m * w * w * spread.xx / 2.0,
            m,
        })
    }

    pub fn force(&self, x: f64, p: f64) -> f64 {
        -self.gain * p - self.m * self.stiffness * x
    }
}

/// Stationary second moments of displacement, velocity and filter output, and mean energies.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FilteredMoments {
    pub xx: f64,
    pub xv: f64,
    pub xz: f64,
    pub vv: f64,
    pub vz: f64,
    pub zz: f64,
    pub potential: f64,
    pub kinetic: f64,
    pub total: f64,
    pub inferred: f64,
}

/// Feedback acceleration is minus the gain times the derivative of the filtered position.
/// Only the detector's two-sided white noise drives this classical oscillator.
pub fn filtered_moments(
    omega: f64,
    gain: f64,
    bandwidth: f64,
    noise: f64,
    m: f64,
) -> Result<FilteredMoments> {
    positive(&[
        ("omega", omega),
        ("gain", gain),
        ("bandwidth", bandwidth),
        ("m", m),
    ])?;
    from_zero("noise", noise)?;
    for (name, value) in [
        ("omega", omega),
        ("gain", gain),
        ("bandwidth", bandwidth),
        ("m", m),
    ] {
        number(name, value)?;
    }
    let product = |xs: &[f64]| scaled_product(xs, &[], false);
    let xx = product(&[gain, noise, 0.5]);
    let zz = product(&[bandwidth, noise, 0.5]);
    let vz = -product(&[gain, bandwidth, noise, 0.5]);
    // Scale ω² + γB. Mass can bring a tiny variance back into range.
    let scale = omega.max(gain.sqrt() * bandwidth.sqrt());
    let a = (omega / scale).powi(2);
    let b = scaled_product(&[gain, bandwidth], &[scale, scale], false);
    let vv = product(&[gain, noise, scale, scale, a + b, 0.5]);
    let inferred = product(&[m, omega, omega, gain, noise, 0.5]);
    let potential = product(&[m, omega, omega, gain, noise, 0.25]);
    let kinetic = product(&[gain, noise, scale, scale, m, a + b, 0.25]);
    let total = product(&[gain, noise, scale, scale, m, 2.0 * a + b, 0.25]);
    if ![xx, zz, vz, vv, inferred, total]
        .iter()
        .all(|x| x.is_finite())
    {
        return invalid("filtered_moments result is outside the finite range");
    }
    Ok(FilteredMoments {
        xx,
        xv: 0.0,
        xz: 0.0,
        vv,
        vz,
        zz,
        potential,
        kinetic,
        total,
        inferred,
    })
}
