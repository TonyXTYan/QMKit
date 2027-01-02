//! A trapped Bose gas that condenses, and how it looks after a flight (spec/api.md, `condensate`).

use crate::{bisect, invalid, positive, scaled_product, Result};
use std::f64::consts::PI;

pub(crate) const ZETA2: f64 = PI * PI / 6.0;
const ZETA3: f64 = 1.2020569031595942;
const ZETA4: f64 = PI * PI * PI * PI / 90.0;
// ζ(0), ζ(−1), ζ(−3), … over the factorials that go with them, by power of ln z.
const LI2: [(i32, f64); 7] = [
    (2, -1.0 / 4.0),
    (3, -1.0 / 72.0),
    (5, 1.0 / 14400.0),
    (7, -1.0 / 1270080.0),
    (9, 1.0 / 87091200.0),
    (11, -1.0 / 5269017600.0),
    (13, 691.0 / 32760.0 / 6227020800.0),
];
const LI3: [(i32, f64); 6] = [
    (3, -1.0 / 12.0),
    (4, -1.0 / 288.0),
    (6, 1.0 / 86400.0),
    (8, -1.0 / 10160640.0),
    (10, 1.0 / 870912000.0),
    (12, -1.0 / 63228211200.0),
];
const LI4: [(i32, f64); 6] = [
    (4, -1.0 / 48.0),
    (5, -1.0 / 1440.0),
    (7, 1.0 / 604800.0),
    (9, -1.0 / 91445760.0),
    (11, 1.0 / 9580032000.0),
    (13, -1.0 / 821966745600.0),
];

pub(crate) fn li(order: i32, z: f64) -> f64 {
    if z < 0.5 {
        let (mut out, mut power, mut k) = (0.0, z, 1);
        while power > 1e-18 * z && k < 80 {
            out += power / f64::from(k).powi(order);
            k += 1;
            power *= z;
        }
        return out;
    }
    let u = z.ln();
    if u == 0.0 {
        return match order {
            2 => ZETA2,
            3 => ZETA3,
            _ => ZETA4,
        };
    }
    let tail = |table: &[(i32, f64)]| table.iter().map(|&(k, c)| c * u.powi(k)).sum::<f64>();
    match order {
        2 => ZETA2 + u * (1.0 - (-u).ln()) + tail(&LI2),
        3 => ZETA3 + ZETA2 * u + u * u / 2.0 * (1.5 - (-u).ln()) + tail(&LI3),
        _ => {
            ZETA4
                + ZETA3 * u
                + ZETA2 * u * u / 2.0
                + u.powi(3) / 6.0 * (11.0 / 6.0 - (-u).ln())
                + tail(&LI4)
        }
    }
}

pub fn polylog(order: i64, z: f64) -> Result<f64> {
    if !(2..=4).contains(&order) {
        return invalid(format!("order must be 2, 3 or 4, got {order}"));
    }
    if !(0.0..=1.0).contains(&z) {
        return invalid(format!("z must lie in [0, 1], got {z}"));
    }
    Ok(li(order as i32, z))
}

/// Two numbers, along the trap's axis and across it.
pub type Pair = [f64; 2];

#[derive(Debug, Clone, Copy)]
pub struct Trap {
    pub atoms: f64,
    pub axial: f64,
    pub radial: f64,
    pub a: f64,
    pub m: f64,
    pub hbar: f64,
    pub omega: f64,
    pub length: f64,
    pub ktc: f64,
    pub eta: f64,
}

pub(crate) fn flown(flight: f64) -> Result<()> {
    if !(flight >= 0.0) {
        return invalid(format!("flight must not be negative, got {flight}"));
    }
    Ok(())
}

impl Trap {
    pub fn new(atoms: f64, axial: f64, radial: f64, a: f64, m: f64, hbar: f64) -> Result<Trap> {
        positive(&[
            ("atoms", atoms),
            ("axial", axial),
            ("radial", radial),
            ("m", m),
            ("hbar", hbar),
        ])?;
        if !(a >= 0.0) {
            return invalid(format!("a must not be negative, got {a}"));
        }
        let omega = (axial * radial * radial).powf(1.0 / 3.0);
        let length = (hbar / (m * omega)).sqrt();
        let ktc = hbar * omega * (atoms / ZETA3).powf(1.0 / 3.0);
        let mut trap = Trap {
            atoms,
            axial,
            radial,
            a,
            m,
            hbar,
            omega,
            length,
            ktc,
            eta: 0.0,
        };
        trap.eta = trap.chemical(1.0) / ktc;
        Ok(trap)
    }

    /// The Thomas–Fermi chemical potential with this share of the atoms condensed.
    pub fn chemical(&self, share: f64) -> f64 {
        0.5 * self.hbar * self.omega * (15.0 * share * self.atoms * self.a / self.length).powf(0.4)
    }

    pub fn fraction(&self, t: f64) -> Result<f64> {
        positive(&[("t", t)])?;
        if t >= 1.0 {
            return Ok(0.0);
        }
        let k = ZETA2 / ZETA3 * self.eta * t * t;
        let most = 1.0 - t.powi(3);
        Ok(if k > 0.0 {
            bisect(|f| f + k * f.powf(0.4) - most, 0.0, most)
        } else {
            most
        })
    }

    pub fn fugacity(&self, t: f64) -> Result<f64> {
        positive(&[("t", t)])?;
        Ok(if t <= 1.0 {
            1.0
        } else {
            bisect(|z| li(3, z) - ZETA3 / t.powi(3), 0.0, 1.0)
        })
    }

    /// How many times the condensate has grown along the axis and across it, after Castin and Dum.
    pub fn scales(&self, flight: f64) -> Result<Pair> {
        flown(flight)?;
        let (wa, wr) = (self.axial, self.radial);
        if self.a == 0.0 {
            return Ok([(wa * flight).hypot(1.0), (wr * flight).hypot(1.0)]);
        }
        let n = (50.0 * wa.max(wr) * flight).ceil().max(1.0);
        let h = flight / n;
        let pull = |p: f64, q: f64| {
            let volume = p * q * q;
            (wa * wa / (p * volume), wr * wr / (q * volume))
        };
        let (mut p, mut q, mut u, mut v) = (1.0, 1.0, 0.0, 0.0);
        for _ in 0..n as u64 {
            let (a1, b1) = pull(p, q);
            let (a2, b2) = pull(p + h / 2.0 * u, q + h / 2.0 * v);
            let (a3, b3) = pull(
                p + h / 2.0 * u + h * h / 4.0 * a1,
                q + h / 2.0 * v + h * h / 4.0 * b1,
            );
            let (a4, b4) = pull(p + h * u + h * h / 2.0 * a2, q + h * v + h * h / 2.0 * b2);
            p += h * u + h * h / 6.0 * (a1 + a2 + a3);
            u += h / 6.0 * (a1 + 2.0 * a2 + 2.0 * a3 + a4);
            q += h * v + h * h / 6.0 * (b1 + b2 + b3);
            v += h / 6.0 * (b1 + 2.0 * b2 + 2.0 * b3 + b4);
        }
        Ok([p, q])
    }

    pub fn cloud(&self, t: f64, flight: f64) -> Result<Pair> {
        positive(&[("t", t)])?;
        flown(flight)?;
        let speed = (t * self.ktc / self.m).sqrt();
        Ok([self.axial, self.radial].map(|w| speed / w * (w * flight).hypot(1.0)))
    }

    pub fn core(&self, t: f64, flight: f64) -> Result<Pair> {
        let share = self.fraction(t)?;
        let [p, q] = self.scales(flight)?;
        if self.a == 0.0 {
            let rest = |w: f64| (self.hbar / (2.0 * self.m * w)).sqrt();
            return Ok([rest(self.axial) * p, rest(self.radial) * q]);
        }
        let speed = (2.0 * self.chemical(share) / self.m).sqrt();
        Ok([speed / self.axial * p, speed / self.radial * q])
    }

    /// Atoms per area seen from the side, the thermal ones and the condensed ones, with a row for each x.
    pub fn column(
        &self,
        x: &[f64],
        y: &[f64],
        t: f64,
        flight: f64,
    ) -> Result<(Vec<f64>, Vec<f64>)> {
        let (share, z) = (self.fraction(t)?, self.fugacity(t)?);
        let [sa, sr] = self.cloud(t, flight)?;
        let over = |f: &dyn Fn(f64, f64) -> f64| {
            x.iter()
                .flat_map(|&u| y.iter().map(move |&v| (u, v)))
                .map(|(u, v)| f(u, v))
                .collect::<Vec<_>>()
        };
        let level = (1.0 - share) * self.atoms / (2.0 * PI * sa * sr * li(3, z));
        let thermal =
            over(&|u, v| level * li(2, z * (-((u / sa).powi(2) + (v / sr).powi(2)) / 2.0).exp()));
        if share == 0.0 {
            let none = vec![0.0; thermal.len()];
            return Ok((thermal, none));
        }
        let [ra, rr] = self.core(t, flight)?;
        let r2 = |u: f64, v: f64| (u / ra).powi(2) + (v / rr).powi(2);
        let level = share * self.atoms / (2.0 * PI * ra * rr);
        let core = if self.a == 0.0 {
            over(&|u, v| level * (-r2(u, v) / 2.0).exp())
        } else {
            over(&|u, v| 5.0 * level * (1.0 - r2(u, v)).max(0.0).powf(1.5))
        };
        Ok((thermal, core))
    }
}

/// Prescribed axial profile of the planar mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AxialProfile {
    Periodic,
    Sine,
}

/// The axial overlap, planar coupling, interaction energy, sound speed and angular frequency.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SlabMode {
    pub overlap: f64,
    pub planar: f64,
    pub mu: f64,
    pub speed: f64,
    pub omega: f64,
}

/// Project a repulsive contact interaction onto one normalised axial mode.
/// Density is per area. The hard-wall sine is frozen as the interaction changes.
pub fn slab_mode(
    height: f64,
    coupling: f64,
    density: f64,
    k: f64,
    profile: AxialProfile,
    m: f64,
    hbar: f64,
) -> Result<SlabMode> {
    positive(&[
        ("height", height),
        ("density", density),
        ("m", m),
        ("hbar", hbar),
    ])?;
    if ![height, coupling, density, k, m, hbar]
        .iter()
        .all(|x| x.is_finite())
        || coupling < 0.0
    {
        return invalid("slab_mode needs finite inputs and non-negative coupling");
    }
    let shape = match profile {
        AxialProfile::Periodic => 1.0,
        AxialProfile::Sine => 1.5,
    };
    let overlap = shape / height;
    let planar = scaled_product(&[coupling, shape], &[height], false);
    let interaction = [density, coupling, shape];
    let mu = scaled_product(&interaction, &[height], false);
    let speed = scaled_product(&interaction, &[height, m], true);
    let q = k.abs();
    // Scale the outer wave number so a subnormal frequency rounds only after hypot.
    let frequency = |outer| {
        let acoustic = scaled_product(
            &[density, coupling, shape, outer, outer],
            &[height, m],
            true,
        );
        let recoil = scaled_product(&[hbar, q, outer], &[2.0, m], false);
        acoustic.hypot(recoil)
    };
    let mut omega = frequency(q);
    if q > 0.0 && omega < f64::MIN_POSITIVE {
        omega = frequency(q / f64::EPSILON) * f64::EPSILON;
    }
    if ![overlap, planar, mu, speed, omega]
        .iter()
        .all(|x| x.is_finite())
    {
        return invalid("slab_mode result is outside the finite range");
    }
    Ok(SlabMode {
        overlap,
        planar,
        mu,
        speed,
        omega,
    })
}
