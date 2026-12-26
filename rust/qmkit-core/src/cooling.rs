//! Atoms in six beams of light and a quadrupole field: the push of the light, and what it cools to (spec/api.md, `cooling`).

use crate::{invalid, positive, Result};

fn finite(name: &str, v: f64) -> Result<f64> {
    if v.is_finite() {
        Ok(v)
    } else {
        invalid(format!("{name} must be a finite number, got {v}"))
    }
}

/// Six beams along x, y and z, and a field `moment·gradient·(−x/2, −y/2, z)`. The atom has one state below and three above.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Trap {
    pub detuning: f64,
    pub saturation: f64,
    pub gradient: f64,
    pub waist: f64,
    pub moment: f64,
    pub gamma: f64,
    pub k: f64,
    pub hbar: f64,
    /// The friction for an atom at rest in the middle, a force for each unit of speed.
    pub damping: f64,
    /// The spring along z, the axis of the coils. Across it, it is half that.
    pub stiffness: f64,
    /// Where the kicks and the friction balance, infinite if the light does not cool.
    pub kt: f64,
}

/// The settings of a [`Trap`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Light {
    pub detuning: f64,
    pub saturation: f64,
    pub gradient: f64,
    pub waist: f64,
    pub moment: f64,
    pub gamma: f64,
    pub k: f64,
    pub hbar: f64,
}

impl Default for Light {
    fn default() -> Self {
        Light {
            detuning: -0.5,
            saturation: 0.1,
            gradient: 0.0,
            waist: f64::INFINITY,
            moment: 1.0,
            gamma: 1.0,
            k: 1.0,
            hbar: 1.0,
        }
    }
}

impl Trap {
    pub fn new(light: Light) -> Result<Self> {
        let Light {
            detuning,
            saturation,
            gradient,
            waist,
            moment,
            gamma,
            k,
            hbar,
        } = light;
        positive(&[
            ("saturation", saturation),
            ("waist", waist),
            ("gamma", gamma),
            ("k", k),
            ("hbar", hbar),
        ])?;
        for (name, v) in [
            ("detuning", detuning),
            ("saturation", saturation),
            ("gradient", gradient),
            ("moment", moment),
        ] {
            finite(name, v)?;
        }
        let d = detuning / gamma;
        let full = 1.0 + 6.0 * saturation + 4.0 * d * d;
        let damping = -8.0 * hbar * k * k * saturation * d / (full * full);
        Ok(Trap {
            detuning,
            saturation,
            gradient,
            waist,
            moment,
            gamma,
            k,
            hbar,
            damping,
            stiffness: damping * moment * gradient / (hbar * k),
            kt: if d < 0.0 {
                hbar * gamma * full / (-8.0 * d)
            } else {
                f64::INFINITY
            },
        })
    }

    /// The photons a unit of time that an atom takes from the beams that push along +x, −x, +y, −y, +z and −z.
    pub fn rates(&self, position: [f64; 3], velocity: [f64; 3]) -> Result<[f64; 6]> {
        for (name, list) in [("position", position), ("velocity", velocity)] {
            for v in list {
                finite(name, v)?;
            }
        }
        let shift = self.moment * self.gradient / (self.hbar * self.gamma);
        let field = [
            -shift * position[0] / 2.0,
            -shift * position[1] / 2.0,
            shift * position[2],
        ];
        let size = field.iter().map(|b| b * b).sum::<f64>().sqrt();
        // How much light there is in each part of a beam, and its detuning in linewidths.
        let mut parts = [(0.0, 0.0); 18];
        for axis in 0..3 {
            let off: f64 = (0..3)
                .filter(|&i| i != axis)
                .map(|i| position[i] * position[i])
                .sum();
            let bright = self.saturation * (-2.0 * off / (self.waist * self.waist)).exp();
            let along = if size > 0.0 {
                field[axis] / size
            } else if axis == 2 {
                1.0
            } else {
                0.0
            };
            // The light on the axis of the coils turns the other way.
            let turn = if axis == 2 { along } else { -along };
            for (side, sign) in [1.0, -1.0].into_iter().enumerate() {
                let seen = (self.detuning - sign * self.k * velocity[axis]) / self.gamma;
                let shares = [
                    (1.0, (1.0 + sign * turn).powi(2) / 4.0),
                    (0.0, (1.0 - along * along) / 2.0),
                    (-1.0, (1.0 - sign * turn).powi(2) / 4.0),
                ];
                for (j, (q, share)) in shares.into_iter().enumerate() {
                    parts[6 * axis + 3 * side + j] = (bright * share, seen - q * size);
                }
            }
        }
        let wide = 1.0 + parts.iter().map(|p| p.0).sum::<f64>() / 2.0;
        let mut out = [0.0; 6];
        for (i, &(s, d)) in parts.iter().enumerate() {
            let full: f64 = parts
                .iter()
                .map(|&(t, e)| t / (1.0 + 4.0 * (d - e) * (d - e) / wide))
                .sum();
            out[i / 3] += self.gamma / 2.0 * s / (1.0 + full + 4.0 * d * d);
        }
        Ok(out)
    }

    pub fn force(&self, position: [f64; 3], velocity: [f64; 3]) -> Result<[f64; 3]> {
        let r = self.rates(position, velocity)?;
        Ok([0, 1, 2].map(|i| self.hbar * self.k * (r[2 * i] - r[2 * i + 1])))
    }
}

/// The detuning at which `Trap::kt` is lowest for this saturation, and that lowest value.
pub fn coldest(saturation: f64, gamma: f64, hbar: f64) -> Result<(f64, f64)> {
    positive(&[("gamma", gamma), ("hbar", hbar)])?;
    if !(saturation >= 0.0 && saturation.is_finite()) {
        return invalid(format!(
            "saturation must be a finite number from 0, got {saturation}"
        ));
    }
    let wide = (1.0 + 6.0 * saturation).sqrt();
    Ok((-gamma * wide / 2.0, hbar * gamma * wide / 2.0))
}
