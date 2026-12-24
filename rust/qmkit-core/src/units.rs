//! Unit systems: bundles of constants to pass into constructors, and a converter between them (CODATA 2022; h, c, e
//! and k_B are exact).

use std::f64::consts::PI;

use crate::{invalid, positive, Result};

/// `ones` names what equals 1 by choice. `scale` is the size of the units of mass, length, time and temperature in kg, m,
/// s and K, or `None` where the choice leaves them open.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct UnitSystem {
    pub name: &'static str,
    pub hbar: f64,
    pub h: f64,
    pub c: f64,
    pub m_e: f64,
    pub length: &'static str,
    pub time: &'static str,
    pub energy: &'static str,
    pub mass: &'static str,
    pub k_b: f64,
    pub m_u: Option<f64>,
    pub temperature: &'static str,
    pub ones: &'static [&'static str],
    pub scale: Option<[f64; 4]>,
}

const H: f64 = 6.62607015e-34;
const C: f64 = 299792458.0;
const E: f64 = 1.602176634e-19;
const ME: f64 = 9.1093837139e-31;
const KB: f64 = 1.380649e-23;
const MU: f64 = 1.66053906892e-27;
const A0: f64 = 5.29177210544e-11;
const EH: f64 = 4.359744722206e-18;
const HBAR: f64 = H / (2.0 * PI);
const C_NMFS: f64 = C * 1e9 / 1e15;

pub const NATURAL: UnitSystem = UnitSystem {
    name: "natural",
    hbar: 1.0,
    h: 2.0 * PI,
    c: 1.0,
    m_e: 1.0,
    length: "1",
    time: "1",
    energy: "1",
    mass: "1",
    k_b: 1.0,
    m_u: None,
    temperature: "1",
    ones: &["hbar", "m"],
    scale: None,
};

pub const SI: UnitSystem = UnitSystem {
    name: "SI",
    hbar: H / (2.0 * PI),
    h: H,
    c: C,
    m_e: ME,
    length: "m",
    time: "s",
    energy: "J",
    mass: "kg",
    k_b: KB,
    m_u: Some(MU),
    temperature: "K",
    ones: &[],
    scale: Some([1.0, 1.0, 1.0, 1.0]),
};

pub const EV_NM_FS: UnitSystem = UnitSystem {
    name: "eV-nm-fs",
    hbar: H / (2.0 * PI) / E * 1e15,
    h: H / E * 1e15,
    c: C_NMFS,
    m_e: ME * C * C / E / (C_NMFS * C_NMFS),
    length: "nm",
    time: "fs",
    energy: "eV",
    mass: "eV fs^2/nm^2",
    k_b: KB / E,
    m_u: Some(MU * C * C / E / (C_NMFS * C_NMFS)),
    temperature: "K",
    ones: &[],
    scale: Some([E * 1e-12, 1e-9, 1e-15, 1.0]),
};

/// ħ = m_e = e = 4πε₀ = 1: lengths in Bohr radii and energies in hartrees.
pub const ATOMIC: UnitSystem = UnitSystem {
    hbar: 1.0,
    h: 2.0 * PI,
    m_e: 1.0,
    ..system(
        "atomic",
        [HBAR / A0 * HBAR / A0 / EH, A0, HBAR / EH, 1.0],
        ["a0", "hbar/Eh", "Eh", "m_e", "K"],
        &["hbar", "m_e", "e", "4 pi eps0"],
    )
};

/// Micrometres, milliseconds, atomic mass units and nanokelvin.
pub const LAB_ATOM: UnitSystem = UnitSystem {
    m_u: Some(1.0),
    ..system(
        "lab-atom",
        [MU, 1e-6, 1e-3, 1e-9],
        ["um", "ms", "u um^2/ms^2", "u", "nK"],
        &[],
    )
};

/// The constants in units of these sizes. Those that are 1 by definition are put in afterwards, since a division rounds.
const fn system(
    name: &'static str,
    scale: [f64; 4],
    labels: [&'static str; 5],
    ones: &'static [&'static str],
) -> UnitSystem {
    let [kg, metre, second, kelvin] = scale;
    let action = kg * metre / second * metre;
    let [length, time, energy, mass, temperature] = labels;
    UnitSystem {
        name,
        hbar: HBAR / action,
        h: H / action,
        c: C * second / metre,
        m_e: ME / kg,
        length,
        time,
        energy,
        mass,
        k_b: KB * kelvin / (action / second),
        m_u: Some(MU / kg),
        temperature,
        ones,
        scale: Some(scale),
    }
}

/// ħ = c = k_B = 1, with energies in eV, keV, MeV, GeV or TeV.
pub fn relativistic(energy: &str) -> Result<UnitSystem> {
    macro_rules! of {
        ($unit:literal, $size:expr) => {
            (
                $size,
                concat!("relativistic ", $unit),
                [
                    concat!("hbar c/", $unit),
                    concat!("hbar/", $unit),
                    $unit,
                    concat!($unit, "/c^2"),
                    concat!($unit, "/k_B"),
                ],
            )
        };
    }
    let (size, name, labels) = match energy {
        "eV" => of!("eV", 1.0),
        "keV" => of!("keV", 1e3),
        "MeV" => of!("MeV", 1e6),
        "GeV" => of!("GeV", 1e9),
        "TeV" => of!("TeV", 1e12),
        _ => {
            return invalid(format!(
                "energy must be one of eV, keV, MeV, GeV, TeV, got {energy}"
            ))
        }
    };
    let joule = size * E;
    let scale = [joule / C / C, HBAR * C / joule, HBAR / joule, joule / KB];
    Ok(UnitSystem {
        hbar: 1.0,
        h: 2.0 * PI,
        c: 1.0,
        k_b: 1.0,
        ..system(name, scale, labels, &["hbar", "c", "k_B"])
    })
}

/// The sizes of a system's units, where they are settled.
pub fn sizes(base: &UnitSystem) -> Result<[f64; 4]> {
    match base.scale {
        Some(scale) => Ok(scale),
        None => invalid(format!(
            "the {} units leave the sizes of mass and length open; units.scaled(m, length, base) sets them",
            base.name
        )),
    }
}

/// Where ħ = k_B = 1 and a unit of mass is `kg`, one of length `metre`.
fn quantum(
    name: &'static str,
    kg: f64,
    metre: f64,
    labels: [&'static str; 5],
    ones: &'static [&'static str],
) -> UnitSystem {
    let second = kg * metre / HBAR * metre;
    UnitSystem {
        hbar: 1.0,
        h: 2.0 * PI,
        k_b: 1.0,
        ..system(name, [kg, metre, second, HBAR / second / KB], labels, ones)
    }
}

/// ħ = m = k_B = 1 for a particle of mass `m`, with this `length` as the unit of length. Both are in the units of `base`.
pub fn scaled(m: f64, length: f64, base: &UnitSystem) -> Result<UnitSystem> {
    positive(&[("m", m), ("length", length)])?;
    let [kg, metre, ..] = sizes(base)?;
    Ok(quantum(
        "scaled",
        m * kg,
        length * metre,
        [
            "length",
            "m length^2/hbar",
            "hbar^2/(m length^2)",
            "m",
            "hbar^2/(m length^2 k_B)",
        ],
        &["hbar", "m", "k_B"],
    ))
}

/// ħ = k = E_r = k_B = 1, with E_r = ħ²k²/2m, so the mass is ½. `m` and `k` are in the units of `base`.
pub fn recoil(m: f64, k: f64, base: &UnitSystem) -> Result<UnitSystem> {
    positive(&[("m", m), ("k", k)])?;
    let [kg, metre, ..] = sizes(base)?;
    Ok(quantum(
        "recoil",
        2.0 * m * kg,
        metre / k,
        ["1/k", "hbar/E_r", "E_r", "2 m", "E_r/k_B"],
        &["hbar", "k", "E_r", "k_B"],
    ))
}

/// Exponents of mass, length, time and temperature.
pub type Power = [f64; 4];

const QUANTITIES: [(&str, Power); 12] = [
    ("mass", [1.0, 0.0, 0.0, 0.0]),
    ("length", [0.0, 1.0, 0.0, 0.0]),
    ("time", [0.0, 0.0, 1.0, 0.0]),
    ("temperature", [0.0, 0.0, 0.0, 1.0]),
    ("energy", [1.0, 2.0, -2.0, 0.0]),
    ("momentum", [1.0, 1.0, -1.0, 0.0]),
    ("velocity", [0.0, 1.0, -1.0, 0.0]),
    ("acceleration", [0.0, 1.0, -2.0, 0.0]),
    ("force", [1.0, 1.0, -2.0, 0.0]),
    ("wavenumber", [0.0, -1.0, 0.0, 0.0]),
    ("frequency", [0.0, 0.0, -1.0, 0.0]),
    ("action", [1.0, 2.0, -1.0, 0.0]),
];

/// The exponents of a quantity that has a name.
pub fn quantity(name: &str) -> Result<Power> {
    match QUANTITIES.iter().find(|q| q.0 == name) {
        Some(q) => Ok(q.1),
        None => invalid(format!(
            "quantity must be one of {}, or four exponents, got {name}",
            QUANTITIES.map(|q| q.0).join(", ")
        )),
    }
}

fn unit(name: &str) -> Option<(f64, Power)> {
    let (size, of) = match name {
        "kg" => (1.0, "mass"),
        "g" => (1e-3, "mass"),
        "u" => (MU, "mass"),
        "m_e" => (ME, "mass"),
        "m" => (1.0, "length"),
        "angstrom" => (1e-10, "length"),
        "a0" => (A0, "length"),
        "s" => (1.0, "time"),
        "min" => (60.0, "time"),
        "Hz" => (1.0, "frequency"),
        "N" => (1.0, "force"),
        "J" => (1.0, "energy"),
        "eV" => (E, "energy"),
        "Eh" => (EH, "energy"),
        "K" => (1.0, "temperature"),
        "h" => (H, "action"),
        "hbar" => (HBAR, "action"),
        "c" => (C, "velocity"),
        "k_B" => return Some((KB, [1.0, 2.0, -2.0, -1.0])),
        _ => return None,
    };
    quantity(of).ok().map(|power| (size, power))
}

fn prefix(letter: char) -> Option<f64> {
    Some(match letter {
        'f' => 1e-15,
        'p' => 1e-12,
        'n' => 1e-9,
        'u' | '\u{b5}' | '\u{3bc}' => 1e-6,
        'm' => 1e-3,
        'c' => 1e-2,
        'k' => 1e3,
        'M' => 1e6,
        'G' => 1e9,
        'T' => 1e12,
        _ => return None,
    })
}

fn named(name: &str) -> Option<(f64, Power)> {
    unit(name).or_else(|| {
        let mut letters = name.chars();
        let factor = prefix(letters.next()?)?;
        let rest = letters.as_str();
        if !["g", "m", "s", "Hz", "N", "J", "eV", "K"].contains(&rest) {
            return None;
        }
        unit(rest).map(|(size, power)| (factor * size, power))
    })
}

/// `name` or `name^n`.
fn word(text: &str) -> Option<(f64, Power, i32)> {
    let (name, n) = match text.split_once('^') {
        None => (text, 1),
        Some((name, n)) => {
            let digits = n.strip_prefix('-').unwrap_or(n);
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            (name, n.parse().ok()?)
        }
    };
    named(name).map(|(size, power)| (size, power, n))
}

/// A unit written like "eV fs^2/nm^2": its size in SI units, and its exponents.
pub fn read(text: &str) -> Result<(f64, Power)> {
    let halves: Vec<Vec<&str>> = text
        .split('/')
        .map(|half| half.split_whitespace().collect())
        .collect();
    if halves.len() > 2 || halves.iter().any(|half| half.is_empty()) {
        return invalid(format!(
            "a unit is written like \"eV fs^2/nm^2\", with one / at most, got {text:?}"
        ));
    }
    let (mut size, mut power) = (1.0, [0.0; 4]);
    for (sign, half) in [1, -1].into_iter().zip(&halves) {
        for w in half.iter().filter(|w| **w != "1") {
            let Some((of, dims, n)) = word(w) else {
                return invalid(format!("unknown unit {w:?} in {text:?}"));
            };
            size *= of.powi(sign * n);
            for (p, d) in power.iter_mut().zip(dims) {
                *p += f64::from(sign * n) * d;
            }
        }
    }
    Ok((size, power))
}

/// The units a number is in: those of a system, or one that is written out.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Unit<'a> {
    System(&'a UnitSystem),
    Named(&'a str),
}

impl Unit<'_> {
    fn size(&self, power: &Power) -> Result<f64> {
        match self {
            Unit::System(of) => Ok(sizes(of)?
                .iter()
                .zip(power)
                .map(|(s, p)| s.powf(*p))
                .product()),
            Unit::Named(text) => {
                let (size, has) = read(text)?;
                if has != *power {
                    let name = QUANTITIES.iter().find(|q| q.1 == *power);
                    return invalid(format!(
                        "{text:?} is not a unit of {}",
                        name.map_or(format!("{power:?}"), |q| q.0.to_string())
                    ));
                }
                Ok(size)
            }
        }
    }
}

/// What a number in the units of `source` is multiplied by to be in those of `target`. [`quantity`] gives the exponents by name.
pub fn factor(power: &Power, source: Unit, target: Unit) -> Result<f64> {
    if power.iter().any(|p| !p.is_finite()) {
        return invalid(
            "a quantity is a name or the exponents of mass, length, time and temperature",
        );
    }
    Ok(source.size(power)? / target.size(power)?)
}

pub fn by_name(name: &str) -> Option<UnitSystem> {
    match name {
        "NATURAL" => Some(NATURAL),
        "SI" => Some(SI),
        "EV_NM_FS" => Some(EV_NM_FS),
        "ATOMIC" => Some(ATOMIC),
        "LAB_ATOM" => Some(LAB_ATOM),
        _ => None,
    }
}
