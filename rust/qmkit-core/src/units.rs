//! Unit systems: bundles of constants to pass into constructors (CODATA 2022; h, c and e are exact).

use std::f64::consts::PI;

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
}

const H: f64 = 6.62607015e-34;
const C: f64 = 299792458.0;
const E: f64 = 1.602176634e-19;
const ME: f64 = 9.1093837139e-31;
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
};

pub fn by_name(name: &str) -> Option<UnitSystem> {
    match name {
        "NATURAL" => Some(NATURAL),
        "SI" => Some(SI),
        "EV_NM_FS" => Some(EV_NM_FS),
        _ => None,
    }
}
