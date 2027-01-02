//! QMKit, Rust track: units, 1D grids and measure-aware transforms, the 1D teaching toolkit, 2D
//! evolution, and the physics behind the demo gallery (phase space, hydrogen, a driven qubit, a Bell test, a
//! quantum eraser, ghost imaging, paths, two-photon interference, quantum reference frames, a tilted lattice,
//! Grover's search, Shor's algorithm, a trapped-ion gate, the quantum Zeno effect, correlated atoms, large spins,
//! a condensate, a Fermi gas, teleportation and Bragg pulses), a flat quantum fluid, a free field, and small systems of any kind: Hermitian matrices, levels
//! that change in time, perturbation theory, density matrices with loss, continuous measurement and feedback, number states,
//! and bosons on a few sites.
//!
//! The API is specified in `spec/api.md` and the conventions in `spec/conventions.md`; this crate follows them
//! name for name, in `snake_case`. The WebAssembly binding (`qmkit-wasm`) and the Python binding (`qmkit-py`,
//! module `qmkit_rs`) both sit on this crate.
#![forbid(unsafe_code)]
// Comparisons are written `!(x > 0.0)` on purpose: unlike `x <= 0.0` they also reject a NaN.
#![allow(clippy::neg_cmp_op_on_partial_ord, clippy::nonminimal_bool)]

/// Runs the Rust in the guides, so that it stays right.
#[cfg(doctest)]
#[doc = include_str!("../../../docs/feedback.md")]
struct Guide;
#[cfg(doctest)]
#[doc = include_str!("../../../docs/quantum-fluid.md")]
struct FluidGuide;

pub mod bell;
pub mod bragg;
pub mod cavity;
pub mod condensate;
pub mod conventions;
pub mod cooling;
pub mod density;
pub mod eraser;
pub mod evolve1d;
pub mod evolve2d;
pub mod feedback;
pub mod fermi;
pub mod field;
pub mod fluid;
pub mod fock;
pub mod fourier;
pub mod frames;
pub mod ghost;
pub mod grid;
pub mod grid2d;
pub mod grover;
pub mod hbt;
pub mod hom;
pub mod hubbard;
pub mod hydrogen;
pub mod ions;
pub mod lattice;
pub mod levels;
pub mod lindblad;
pub mod matrix;
pub mod packets;
pub mod paths;
pub mod perturb;
pub mod phase_space;
pub mod qubit;
pub mod scatter;
pub mod shor;
pub mod solve1d;
pub mod solve2d;
pub mod spin;
pub mod superpose;
pub mod teleport;
pub mod uncertainty;
pub mod units;
pub mod wells;
pub mod zeno;

pub use grid::{Grid, GridKind, Moments};
pub use grid2d::{Grid2D, Moments2D};
pub use rustfft::num_complex::Complex64 as C64;

/// Every failure is invalid input; the message says which.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(pub String);

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;

pub(crate) fn invalid<T>(msg: impl Into<String>) -> Result<T> {
    Err(Error(msg.into()))
}

/// Two neighbours of a recurrence, standing for `prev·e^power` and `now·e^power`, with their size moved into the power if it has strayed
/// far from 1. A state can be of ordinary size where its Gaussian or its factorials alone are 0 or infinite.
pub(crate) fn tame(prev: f64, now: f64, power: f64) -> (f64, f64, f64) {
    let size = prev.abs().max(now.abs());
    if size > 1e100 || (size < 1e-100 && size > 0.0) {
        (prev / size, now / size, power + size.ln())
    } else {
        (prev, now, power)
    }
}

/// now·e^power, in two halves because e^power may underflow where the product does not.
pub(crate) fn whole(now: f64, power: f64) -> f64 {
    let half = (power / 2.0).exp();
    now * half * half
}

/// Short products of finite, non-negative factors. Keep powers of two separate
/// until after division and the optional square root, even for subnormal inputs.
pub(crate) fn scaled_product(top: &[f64], bottom: &[f64], root: bool) -> f64 {
    if top.contains(&0.0) {
        return 0.0;
    }
    let (mut value, mut power): (f64, i32) = (1.0, 0);
    for (factors, divide) in [(top, false), (bottom, true)] {
        for &x in factors {
            let e = ((x.to_bits() >> 52) as i32 - 1023).max(-1022);
            let f = x / 2.0_f64.powi(e);
            value = if divide { value / f } else { value * f };
            power += if divide { -e } else { e };
        }
    }
    if root {
        if power % 2 != 0 {
            value *= 2.0;
            power -= 1;
        }
        value = value.sqrt();
        power /= 2;
    }
    // Apply the normal part last so rounding to a subnormal happens just once.
    let e = power.clamp(-1022, 1023);
    value * 2.0_f64.powi(power - e) * 2.0_f64.powi(e)
}

pub(crate) fn positive(pairs: &[(&str, f64)]) -> Result<()> {
    for (name, v) in pairs {
        // `!(v > 0)` also rejects NaN.
        if !(*v > 0.0) {
            return invalid(format!("{name} must be positive, got {v}"));
        }
    }
    Ok(())
}

pub(crate) fn positive_int(name: &str, v: i64) -> Result<()> {
    if v < 1 {
        return invalid(format!("{name} must be a positive integer, got {v}"));
    }
    Ok(())
}

pub(crate) fn count_of(name: &str, v: i64, least: i64, most: i64) -> Result<()> {
    if v < least || v > most {
        let to = if most == i64::MAX {
            String::new()
        } else {
            format!(" to {most}")
        };
        return invalid(format!(
            "{name} must be a whole number from {least}{to}, got {v}"
        ));
    }
    Ok(())
}

/// Root of an increasing function on (lo, hi) with f(lo) < 0 < f(hi), bisected to the last bit.
pub(crate) fn bisect(f: impl Fn(f64) -> f64, mut lo: f64, mut hi: f64) -> f64 {
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        if mid <= lo || mid >= hi {
            break;
        }
        if f(mid) < 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}
