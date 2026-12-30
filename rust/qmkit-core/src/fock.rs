//! Number states: counting quanta in one mode or several (spec/api.md, `fock`). Matrices are row by row.

use std::f64::consts::FRAC_PI_2;

use crate::matrix::{kron, state};
use crate::spin::{grow, MOST};
use crate::{count_of, invalid, tame, whole, Result, C64};

/// The most fermion modes, which make 256 states.
pub const MODES: i64 = 8;

fn real(x: f64) -> C64 {
    C64::new(x, 0.0)
}

/// Symmetrised beat weight and the product of Wigner intensities of two distinct modes.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BeatWeight {
    pub weight: f64,
    pub intensity: f64,
    /// Keep the ordering correction even when it is too small to affect the rounded intensity.
    pub offset: f64,
}

/// Use the joint number moment ⟨Na Nb⟩, including any correlation between the modes.
pub fn beat_weight(mean_a: f64, mean_b: f64, joint: f64) -> Result<BeatWeight> {
    if ![mean_a, mean_b, joint]
        .iter()
        .all(|x| x.is_finite() && *x >= 0.0)
    {
        return invalid("the number moments must be finite and non-negative");
    }
    if (mean_a == 0.0 || mean_b == 0.0) && joint != 0.0 {
        return invalid("an empty mode requires a zero joint moment");
    }
    // Halve small moments together to keep subnormals, large means apart to avoid overflow.
    let weight = if mean_a.max(mean_b).max(joint) < 1.0 {
        (2.0 * joint + (mean_a + mean_b)) / 2.0
    } else {
        joint + (mean_a / 2.0 + mean_b / 2.0)
    };
    if !weight.is_finite() {
        return invalid("the beat weight is outside the finite range");
    }
    let offset = 0.25;
    Ok(BeatWeight {
        weight,
        intensity: weight + offset,
        offset,
    })
}

pub fn lower(size: i64) -> Result<Vec<C64>> {
    count_of("size", size, 1, i64::MAX)?;
    let n = size as usize;
    let mut out = vec![real(0.0); n * n];
    for k in 1..n {
        out[(k - 1) * n + k] = real((k as f64).sqrt());
    }
    Ok(out)
}

/// `e^{−root²/2} rootⁿ/√n!` for n below `count`.
fn amplitudes(root: f64, count: usize) -> Vec<f64> {
    let (mut now, mut power) = (1.0, -root * root / 2.0);
    (1..=count)
        .map(|n| {
            let out = whole(now, power);
            (_, now, power) = tame(0.0, now * root / (n as f64).sqrt(), power);
            out
        })
        .collect()
}

pub fn poisson(mean: f64, n: &[i64]) -> Result<Vec<f64>> {
    if !(mean >= 0.0 && mean.is_finite()) {
        return invalid(format!("mean must not be negative, got {mean}"));
    }
    if let Some(v) = n.iter().find(|v| **v < 0) {
        return invalid(format!("n must be whole numbers from 0, got {v}"));
    }
    let most = n.iter().max().map_or(0, |v| *v as usize + 1);
    let sizes = amplitudes(mean.sqrt(), most);
    Ok(n.iter().map(|&v| sizes[v as usize].powi(2)).collect())
}

/// A state that did not fit its room, and the weight of what was cut off.
#[derive(Debug, Clone)]
pub struct Cut {
    pub psi: Vec<C64>,
    pub lost: f64,
}

pub fn coherent(alpha: C64, size: i64) -> Result<Cut> {
    count_of("size", size, 1, i64::MAX)?;
    let (mean, count) = (alpha.norm_sqr(), size as usize);
    if !mean.is_finite() {
        return invalid("alpha must be finite");
    }
    let sizes = amplitudes(alpha.norm(), count + 1);
    let mut lost = 0.0;
    if mean < size as f64 {
        // Term by term, so that a small share keeps its digits.
        let (mut term, mut n) = (sizes[count].powi(2), size as f64);
        while term > 1e-17 * lost {
            lost += term;
            n += 1.0;
            term *= mean / n;
        }
    } else {
        lost = (1.0 - sizes[..count].iter().map(|v| v * v).sum::<f64>()).max(0.0);
    }
    let angle = alpha.arg();
    let psi = (0..count)
        .map(|n| C64::from_polar(sizes[n], n as f64 * angle))
        .collect();
    Ok(Cut { psi, lost })
}

fn mode_sizes(sizes: &[i64]) -> Result<()> {
    if sizes.is_empty() {
        return invalid("sizes must name at least one mode");
    }
    sizes
        .iter()
        .try_for_each(|&s| count_of("sizes", s, 1, i64::MAX))
}

/// The lowering operator of each mode, on the states of all of them.
pub fn modes(sizes: &[i64]) -> Result<Vec<Vec<C64>>> {
    mode_sizes(sizes)?;
    let one = |sizes: &[i64]| -> Vec<C64> {
        let n = sizes.iter().product::<i64>() as usize;
        (0..n * n)
            .map(|q| real(f64::from(u8::from(q % (n + 1) == 0))))
            .collect()
    };
    (0..sizes.len())
        .map(|j| {
            kron(
                &kron(&one(&sizes[..j]), &lower(sizes[j])?)?,
                &one(&sizes[j + 1..]),
            )
        })
        .collect()
}

/// `e^{−iθ(a₁†a₂e^{iφ} + h.c.)}` on a state of two modes.
pub fn beam_splitter(psi: &[C64], sizes: &[i64], theta: f64, phase: f64) -> Result<Cut> {
    mode_sizes(sizes)?;
    let (first, second) = match *sizes {
        [a, b] if a.saturating_add(b) - 2 <= MOST => (a as usize, b as usize),
        _ => {
            return invalid(format!(
            "sizes must be those of two modes, for at most {MOST} quanta together, got {sizes:?}"
        ))
        }
    };
    state(psi, "psi", Some(first * second))?;
    let (s, c) = theta.sin_cos();
    let turn: Vec<C64> = (0..first + second)
        .map(|n| C64::from_polar(1.0, (phase + FRAC_PI_2) * n as f64))
        .collect();
    let mut out = vec![real(0.0); first * second];
    let (mut lost, mut d) = (0.0, vec![1.0]);
    // Two modes that hold `total` quanta are a spin total/2, with m half the difference, and the mixing turns it about an axis across z.
    for total in 0..first + second - 1 {
        if total > 0 {
            d = grow(&d, total, c, s);
        }
        let fits = |n: usize| n < second && total - n < first; // n counts the quanta in the second mode
        let part: Vec<(usize, C64)> = (0..=total)
            .filter(|&n| fits(n))
            .map(|n| (n, psi[(total - n) * second + n] * turn[n]))
            .collect();
        if part.iter().all(|(_, z)| z.norm_sqr() == 0.0) {
            continue;
        }
        for n in 0..=total {
            let row = &d[n * (total + 1)..];
            let mixed: C64 = part.iter().map(|&(from, z)| row[from] * z).sum();
            if fits(n) {
                out[(total - n) * second + n] = mixed * turn[n].conj();
            } else {
                lost += mixed.norm_sqr();
            }
        }
    }
    Ok(Cut { psi: out, lost })
}

/// The lowering operator of each fermion mode, with a minus for every fermion in a mode before it.
pub fn fermions(modes: i64) -> Result<Vec<Vec<C64>>> {
    count_of("modes", modes, 1, MODES)?;
    let size = 1usize << modes;
    Ok((0..modes)
        .map(|j| {
            let bit = 1usize << (modes - 1 - j);
            let mut out = vec![real(0.0); size * size];
            for from in (0..size).filter(|from| from & bit != 0) {
                let before = (from / (2 * bit)).count_ones();
                out[(from - bit) * size + from] = real(if before % 2 == 0 { 1.0 } else { -1.0 });
            }
            out
        })
        .collect())
}
