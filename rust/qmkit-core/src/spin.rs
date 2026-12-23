//! A spin of any size: turning it, squeezing it, and its picture on a sphere (spec/api.md, `spin`).

use crate::{invalid, Result, C64};

/// The largest 2j.
pub const MOST: i64 = 400;

fn twice(j: f64) -> Result<usize> {
    let n = 2.0 * j;
    if !(n.fract() == 0.0 && (0.0..=MOST as f64).contains(&n)) {
        return invalid(format!(
            "j must be 0, 1/2, 1, … up to {}, got {j}",
            MOST / 2
        ));
    }
    Ok(n as usize)
}

/// The matrix for k halves from that for one less: a spin of k halves is k spins of one half, symmetrised, and this adds one more.
pub(crate) fn grow(d: &[f64], k: usize, c: f64, s: f64) -> Vec<f64> {
    let up = |i: usize| ((k - i) as f64).sqrt(); // √(j + m), where a parent has this half up
    let down = |i: usize| ((i + 1) as f64).sqrt(); // √(j − m), where it has it down
    let mut new = vec![0.0; (k + 1) * (k + 1)];
    for a in 0..k {
        for b in 0..k {
            let v = d[a * k + b] / k as f64;
            new[a * (k + 1) + b] += c * up(a) * up(b) * v;
            new[(a + 1) * (k + 1) + b] += s * down(a) * up(b) * v;
            new[a * (k + 1) + b + 1] -= s * up(a) * down(b) * v;
            new[(a + 1) * (k + 1) + b + 1] += c * down(a) * down(b) * v;
        }
    }
    new
}

/// Row by row from m′ = j down, and along each row from m = j down.
pub fn rotation(j: f64, angle: f64) -> Result<Vec<f64>> {
    let (s, c) = (angle / 2.0).sin_cos();
    Ok((1..=twice(j)?).fold(vec![1.0], |d, k| grow(&d, k, c, s)))
}

pub fn kernel(j: f64) -> Result<Vec<f64>> {
    let n = twice(j)?;
    let size = (n + 1) as f64;
    let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(x, y)| x * y).sum::<f64>();
    let mut p = vec![vec![1.0 / size.sqrt(); n + 1]];
    let mut out = vec![1.0 / size; n + 1];
    // The polynomials in m that are orthonormal over its values, each made from the one before and cleaned twice.
    for k in 1..=n {
        let mut v: Vec<f64> = p[k - 1]
            .iter()
            .enumerate()
            .map(|(i, x)| x * (n as f64 / 2.0 - i as f64))
            .collect();
        for _ in 0..2 {
            for q in &p {
                let along = dot(q, &v);
                v.iter_mut().zip(q).for_each(|(x, y)| *x -= along * y);
            }
        }
        let norm = dot(&v, &v).sqrt();
        let weight = ((2 * k + 1) as f64 / size).sqrt();
        for (x, o) in v.iter_mut().zip(&mut out) {
            *x /= norm;
            *o += weight * *x;
        }
        p.push(v);
    }
    Ok(out)
}

fn count(n: i64) -> Result<i32> {
    if !(2..=1000).contains(&n) {
        return invalid(format!("n must be a whole number from 2 to 1000, got {n}"));
    }
    Ok(n as i32)
}

pub fn twisted(n: i64, angle: f64) -> Result<Vec<C64>> {
    let n = count(n)?;
    let mut size = 2f64.powf(-n as f64 / 2.0);
    Ok((0..=n)
        .map(|k| {
            let m = n as f64 / 2.0 - k as f64;
            let v = C64::from_polar(size, -angle * m * m);
            size *= ((n - k) as f64 / (k + 1) as f64).sqrt();
            v
        })
        .collect())
}

#[derive(Debug, Clone, Copy)]
pub struct Twist {
    pub mean: f64,
    pub least: f64,
    pub most: f64,
    pub tilt: f64,
    pub wineland: f64,
}

pub fn twist(n: i64, angle: f64) -> Result<Twist> {
    let n = count(n)?;
    let a = 1.0 - (2.0 * angle).cos().powi(n - 2);
    let b = 4.0 * angle.sin() * angle.cos().powi(n - 2);
    let root = a.hypot(b);
    let q = (n - 1) as f64 / 4.0;
    let mean = angle.cos().powi(n - 1);
    let square = mean * mean;
    // 1 + q(a − root), written so that nothing is lost where the two nearly cancel. For two spins it is 1 − |sin|, which vanishes along with the mean.
    let least = if n == 2 {
        square / (1.0 + angle.sin().abs())
    } else if a + root > 0.0 {
        1.0 - q * b * b / (a + root)
    } else {
        1.0
    };
    Ok(Twist {
        mean,
        least,
        most: 1.0 + q * (a + root),
        tilt: if root > 0.0 {
            b.atan2(a) / 2.0
        } else {
            std::f64::consts::FRAC_PI_4
        },
        wineland: if square > 0.0 {
            least / square
        } else {
            f64::INFINITY
        },
    })
}
