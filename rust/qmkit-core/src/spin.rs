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

/// The matrices of J_x, J_y and J_z, row by row.
pub fn matrices(j: f64) -> Result<[Vec<C64>; 3]> {
    let n = twice(j)?;
    let mut out = [(); 3].map(|_| vec![C64::new(0.0, 0.0); (n + 1) * (n + 1)]);
    for i in 0..=n {
        out[2][i * (n + 2)] = C64::new(n as f64 / 2.0 - i as f64, 0.0);
        if i < n {
            let (above, below) = (i * (n + 2) + 1, i * (n + 2) + n + 1);
            let beside = (((i + 1) * (n - i)) as f64).sqrt() / 2.0; // half of √(j(j+1) − m(m+1))
            out[0][above] = C64::new(beside, 0.0);
            out[0][below] = C64::new(beside, 0.0);
            out[1][above] = C64::new(0.0, -beside);
            out[1][below] = C64::new(0.0, beside);
        }
    }
    Ok(out)
}

/// Row by row from m′ = j down, and along each row from m = j down.
pub fn rotation(j: f64, angle: f64) -> Result<Vec<f64>> {
    let (s, c) = (angle / 2.0).sin_cos();
    Ok((1..=twice(j)?).fold(vec![1.0], |d, k| grow(&d, k, c, s)))
}

pub fn kernel(j: f64, s: f64) -> Result<Vec<f64>> {
    let n = twice(j)?;
    if !(-1.0..=1.0).contains(&s) {
        return invalid(format!("s must lie from -1 to 1, got {s}"));
    }
    let half = n / 2 + 1; // from the top down to the middle; the rest follows by symmetry
    let mut out = vec![0.0; n + 1];
    let mut t = vec![0.0; half];
    let mut share = 1.0f64; // ⟨j j; k 0 | j j⟩, how much of its k-th multipole a sharp arrow has
    for k in 0..=n {
        // The k-th multipole along the axis, from its own difference equation in m. From the top inwards it loses no digits.
        let size = ((2 * k + 1) as f64 / (n + 1) as f64).sqrt();
        t[0] = share * size;
        for i in 0..half - 1 {
            let (down, back) = (((n - i) * (i + 1)) as f64, (i * (n - i + 1)) as f64);
            let before = if i > 0 { back * t[i - 1] } else { 0.0 };
            t[i + 1] = ((down + back - (k * (k + 1)) as f64) * t[i] - before) / down;
        }
        let weight = size * share.powf(-s);
        for (i, v) in t.iter().enumerate() {
            out[i] += weight * v;
            if n - i >= half {
                out[n - i] += if k % 2 == 1 { -weight } else { weight } * v;
            }
        }
        share *= ((n - k) as f64 / (n + k + 2) as f64).sqrt();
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

/// n, for a state of n + 1 numbers.
fn places(state: &[C64]) -> Result<usize> {
    if !(2..=1001).contains(&state.len()) {
        return invalid(format!(
            "a state is a list of 2 to 1001 numbers, got {}",
            state.len()
        ));
    }
    Ok(state.len() - 1)
}

/// What J₊ makes of the state k + 1 places from the top.
fn raise(n: usize, k: usize) -> f64 {
    (((k + 1) * (n - k)) as f64).sqrt()
}

fn length(z: &[C64]) -> f64 {
    z.iter().map(|v| v.norm_sqr()).sum::<f64>().sqrt()
}

/// The state after `e^{−iHt}` with `H = Σ field_a J_a + Σ twist_ab J_a J_b`.
pub fn evolve(state: &[C64], t: f64, field: [f64; 3], twist: [[f64; 3]; 3]) -> Result<Vec<C64>> {
    let n = places(state)?;
    let sound = |v: &f64| v.is_finite();
    if !(t.is_finite() && field.iter().all(sound) && twist.iter().flatten().all(sound)) {
        return invalid(
            "field is three finite numbers, twist three rows of three, and t a finite time",
        );
    }
    if twist[0][1] != twist[1][0] || twist[0][2] != twist[2][0] || twist[1][2] != twist[2][1] {
        return invalid("twist must be symmetric");
    }
    let m = |k: usize| n as f64 / 2.0 - k as f64;
    // H joins a state to its next two neighbours at most.
    let square = n as f64 / 2.0 * (n as f64 / 2.0 + 1.0);
    let mut flat: Vec<f64> = (0..=n)
        .map(|k| {
            let z = m(k) * m(k);
            twist[2][2] * z + (twist[0][0] + twist[1][1]) / 2.0 * (square - z) + field[2] * m(k)
        })
        .collect();
    let one: Vec<C64> = (0..n)
        .map(|k| {
            let pair = 2.0 * m(k) - 1.0;
            C64::new(
                field[0] + twist[0][2] * pair,
                -field[1] - twist[1][2] * pair,
            ) * (raise(n, k) / 2.0)
        })
        .collect();
    let two: Vec<C64> = (0..n - 1)
        .map(|k| {
            C64::new(twist[0][0] - twist[1][1], -2.0 * twist[0][1])
                * (raise(n, k) * raise(n, k + 1) / 4.0)
        })
        .collect();
    let (low, high) = flat
        .iter()
        .fold((f64::INFINITY, f64::NEG_INFINITY), |(a, b), &v| {
            (a.min(v), b.max(v))
        });
    let middle = (low + high) / 2.0;
    flat.iter_mut().for_each(|v| *v -= middle);
    let mut reach: Vec<f64> = flat.iter().map(|v| v.abs()).collect();
    for (step, line) in [(1, &one), (2, &two)] {
        for (k, v) in line.iter().enumerate() {
            reach[k] += v.norm();
            reach[k + step] += v.norm();
        }
    }
    let phase = reach.iter().fold(0.0f64, |a, &v| a.max(v)) * t.abs();
    // Written so that a phase that is not a number is refused as well.
    if !matches!(phase.partial_cmp(&1e5), Some(o) if o.is_le()) {
        return invalid("t is too long: over 100000 radians for the fastest part of the state");
    }
    let steps = (phase / 2.0).ceil().max(1.0) as usize;
    let dt = t / steps as f64;
    let mut psi = state.to_vec();
    let mut next = vec![C64::new(0.0, 0.0); n + 1];
    for _ in 0..steps {
        let mut term = psi.clone();
        let whole = length(&psi);
        for order in 1..60 {
            for k in 0..=n {
                let mut v = term[k] * flat[k];
                if k < n {
                    v += one[k] * term[k + 1];
                }
                if k > 0 {
                    v += one[k - 1].conj() * term[k - 1];
                }
                if k + 1 < n {
                    v += two[k] * term[k + 2];
                }
                if k > 1 {
                    v += two[k - 2].conj() * term[k - 2];
                }
                next[k] = v * C64::new(0.0, -dt / order as f64);
            }
            std::mem::swap(&mut term, &mut next);
            psi.iter_mut().zip(&term).for_each(|(a, b)| *a += b);
            if length(&term) <= 1e-17 * whole {
                break;
            }
        }
    }
    let turn = C64::from_polar(1.0, -middle * t);
    Ok(psi.into_iter().map(|v| v * turn).collect())
}

#[derive(Debug, Clone, Copy)]
pub struct Moments {
    /// ⟨J⟩ over j.
    pub arrow: [f64; 3],
    /// The covariances of J_x, J_y and J_z over n/4.
    pub spread: [[f64; 3]; 3],
}

pub fn moments(state: &[C64]) -> Result<Moments> {
    let n = places(state)?;
    let size = length(state);
    if !(size > 0.0 && size.is_finite()) {
        return invalid("the zero state has no moments");
    }
    let psi: Vec<C64> = state.iter().map(|v| v / size).collect();
    let mut turned = [psi.clone(), psi.clone(), psi.clone()];
    for k in 0..=n {
        let zero = C64::new(0.0, 0.0);
        let up = if k < n {
            psi[k + 1] * raise(n, k)
        } else {
            zero
        };
        let down = if k > 0 {
            psi[k - 1] * raise(n, k - 1)
        } else {
            zero
        };
        turned[0][k] = (up + down) / 2.0;
        turned[1][k] = (up - down) * C64::new(0.0, -0.5);
        turned[2][k] = psi[k] * (n as f64 / 2.0 - k as f64);
    }
    let dot = |a: &[C64], b: &[C64]| a.iter().zip(b).map(|(x, y)| (x.conj() * y).re).sum::<f64>();
    // What is left of J ψ across ψ: its products are the covariances, with nothing large to cancel.
    let mut arrow = [0.0; 3];
    for (a, v) in arrow.iter_mut().zip(turned.iter_mut()) {
        *a = dot(&psi, v);
        v.iter_mut().zip(&psi).for_each(|(x, p)| *x -= p * *a);
        *a /= n as f64 / 2.0;
    }
    let mut spread = [[0.0; 3]; 3];
    for (a, row) in spread.iter_mut().enumerate() {
        for (b, v) in row.iter_mut().enumerate() {
            *v = dot(&turned[a.min(b)], &turned[a.max(b)]) / (n as f64 / 4.0);
        }
    }
    Ok(Moments { arrow, spread })
}

/// The largest eigenvalue of a symmetric matrix, by turning it in one plane after the other until it is diagonal.
fn largest(mut v: [[f64; 3]; 3]) -> f64 {
    for turn in 0..24 {
        let (p, q) = [(0, 1), (0, 2), (1, 2)][turn % 3];
        if v[p][q] == 0.0 {
            continue;
        }
        let (s, c) = ((2.0 * v[p][q]).atan2(v[p][p] - v[q][q]) / 2.0).sin_cos();
        for row in v.iter_mut() {
            (row[p], row[q]) = (c * row[p] + s * row[q], c * row[q] - s * row[p]);
        }
        let (a, b) = (v[p], v[q]);
        for i in 0..3 {
            v[p][i] = c * a[i] + s * b[i];
            v[q][i] = c * b[i] - s * a[i];
        }
    }
    v[0][0].max(v[1][1]).max(v[2][2])
}

#[derive(Debug, Clone, Copy)]
pub struct Squeezing {
    pub mean: f64,
    pub least: f64,
    pub most: f64,
    pub tilt: f64,
    pub wineland: f64,
    pub fisher: f64,
}

pub fn squeezing(state: &[C64]) -> Result<Squeezing> {
    let Moments { arrow, spread } = moments(state)?;
    let mean = arrow.iter().map(|v| v * v).sum::<f64>().sqrt();
    let u = if mean > 1e-9 {
        arrow.map(|v| v / mean)
    } else {
        [1.0, 0.0, 0.0]
    };
    let round = u[0].hypot(u[1]);
    let p = if round > 1e-9 {
        [-u[1] / round, u[0] / round, 0.0]
    } else {
        [0.0, 1.0, 0.0]
    };
    let q = [
        u[1] * p[2] - u[2] * p[1],
        u[2] * p[0] - u[0] * p[2],
        u[0] * p[1] - u[1] * p[0],
    ];
    let dot = |a: &[f64; 3], b: &[f64; 3]| a.iter().zip(b).map(|(x, y)| x * y).sum::<f64>();
    let along = |a: &[f64; 3], b: &[f64; 3]| dot(a, &spread.map(|row| dot(&row, b)));
    let (pp, qq, pq) = (along(&p, &p), along(&q, &q), along(&p, &q));
    let root = ((pp - qq) / 2.0).hypot(pq);
    let least = ((pp + qq) / 2.0 - root).max(0.0);
    Ok(Squeezing {
        mean,
        least,
        most: (pp + qq) / 2.0 + root,
        tilt: (2.0 * pq).atan2(pp - qq) / 2.0,
        wineland: if mean > 1e-9 {
            least / (mean * mean)
        } else {
            f64::INFINITY
        },
        fisher: largest(spread),
    })
}
