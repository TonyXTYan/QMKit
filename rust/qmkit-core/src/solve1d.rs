//! Numerical 1D eigenstates on a Dirichlet grid, and a condensate's ground state on a periodic one (spec/api.md, `solve1d`).
//!
//! `eigen` finds each eigenvalue by Sturm-count bisection and its vector by inverse iteration with a pivoting
//! tridiagonal solve, exactly as the JS track does, so the two agree to round-off.

use rustfft::FftPlanner;

use crate::grid::{Grid, GridKind};
use crate::{invalid, positive, positive_int, Result, C64};

fn check(grid: &Grid, v: &[f64]) -> Result<()> {
    if grid.kind != GridKind::Dirichlet {
        return invalid("solve1d needs a Dirichlet grid");
    }
    if v.len() != grid.n {
        return invalid(format!("V must have one value per grid point ({})", grid.n));
    }
    Ok(())
}

const TINY: f64 = 1e-300;

/// Eigenvalues below `lam` of the tridiagonal matrix with diagonal `d` and constant off-diagonal −t.
fn sturm_count(d: &[f64], t: f64, lam: f64) -> usize {
    let t2 = t * t;
    let mut count = 0;
    let mut q = d[0] - lam;
    let mut i = 0;
    loop {
        if q < 0.0 {
            count += 1;
        }
        i += 1;
        if i >= d.len() {
            break;
        }
        q = d[i] - lam - t2 / if q == 0.0 { TINY } else { q };
    }
    count
}

/// Solve a tridiagonal system with partial pivoting (LAPACK dgtsv); zero pivots become tiny, which is to be large enough for b / tiny to be squared.
fn solve_tridiagonal(dl: &mut [f64], d: &mut [f64], du: &mut [f64], b: &mut [f64], tiny: f64) {
    let n = d.len();
    if n > 1 {
        for i in 0..n - 1 {
            if d[i].abs() >= dl[i].abs() {
                if d[i] == 0.0 {
                    d[i] = tiny;
                }
                let fact = dl[i] / d[i];
                d[i + 1] -= fact * du[i];
                b[i + 1] -= fact * b[i];
                dl[i] = 0.0;
            } else {
                let fact = d[i] / dl[i];
                d[i] = dl[i];
                let temp = d[i + 1];
                d[i + 1] = du[i] - fact * temp;
                if i + 2 < n {
                    dl[i] = du[i + 1];
                    du[i + 1] = -fact * dl[i];
                }
                du[i] = temp;
                let tb = b[i];
                b[i] = b[i + 1];
                b[i + 1] = tb - fact * b[i + 1];
            }
        }
    }
    if d[n - 1] == 0.0 {
        d[n - 1] = tiny;
    }
    b[n - 1] /= d[n - 1];
    if n > 1 {
        b[n - 2] = (b[n - 2] - du[n - 2] * b[n - 1]) / d[n - 2];
    }
    for i in (0..n.saturating_sub(2)).rev() {
        b[i] = (b[i] - du[i] * b[i + 1] - dl[i] * b[i + 2]) / d[i];
    }
}

pub(crate) fn fix_sign(v: &mut [f64]) {
    let max = v.iter().fold(0.0f64, |a, x| a.max(x.abs()));
    if let Some(first) = v.iter().find(|x| x.abs() > 1e-6 * max) {
        if *first < 0.0 {
            v.iter_mut().for_each(|x| *x = -*x);
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Eigen {
    pub energies: Vec<f64>,
    pub states: Vec<Vec<f64>>,
}

/// The lowest `count` eigenpairs of the tridiagonal matrix with diagonal `d` and constant off-diagonal −t, with Σv²·step = 1.
pub(crate) fn lowest(d: &[f64], t: f64, count: usize, step: f64) -> Eigen {
    let n = d.len();
    let lo0 = d.iter().fold(f64::INFINITY, |a, x| a.min(x - 2.0 * t));
    let hi0 = d.iter().fold(f64::NEG_INFINITY, |a, x| a.max(x + 2.0 * t));
    let mut energies: Vec<f64> = Vec::with_capacity(count);
    let mut states: Vec<Vec<f64>> = Vec::with_capacity(count);
    let round = (f64::EPSILON * (hi0 - lo0)).max(TINY);
    for i in 0..count {
        // The (i+1)-th eigenvalue: the smallest lam with more than i eigenvalues below it.
        let mut lo = if i > 0 { energies[i - 1] } else { lo0 };
        let mut hi = hi0;
        for _ in 0..2000 {
            let mid = 0.5 * (lo + hi);
            if mid <= lo || mid >= hi {
                break;
            }
            if sturm_count(d, t, mid) > i {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        let lam = 0.5 * (lo + hi);
        energies.push(lam);
        // Inverse iteration from a fixed, non-symmetric start vector. Levels can be as close as rounding, in two wells with a high wall between
        // them for one, and then it leads to any mixture of their states. So each has a start of its own and is kept apart from those just below.
        let mut vec: Vec<f64> = (0..n)
            .map(|j| 1.0 + 0.5 * (1.7 * j as f64 + 0.3 + i as f64).sin())
            .collect();
        let near = (0..i)
            .find(|&k| lam - energies[k] < 1e-3 * (hi0 - lo0))
            .unwrap_or(i);
        for _ in 0..3 {
            let mut dl = vec![-t; n.saturating_sub(1)];
            let mut du = vec![-t; n.saturating_sub(1)];
            let mut dd: Vec<f64> = d.iter().map(|x| x - lam).collect();
            solve_tridiagonal(&mut dl, &mut dd, &mut du, &mut vec, round);
            // Twice, as one pass leaves rounding, which can be most of what is left.
            for u in states[near..].iter().chain(&states[near..]) {
                let along: f64 = u.iter().zip(&vec).map(|(a, b)| a * b * step).sum();
                vec.iter_mut().zip(u).for_each(|(x, a)| *x -= along * a);
            }
            let s: f64 = vec.iter().map(|x| x * x).sum();
            let inv = 1.0 / (s * step).sqrt();
            vec.iter_mut().for_each(|x| *x *= inv);
        }
        fix_sign(&mut vec);
        states.push(vec);
    }
    Eigen { energies, states }
}

/// Lowest `count` eigenpairs of −(ħ²/2m) d²/dx² + V with the three-point stencil.
pub fn eigen(v: &[f64], grid: &Grid, m: f64, hbar: f64, count: usize) -> Result<Eigen> {
    check(grid, v)?;
    positive(&[("m", m), ("hbar", hbar)])?;
    positive_int("count", count as i64)?;
    let n = grid.n;
    if count > n {
        return invalid("count is larger than the number of grid points");
    }
    let t = hbar * hbar / (2.0 * m * grid.dx * grid.dx);
    let d: Vec<f64> = v.iter().map(|x| x + 2.0 * t).collect();
    Ok(lowest(&d, t, count, grid.dx))
}

#[derive(Debug, Clone, PartialEq)]
pub struct Shot {
    pub psi: Vec<f64>,
    pub mismatch: f64,
}

/// Numerov from the left wall with ψ = 0 and unit slope; V at the walls is taken as its nearest interior value.
pub fn shoot(v: &[f64], grid: &Grid, e: f64, m: f64, hbar: f64) -> Result<Shot> {
    check(grid, v)?;
    positive(&[("m", m), ("hbar", hbar)])?;
    let n = grid.n;
    let h2 = grid.dx * grid.dx / 12.0;
    let g = |j: usize| 2.0 * m * (v[j.saturating_sub(1).min(n - 1)] - e) / (hbar * hbar);
    let mut psi = vec![0.0; n + 2];
    psi[1] = grid.dx;
    for j in 1..=n {
        psi[j + 1] = (2.0 * (1.0 + 5.0 * h2 * g(j)) * psi[j] - (1.0 - h2 * g(j - 1)) * psi[j - 1])
            / (1.0 - h2 * g(j + 1));
    }
    Ok(Shot {
        mismatch: psi[n + 1],
        psi: psi[1..=n].to_vec(),
    })
}

/// Solves with the matrix that has `d` on its diagonal and −t beside it and in the two corners, if it is positive.
struct Ring {
    pivot: Vec<f64>,
    side: Vec<f64>,
    end: Vec<f64>,
}

impl Ring {
    fn new(d: &[f64], t: f64) -> Option<Ring> {
        let n = d.len();
        let (mut pivot, mut side, mut end) = (vec![0.0; n], vec![0.0; n], vec![0.0; n]);
        let (mut now, mut corner, mut last) = (d[0], -t, d[n - 1]);
        for i in 0..n - 1 {
            if i == n - 2 {
                corner -= t;
            }
            if !(now > 0.0) {
                return None;
            }
            pivot[i] = now;
            side[i] = if i < n - 2 { -t / now } else { 0.0 };
            end[i] = corner / now;
            last -= corner * corner / now;
            now = d[i + 1] + t * side[i];
            corner = t * end[i];
        }
        pivot[n - 1] = last;
        (last > 0.0).then_some(Ring { pivot, side, end })
    }

    fn solve(&self, b: &[f64]) -> Vec<f64> {
        let n = b.len();
        let mut x = b.to_vec();
        for i in 0..n - 1 {
            x[i + 1] -= self.side[i] * x[i];
            x[n - 1] -= self.end[i] * x[i];
        }
        x.iter_mut().zip(&self.pivot).for_each(|(x, p)| *x /= p);
        for i in (0..n - 1).rev() {
            x[i] -= self.side[i] * x[i + 1] + self.end[i] * x[n - 1];
        }
        x
    }
}

/// The energy still to be gained, as a share of all there is, at which the search ends.
const FLOOR: f64 = 1e-26;

#[derive(Debug, Clone, PartialEq)]
pub struct Condensate {
    pub psi: Vec<f64>,
    pub mu: f64,
    pub energy: f64,
    pub kinetic: f64,
    pub potential: f64,
    pub interaction: f64,
}

/// a + by·b
fn plus(a: &[f64], by: f64, b: &[f64]) -> Vec<f64> {
    a.iter().zip(b).map(|(x, y)| x + by * y).collect()
}

fn scaled(a: &[f64], by: f64) -> Vec<f64> {
    a.iter().map(|x| x * by).collect()
}

/// The state of least energy with g|ψ|² added to V: conjugate gradients on the unit sphere, each step led by the energy's own curvature.
pub fn condensate(v: &[f64], grid: &Grid, g: f64, m: f64, hbar: f64) -> Result<Condensate> {
    if grid.kind != GridKind::Periodic {
        return invalid("condensate needs a periodic grid");
    }
    let (n, dx) = (grid.n, grid.dx);
    if n < 4 {
        return invalid("condensate needs at least 4 points");
    }
    if v.len() != n || !v.iter().all(|x| x.is_finite()) {
        return invalid(format!("V must have one finite value per grid point ({n})"));
    }
    positive(&[("m", m), ("hbar", hbar)])?;
    if !g.is_finite() {
        return invalid(format!("g must be finite, got {g}"));
    }
    let length = n as f64 * dx;
    let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(x, y)| x * y).sum::<f64>() * dx;
    let unit = |f: &[f64]| scaled(f, 1.0 / dot(f, f).sqrt());
    let low = v.iter().fold(f64::INFINITY, |a, &b| a.min(b));
    let w: Vec<f64> = v.iter().map(|x| x - low).collect();
    let unit_cost = hbar * hbar / (2.0 * m);
    let cost: Vec<f64> = (0..n)
        .map(|j| {
            if j < n - n / 2 {
                j as f64
            } else {
                j as f64 - n as f64
            }
        })
        .map(|s| unit_cost * (s * 2.0 * std::f64::consts::PI / length).powi(2) / n as f64)
        .collect();
    let mut planner = FftPlanner::new();
    let (fwd, inv) = (planner.plan_fft_forward(n), planner.plan_fft_inverse(n));
    // The energy without g of two real functions at once, as the two halves of a complex one.
    let act = |a: &[f64], b: &[f64]| -> (Vec<f64>, Vec<f64>) {
        let mut z: Vec<C64> = a.iter().zip(b).map(|(&x, &y)| C64::new(x, y)).collect();
        fwd.process(&mut z);
        z.iter_mut().zip(&cost).for_each(|(z, c)| *z *= c);
        inv.process(&mut z);
        (
            (0..n).map(|i| z[i].re + w[i] * a[i]).collect(),
            (0..n).map(|i| z[i].im + w[i] * b[i]).collect(),
        )
    };
    // The three-point stencil stands in for the kinetic energy where an equation has to be solved: that is quick, and it need not be exact.
    let t = unit_cost / (dx * dx);
    let smallest = unit_cost / (length * length);
    let lost = || invalid("no state of least energy was found");
    // The start is what an even push everywhere makes of the empty system: it is large where a particle likes to be.
    let Some(open) = Ring::new(&plus(&w, 1.0, &vec![2.0 * t + smallest; n]), t) else {
        return lost();
    };
    let mut psi = open.solve(&vec![1.0; n]);
    if g < 0.0 {
        // Drawn together at one place, or an even spread would never break up.
        let lowest = (0..n)
            .filter(|&i| w[i] == 0.0)
            .min_by_key(|&i| i.abs_diff(n / 2))
            .unwrap_or(n / 2);
        for (p, x) in psi.iter_mut().zip(&grid.x) {
            let far = (x - grid.x[lowest]).abs();
            let near = far.min(length - far);
            // The first factor breaks a tie also where g is tiny.
            *p *= (1.0 - near / (4.0 * length)) / (-g / (4.0 * unit_cost) * near).min(300.0).cosh();
        }
    }
    psi = unit(&psi.iter().map(|x| x.abs()).collect::<Vec<_>>());
    let (mut h, _) = act(&psi, &psi);
    let mut before: Option<(Vec<f64>, f64, Vec<f64>)> = None;
    let (mut least, mut waited) = (f64::INFINITY, 0);
    loop {
        let rho: Vec<f64> = psi.iter().map(|x| x * x).collect();
        let (a, q0) = (dot(&psi, &h), dot(&rho, &rho));
        let mu = a + g * q0;
        let mut r: Vec<f64> = (0..n).map(|i| h[i] + (g * rho[i] - mu) * psi[i]).collect();
        r = plus(&r, -dot(&psi, &r), &psi);
        let scale = smallest + a + g.abs() * q0;
        let mut shift = dot(&r, &r).sqrt().max(1e-12 * scale);
        if !shift.is_finite() {
            return lost();
        }
        let near = loop {
            let d: Vec<f64> = (0..n)
                .map(|i| w[i] + 2.0 * t + if g > 0.0 { 3.0 * g } else { g } * rho[i] - mu + shift)
                .collect();
            if let Some(it) = Ring::new(&d, t) {
                break it;
            }
            shift *= 4.0;
        };
        let y = near.solve(&psi);
        let mut z = near.solve(&r);
        z = plus(&z, -dot(&psi, &z) / dot(&psi, &y), &y);
        z = plus(&z, -dot(&psi, &z), &psi);
        let gain = dot(&r, &z);
        waited = if gain < least / 2.0 { 0 } else { waited + 1 };
        least = least.min(gain);
        if gain <= FLOOR * scale || (waited >= 20 && gain <= 1e-16 * scale) {
            break;
        }
        if waited >= 500 {
            return lost();
        }
        let mut d = scaled(&z, -1.0);
        if let Some((old, was, way)) = &before {
            let more = ((gain - dot(old, &z)) / was).max(0.0);
            d = plus(&d, more, way);
            d = plus(&d, -dot(&psi, &d), &psi);
            if dot(&d, &r) >= 0.0 {
                d = scaled(&z, -1.0);
            }
        }
        let u = unit(&d);
        // The energy along the great circle ψ cos θ + u sin θ, and the lowest place on it.
        let (hu, hpsi) = act(&u, &psi);
        let (e, slope0) = (dot(&u, &hu), dot(&u, &r));
        let mut q = [0.0; 4];
        for (p, u) in psi.iter().zip(&u) {
            q[0] += p * p * p * u * dx;
            q[1] += p * p * u * u * dx;
            q[2] += p * u * u * u * dx;
            q[3] += u * u * u * u * dx;
        }
        let slope = |angle: f64| {
            let (s, c) = angle.sin_cos();
            let (cc, ss) = (c * c, s * s);
            let many = q[0] * ss * (1.0 - 4.0 * cc)
                + c * s * (3.0 * q[1] * (cc - ss) - q0 * cc + q[3] * ss)
                + q[2] * ss * (3.0 * cc - ss);
            (e - a) * c * s + slope0 * (cc - ss) + g * many
        };
        let bend = e - a + g * (3.0 * q[1] - q0);
        let (mut lo, mut hi) = (0.0, 0.1);
        if bend > 0.0 {
            hi = (-2.0 * slope0 / bend).min(1.0);
        }
        while slope(hi) < 0.0 && hi < std::f64::consts::PI {
            (lo, hi) = (hi, 2.0 * hi);
        }
        let angle = crate::bisect(slope, lo, hi);
        let (s, c) = angle.sin_cos();
        psi = plus(&scaled(&psi, c), s, &u);
        let by = 1.0 / dot(&psi, &psi).sqrt();
        psi = scaled(&psi, by);
        h = scaled(&plus(&scaled(&hpsi, c), s, &hu), by);
        before = Some((r, gain, d));
    }
    if psi.iter().sum::<f64>() < 0.0 {
        psi = scaled(&psi, -1.0);
    }
    let rho: Vec<f64> = psi.iter().map(|x| x * x).collect();
    let (h, _) = act(&psi, &psi);
    let kinetic = dot(&psi, &h) - dot(&w, &rho);
    let (potential, interaction) = (dot(v, &rho), g / 2.0 * dot(&rho, &rho));
    Ok(Condensate {
        psi,
        mu: kinetic + potential + 2.0 * interaction,
        energy: kinetic + potential + interaction,
        kinetic,
        potential,
        interaction,
    })
}
