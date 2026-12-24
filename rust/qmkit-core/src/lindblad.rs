//! Small systems that lose, gain or dephase: the master equation, and single runs of it (spec/api.md, `lindblad`).
//!
//! Matrices are row by row, and the rates stand inside the jumps.

use crate::density::outer;
use crate::matrix::{dagger, hermitian, multiply, square, state, sum};
use crate::{invalid, positive, Result, C64};

/// The largest norm of a step's exponent: far enough to be quick, short enough that no digits cancel.
pub(crate) const REACH: f64 = 3.0;
/// The rate, over the fastest, that tells what stays from what goes.
const SLOW: f64 = 1e-10;
/// Three smaller ε, a tenth of each other, to count the steady states by, as shares of the first.
const LESS: [f64; 3] = [0.05, 0.005, 0.0005];
const ZERO: C64 = C64::new(0.0, 0.0);

fn weight(v: &[C64]) -> f64 {
    v.iter().map(|z| z.norm_sqr()).sum()
}

fn largest(v: &[C64]) -> f64 {
    v.iter()
        .fold(0.0, |m: f64, z| m.max(z.re.abs()).max(z.im.abs()))
}

/// The entries of a matrix that are not zero, for each row: column and value.
#[derive(Debug, Clone)]
pub(crate) struct Sparse(pub(crate) Vec<Vec<(usize, C64)>>);

impl Sparse {
    fn new(n: usize, a: &[C64]) -> Sparse {
        let entries = |row: &[C64]| {
            row.iter()
                .copied()
                .enumerate()
                .filter(|(_, z)| *z != ZERO)
                .collect()
        };
        Sparse(a.chunks_exact(n).map(entries).collect())
    }
    /// Adds S·v to `out`, for a `v` with so many columns.
    pub(crate) fn left(&self, v: &[C64], out: &mut [C64], columns: usize) {
        for (row, to) in self.0.iter().zip(out.chunks_exact_mut(columns)) {
            for &(k, x) in row {
                let from = &v[k * columns..(k + 1) * columns];
                to.iter_mut().zip(from).for_each(|(o, y)| *o += x * y);
            }
        }
    }
    /// Adds v·S† to `out`, both square.
    fn right(&self, v: &[C64], out: &mut [C64]) {
        let n = self.0.len();
        for (from, to) in v.chunks_exact(n).zip(out.chunks_exact_mut(n)) {
            for (o, row) in to.iter_mut().zip(&self.0) {
                *o += row.iter().map(|&(k, x)| from[k] * x.conj()).sum::<C64>();
            }
        }
    }
    /// For each column: row and value.
    fn columns(&self) -> Vec<Vec<(usize, C64)>> {
        let mut out = vec![Vec::new(); self.0.len()];
        for (i, row) in self.0.iter().enumerate() {
            row.iter().for_each(|&(j, x)| out[j].push((i, x)));
        }
        out
    }
}

/// The terms (t·act)^k v / k! until they no longer count, and their sum.
pub(crate) fn series(
    act: impl Fn(&[C64]) -> Vec<C64>,
    v: &[C64],
    t: f64,
) -> (Vec<Vec<C64>>, Vec<C64>) {
    let (mut terms, mut total) = (vec![v.to_vec()], v.to_vec());
    let (mut size, mut small) = (0.0f64, 0);
    // One term may vanish and the next not.
    while small < 2 {
        let mut next = act(&terms[terms.len() - 1]);
        let by = t / terms.len() as f64;
        for (z, o) in next.iter_mut().zip(&mut total) {
            *z *= by;
            *o += *z;
        }
        size = size.max(largest(&total));
        small = if largest(&next) <= 1e-17 * size {
            small + 1
        } else {
            0
        };
        terms.push(next);
    }
    (terms, total)
}

/// e^{t·act} on v, in steps short enough for the series. `size` is a bound on the norm of `act`.
fn along(act: impl Fn(&[C64]) -> Vec<C64>, size: f64, mut v: Vec<C64>, t: f64) -> Vec<C64> {
    let steps = (size * t.abs() / REACH).ceil() as u64;
    for _ in 0..steps {
        v = series(&act, &v, t / steps as f64).1;
    }
    v
}

/// The largest sum of a row's sizes, a bound on the norm.
fn widest(n: usize, a: &[C64]) -> f64 {
    a.chunks_exact(n)
        .map(|row| row.iter().map(|z| z.norm()).sum())
        .fold(0.0, f64::max)
}

/// `dρ/dt = Gρ + ρG† + Σ LρL†`, with `G = −iH/ħ − ½ΣL†L`.
#[derive(Debug, Clone)]
pub struct Generator {
    n: usize,
    g: Sparse,
    jumps: Vec<Sparse>,
    size: f64,
    /// The middle of H over ħ, which is taken out: it changes no density matrix, and this shortens the series.
    shift: f64,
}

impl Generator {
    pub fn new(h: &[C64], jumps: &[Vec<C64>], hbar: f64) -> Result<Self> {
        positive(&[("hbar", hbar)])?;
        let (n, mut h) = hermitian(h, "H")?;
        let mut loss = vec![ZERO; n * n];
        for l in jumps {
            square(l, "each jump", Some(n))?;
            loss.iter_mut()
                .zip(multiply(&dagger(l)?, l)?)
                .for_each(|(o, z)| *o += z);
        }
        let levels = || h.iter().step_by(n + 1).map(|z| z.re);
        let middle = (levels().fold(f64::INFINITY, f64::min)
            + levels().fold(f64::NEG_INFINITY, f64::max))
            / 2.0;
        h.iter_mut().step_by(n + 1).for_each(|z| z.re -= middle);
        let size = widest(n, &h) / hbar + widest(n, &loss) / 2.0;
        if !size.is_finite() {
            return invalid("H and the jumps are too large");
        }
        let g: Vec<C64> = h
            .iter()
            .zip(&loss)
            .map(|(h, k)| C64::new(h.im, -h.re) / hbar - k / 2.0)
            .collect();
        Ok(Generator {
            n,
            g: Sparse::new(n, &g),
            jumps: jumps.iter().map(|l| Sparse::new(n, l)).collect(),
            size,
            shift: middle / hbar,
        })
    }

    fn apply(&self, rho: &[C64]) -> Vec<C64> {
        let n = self.n;
        let mut out = vec![ZERO; n * n];
        self.g.left(rho, &mut out, n);
        self.g.right(rho, &mut out);
        for l in &self.jumps {
            let mut half = vec![ZERO; n * n];
            l.left(rho, &mut half, n);
            l.right(&half, &mut out);
        }
        out
    }

    /// The density matrix that a run starts from, given as one or as a state.
    fn start(&self, rho: &[C64]) -> Result<Vec<C64>> {
        if rho.len() == self.n && self.n > 1 {
            state(rho, "rho", None)?;
            return Ok(outer(rho));
        }
        square(rho, "rho", Some(self.n))?;
        Ok(rho.to_vec())
    }

    fn flow(&self, rho: Vec<C64>, t: f64) -> Vec<C64> {
        along(|v| self.apply(v), 2.0 * self.size, rho, t)
    }

    /// The columns of ε − 𝓛 for a Hermitian ρ written as the real matrix Re ρ + Im ρ.
    fn real_columns(&self, eps: f64) -> Vec<Vec<(usize, f64)>> {
        let n = self.n;
        let drift = self.g.columns();
        let kicks: Vec<_> = self.jumps.iter().map(|l| l.columns()).collect();
        let mut sum = vec![0.0; n * n];
        let mut seen = vec![false; n * n];
        (0..n * n)
            .map(|q| {
                let (i, j) = (q / n, q % n);
                let mut touched = Vec::new();
                let mut add = |at: usize, z: C64| {
                    if !seen[at] {
                        seen[at] = true;
                        touched.push(at);
                    }
                    sum[at] -= z.re + z.im;
                };
                let halves = [(i, j, C64::new(0.5, 0.5)), (j, i, C64::new(0.5, -0.5))];
                let whole = [(i, i, C64::new(1.0, 0.0))];
                for &(a, b, z) in if i == j { &whole[..] } else { &halves[..] } {
                    drift[a].iter().for_each(|&(r, x)| add(r * n + b, z * x));
                    drift[b]
                        .iter()
                        .for_each(|&(c, x)| add(a * n + c, z * x.conj()));
                    for l in &kicks {
                        for &(r, x) in &l[a] {
                            l[b].iter()
                                .for_each(|&(c, y)| add(r * n + c, z * x * y.conj()));
                        }
                    }
                }
                add(q, C64::new(-eps, 0.0));
                touched
                    .into_iter()
                    .map(|at| {
                        seen[at] = false;
                        (at, std::mem::take(&mut sum[at]))
                    })
                    .collect()
            })
            .collect()
    }
}

/// ρ at each of the times, from `rho` at 0, which may also be a state.
pub fn evolve(
    h: &[C64],
    jumps: &[Vec<C64>],
    rho: &[C64],
    times: &[f64],
    hbar: f64,
) -> Result<Vec<Vec<C64>>> {
    let gen = Generator::new(h, jumps, hbar)?;
    let mut rho = gen.start(rho)?;
    check_times(times)?;
    let mut now = 0.0;
    Ok(times
        .iter()
        .map(|&t| {
            rho = gen.flow(std::mem::take(&mut rho), t - now);
            now = t;
            rho.clone()
        })
        .collect())
}

fn check_times(times: &[f64]) -> Result<()> {
    let mut last = 0.0;
    for &t in times {
        if !(t.is_finite() && t >= last) {
            return invalid("times must be a list of times from 0 on that never go back");
        }
        last = t;
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub struct Stepper {
    gen: Generator,
    pub dt: f64,
}

impl Stepper {
    pub fn new(h: &[C64], jumps: &[Vec<C64>], dt: f64, hbar: f64) -> Result<Self> {
        positive(&[("dt", dt)])?;
        let gen = Generator::new(h, jumps, hbar)?;
        Ok(Stepper { gen, dt })
    }

    pub fn step(&self, rho: &[C64], steps: usize) -> Result<Vec<C64>> {
        Ok(self.gen.flow(self.gen.start(rho)?, self.dt * steps as f64))
    }
}

/// Solves with a real matrix given by its columns. Its rows are put in an order that keeps it narrow first.
struct Narrow {
    n: usize,
    a: Vec<f64>,
    width: usize,
    below: usize,
    reach: usize,
    swaps: Vec<usize>,
    place: Vec<usize>,
}

impl Narrow {
    fn new(columns: &[Vec<(usize, f64)>]) -> Narrow {
        let n = columns.len();
        let mut near = vec![Vec::new(); n];
        for (c, column) in columns.iter().enumerate() {
            for &(r, _) in column {
                near[r].push(c);
                near[c].push(r);
            }
        }
        for list in &mut near {
            list.sort_unstable();
            list.dedup();
        }
        // After Cuthill and McKee: outwards from a place at the edge, those with few neighbours first.
        const NONE: usize = usize::MAX;
        let mut place = vec![NONE; n];
        let mut order = Vec::with_capacity(n);
        let mut firsts: Vec<usize> = (0..n).collect();
        firsts.sort_by_key(|&i| near[i].len());
        for first in firsts {
            if place[first] != NONE {
                continue;
            }
            let mut k = order.len();
            place[first] = k;
            order.push(first);
            while k < order.len() {
                let mut next = near[order[k]].clone();
                next.sort_by_key(|&i| near[i].len());
                for to in next {
                    if place[to] == NONE {
                        place[to] = order.len();
                        order.push(to);
                    }
                }
                k += 1;
            }
        }
        let (mut below, mut above) = (0, 0);
        for (c, column) in columns.iter().enumerate() {
            for &(r, _) in column {
                below = below.max(place[r].saturating_sub(place[c]));
                above = above.max(place[c].saturating_sub(place[r]));
            }
        }
        let reach = (above + below).min(n - 1); // exchanging rows widens it
        let width = (below + reach + 1).min(n);
        let mut it = Narrow {
            n,
            a: vec![0.0; n * width],
            width,
            below,
            reach,
            swaps: vec![0; n],
            place,
        };
        for (c, column) in columns.iter().enumerate() {
            for &(r, v) in column {
                let at = it.at(it.place[r], it.place[c]);
                it.a[at] += v;
            }
        }
        it.factor();
        it
    }
    /// ln|det|
    fn size(&self) -> f64 {
        (0..self.n).map(|k| self.a[self.at(k, k)].abs().ln()).sum()
    }

    fn at(&self, r: usize, c: usize) -> usize {
        if self.width == self.n {
            r * self.n + c
        } else {
            r * self.width + self.below + c - r
        }
    }

    fn factor(&mut self) {
        let n = self.n;
        for k in 0..n {
            let (last, end) = ((k + self.below).min(n - 1), (k + self.reach).min(n - 1));
            let size = |r: usize| self.a[self.at(r, k)].abs();
            let p = (k + 1..=last).fold(k, |p, r| if size(r) > size(p) { r } else { p });
            self.swaps[k] = p;
            let count = end - k + 1;
            let top = self.at(k, k);
            if p != k {
                let other = self.at(p, k);
                (0..count).for_each(|c| self.a.swap(top + c, other + c));
            }
            for r in k + 1..=last {
                let at = self.at(r, k);
                if self.a[at] == 0.0 {
                    continue;
                }
                self.a[at] /= self.a[top];
                let f = self.a[at];
                let (upper, lower) = self.a.split_at_mut(at);
                lower[1..count]
                    .iter_mut()
                    .zip(&upper[top + 1..top + count])
                    .for_each(|(x, y)| *x -= f * y);
            }
        }
    }

    fn solve(&self, b: &[f64]) -> Vec<f64> {
        let n = self.n;
        let mut x = vec![0.0; n];
        b.iter().zip(&self.place).for_each(|(v, &p)| x[p] = *v);
        for k in 0..n {
            x.swap(k, self.swaps[k]);
            for r in k + 1..=(k + self.below).min(n - 1) {
                x[r] -= self.a[self.at(r, k)] * x[k];
            }
        }
        for k in (0..n).rev() {
            let row = self.at(k, k);
            let end = (k + self.reach).min(n - 1);
            let known: f64 = (k + 1..=end).map(|c| self.a[row + c - k] * x[c]).sum();
            x[k] = (x[k] - known) / self.a[row];
        }
        self.place.iter().map(|&p| x[p]).collect()
    }
}

/// ε(ε − 𝓛)⁻¹ρ is the mean of ρ(t) over a very long time. It is taken of two starts, which must come to the same. Two starts can be alike in
/// just what a system keeps, so the steady states are counted too: each makes det(ε − 𝓛) smaller in step with ε. What fades, at a rate λ, adds
/// ln(λ + ε) to ln det, which is nearly straight in ε. Three ε a tenth of each other take that out, however many slow rates there are.
pub fn steady(h: &[C64], jumps: &[Vec<C64>], hbar: f64) -> Result<Vec<C64>> {
    let gen = Generator::new(h, jumps, hbar)?;
    let n = gen.n;
    if n == 1 {
        return Ok(vec![C64::new(1.0, 0.0)]);
    }
    let refuse = || invalid("there is more than one steady state");
    if gen.size == 0.0 {
        return refuse();
    }
    // A mixture with shares √1, √2, …, and a pure state with even shares and uneven phases. No set of the n states but all of them has the same
    // chance in both: the largest prime p up to n is over n/2, so √p comes in once and nothing cancels it.
    let mut a = vec![0.0; n * n];
    (0..n).for_each(|i| a[i * n + i] = ((i + 1) as f64).sqrt());
    let wave: Vec<C64> = (0..n)
        .map(|i| C64::from_polar(1.0, (i * i) as f64))
        .collect();
    let mut b: Vec<f64> = outer(&wave).iter().map(|z| z.re + z.im).collect();
    let eps = SLOW * 2.0 * gen.size;
    let inverse = Narrow::new(&gen.real_columns(eps));
    let next = |x: &[f64]| {
        let y = inverse.solve(x);
        let total: f64 = y.iter().step_by(n + 1).sum();
        y.iter().map(|v| v / total).collect::<Vec<_>>()
    };
    let mut apart = f64::INFINITY;
    for _ in 0..20 {
        (a, b) = (next(&a), next(&b));
        apart = a
            .iter()
            .zip(&b)
            .map(|(x, y)| (x - y).abs())
            .fold(0.0, f64::max);
        if apart < 1e-13 {
            break;
        }
    }
    // `fold` with `max` passes over a NaN, which a matrix that cannot be solved with would leave.
    if !(apart < 1e-9) || a.iter().any(|v| !v.is_finite()) {
        return refuse();
    }
    let [p, q, r] = LESS.map(|share| Narrow::new(&gen.real_columns(share * eps)).size());
    if !((10.0 * (q - r) - (p - q)) / (9.0 * std::f64::consts::LN_10) < 1.9) {
        return refuse();
    }
    Ok((0..n * n)
        .map(|q| (a[q], a[q % n * n + q / n]))
        .map(|(x, y)| C64::new((x + y) / 2.0, (x - y) / 2.0))
        .collect())
}

/// One run, piece by piece: [`trajectory`] puts the pieces together.
#[derive(Debug, Clone)]
pub struct Runner(Generator);

/// Where a run has come to without a click, or just before one.
#[derive(Debug, Clone)]
pub struct Drift {
    pub psi: Vec<C64>,
    pub t: f64,
    pub clicked: bool,
}

impl Runner {
    pub fn new(h: &[C64], jumps: &[Vec<C64>], hbar: f64) -> Result<Self> {
        Ok(Runner(Generator::new(h, jumps, hbar)?))
    }

    /// The state to start from: `psi`, normalised.
    pub fn start(&self, psi: &[C64]) -> Result<Vec<C64>> {
        state(psi, "psi", Some(self.0.n))?;
        let by = weight(psi).sqrt();
        Ok(psi.iter().map(|z| z / by).collect())
    }

    fn act(&self, op: &Sparse, v: &[C64]) -> Vec<C64> {
        let mut out = vec![ZERO; v.len()];
        op.left(v, &mut out, 1);
        out
    }

    fn after(&self, psi: &[C64]) -> Vec<Vec<C64>> {
        self.0.jumps.iter().map(|l| self.act(l, psi)).collect()
    }

    /// On from `now` until the norm squared has fallen to `least`, which is when there is a click, or else until `until`.
    pub fn drift(&self, psi: &[C64], mut now: f64, until: f64, least: f64) -> Drift {
        let mut psi = psi.to_vec();
        while now < until {
            let step = if self.0.size > 0.0 {
                (until - now).min(REACH / self.0.size)
            } else {
                until - now
            };
            let (terms, _) = series(|v| self.act(&self.0.g, v), &psi, step);
            let part = |s: f64| {
                terms.iter().rev().fold(vec![ZERO; psi.len()], |sum, term| {
                    sum.iter().zip(term).map(|(o, z)| o * s + z).collect()
                })
            };
            let end: Vec<C64> = part(1.0);
            if weight(&end) <= least {
                let (mut lo, mut hi) = (0.0, 1.0);
                loop {
                    let mid = (lo + hi) / 2.0;
                    if !(lo < mid && mid < hi) {
                        break;
                    }
                    if weight(&part(mid)) > least {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                let last = part(hi);
                // Or it was round-off that made the norm fall.
                if self.after(&last).iter().any(|v| weight(v) > 0.0) {
                    return Drift {
                        psi: last,
                        t: now + hi * step,
                        clicked: true,
                    };
                }
            }
            now = if step == until - now {
                until
            } else {
                now + step
            };
            psi = end;
            // Then no click ever comes, and the norm would fall until nothing is left of it.
            if least == 0.0 {
                let by = weight(&psi).sqrt();
                psi.iter_mut().for_each(|z| *z /= by);
            }
        }
        Drift {
            psi,
            t: now,
            clicked: false,
        }
    }

    /// Which jump it was, and the state after it. `pick` in [0, 1) chooses among them by their rates.
    pub fn click(&self, psi: &[C64], pick: f64) -> (usize, Vec<C64>) {
        let mut after = self.after(psi);
        let mut total = 0.0;
        let sums: Vec<f64> = after
            .iter()
            .map(|v| {
                total += weight(v);
                total
            })
            .collect();
        let which = sums.iter().position(|s| *s > pick * total).unwrap_or(0);
        let psi = after.swap_remove(which);
        let by = weight(&psi).sqrt();
        (which, psi.iter().map(|z| z / by).collect())
    }

    /// The state at the time `t`, normalised and with the phase that belongs to H.
    pub fn seen(&self, psi: &[C64], t: f64) -> Vec<C64> {
        let turn = C64::from_polar(1.0 / weight(psi).sqrt(), -self.0.shift * t);
        psi.iter().map(|z| z * turn).collect()
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Click {
    pub t: f64,
    pub jump: usize,
}

#[derive(Debug, Clone)]
pub struct Trajectory {
    pub states: Vec<Vec<C64>>,
    pub clicks: Vec<Click>,
}

fn drawn(random: &mut dyn FnMut() -> f64) -> Result<f64> {
    let v = random();
    if !(0.0..1.0).contains(&v) {
        return invalid(format!(
            "random must give numbers from 0 up to but not 1, got {v}"
        ));
    }
    Ok(v)
}

/// A single run from `psi`. `random` is asked when the next click comes, then which jump it is, and so on in turn.
pub fn trajectory(
    h: &[C64],
    jumps: &[Vec<C64>],
    psi: &[C64],
    times: &[f64],
    random: &mut dyn FnMut() -> f64,
    hbar: f64,
) -> Result<Trajectory> {
    let run = Runner::new(h, jumps, hbar)?;
    let mut psi = run.start(psi)?;
    check_times(times)?;
    let (mut states, mut clicks) = (Vec::new(), Vec::new());
    let mut least = drawn(random)?;
    let mut now = 0.0;
    for &t in times {
        loop {
            let at = run.drift(&psi, now, t, least);
            (psi, now) = (at.psi, at.t);
            if !at.clicked {
                break;
            }
            let (jump, after) = run.click(&psi, drawn(random)?);
            psi = after;
            clicks.push(Click { t: now, jump });
            least = drawn(random)?;
        }
        states.push(run.seen(&psi, t));
    }
    Ok(Trajectory { states, clicks })
}

/// One channel of a [`Monitor`]: `√η·L`, and what its record needs to be drawn.
#[derive(Debug, Clone)]
struct Channel {
    on: bool,
    /// What the middle of L adds to the record.
    apart: f64,
    kick: Sparse,
    size: f64,
    /// `√η(L + L†)`.
    seen: Sparse,
    /// Its mean over a step, to second order, and what one unit of each drive adds to that.
    mean: Sparse,
    push: Vec<Sparse>,
    /// How its record varies together with that of each channel, beside the noise.
    joint: Vec<Sparse>,
}

/// `dρ = 𝓛ρ dt + Σ√η (Lρ + ρL† − ⟨L + L†⟩ρ) dW`, with the record `√η⟨L + L†⟩ + dW/dt` averaged over each step.
///
/// Without the last term it is linear in ρ: `dρ = 𝓛ρ dt + Σ 𝓑ρ dY` with `𝓑ρ = √η(Lρ + ρL†)`. For one step that gives
/// `e^(D dt/2) e^(𝓑Y) e^(D dt/2)` with `D = 𝓛 − ½Σ𝓑²`, and each of the three keeps a density matrix positive and a pure
/// state pure where nothing is missed.
#[derive(Debug, Clone)]
pub struct Monitor {
    n: usize,
    pub dt: f64,
    g: Sparse,
    size: f64,
    channels: Vec<Channel>,
    missed: Vec<Sparse>,
    drives: Vec<(Sparse, f64)>,
    turn: C64,
}

/// The state after a step, as a list of amplitudes or a density matrix, and the record of each jump.
#[derive(Debug, Clone)]
pub struct Watched {
    pub state: Vec<C64>,
    pub record: Vec<f64>,
}

impl Monitor {
    /// `efficiency` holds one number for each jump.
    pub fn new(
        h: &[C64],
        jumps: &[Vec<C64>],
        dt: f64,
        efficiency: &[f64],
        drives: &[Vec<C64>],
        hbar: f64,
    ) -> Result<Self> {
        positive(&[("dt", dt)])?;
        let n = Generator::new(h, jumps, hbar)?.n;
        // The middle c = tr L/n of a jump tells nothing: L − c with iħ(c*L − cL†)/2 more in H moves the same states, and adds 2√η Re c to
        // the record. So it is taken out first, or the likelihoods would cancel only after the digits are gone.
        let (given, mut jumps) = (jumps, jumps.to_vec());
        let mut h = vec![(C64::new(1.0, 0.0), h.to_vec())];
        let mut middles = Vec::new();
        for (l, whole) in jumps.iter_mut().zip(given) {
            let c = whole.iter().step_by(n + 1).sum::<C64>() / n as f64;
            l.iter_mut().step_by(n + 1).for_each(|z| *z -= c);
            let turn = C64::new(0.0, hbar / 2.0);
            h.push((turn * c.conj(), l.clone()));
            h.push((-turn * c, dagger(l)?));
            middles.push(c);
        }
        let gen = Generator::new(&sum(&h)?, &jumps, hbar)?;
        numbers("efficiency", efficiency, jumps.len())?;
        if let Some(e) = efficiency.iter().find(|e| !(0.0..=1.0).contains(*e)) {
            return invalid(format!("efficiency must lie in [0, 1], got {e}"));
        }
        let real = |x: f64| C64::new(x, 0.0);
        let half = real(dt / 2.0);
        let times = |a: &[C64], x: C64| -> Vec<C64> { a.iter().map(|z| z * x).collect() };
        let mut whole = vec![ZERO; n * n];
        for (i, row) in gen.g.0.iter().enumerate() {
            row.iter().for_each(|&(j, z)| whole[i * n + j] = z);
        }
        let kicks: Vec<_> = jumps
            .iter()
            .zip(efficiency)
            .map(|(l, e)| times(l, real(e.sqrt())))
            .collect();
        let mut pushes = Vec::new();
        for f in drives {
            let (size, f) = hermitian(f, "each drive")?;
            if size != n {
                return invalid(format!("each drive must have {n} rows, got {size}"));
            }
            pushes.push(times(&f, C64::new(0.0, -1.0 / hbar)));
        }
        let mut size = gen.size;
        let mut g = vec![(real(1.0), whole.clone())];
        for k in &kicks {
            let twice = multiply(k, k)?;
            size += widest(n, &twice) / 2.0;
            g.push((real(-0.5), twice));
        }
        let seen: Vec<_> = kicks
            .iter()
            .map(|k| sum(&[(real(1.0), k.clone()), (real(1.0), dagger(k)?)]))
            .collect::<Result<_>>()?;
        let channel = |j: usize| -> Result<Channel> {
            let c = &seen[j];
            let mut mean = vec![
                (real(1.0), c.clone()),
                (half, multiply(&dagger(&whole)?, c)?),
                (half, multiply(c, &whole)?),
            ];
            for l in &jumps {
                mean.push((half, multiply(&multiply(&dagger(l)?, c)?, l)?));
            }
            let push = pushes.iter().map(|f| {
                let there = sum(&[(half, multiply(c, f)?), (-half, multiply(f, c)?)])?;
                Ok(Sparse::new(n, &there))
            });
            let joint = seen.iter().zip(&kicks).map(|(d, k)| {
                let mut parts = Vec::new();
                for (a, k) in [(c, k), (d, &kicks[j])] {
                    parts.push((real(0.5), multiply(a, k)?));
                    parts.push((real(0.5), multiply(&dagger(k)?, a)?));
                }
                Ok(Sparse::new(n, &sum(&parts)?))
            });
            Ok(Channel {
                on: efficiency[j] > 0.0,
                apart: 2.0 * efficiency[j].sqrt() * middles[j].re,
                kick: Sparse::new(n, &kicks[j]),
                size: widest(n, &kicks[j]),
                seen: Sparse::new(n, c),
                mean: Sparse::new(n, &sum(&mean)?),
                push: push.collect::<Result<_>>()?,
                joint: joint.collect::<Result<_>>()?,
            })
        };
        let missed = jumps.iter().zip(efficiency).filter(|(_, e)| **e < 1.0);
        Ok(Monitor {
            n,
            dt,
            g: Sparse::new(n, &sum(&g)?),
            size,
            channels: (0..kicks.len()).map(channel).collect::<Result<_>>()?,
            missed: missed
                .map(|(l, e)| Sparse::new(n, &times(l, real((1.0 - e).sqrt()))))
                .collect(),
            drives: pushes
                .iter()
                .map(|f| (Sparse::new(n, f), widest(n, f)))
                .collect(),
            turn: C64::from_polar(1.0, -gen.shift * dt),
        })
    }

    /// Whether these are the amplitudes of a state.
    fn listed(&self, rho: &[C64]) -> bool {
        rho.len() == self.n && self.n > 1
    }

    /// Over its norm or its trace.
    fn whole(&self, rho: Vec<C64>, problem: &str) -> Result<Vec<C64>> {
        let total = if self.listed(&rho) {
            weight(&rho).sqrt()
        } else {
            rho.iter().step_by(self.n + 1).map(|z| z.re).sum()
        };
        if !(total > 0.0 && total.is_finite()) {
            return invalid(problem);
        }
        Ok(rho.into_iter().map(|z| z / total).collect())
    }

    /// e^{t·act} on a state, made whole after every short piece: the state may stay near 1 where its likelihood leaves the range of numbers.
    fn along(
        &self,
        act: impl Fn(&[C64]) -> Vec<C64>,
        size: f64,
        mut v: Vec<C64>,
        t: f64,
    ) -> Result<Vec<C64>> {
        let steps = (size * t.abs() / REACH).ceil();
        if steps.is_nan() || steps > 1e6 {
            return invalid("the step is too long for what is measured or driven");
        }
        for _ in 0..steps as u64 {
            v = self.whole(
                series(&act, &v, t / steps).1,
                "this record cannot come from this state",
            )?;
        }
        Ok(v)
    }

    /// A state stays one where all is seen.
    fn begin(&self, rho: &[C64]) -> Result<Vec<C64>> {
        let start = if self.listed(rho) {
            state(rho, "rho", None)?;
            if self.missed.is_empty() {
                rho.to_vec()
            } else {
                outer(rho)
            }
        } else {
            square(rho, "rho", Some(self.n))?;
            rho.to_vec()
        };
        self.whole(start, "rho must have a positive trace")
    }

    fn after(&self, rho: Vec<C64>, record: &[f64], drive: &[f64]) -> Result<Vec<C64>> {
        let n = self.n;
        let pure = self.listed(&rho);
        let act = |ops: &[(f64, &Sparse)], missed: &[Sparse], v: &[C64]| -> Vec<C64> {
            let mut out = vec![ZERO; v.len()];
            for &(u, op) in ops {
                let mut one = vec![ZERO; v.len()];
                op.left(v, &mut one, if pure { 1 } else { n });
                if !pure {
                    op.right(v, &mut one);
                }
                out.iter_mut().zip(one).for_each(|(o, z)| *o += z * u);
            }
            for l in missed {
                let mut half = vec![ZERO; n * n];
                l.left(v, &mut half, n);
                l.right(&half, &mut out);
            }
            out
        };
        let mut size = self.size;
        let mut ways = vec![(1.0, &self.g)];
        for ((op, w), &u) in self.drives.iter().zip(drive) {
            if u != 0.0 {
                ways.push((u, op));
                size += u.abs() * w;
            }
        }
        let half = |v: Vec<C64>| {
            self.along(
                |v| act(&ways, &self.missed, v),
                2.0 * size,
                v,
                self.dt / 2.0,
            )
        };
        let mut rho = half(rho)?;
        let on: Vec<_> = self
            .channels
            .iter()
            .zip(record)
            .filter(|(c, _)| c.on)
            .collect();
        // There and back, so that the order of the channels makes no first-order difference.
        if let Some((last, first)) = on.split_last() {
            let there = first.iter().map(|k| (k, 0.5));
            let back = first.iter().rev().map(|k| (k, 0.5));
            for ((c, y), share) in there.chain([(last, 1.0)]).chain(back) {
                rho = self.along(
                    |v| act(&[(1.0, &c.kick)], &[], v),
                    2.0 * c.size,
                    rho,
                    *y * self.dt * share,
                )?;
            }
        }
        let rho = half(rho)?;
        Ok(if pure {
            rho.iter().map(|z| z * self.turn).collect()
        } else {
            rho
        })
    }

    /// The state after a step in which the detectors gave this record.
    pub fn follow(&self, rho: &[C64], record: &[f64], drive: &[f64]) -> Result<Vec<C64>> {
        numbers("record", record, self.channels.len())?;
        numbers("drive", drive, self.drives.len())?;
        let bare: Vec<f64> = record
            .iter()
            .zip(&self.channels)
            .map(|(r, c)| r - c.apart)
            .collect();
        self.after(self.begin(rho)?, &bare, drive)
    }

    /// The record that these normal numbers make, one for each jump, and the state after it.
    pub fn step(&self, rho: &[C64], noise: &[f64], drive: &[f64]) -> Result<Watched> {
        numbers("noise", noise, self.channels.len())?;
        numbers("drive", drive, self.drives.len())?;
        let rho = self.begin(rho)?;
        let pure = self.listed(&rho);
        let of = |a: &Sparse| -> f64 {
            let mut total = 0.0;
            for (i, row) in a.0.iter().enumerate() {
                for &(j, x) in row {
                    let z = if pure {
                        rho[j] * rho[i].conj()
                    } else {
                        rho[j * self.n + i]
                    };
                    total += (z * x).re;
                }
            }
            total
        };
        let now: Vec<f64> = self.channels.iter().map(|c| of(&c.seen)).collect();
        let bare = self
            .channels
            .iter()
            .enumerate()
            .map(|(j, c)| {
                if !c.on {
                    return 0.0;
                }
                let push: f64 = c.push.iter().zip(drive).map(|(p, u)| u * of(p)).sum();
                let more: f64 = (0..noise.len())
                    .filter(|&k| self.channels[k].on)
                    .map(|k| (of(&c.joint[k]) - now[j] * now[k]) * noise[k])
                    .sum();
                of(&c.mean) + push + (noise[j] + self.dt / 2.0 * more) / self.dt.sqrt()
            })
            .collect::<Vec<f64>>();
        Ok(Watched {
            state: self.after(rho, &bare, drive)?,
            record: bare
                .iter()
                .zip(&self.channels)
                .map(|(r, c)| r + c.apart)
                .collect(),
        })
    }
}

fn numbers(name: &str, v: &[f64], size: usize) -> Result<()> {
    if v.len() != size {
        return invalid(format!("{name} must hold {size} numbers, got {}", v.len()));
    }
    if !v.iter().all(|x| x.is_finite()) {
        return invalid(format!("{name} must hold finite numbers"));
    }
    Ok(())
}
