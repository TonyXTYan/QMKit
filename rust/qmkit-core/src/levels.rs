//! A few levels whose matrix changes, in time or along any other line (spec/api.md, `levels`).
//!
//! `evolve` and `follow` ask a function for the matrix. Where such a function lives on the other side of a binding, [`attempt`],
//! [`Pace`] and [`line_up`] are the pieces that they are made of.

use crate::lindblad::{series, REACH};
use crate::matrix::{dagger, eigh, hermitian, multiply, state, Eigh};
use crate::{invalid, positive, Result, C64};

/// How far a step may be off.
const ERROR: f64 = 1e-10;
/// Levels closer than this share of the largest one count as equal.
const CLOSE: f64 = 1e-9;
/// A state goes on in the one that holds at least this share of it.
const CLEAR: f64 = 0.75;
const ZERO: C64 = C64::new(0.0, 0.0);

/// Where in a step the matrix is asked for: Gauss's three places, as shares of the step.
pub fn nodes() -> [f64; 3] {
    let node = 0.15f64.sqrt();
    [0.5 - node, 0.5, 0.5 + node]
}

/// Σ factor·A.
fn blend(terms: &[(f64, &[C64])]) -> Vec<C64> {
    let mut out = vec![ZERO; terms[0].1.len()];
    for (by, a) in terms {
        out.iter_mut().zip(*a).for_each(|(o, z)| *o += by * z);
    }
    out
}

/// −i[a, b], Hermitian if both are.
fn swap(a: &[C64], b: &[C64]) -> Result<Vec<C64>> {
    let c = multiply(a, b)?;
    let less = dagger(&c)?;
    Ok(c.iter()
        .zip(&less)
        .map(|(x, y)| x - y)
        .map(|z| C64::new(z.im, -z.re))
        .collect())
}

/// The Hermitian O for which e^{−iO} is the step, to sixth order in d and to fourth (Magnus; Blanes, Casas, Oteo and Ros 2009).
fn magnus([first, middle, last]: [&[C64]; 3], d: f64) -> Result<[Vec<C64>; 2]> {
    let slope = 15f64.sqrt() * d / 3.0;
    let bend = 10.0 * d / 3.0;
    let a = blend(&[(d, middle)]);
    let b = blend(&[(slope, last), (-slope, first)]);
    let c = blend(&[(bend, last), (-2.0 * bend, middle), (bend, first)]);
    let ab = swap(&a, &b)?;
    let mean = blend(&[(1.0, &a), (1.0 / 12.0, &c)]);
    let twice = swap(&a, &blend(&[(2.0, &c), (1.0, &ab)]))?;
    let more = swap(
        &blend(&[(-20.0, &a), (-1.0, &c), (1.0, &ab)]),
        &blend(&[(1.0, &b), (-1.0 / 60.0, &twice)]),
    )?;
    Ok([
        blend(&[(1.0, &mean), (1.0 / 240.0, &more)]),
        blend(&[(1.0, &mean), (-1.0 / 12.0, &ab)]),
    ])
}

fn times(o: &[C64], v: &[C64]) -> Vec<C64> {
    o.chunks_exact(v.len())
        .map(|row| row.iter().zip(v).map(|(x, y)| x * y).sum())
        .collect()
}

fn size(v: &[C64]) -> f64 {
    v.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

/// e^{−iO}ψ as a power series, summed until its terms no longer count.
fn turned(mut o: Vec<C64>, psi: &[C64]) -> Vec<C64> {
    let n = psi.len();
    let levels = || o.iter().step_by(n + 1).map(|z| z.re);
    let middle =
        (levels().fold(f64::INFINITY, f64::min) + levels().fold(f64::NEG_INFINITY, f64::max)) / 2.0;
    o.iter_mut().step_by(n + 1).for_each(|z| z.re -= middle);
    let most = o
        .chunks_exact(n)
        .map(|row| row.iter().map(|z| z.norm()).sum())
        .fold(0.0, f64::max);
    let parts = (most / REACH).ceil().max(1.0) as usize;
    let act = |v: &[C64]| -> Vec<C64> {
        let out = times(&o, v);
        out.iter().map(|z| C64::new(z.im, -z.re)).collect()
    };
    let mut psi = psi.to_vec();
    for _ in 0..parts {
        psi = series(act, &psi, 1.0 / parts as f64).1;
    }
    let turn = C64::from_polar(1.0, -middle);
    psi.iter().map(|z| z * turn).collect()
}

/// One step of length `d` with H at its three [`nodes`]: how far it may be off, and the state after it.
pub fn attempt(h: [&[C64]; 3], psi: &[C64], d: f64, hbar: f64) -> Result<(f64, Vec<C64>)> {
    let read = |h: &[C64]| -> Result<Vec<C64>> {
        let (n, h) = hermitian(h, "H")?;
        state(psi, "psi", Some(n))?;
        Ok(h)
    };
    let (first, middle, last) = (read(h[0])?, read(h[1])?, read(h[2])?);
    let [fine, rough] = magnus([&first, &middle, &last], d / hbar)?;
    let error = size(&times(&blend(&[(1.0, &fine), (-1.0, &rough)]), psi)) / size(psi);
    if !error.is_finite() {
        return invalid("H is too large");
    }
    Ok((error, turned(fine, psi)))
}

/// Chooses the steps of [`evolve`]: ask for the next one, try it, and say how far it was off. The way to each time counts
/// from the one before, because a short step added to a large time would be rounded, or lost: set `now` to 0 on the way to the next.
#[derive(Debug, Clone, Copy)]
pub struct Pace {
    pub now: f64,
    /// The length to try next, the longest one, and how far there is to go from start to end.
    pub d: f64,
    pub most: f64,
    pub span: f64,
}

impl Pace {
    /// Checks the settings along the way. `step` is the longest step, by default a hundredth of the whole.
    pub fn new(times: &[f64], hbar: f64, start: f64, step: Option<f64>) -> Result<Pace> {
        positive(&[("hbar", hbar), ("step", step.unwrap_or(1.0))])?;
        let mut last = start;
        for &t in times {
            if !(t.is_finite() && t >= last) {
                return invalid(
                    "times must be a list of times from the start on that never go back",
                );
            }
            last = t;
        }
        if !start.is_finite() {
            return invalid("start must be finite");
        }
        let span = last - start;
        if step.is_some_and(|step| span + step == span) {
            return invalid("step is too short to count beside the time from the start to the last of the times");
        }
        let most = step.unwrap_or(span / 100.0);
        Ok(Pace {
            now: 0.0,
            d: most,
            most,
            span,
        })
    }

    pub fn next(&self, until: f64) -> f64 {
        self.d.min(until - self.now)
    }

    /// Whether the step from `next(until)` counts. If not, a shorter one comes next.
    pub fn done(&mut self, until: f64, error: f64) -> bool {
        let h = self.next(until);
        let change = if error > 0.0 {
            (0.9 * (ERROR / error).powf(0.2)).clamp(0.2, 4.0)
        } else {
            4.0
        };
        if error > ERROR && h > 1e-13 * self.span {
            self.d = h * change;
            return false;
        }
        let cut = h == until - self.now;
        self.now = if cut { until } else { self.now + h };
        // A step cut short by the time asked for says nothing about the next, unless it was too long already.
        if !cut || change < 1.0 {
            self.d = self.most.min(h * change);
        }
        true
    }
}

/// The state at each of the times, from `psi` at `start`, with H(t) as `h` gives it.
pub fn evolve(
    h: &mut dyn FnMut(f64) -> Vec<C64>,
    psi: &[C64],
    times: &[f64],
    hbar: f64,
    start: f64,
    step: Option<f64>,
) -> Result<Vec<Vec<C64>>> {
    state(psi, "psi", None)?;
    let mut pace = Pace::new(times, hbar, start, step)?;
    let mut psi = psi.to_vec();
    let (mut from, mut out) = (start, Vec::with_capacity(times.len()));
    for &time in times {
        let until = time - from;
        pace.now = 0.0;
        while pace.now < until {
            let d = pace.next(until);
            let here = nodes().map(|s| h(from + (pace.now + d * s)));
            let (error, after) = attempt([&here[0], &here[1], &here[2]], &psi, d, hbar)?;
            if pace.done(until, error) {
                psi = after;
            }
        }
        from = time;
        out.push(psi.clone());
    }
    Ok(out)
}

fn overlap(a: &[C64], b: &[C64]) -> C64 {
    a.iter().zip(b).map(|(x, y)| x.conj() * y).sum()
}

fn widest(lists: &[&[f64]]) -> f64 {
    lists
        .iter()
        .flat_map(|l| l.iter())
        .fold(0.0, |m: f64, w| m.max(w.abs()))
}

/// How far apart levels between these two places may be and still count as equal.
pub fn near(a: &[f64], b: &[f64]) -> f64 {
    CLOSE * widest(&[a, b])
}

/// Whether two of the levels, given in order, count as equal.
pub fn has_equals(values: &[f64]) -> bool {
    let close = near(values, values);
    values.windows(2).any(|w| w[1] - w[0] <= close)
}

/// The levels at a new place, each put where the state goes on that it holds most of, and whether nothing is left in doubt: that no two
/// have changed places since `old`, and each is clearly the same. Equal ones, no further apart than `close`, are mixed until they fit.
pub fn line_up(old: &Eigh, new: &Eigh, close: f64) -> (Eigh, bool) {
    let n = new.values.len();
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for k in 0..n {
        match groups.last_mut() {
            Some(group) if new.values[k] - new.values[k - 1] <= close => group.push(k),
            _ => groups.push(vec![k]),
        }
    }
    let shares: Vec<Vec<f64>> = groups
        .iter()
        .map(|group| {
            let share = |o: &Vec<C64>| {
                group
                    .iter()
                    .map(|&k| overlap(&new.vectors[k], o).norm_sqr())
                    .sum()
            };
            old.vectors.iter().map(share).collect()
        })
        .collect();
    let mut takes: Vec<Vec<usize>> = vec![Vec::new(); groups.len()];
    let mut taken = vec![false; n];
    let mut clear = 1.0f64;
    for _ in 0..n {
        let mut best = (-1.0, 0, 0);
        for (g, row) in shares.iter().enumerate() {
            if takes[g].len() < groups[g].len() {
                for (line, &share) in row.iter().enumerate() {
                    if !taken[line] && share > best.0 {
                        best = (share, g, line);
                    }
                }
            }
        }
        clear = clear.min(best.0);
        takes[best.1].push(best.2);
        taken[best.2] = true;
    }
    let mut out = Eigh {
        values: vec![0.0; n],
        vectors: vec![Vec::new(); n],
    };
    for (group, lines) in groups.iter().zip(&mut takes) {
        lines.sort_unstable();
        for (i, &line) in lines.iter().enumerate() {
            out.values[line] = new.values[group[i]];
            let mut v = vec![ZERO; n];
            for &k in group {
                let by = overlap(&new.vectors[k], &old.vectors[line]);
                v.iter_mut()
                    .zip(&new.vectors[k])
                    .for_each(|(o, z)| *o += by * z);
            }
            for &other in &lines[..i] {
                let by = overlap(&out.vectors[other], &v);
                v.iter_mut()
                    .zip(&out.vectors[other])
                    .for_each(|(o, z)| *o -= by * z);
            }
            let by = size(&v);
            out.vectors[line] = v.iter().map(|z| z / by).collect();
        }
    }
    let (a, b) = (&old.values, &out.values);
    let in_order = (0..n).all(|i| {
        (0..i).all(|j| {
            let (x, y) = (a[i] - a[j], b[i] - b[j]);
            x * y >= 0.0 || x.abs() <= close || y.abs() <= close
        })
    });
    (out, clear >= CLEAR && in_order)
}

/// The levels and states of H at each of the values, along lines that cross only where two levels meet.
pub fn follow(h: &mut dyn FnMut(f64) -> Vec<C64>, values: &[f64]) -> Result<Vec<Eigh>> {
    if values.is_empty() || !values.iter().all(|v| v.is_finite()) {
        return invalid("values must be a list of finite numbers");
    }
    let mut here = eigh(&h(values[0]))?;
    if values.len() > 1 && has_equals(&here.values) {
        // Equal at the start: what they are just after tells them apart.
        let after = eigh(&h(values[0] + 1e-4 * (values[1] - values[0])))?;
        here = line_up(&after, &here, near(&here.values, &here.values)).0;
    }
    let mut out = vec![here];
    for w in values.windows(2) {
        let there = eigh(&h(w[1]))?;
        let here = &out[out.len() - 1];
        let close = near(&here.values, &there.values);
        out.push(go(h, w[0], here, w[1], &there, close)?);
    }
    Ok(out)
}

fn go(
    h: &mut dyn FnMut(f64) -> Vec<C64>,
    a: f64,
    here: &Eigh,
    b: f64,
    there: &Eigh,
    close: f64,
) -> Result<Eigh> {
    let (next, sure) = line_up(here, there, close);
    let middle = (a + b) / 2.0;
    if sure || !(a.min(b) < middle && middle < a.max(b)) {
        return Ok(next);
    }
    // Two of them may have met on the way, or only come near each other: look closer.
    let between = eigh(&h(middle))?;
    let between = go(h, a, here, middle, &between, close)?;
    go(h, middle, &between, b, there, close)
}
