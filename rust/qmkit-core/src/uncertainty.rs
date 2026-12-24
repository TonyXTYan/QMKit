//! Errors carried through any calculation (spec/api.md, `uncertainty`).
//!
//! [`propagate`] does all of it. The bindings hold the function on their own side, so what it is made of is public too: where to ask
//! the function ([`Inputs::beside`], [`Inputs::probes`], [`Inputs::samples`]) and what the answers say ([`Inputs::tangent`],
//! [`statistics`]).

use std::f64::consts::PI;

use crate::{invalid, Result};

/// Of an error: how far the derivative looks to either side, and twice as far.
const STEP: f64 = 0.1;
/// As a share of the largest number that goes in: less than this is nothing.
const ROUNDING: f64 = 1e-15;
/// The shares of a normal distribution below −σ and below +σ.
const SHARES: [f64; 2] = [0.158_655_253_931_457_05, 0.841_344_746_068_542_9];

/// Where five points stand for a normal distribution, in standard deviations, and what each weighs, without the one in the
/// middle: exact for powers up to the ninth.
fn five() -> [(f64, f64); 4] {
    let r = 10f64.sqrt();
    let (near, far) = ((5.0 - r).sqrt(), (5.0 + r).sqrt());
    let (w, v) = ((7.0 + 2.0 * r) / 60.0, (7.0 - 2.0 * r) / 60.0);
    [(near, w), (-near, w), (far, v), (-far, v)]
}

/// How far apart x − by and x + by are, once rounded.
fn apart(x: f64, by: f64) -> f64 {
    (x + by) - (x - by)
}

type Rows = Vec<Vec<f64>>;

/// The errors of the inputs: one standard deviation each, or their covariance matrix.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Errors<'a> {
    Independent(&'a [f64]),
    Covariance(&'a [Vec<f64>]),
}

fn all_errors(errors: &[f64]) -> bool {
    errors.iter().all(|v| *v >= 0.0 && v.is_finite())
}

/// The covariance matrix of these errors with this correlation matrix.
pub fn covariance(errors: &[f64], correlation: &[Vec<f64>]) -> Result<Rows> {
    if !all_errors(errors) {
        return invalid("errors must be a list of numbers that are not negative");
    }
    let n = errors.len();
    let square = correlation.len() == n && correlation.iter().all(|row| row.len() == n);
    if !square || correlation.iter().enumerate().any(|(i, row)| row[i] != 1.0) {
        return invalid("correlation must be a square matrix, as large as errors is long, with 1 on its diagonal");
    }
    let out: Rows = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| correlation[i][j] * errors[i] * errors[j])
                .collect()
        })
        .collect();
    root(&out)?;
    Ok(out)
}

/// The lower triangle L with LLᵀ = cov, as rows. A direction without spread gives a column of zeros. Where next to nothing is left of a
/// direction, it counts if the rest of the matrix agrees with it, and as the rounding of the matrix if not.
fn root(cov: &[Vec<f64>]) -> Result<Rows> {
    let n = cov.len();
    let like = |a: f64, b: f64| (a - b).abs() <= 1e-9 * b.abs();
    let square = cov.iter().all(|row| row.len() == n);
    if !square
        || (0..n).any(|i| (0..n).any(|j| !cov[i][j].is_finite() || !like(cov[i][j], cov[j][i])))
    {
        return invalid("a covariance matrix must be square, symmetric and finite");
    }
    let size: Vec<f64> = (0..n).map(|i| cov[i][i].max(0.0).sqrt()).collect();
    let mut l = vec![vec![0.0; n]; n];
    for j in 0..n {
        let less = |i: usize, m: usize| cov[i][m] - (0..j).map(|k| l[i][k] * l[m][k]).sum::<f64>();
        let rest: Vec<f64> = (0..n).map(|i| less(i, j)).collect();
        let slack = 1e-10 * size[j] * size[j];
        let agrees = || {
            (j + 1..n)
                .all(|i| rest[i] * rest[i] / rest[j] <= less(i, i) + 1e-10 * size[i] * size[i])
        };
        if rest[j] > slack || (rest[j] > (j + 1) as f64 * ROUNDING * size[j] * size[j] && agrees())
        {
            l[j][j] = rest[j].sqrt();
            for i in j + 1..n {
                l[i][j] = rest[i] / l[j][j];
            }
        } else if rest[j] < -slack || (j + 1..n).any(|i| rest[i].abs() > 1e-5 * size[j] * size[i]) {
            return invalid("no set of errors has this covariance matrix: it is not positive");
        }
    }
    Ok(l)
}

/// What the derivatives give: for each output its error, the root mean square distance of f from its tangent over the errors, and that
/// as a share of the error; for each input what its whole error changes; and the covariance of the outputs.
#[derive(Debug, Clone, PartialEq)]
pub struct Tangent {
    pub sigma: Vec<f64>,
    pub sigma_error: Vec<f64>,
    pub nonlinearity: Vec<f64>,
    pub contributions: Rows,
    pub covariance: Rows,
}

/// What a list of samples gives, for each output.
#[derive(Debug, Clone, PartialEq)]
pub struct Statistics {
    pub mean: Vec<f64>,
    pub sigma: Vec<f64>,
    pub low: Vec<f64>,
    pub high: Vec<f64>,
    pub sigma_error: Vec<f64>,
    pub covariance: Rows,
}

/// The inputs and their errors, checked.
#[derive(Debug, Clone, PartialEq)]
pub struct Inputs {
    pub values: Vec<f64>,
    pub sigma: Vec<f64>,
    root: Rows,
}

impl Inputs {
    pub fn new(values: &[f64], errors: Errors) -> Result<Self> {
        let n = values.len();
        if n == 0 || values.iter().any(|v| !v.is_finite()) {
            return invalid("values must be a list of finite numbers");
        }
        let long = match errors {
            Errors::Independent(e) => e.len(),
            Errors::Covariance(c) => c.len(),
        };
        if long != n {
            return invalid(
                "errors must hold one number for each value, or be their covariance matrix",
            );
        }
        let (sigma, root) = match errors {
            Errors::Independent(e) => {
                if !all_errors(e) {
                    return invalid("errors must not be negative");
                }
                let one = |i: usize| {
                    (0..n)
                        .map(|j| if i == j { e[i] } else { 0.0 })
                        .collect::<Vec<_>>()
                };
                (e.to_vec(), (0..n).map(one).collect())
            }
            Errors::Covariance(c) => {
                let root = root(c)?;
                ((0..n).map(|i| c[i][i].max(0.0).sqrt()).collect(), root)
            }
        };
        if (0..n).any(|i| sigma[i] > 0.0 && apart(values[i], STEP * sigma[i]) == 0.0) {
            return invalid("an error is too small beside its value to be told from none: give the value from a nearer origin, or an error of 0");
        }
        Ok(Inputs {
            values: values.to_vec(),
            sigma,
            root,
        })
    }

    fn moved(&self, by: impl Fn(usize) -> f64) -> Vec<f64> {
        self.values
            .iter()
            .enumerate()
            .map(|(i, v)| v + by(i))
            .collect()
    }

    /// The inputs that have an error.
    fn varied(&self) -> Vec<usize> {
        (0..self.values.len())
            .filter(|i| self.sigma[*i] > 0.0)
            .collect()
    }

    /// The directions, combinations of the inputs, that have a spread.
    fn directions(&self) -> Vec<usize> {
        (0..self.values.len())
            .filter(|j| self.root.iter().any(|row| row[*j] != 0.0))
            .collect()
    }

    /// The middle, then four points close to it along each input with an error. f has to accept all of them.
    pub fn beside(&self) -> Rows {
        let mut out = vec![self.values.clone()];
        for i in self.varied() {
            for s in [1.0, -1.0, 2.0, -2.0] {
                out.push(self.moved(|k| {
                    if k == i {
                        s * STEP * self.sigma[i]
                    } else {
                        0.0
                    }
                }));
            }
        }
        out
    }

    /// Points as far off as the errors reach: four along each direction, then one for each two directions together.
    pub fn probes(&self) -> Rows {
        let (used, l) = (self.directions(), &self.root);
        let mut out = Vec::new();
        for &j in &used {
            for (z, _) in five() {
                out.push(self.moved(|i| z * l[i][j]));
            }
        }
        let near = five()[0].0;
        for (a, &j) in used.iter().enumerate() {
            for &k in &used[a + 1..] {
                out.push(self.moved(|i| near * (l[i][j] + l[i][k])));
            }
        }
        out
    }

    /// What f gives at [`Inputs::beside`] and at [`Inputs::probes`] says how large the error is, and how far to trust that. Where f does
    /// not accept the probes, `far` is `None`.
    pub fn tangent(&self, near: &[Vec<f64>], far: Option<&[Vec<f64>]>) -> Result<Tangent> {
        let n = self.values.len();
        let (varied, used) = (self.varied(), self.directions());
        let probes = 4 * used.len() + used.len() * used.len().saturating_sub(1) / 2;
        let outputs = near.first().map_or(0, Vec::len);
        let shaped = |rows: &[Vec<f64>], count: usize| {
            rows.len() == count && rows.iter().all(|r| r.len() == outputs)
        };
        if outputs == 0
            || !shaped(near, 1 + 4 * varied.len())
            || !far.is_none_or(|f| shaped(f, probes))
        {
            return invalid("f must give as many numbers each time");
        }
        let centre = &near[0];
        let mut slope = vec![vec![0.0; outputs]; n];
        for (q, &i) in varied.iter().enumerate() {
            let at = &near[1 + 4 * q..];
            let (x, by) = (self.values[i], STEP * self.sigma[i]);
            let (near, far) = (apart(x, by), apart(x, 2.0 * by));
            for o in 0..outputs {
                let steep = 4.0 * (at[0][o] - at[1][o]) / near - (at[2][o] - at[3][o]) / far;
                slope[i][o] = self.sigma[i] * steep / 3.0;
            }
        }
        let along = |j: usize, o: usize| -> f64 {
            varied
                .iter()
                .map(|&i| self.root[i][j] * slope[i][o] / self.sigma[i])
                .sum()
        };
        let along: Rows = used
            .iter()
            .map(|&j| (0..outputs).map(|o| along(j, o)).collect())
            .collect();
        let covariance: Rows = (0..outputs)
            .map(|a| {
                (0..outputs)
                    .map(|b| along.iter().map(|d| d[a] * d[b]).sum())
                    .collect()
            })
            .collect();
        let sigma: Vec<f64> = (0..outputs).map(|o| covariance[o][o].sqrt()).collect();
        let stray: Vec<(f64, f64)> = (0..outputs)
            .map(|o| {
                far.map_or((f64::INFINITY, centre[o].abs()), |far| {
                    stray(centre[o], &along, far, o)
                })
            })
            .collect();
        // Where all that f does is lost in the rounding, which the short step of the derivative magnifies, f counts as constant.
        let share = |((off, size), all): (&(f64, f64), &f64)| {
            if *off <= ROUNDING * size && *all <= ROUNDING / STEP * size {
                0.0
            } else {
                off / all
            }
        };
        Ok(Tangent {
            nonlinearity: stray.iter().zip(&sigma).map(share).collect(),
            contributions: slope
                .iter()
                .map(|row| row.iter().map(|v| v.abs()).collect())
                .collect(),
            sigma,
            sigma_error: stray.iter().map(|(off, _)| *off).collect(),
            covariance,
        })
    }

    /// Points spread as the errors are, from numbers between 0 and 1: two of those give two normal ones (Box and Muller).
    pub fn samples(&self, count: usize, mut random: impl FnMut() -> f64) -> Result<Rows> {
        let n = self.values.len();
        let mut normal = Vec::with_capacity(count * n + 1);
        while normal.len() < count * n {
            let (u, v) = (random(), random());
            if !(0.0..1.0).contains(&u) || !(0.0..1.0).contains(&v) {
                return invalid("random must give numbers from 0 up to but not 1");
            }
            let r = (-2.0 * (1.0 - u).ln()).sqrt();
            normal.extend([r * (2.0 * PI * v).cos(), r * (2.0 * PI * v).sin()]);
        }
        Ok(normal
            .chunks_exact(n)
            .take(count)
            .map(|z| self.moved(|i| self.root[i].iter().zip(z).map(|(l, w)| l * w).sum::<f64>()))
            .collect())
    }
}

/// The root mean square distance of f from its tangent over the errors, and the largest number that f gave.
fn stray(centre: f64, along: &[Vec<f64>], far: &[Vec<f64>], o: usize) -> (f64, f64) {
    let (mut square, mut shift, mut size) = (0.0, 0.0, centre.abs());
    let points = five();
    for (j, d) in along.iter().enumerate() {
        let (mut mean, mut mean2) = (0.0, 0.0);
        for (k, (z, w)) in points.iter().enumerate() {
            let value = far[4 * j + k][o];
            let off = value - centre - z * d[o];
            size = size.max(value.abs());
            mean += w * off;
            mean2 += w * off * off;
        }
        shift += mean;
        square += mean2 - mean * mean;
    }
    let (n, near2) = (along.len(), points[0].0 * points[0].0);
    let mut pairs = far[4 * n..].iter();
    for a in 0..n {
        for b in a + 1..n {
            let both = pairs.next().map_or(f64::NAN, |row| row[o]);
            square += ((both - far[4 * a][o] - far[4 * b][o] + centre) / near2).powi(2);
        }
    }
    let v = (square.max(0.0) + shift * shift).sqrt();
    if v.is_nan() || square.is_nan() {
        (f64::INFINITY, size)
    } else {
        (v, size)
    }
}

/// The statistics of what f gave at each sample.
pub fn statistics(rows: &[Vec<f64>]) -> Result<Statistics> {
    let (count, outputs) = (rows.len(), rows.first().map_or(0, Vec::len));
    if count < 2 || outputs == 0 || rows.iter().any(|r| r.len() != outputs) {
        return invalid("f must give as many numbers each time");
    }
    let many = count as f64;
    // Counted from the first sample, so that a large offset costs no digits.
    let first = &rows[0];
    let lead: Vec<f64> = (0..outputs)
        .map(|o| rows.iter().map(|r| r[o] - first[o]).sum::<f64>() / many)
        .collect();
    let mean = (0..outputs).map(|o| first[o] + lead[o]).collect();
    let off = |r: &[f64], o: usize| r[o] - first[o] - lead[o];
    let covariance: Rows = (0..outputs)
        .map(|a| {
            (0..outputs)
                .map(|b| rows.iter().map(|r| off(r, a) * off(r, b)).sum::<f64>() / (many - 1.0))
                .collect()
        })
        .collect();
    let sigma: Vec<f64> = (0..outputs).map(|o| covariance[o][o].sqrt()).collect();
    let sigma_error = (0..outputs)
        .map(|o| {
            let second = sigma[o] * sigma[o] * (many - 1.0) / many;
            if !(second > 0.0) {
                return 0.0;
            }
            let fourth = rows.iter().map(|r| off(r, o).powi(4)).sum::<f64>() / many;
            sigma[o] * ((fourth / (second * second) - 1.0).max(0.0) / (4.0 * many)).sqrt()
        })
        .collect();
    let mut edges = SHARES.map(|_| Vec::with_capacity(outputs));
    for o in 0..outputs {
        let mut sorted: Vec<f64> = rows.iter().map(|r| r[o]).collect();
        sorted.sort_by(f64::total_cmp);
        for (edge, share) in edges.iter_mut().zip(SHARES) {
            let at = share * (many - 1.0);
            let i = at as usize;
            edge.push(sorted[i] + at.fract() * (sorted[i + 1] - sorted[i]));
        }
    }
    let [low, high] = edges;
    Ok(Statistics {
        mean,
        sigma,
        low,
        high,
        sigma_error,
        covariance,
    })
}

/// How [`propagate`] finds the error.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Method {
    /// By derivatives, and by sampling where f is not straight enough over the errors.
    #[default]
    Auto,
    Derivative,
    Sampling,
}

/// One value for each output of f. What only the derivatives say is `None` where they were not asked.
#[derive(Debug, Clone, PartialEq)]
pub struct Propagated {
    pub value: Vec<f64>,
    pub sigma: Vec<f64>,
    pub low: Vec<f64>,
    pub high: Vec<f64>,
    pub mean: Vec<f64>,
    /// `Derivative` or `Sampling`.
    pub method: Method,
    pub sigma_error: Vec<f64>,
    pub nonlinearity: Option<Vec<f64>>,
    pub linear: Option<bool>,
    pub contributions: Option<Rows>,
    pub covariance: Rows,
}

/// The settings of [`propagate`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Options {
    pub method: Method,
    pub tolerance: f64,
    pub samples: usize,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            method: Method::Auto,
            tolerance: 0.1,
            samples: 2000,
        }
    }
}

/// What f gives at a place that it has to accept.
fn finite(f: &mut impl FnMut(&[f64]) -> Result<Vec<f64>>, x: &[f64]) -> Result<Vec<f64>> {
    let out = f(x)?;
    if out.iter().all(|v| v.is_finite()) {
        return Ok(out);
    }
    invalid(format!(
        "f gives {out:?} at {x:?}, which lies within the errors"
    ))
}

/// Carries the errors of `values` through `f`. `random` gives numbers from 0 up to but not 1, and is asked only for sampling.
pub fn propagate(
    mut f: impl FnMut(&[f64]) -> Result<Vec<f64>>,
    values: &[f64],
    errors: Errors,
    options: Options,
    random: impl FnMut() -> f64,
) -> Result<Propagated> {
    let Options {
        method,
        tolerance,
        samples,
    } = options;
    if !(tolerance >= 0.0) {
        return invalid(format!("tolerance must not be negative, got {tolerance}"));
    }
    if samples < 10 {
        return invalid(format!(
            "samples must be a whole number from 10, got {samples}"
        ));
    }
    let inputs = Inputs::new(values, errors)?;
    let mut told = None;
    let mut value = None;
    if method != Method::Sampling {
        let near: Rows = inputs
            .beside()
            .iter()
            .map(|x| finite(&mut f, x))
            .collect::<Result<_>>()?;
        let far: Option<Rows> = inputs
            .probes()
            .iter()
            .map(|x| f(x))
            .collect::<Result<_>>()
            .ok();
        let t = inputs.tangent(&near, far.as_deref())?;
        let centre = near[0].clone();
        let linear = t.nonlinearity.iter().all(|v| *v <= tolerance);
        if linear || method == Method::Derivative {
            let shifted = |by: f64| -> Vec<f64> {
                centre
                    .iter()
                    .zip(&t.sigma)
                    .map(|(c, s)| c + by * s)
                    .collect()
            };
            return Ok(Propagated {
                low: shifted(-1.0),
                high: shifted(1.0),
                mean: centre.clone(),
                value: centre,
                sigma: t.sigma,
                method: Method::Derivative,
                sigma_error: t.sigma_error,
                nonlinearity: Some(t.nonlinearity),
                linear: Some(linear),
                contributions: Some(t.contributions),
                covariance: t.covariance,
            });
        }
        value = Some(centre);
        told = Some(t);
    }
    let value = match value {
        Some(centre) => centre,
        None => finite(&mut f, &inputs.values)?,
    };
    let rows: Rows = inputs
        .samples(samples, random)?
        .iter()
        .map(|x| finite(&mut f, x))
        .collect::<Result<_>>()?;
    if rows.iter().any(|row| row.len() != value.len()) {
        return invalid("f must give as many numbers each time");
    }
    let s = statistics(&rows)?;
    Ok(Propagated {
        value,
        sigma: s.sigma,
        low: s.low,
        high: s.high,
        mean: s.mean,
        method: Method::Sampling,
        sigma_error: s.sigma_error,
        linear: told.as_ref().map(|_| false),
        nonlinearity: told.as_ref().map(|t| t.nonlinearity.clone()),
        contributions: told.map(|t| t.contributions),
        covariance: s.covariance,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_straight_line_needs_no_samples() {
        let f = |x: &[f64]| Ok(vec![x[0] + 2.0 * x[1]]);
        let got = propagate(
            f,
            &[1.0, 2.0],
            Errors::Independent(&[0.3, 0.2]),
            Options::default(),
            || 0.5,
        )
        .unwrap();
        assert_eq!((got.method, got.linear), (Method::Derivative, Some(true)));
        assert!((got.sigma[0] - 0.5).abs() < 1e-12);
    }

    #[test]
    fn f_has_to_give_as_many_numbers_each_time() {
        let sampling = Options {
            method: Method::Sampling,
            ..Options::default()
        };
        let f = |x: &[f64]| Ok(vec![0.0; if x[0] == 1.0 { 1 } else { 2 }]);
        for (errors, options) in [([0.1], Options::default()), ([0.1], sampling)] {
            assert!(propagate(f, &[1.0], Errors::Independent(&errors), options, || 0.3).is_err());
        }
    }

    #[test]
    fn where_f_refuses_the_errors_the_derivative_is_not_trusted() {
        let f = |x: &[f64]| {
            if x[0] > 0.0 {
                Ok(vec![x[0]])
            } else {
                invalid("no")
            }
        };
        let run = |method| {
            let options = Options {
                method,
                ..Options::default()
            };
            propagate(f, &[1.0], Errors::Independent(&[0.6]), options, || 0.01)
        };
        let got = run(Method::Derivative).unwrap();
        assert_eq!(
            (got.linear, got.sigma_error[0]),
            (Some(false), f64::INFINITY)
        );
        assert_eq!(run(Method::Auto).unwrap().method, Method::Sampling);
    }
}
