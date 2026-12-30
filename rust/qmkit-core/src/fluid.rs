//! A flat quantum fluid: its energies by scale, its vortices, the flow of energy between scales, and a loop that acts on its sound
//! (spec/api.md, `fluid`).

use std::collections::{HashMap, HashSet, VecDeque};
use std::f64::consts::PI;
use std::sync::Arc;

use rustfft::{Fft, FftPlanner};

use crate::evolve2d::transpose;
use crate::{bisect, invalid, positive, scaled_product, Grid, Grid2D, Result, C64};

/// n = r²/(r² + CORE·ξ²) has the right slope in the middle of a vortex (Bradley and Anderson, PRX 2, 041001).
const CORE: f64 = 1.0 / (0.8249 * 0.8249);
/// The least density, as a share of the usual one, that a smooth flow is worked out with.
const THIN: f64 = 1e-3;

/// What a gas becomes that a trap squeezes flat.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Flat {
    /// √(ħ/mω)
    pub thickness: f64,
    /// g̃ = √(8π)·a/thickness, which has no units
    pub strength: f64,
    /// g̃ħ²/m
    pub g: f64,
}

pub fn flat(a: f64, omega: f64, m: f64, hbar: f64) -> Result<Flat> {
    positive(&[("a", a), ("omega", omega), ("m", m), ("hbar", hbar)])?;
    let thickness = (hbar / (m * omega)).sqrt();
    let strength = (8.0 * PI).sqrt() * a / thickness;
    Ok(Flat {
        thickness,
        strength,
        g: strength * hbar * hbar / m,
    })
}

/// Labelled positions of two point vortices, their separation and angular velocity.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct VortexPair {
    pub x1: f64,
    pub y1: f64,
    pub x2: f64,
    pub y2: f64,
    pub distance: f64,
    pub omega: f64,
}

/// Two equal signed circulations in the open plane. Positive circulation turns anticlockwise.
pub fn vortex_pair(
    x1: f64,
    y1: f64,
    x2: f64,
    y2: f64,
    circulation: f64,
    t: f64,
) -> Result<VortexPair> {
    if ![x1, y1, x2, y2, circulation, t]
        .iter()
        .all(|x| x.is_finite())
    {
        return invalid("a vortex pair needs six finite real numbers");
    }
    let (dx, dy) = (x1 - x2, y1 - y2);
    let distance = dx.hypot(dy);
    if distance == 0.0 || !distance.is_finite() {
        return invalid("the vortex separation must be finite and positive");
    }
    // The angle can remain finite and non-zero when d² overflows or omega rounds to zero.
    let gamma = circulation.abs();
    let omega = scaled_product(&[gamma], &[PI, distance, distance], false).copysign(circulation);
    let scale = [2.0 * PI, distance, distance];
    let direction = circulation.signum() * t.signum();
    let half = direction * scaled_product(&[gamma, t.abs()], &scale, false);
    if !omega.is_finite() || !half.is_finite() {
        return invalid("the vortex rate or turn is too large");
    }
    let (s, c) = half.sin_cos();
    // Rotate the separation through half the turn to obtain the direction of the chord.
    // For tiny turns compute the chord before rounding its angle to a subnormal.
    let chord = |v: f64| {
        if half.abs() < f64::MIN_POSITIVE {
            direction * v.signum() * scaled_product(&[gamma, t.abs(), v.abs()], &scale, false)
        } else {
            v * s
        }
    };
    let (u, v) = (chord(dx), chord(dy));
    let (x, y) = (-s * u - c * v, c * u - s * v);
    let (x1, y1, x2, y2) = (x1 + x, y1 + y, x2 - x, y2 - y);
    if ![x1, y1, x2, y2].iter().all(|x| x.is_finite()) {
        return invalid("a vortex position is outside the finite range");
    }
    Ok(VortexPair {
        x1,
        y1,
        x2,
        y2,
        distance,
        omega,
    })
}

/// A sound mode after a given number of midpoint steps.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DampedMode {
    pub q: f64,
    pub p: f64,
    /// Energy passed to the bath in these steps, in units where the mode holds (q²+p²)/2.
    pub loss: f64,
}

/// One linear sound mode with q′ = ωp and p′ = −ωq − 2Γp.
pub fn damped_mode(
    omega: f64,
    rate: f64,
    mut q: f64,
    mut p: f64,
    dt: f64,
    steps: usize,
) -> Result<DampedMode> {
    if ![omega, rate, q, p, dt].iter().all(|x| x.is_finite())
        || omega < 0.0
        || rate < 0.0
        || dt <= 0.0
    {
        return invalid(
            "a damped mode needs finite inputs, non-negative omega and rate and positive dt",
        );
    }
    if steps > 1_000_000 {
        return invalid("a damped mode takes at most 1000000 steps");
    }
    let (turn, drag) = (omega * dt, rate * dt);
    let (a, twice) = (turn / 2.0, 2.0 * drag);
    let d = 1.0 + drag + a * a;
    if !d.is_finite() || !twice.is_finite() {
        return invalid("dt is too large for this mode");
    }
    let mut loss = 0.0;
    for _ in 0..steps {
        let mid = (p - a * q) / d;
        q += turn * mid;
        p = 2.0 * mid - p;
        loss += twice * mid * mid;
    }
    if ![q, p, loss].iter().all(|x| x.is_finite()) {
        return invalid("the mode or its loss is too large");
    }
    Ok(DampedMode { q, p, loss })
}

fn middle(g: &Grid) -> f64 {
    g.x[0] + g.length / 2.0
}

/// A box with a flat bottom and walls that climb to `height` over about `edge`.
pub fn walls(grid: &Grid2D, side: f64, height: f64, edge: f64) -> Result<Vec<f64>> {
    positive(&[("side", side), ("edge", edge)])?;
    let (cx, cy) = (middle(&grid.gx), middle(&grid.gy));
    let mut out = Vec::with_capacity(grid.size());
    for x in &grid.gx.x {
        for y in &grid.gy.x {
            let far = (x - cx).abs().max((y - cy).abs()) - side / 2.0;
            out.push(height / 2.0 * (1.0 + (far / edge).tanh()));
        }
    }
    Ok(out)
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Vortex {
    pub x: f64,
    pub y: f64,
    /// 1 if it turns anticlockwise and −1 if clockwise.
    pub sign: i32,
}

/// The share of vortices whose nearest neighbour turns the same way: ½ for signs drawn by lot, less for pairs and more for groups.
pub fn likeness(vortices: &[Vortex]) -> f64 {
    if vortices.len() < 2 {
        return 0.5;
    }
    let same = vortices.iter().enumerate().filter(|(i, a)| {
        let (mut far, mut sign) = (f64::INFINITY, 0);
        for (j, b) in vortices.iter().enumerate() {
            let d = (a.x - b.x).powi(2) + (a.y - b.y).powi(2);
            if j != *i && d < far {
                (far, sign) = (d, b.sign);
            }
        }
        sign == a.sign
    });
    same.count() as f64 / vortices.len() as f64
}

/// A gap of one or two time units and the remaining counts. Zero marks the end of a block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NextGap {
    pub gap: u32,
    pub short: u32,
    pub long: u32,
}

/// Choose the preferred observation interval when it is still available.
pub fn next_gap(short: u32, long: u32, prefer_long: bool) -> NextGap {
    if long > 0 && (prefer_long || short == 0) {
        NextGap {
            gap: 2,
            short,
            long: long - 1,
        }
    } else if short > 0 {
        NextGap {
            gap: 1,
            short: short - 1,
            long,
        }
    } else {
        NextGap {
            gap: 0,
            short,
            long,
        }
    }
}

/// A displacement from vortex i in one picture to vortex j in the next.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Link {
    pub i: usize,
    pub j: usize,
    pub dx: f64,
    pub dy: f64,
}

/// Reciprocal links and counts of all candidates within reach for each vortex.
#[derive(Debug, Clone, PartialEq)]
pub struct Links {
    pub links: Vec<Link>,
    pub before: Vec<usize>,
    pub after: Vec<usize>,
}

/// Link same-sign vortices only when each is the other’s sole candidate within reach.
/// Reach must be less than half either length to exclude a second image.
pub fn link(
    before: &[Vortex],
    after: &[Vortex],
    reach: f64,
    period: Option<[f64; 2]>,
) -> Result<Links> {
    match_vortices(before, after, reach, period, false)
}

/// As in [`link`], but require each vortex to be the unique nearest candidate of the other.
/// A tie for the shortest distance at either end leaves the pair unlinked.
pub fn nearest(
    before: &[Vortex],
    after: &[Vortex],
    reach: f64,
    period: Option<[f64; 2]>,
) -> Result<Links> {
    match_vortices(before, after, reach, period, true)
}

fn match_vortices(
    before: &[Vortex],
    after: &[Vortex],
    reach: f64,
    period: Option<[f64; 2]>,
    nearest: bool,
) -> Result<Links> {
    #[derive(Clone, Default)]
    struct Choice {
        count: usize,
        best: (i8, f64),
        link: Option<Link>,
    }
    if !reach.is_finite() || reach <= 0.0 {
        return invalid("reach must be finite and positive");
    }
    if let Some(lengths) = period {
        if lengths.iter().any(|l| !l.is_finite() || *l <= 2.0 * reach) {
            return invalid("period needs two finite lengths above twice the reach");
        }
    }
    if before
        .iter()
        .chain(after)
        .any(|v| !v.x.is_finite() || !v.y.is_finite() || !matches!(v.sign, -1 | 1))
    {
        return invalid("each vortex needs finite coordinates and sign 1 or -1");
    }
    let step = |d: f64, axis: usize| match period {
        None => d,
        Some(lengths) => {
            let l = lengths[axis];
            let r = d % l;
            if r.abs() > l / 2.0 {
                r - l.copysign(r)
            } else {
                r
            }
        }
    };
    let mut left = vec![Choice::default(); before.len()];
    let mut right = vec![Choice::default(); after.len()];
    for (i, a) in before.iter().enumerate() {
        for (j, b) in after.iter().enumerate() {
            if a.sign != b.sign {
                continue;
            }
            let (dx, dy) = (step(b.x - a.x, 0), step(b.y - a.y, 1));
            // Rank squares before rounding the root. Use a common power of two
            // in each extreme range so scaling preserves equal grid distances.
            let square = dx * dx + dy * dy;
            let (band, scale) = if square < f64::MIN_POSITIVE {
                (-1, 2.0_f64.powi(600))
            } else if square.is_infinite() {
                (1, 2.0_f64.powi(-600))
            } else {
                (0, 1.0)
            };
            let square = if band == 0 {
                square
            } else {
                let (x, y) = (dx * scale, dy * scale);
                x * x + y * y
            };
            if square.sqrt() / scale <= reach {
                // For the sole-candidate rule all choices tie. A tie erases the
                // choice but keeps the minimum in case a closer one follows.
                let score = if nearest { (band, square) } else { (0, 0.0) };
                for end in [&mut left[i], &mut right[j]] {
                    end.count += 1;
                    if end.count == 1 || score < end.best {
                        end.best = score;
                        end.link = Some(Link { i, j, dx, dy });
                    } else if score == end.best {
                        end.link = None;
                    }
                }
            }
        }
    }
    let links = left
        .iter()
        .filter_map(|a| a.link)
        .filter(|e| right[e.j].link == Some(*e))
        .collect();
    Ok(Links {
        links,
        before: left.into_iter().map(|a| a.count).collect(),
        after: right.into_iter().map(|b| b.count).collect(),
    })
}

/// Vortex paths in grid units. The points are face centres, and a closed path
/// repeats its first point. The two lists of cells give their lower corners.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Worldlines {
    pub paths: Vec<Vec<[f64; 3]>>,
    pub ambiguous: Vec<[usize; 3]>,
    pub masked: Vec<[usize; 3]>,
}

enum Cell {
    Empty,
    Ambiguous,
    Segment([usize; 2]),
}

/// The inward and outward crossings, if present. Indices run round each face
/// anticlockwise as seen from outside, with vertex number x + 2y + 4t.
fn crossings(p: [f64; 8]) -> Cell {
    let faces = [
        [0, 4, 6, 2],
        [1, 3, 7, 5],
        [0, 1, 5, 4],
        [2, 6, 7, 3],
        [0, 2, 3, 1],
        [4, 5, 7, 6],
    ];
    let mut pair = [None; 2];
    for (face, corners) in faces.iter().enumerate() {
        // Unwrapped differences telescope. Only integer turns survive.
        let mut turns = 0;
        for i in 0..4 {
            let d = p[corners[(i + 1) % 4]] - p[corners[i]];
            if (d.abs() - PI).abs() <= 1e-12 {
                return Cell::Ambiguous;
            }
            turns += i32::from(d < -PI) - i32::from(d > PI);
        }
        if turns != 0 && pair[usize::from(turns > 0)].replace(face).is_some() {
            return Cell::Ambiguous;
        }
    }
    match pair {
        [None, None] => Cell::Empty,
        [Some(entry), Some(exit)] => Cell::Segment([entry, exit]),
        _ => Cell::Ambiguous,
    }
}

/// Follow the winding of the phase through space and time. Phases run fastest
/// in x, then y, then time. Use NaN where the phase is undefined. Only the
/// spatial axes can wrap. Stop at a mask or an ambiguous cell without pairing
/// its crossings. A coarse sample can miss a whole turn of the phase.
pub fn worldlines(phases: &[f64], shape: [usize; 3], periodic: bool) -> Result<Worldlines> {
    let [nx, ny, nt] = shape;
    let minimum = if periodic { 3 } else { 2 };
    if nx < minimum
        || ny < minimum
        || nt < 2
        || nx.checked_mul(ny).and_then(|n| n.checked_mul(nt)) != Some(phases.len())
    {
        return invalid("expected nx × ny × nt samples, at least two along each axis and three along periodic axes");
    }
    if phases.iter().any(|p| p.abs() > PI) {
        return invalid("phases must lie in [-π, π] or be NaN");
    }
    // Integer half-steps make two copies of a shared face identical.
    let mut result = Worldlines::default();
    let mut starts = Vec::new();
    let mut next = HashMap::new();
    let mut incoming = HashSet::new();
    let trim = usize::from(!periodic);
    for t in 0..nt - 1 {
        for y in 0..ny - trim {
            for x in 0..nx - trim {
                let p = std::array::from_fn(|i| {
                    let u = (x + (i & 1)) % nx;
                    let v = (y + ((i >> 1) & 1)) % ny;
                    phases[u + nx * (v + ny * (t + (i >> 2)))]
                });
                if p.iter().any(|v| v.is_nan()) {
                    result.masked.push([x, y, t]);
                    continue;
                }
                match crossings(p) {
                    Cell::Ambiguous => result.ambiguous.push([x, y, t]),
                    Cell::Empty => {}
                    Cell::Segment(faces) => {
                        let [a, b] = faces.map(|face| {
                            let mut point = [2 * x + 1, 2 * y + 1, 2 * t + 1];
                            let axis = face / 2;
                            point[axis] = (point[axis] - 1 + 2 * (face % 2)) % (2 * shape[axis]);
                            point
                        });
                        starts.push(a);
                        next.insert(a, b);
                        incoming.insert(b);
                    }
                }
            }
        }
    }
    // Walk open paths first. Remaining segments belong to cycles, which
    // start at the first unused segment in scan order.
    let centre = |point: [usize; 3]| point.map(|c| c as f64 / 2.0);
    for cycle in [false, true] {
        for &start in &starts {
            if incoming.contains(&start) != cycle || !next.contains_key(&start) {
                continue;
            }
            let mut path = vec![centre(start)];
            let mut at = start;
            while let Some(to) = next.remove(&at) {
                path.push(centre(to));
                at = to;
            }
            result.paths.push(path);
        }
    }
    Ok(result)
}

/// J₀ or J₂, by its series, and by Hankel's from where that loses digits: good to about 1e-11.
fn bessel_even(n: usize, z: f64) -> f64 {
    let order = n as f64;
    if z < 14.0 {
        let mut term = if n == 0 { 1.0 } else { z * z / 8.0 };
        let mut sum = term;
        for j in 1..48 {
            let j = f64::from(j);
            term *= -z * z / (4.0 * j * (j + order));
            sum += term;
            if term.abs() < 1e-18 {
                break;
            }
        }
        return sum;
    }
    let (mut p, mut q, mut term) = (1.0, 0.0, 1.0_f64);
    for j in 1..26 {
        let odd = f64::from(2 * j - 1);
        term *= (4.0 * order * order - odd * odd) / (8.0 * f64::from(j) * z);
        let part = if (j / 2) % 2 == 1 { -term } else { term };
        *(if j % 2 == 1 { &mut q } else { &mut p }) += part;
        if term.abs() < 1e-18 {
            break;
        }
    }
    let at = z - order * PI / 2.0 - PI / 4.0;
    (2.0 / (PI * z)).sqrt() * (p * at.cos() - q * at.sin())
}

/// The amplitudes (u, −v) of a mode and the static structure factor at zero temperature.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Bogoliubov {
    pub u: f64,
    pub v: f64,
    pub structure: f64,
}

/// Total mass and momentum, centre-of-mass velocity and the split of the kinetic energy.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Motion {
    pub mass: f64,
    pub px: f64,
    pub py: f64,
    pub vx: f64,
    pub vy: f64,
    /// Kinetic energy in the laboratory.
    pub kinetic: f64,
    /// Kinetic energy of the centre of mass.
    pub bulk: f64,
    /// Kinetic energy in the frame of the centre of mass, including density gradients.
    pub internal: f64,
}

/// Where the energy sits, one number to each wavenumber `k`. In rings, the sum of a part times the width of a ring is its energy.
#[derive(Debug, Clone, PartialEq)]
pub struct Spectra {
    pub k: Vec<f64>,
    pub vortical: Vec<f64>,
    pub sound: Vec<f64>,
    pub pressure: Vec<f64>,
    pub squeezed: Vec<f64>,
}

/// Who gives energy to the motion that is left when everything shorter than a scale is smoothed away.
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct Budget {
    pub held: f64,
    pub up: f64,
    pub pressure: f64,
    pub beams: f64,
    pub looped: f64,
}

/// `density` is the usual one, n₀, and the push of the atoms on each other is g|ψ|².
pub struct Gas {
    pub grid: Grid2D,
    pub g: f64,
    pub density: f64,
    pub m: f64,
    pub hbar: f64,
    /// g·n₀
    pub mu: f64,
    /// ħ/√(m·mu)
    pub healing: f64,
    /// Of sound, √(mu/m)
    pub speed: f64,
    /// The longest step in time that leaves the fluid at rest in peace on this grid.
    pub longest_step: f64,
    /// The wavenumbers of each axis in FFT order, and the same with none for the one wave that is its own opposite.
    k: [Vec<f64>; 2],
    slope: [Vec<f64>; 2],
    fx: [Arc<dyn Fft<f64>>; 2],
    fy: [Arc<dyn Fft<f64>>; 2],
}

type Field = Vec<C64>;
fn re(z: f64) -> C64 {
    C64::new(z, 0.0)
}
fn times_i(z: C64, by: f64) -> C64 {
    C64::new(-by * z.im, by * z.re)
}

impl Gas {
    pub fn new(grid: &Grid2D, g: f64, density: f64, m: f64, hbar: f64) -> Result<Gas> {
        positive(&[("g", g), ("density", density), ("m", m), ("hbar", hbar)])?;
        for n in [grid.gx.n, grid.gy.n] {
            if n < 4 || !n.is_power_of_two() {
                return invalid(format!(
                    "fluid needs a power of two from 4 along each axis, got {n}"
                ));
            }
        }
        let waves = |g: &Grid| -> Vec<f64> {
            (0..g.n)
                .map(|j| (j as f64 - if j < g.n / 2 { 0.0 } else { g.n as f64 }) * g.dk)
                .collect()
        };
        let k = [waves(&grid.gx), waves(&grid.gy)];
        let slope = k.clone().map(|mut k| {
            let half = k.len() / 2;
            k[half] = 0.0;
            k
        });
        let mut planner = FftPlanner::new();
        let mut both = |n| [planner.plan_fft_forward(n), planner.plan_fft_inverse(n)];
        let mu = g * density;
        // In a step the shortest wave turns by its kinetic energy, and by up to 2·arctan(mu·dt/ħ) more by the push. Half a turn in all is
        // too much.
        let top = |k: &[f64]| k[k.len() / 2].powi(2);
        let turn = hbar * (top(&k[0]) + top(&k[1])) / (2.0 * m);
        let longest_step = bisect(
            |dt| turn * dt + 2.0 * (mu * dt / hbar).atan() - PI,
            0.0,
            PI / turn,
        );
        Ok(Gas {
            grid: grid.clone(),
            g,
            density,
            m,
            hbar,
            mu,
            healing: hbar / (m * mu).sqrt(),
            speed: (mu / m).sqrt(),
            longest_step,
            k,
            slope,
            fx: both(grid.gx.n),
            fy: both(grid.gy.n),
        })
    }

    /// Of sound with the wavenumber k, after Bogoliubov.
    pub fn frequency(&self, k: f64) -> f64 {
        let free = (self.hbar * k).powi(2) / (2.0 * self.m);
        (free * (free + 2.0 * self.mu)).sqrt() / self.hbar
    }

    /// A mode of a uniform gas, with u² − v² = 1.
    pub fn bogoliubov(&self, k: f64) -> Result<Bogoliubov> {
        if k <= 0.0 || !k.is_finite() {
            return invalid("bogoliubov needs wavenumbers above 0");
        }
        let x = k * (self.healing / 2.0);
        let y = x.hypot(1.0);
        let structure = x / y;
        let scale = 2.0 * structure.sqrt();
        Ok(Bogoliubov {
            u: (1.0 + structure) / scale,
            // 1 − S = 1 / (y²(1 + S)), even for short waves where S rounds to 1.
            v: 1.0 / scale / (1.0 + structure) / y / y,
            structure,
        })
    }

    /// The rate beyond which a loop that looks every `time`, and holds its answer, feeds this wave: none from a quarter of a turn on.
    pub fn fastest_fading(&self, k: f64, time: f64) -> Result<f64> {
        positive(&[("time", time)])?;
        let w = self.frequency(k);
        let turn = w * time;
        Ok(match turn {
            t if !(t > 0.0) => 1.0 / time,
            t if t < PI / 2.0 => t.cos() * w * w * time / (4.0 * (t / 2.0).sin().powi(2)),
            _ => 0.0,
        })
    }

    fn transform(&self, f: &mut Field, way: usize) {
        let (nx, ny) = (self.grid.gx.n, self.grid.gy.n);
        let mut turned = vec![re(0.0); f.len()];
        self.fy[way].process(f);
        transpose(f, &mut turned, nx, ny);
        self.fx[way].process(&mut turned);
        transpose(&turned, f, ny, nx);
        if way == 1 {
            let share = 1.0 / f.len() as f64;
            f.iter_mut().for_each(|z| *z *= share);
        }
    }
    fn forward(&self, mut f: Field) -> Field {
        self.transform(&mut f, 0);
        f
    }
    fn back(&self, mut f: Field) -> Field {
        self.transform(&mut f, 1);
        f
    }
    fn waves(&self, f: impl Iterator<Item = f64>) -> Field {
        self.forward(f.map(re).collect())
    }
    /// `f` with each value and its two wavenumbers.
    fn each(&self, f: &Field, k: &[Vec<f64>; 2], to: impl Fn(C64, f64, f64) -> C64) -> Field {
        let ny = k[1].len();
        f.iter()
            .enumerate()
            .map(|(q, z)| to(*z, k[0][q / ny], k[1][q % ny]))
            .collect()
    }
    /// The slopes along x and along y of what has these waves.
    fn slopes(&self, waves: &Field) -> [Field; 2] {
        [
            self.back(self.each(waves, &self.slope, |z, kx, _| times_i(z, kx))),
            self.back(self.each(waves, &self.slope, |z, _, ky| times_i(z, ky))),
        ]
    }

    /// ∫ħ²|∇ψ|²/2m + V|ψ|² + g(|ψ|² − n₀)²/2, which is zero for the fluid at rest.
    pub fn energy(&self, psi: &[C64], v: Option<&[f64]>) -> Result<f64> {
        self.grid.check("psi", psi.len())?;
        let ny = self.grid.gy.n;
        let waves = self.forward(psi.to_vec());
        let moving: f64 = waves
            .iter()
            .enumerate()
            .map(|(q, z)| (self.k[0][q / ny].powi(2) + self.k[1][q % ny].powi(2)) * z.norm_sqr())
            .sum();
        let mut sum = self.hbar * self.hbar / (2.0 * self.m) * moving / psi.len() as f64;
        for p in psi {
            sum += self.g / 2.0 * (p.norm_sqr() - self.density).powi(2);
        }
        if let Some(v) = v {
            self.grid.check("V", v.len())?;
            sum += v
                .iter()
                .zip(psi)
                .map(|(v, p)| v * p.norm_sqr())
                .sum::<f64>();
        }
        Ok(sum * self.grid.da())
    }

    /// The motion of a non-empty cloud, with no vector potential. The field need not be normalised.
    pub fn motion(&self, psi: &[C64]) -> Result<Motion> {
        self.grid.check("psi", psi.len())?;
        let ny = self.grid.gy.n;
        let waves = self.forward(psi.to_vec());
        let (mut weight, mut x, mut y) = (0.0, 0.0, 0.0);
        for (q, z) in waves.iter().enumerate() {
            let w = z.norm_sqr();
            weight += w;
            x += w * self.slope[0][q / ny];
            y += w * self.slope[1][q % ny];
        }
        let per = self.grid.da() / psi.len() as f64;
        let mass = self.m * per * weight;
        if !mass.is_finite() || mass <= 0.0 {
            return invalid("motion needs a finite positive total mass");
        }
        let (px, py) = (self.hbar * per * x, self.hbar * per * y);
        let (vx, vy) = (px / mass, py / mass);
        let bulk = (px * vx + py * vy) / 2.0;
        // Centre before squaring to keep small ripples on a fast flow. A Nyquist wave has energy but no signed momentum.
        let spread = |axis: usize, i: usize, mean: f64| {
            let s = self.slope[axis][i];
            (s - mean).powi(2) + (self.k[axis][i] - s).powi(2)
        };
        let (mx, my) = (x / weight, y / weight);
        let variance: f64 = waves
            .iter()
            .enumerate()
            .map(|(q, z)| z.norm_sqr() * (spread(0, q / ny, mx) + spread(1, q % ny, my)))
            .sum();
        let internal = self.hbar.powi(2) / (2.0 * self.m) * per * variance;
        Ok(Motion {
            mass,
            px,
            py,
            vx,
            vy,
            kinetic: bulk + internal,
            bulk,
            internal,
        })
    }

    /// The energy by scale: that of the flow √n·v around vortices (without divergence) and of sound (without curl), of the slopes of
    /// √n, and of the squeezing, where `inside` weighs the places.
    pub fn spectra(&self, psi: &[C64], inside: Option<&[f64]>) -> Result<Spectra> {
        let (gx, gy) = (&self.grid.gx, &self.grid.gy);
        let [ux, uy, px, py, dense] = self.parts(psi, inside)?.map(|f| self.waves(f.into_iter()));
        let dk = gx.dk.max(gy.dk);
        let rings =
            ((gx.n as f64 * gx.dk).min(gy.n as f64 * gy.dk) / (2.0 * dk) + 1e-9).floor() as usize;
        let empty = || vec![0.0; rings + 1];
        let mut out = Spectra {
            k: (0..=rings).map(|r| r as f64 * dk).collect(),
            vortical: empty(),
            sound: empty(),
            pressure: empty(),
            squeezed: empty(),
        };
        let per = self.grid.da() / psi.len() as f64 / dk;
        let (kin, push) = (
            per * self.hbar * self.hbar / (2.0 * self.m),
            per * self.g / 2.0,
        );
        for q in 0..psi.len() {
            let (kx, ky) = (self.k[0][q / gy.n], self.k[1][q % gy.n]);
            let k2 = kx * kx + ky * ky;
            let ring = (k2.sqrt() / dk + 0.5).floor() as usize;
            if ring > rings {
                continue;
            }
            let along = if k2 > 0.0 {
                (ux[q] * kx + uy[q] * ky).norm_sqr() / k2
            } else {
                0.0
            };
            out.sound[ring] += kin * along;
            out.vortical[ring] += kin * (ux[q].norm_sqr() + uy[q].norm_sqr() - along);
            out.pressure[ring] += kin * (px[q].norm_sqr() + py[q].norm_sqr());
            out.squeezed[ring] += push * dense[q].norm_sqr();
        }
        Ok(out)
    }

    /// √n·v along x and y, ∇√n along x and y, and the squeezing.
    fn parts(&self, psi: &[C64], inside: Option<&[f64]>) -> Result<[Vec<f64>; 5]> {
        self.grid.check("psi", psi.len())?;
        if let Some(f) = inside {
            self.grid.check("inside", f.len())?;
        }
        // ψ*∇ψ/|ψ|, whose real part is ∇√n and whose imaginary part √n·v.
        let [x, y] = self.slopes(&self.forward(psi.to_vec())).map(|s| -> Field {
            s.iter()
                .zip(psi)
                .map(|(s, p)| {
                    let size = p.norm();
                    if size > 0.0 {
                        p.conj() * s / size
                    } else {
                        re(0.0)
                    }
                })
                .collect()
        });
        let dense = psi
            .iter()
            .enumerate()
            .map(|(q, p)| (p.norm_sqr() - self.density) * inside.map_or(1.0, |f| f[q]))
            .collect();
        let im = |f: &Field| f.iter().map(|z| z.im).collect();
        let real = |f: &Field| f.iter().map(|z| z.re).collect();
        Ok([im(&x), im(&y), real(&x), real(&y), dense])
    }

    /// The same parts at any wavenumbers `k`, for fields that have nothing beyond the grid: smooth curves, with no sorting into rings. The
    /// integral over the directions of k is done by hand, which leaves the correlations of the fields weighed by Bessel functions of the
    /// distance (Bradley, Kumar, Pal and Yu, PRA 106, 043322).
    pub fn spectra_at(&self, psi: &[C64], k: &[f64], inside: Option<&[f64]>) -> Result<Spectra> {
        if !k.iter().all(|k| *k > 0.0 && k.is_finite()) {
            return invalid("spectra_at needs wavenumbers above 0");
        }
        let (nx, ny) = (self.grid.gx.n, self.grid.gy.n);
        let (dx, dy) = (self.grid.gx.dx, self.grid.gy.dx);
        // On twice as many points each way no field meets its own images.
        let length = [2.0 * self.grid.gx.length, 2.0 * self.grid.gy.length];
        let wide = Grid2D::periodic([2 * nx, 2 * ny], length, [0.0, 0.0])?;
        let wide = Gas::new(&wide, self.g, self.density, self.m, self.hbar)?;
        let [ux, uy, px, py, dense] = self.parts(psi, inside)?.map(|f| {
            let mut all = vec![re(0.0); 4 * f.len()];
            for (q, v) in f.into_iter().enumerate() {
                all[q / ny * 2 * ny + q % ny] = re(v);
            }
            wide.forward(all)
        });
        // What all pairs of points i and j steps apart add up to, forwards and backwards.
        let pairs = |way: f64, of: &dyn Fn(usize) -> f64| -> Vec<f64> {
            let f = wide.back((0..4 * nx * ny).map(|q| re(of(q))).collect());
            (0..nx * ny)
                .map(|q| {
                    let (i, j) = (q / ny, q % ny);
                    let twice = if i > 0 { 1.0 } else { 0.5 } * if j > 0 { 2.0 } else { 1.0 };
                    let there = (2 * nx - i) % (2 * nx);
                    twice * (f[2 * i * ny + j].re + way * f[2 * there * ny + j].re)
                })
                .collect()
        };
        let whole = pairs(1.0, &|q| ux[q].norm_sqr() + uy[q].norm_sqr());
        let less = pairs(1.0, &|q| ux[q].norm_sqr() - uy[q].norm_sqr());
        let cross = pairs(-1.0, &|q| 2.0 * (ux[q].conj() * uy[q]).re);
        let steep = pairs(1.0, &|q| px[q].norm_sqr() + py[q].norm_sqr());
        let squeezes = pairs(1.0, &|q| dense[q].norm_sqr());
        let places: Vec<(f64, f64)> = (0..nx * ny)
            .map(|q| {
                let (x, y) = ((q / ny) as f64 * dx, (q % ny) as f64 * dy);
                let r2 = x * x + y * y;
                if q == 0 {
                    return (0.0, 0.0);
                }
                let turned = (x * x - y * y) * less[q] + 2.0 * x * y * cross[q];
                (r2.sqrt(), turned / r2)
            })
            .collect();
        let empty = || Vec::with_capacity(k.len());
        let mut out = Spectra {
            k: k.to_vec(),
            vortical: empty(),
            sound: empty(),
            pressure: empty(),
            squeezed: empty(),
        };
        for k in k {
            let mut sums = [0.0; 4];
            for (q, (r, turned)) in places.iter().enumerate() {
                let (j0, j2) = (bessel_even(0, k * r), bessel_even(2, k * r));
                sums[0] += j0 * whole[q];
                sums[1] += j2 * turned;
                sums[2] += j0 * steep[q];
                sums[3] += j0 * squeezes[q];
            }
            let per = k * self.grid.da().powi(2) / (2.0 * PI);
            let kin = per * self.hbar * self.hbar / (2.0 * self.m);
            out.vortical.push(kin * (sums[0] + sums[1]) / 2.0);
            out.sound.push(kin * (sums[0] - sums[1]) / 2.0);
            out.pressure.push(kin * sums[2]);
            out.squeezed.push(per * self.g / 2.0 * sums[3]);
        }
        Ok(out)
    }

    /// The places that the phase runs around once, in the squares of four points whose corners all have `inside` above 0.
    pub fn vortices(&self, psi: &[C64], inside: Option<&[f64]>) -> Result<Vec<Vortex>> {
        self.grid.check("psi", psi.len())?;
        if let Some(f) = inside {
            self.grid.check("inside", f.len())?;
        }
        let (gx, gy) = (&self.grid.gx, &self.grid.gy);
        let phase: Vec<f64> = psi.iter().map(|p| p.arg()).collect();
        let wrap = |d: f64| match d {
            d if d > PI => d - 2.0 * PI,
            d if d < -PI => d + 2.0 * PI,
            d => d,
        };
        let mut out = Vec::new();
        for i in 0..gx.n {
            for j in 0..gy.n {
                let (e, n) = ((i + 1) % gx.n, (j + 1) % gy.n);
                let at = [i * gy.n + j, e * gy.n + j, e * gy.n + n, i * gy.n + n];
                let turns: f64 = (0..4)
                    .map(|c| wrap(phase[at[(c + 1) % 4]] - phase[at[c]]))
                    .sum();
                if turns.abs() <= 1.0 || inside.is_some_and(|f| at.iter().any(|&q| !(f[q] > 0.0))) {
                    continue;
                }
                // Where the plane through the four corners is zero.
                let [a, b, c, d] = at.map(|q| psi[q]);
                let (level, east, north) = (
                    (a + b + c + d) / 4.0,
                    (b + c - a - d) / 2.0,
                    (c + d - a - b) / 2.0,
                );
                let det = east.re * north.im - north.re * east.im;
                let [u, v] = if det == 0.0 {
                    [0.5; 2]
                } else {
                    [
                        (north.re * level.im - level.re * north.im) / det,
                        (level.re * east.im - east.re * level.im) / det,
                    ]
                    .map(|w| w.clamp(-0.5, 0.5) + 0.5)
                };
                out.push(Vortex {
                    x: gx.x[i] + u * gx.dx,
                    y: gy.x[j] + v * gy.dx,
                    sign: if turns > 0.0 { 1 } else { -1 },
                });
            }
        }
        Ok(out)
    }

    /// For each wavenumber K, the density and the flow of momentum are smoothed with e^{−k²/2K²}. `held` is the energy of that smooth
    /// motion, and the other four add up to its rate of change: what comes `up` from smaller scales, what the `pressure` does where
    /// the smooth flow spreads, and what the forces of V (`beams`) and of the loop's potential (`looped`) do.
    pub fn flux(
        &self,
        psi: &[C64],
        scales: &[f64],
        v: Option<&[f64]>,
        steer: Option<&[f64]>,
    ) -> Result<Vec<Budget>> {
        self.grid.check("psi", psi.len())?;
        if let Some(k) = scales.iter().find(|k| !(**k > 0.0)) {
            return invalid(format!("scales must be positive wavenumbers, got {k}"));
        }
        let slopes = self.slopes(&self.forward(psi.to_vec()));
        let dens = self.waves(psi.iter().map(|p| p.norm_sqr()));
        let flow = [0, 1].map(|a| {
            let along = psi.iter().zip(&slopes[a]);
            self.waves(along.map(|(p, s)| self.hbar * (p.conj() * s).im))
        });
        let kin = self.hbar * self.hbar / self.m;
        let push = self.waves(psi.iter().map(|p| self.g / 2.0 * p.norm_sqr().powi(2)));
        // What of the component a of momentum is carried along b.
        let stress = |a: usize, b: usize| -> Field {
            let both = slopes[a].iter().zip(&slopes[b]);
            let mut f = self.waves(both.map(|(p, q)| kin * (p.conj() * q).re));
            let bend = self.each(&dens, &self.k, |z, kx, ky| {
                z * (kin / 4.0 * [kx, ky][a] * [kx, ky][b])
            });
            for (q, z) in f.iter_mut().enumerate() {
                *z += bend[q];
                if a == b {
                    *z += push[q];
                }
            }
            f
        };
        let tensor = [stress(0, 0), stress(0, 1), stress(1, 1)];
        let force = |name, u: Option<&[f64]>| -> Result<Option<[Field; 2]>> {
            let Some(u) = u else { return Ok(None) };
            self.grid.check(name, u.len())?;
            let s = self.slopes(&self.waves(u.iter().copied()));
            Ok(Some(s.map(|s| {
                let both = psi.iter().zip(&s);
                self.waves(both.map(|(p, s)| -p.norm_sqr() * s.re))
            })))
        };
        let (beams, steer) = (force("V", v)?, force("loop", steer)?);
        let da = self.grid.da();
        let one = |scale: f64| -> Budget {
            let soft = |f: &Field| -> Vec<f64> {
                let blur = |k: f64| (-k * k / (2.0 * scale * scale)).exp();
                let waves = self.each(f, &self.k, |z, kx, ky| z * (blur(kx) * blur(ky)));
                self.back(waves).iter().map(|z| z.re).collect()
            };
            let mass: Vec<f64> = soft(&dens)
                .iter()
                .map(|n| self.m * n.max(THIN * self.density))
                .collect();
            let v = [0, 1].map(|a| -> Vec<f64> {
                soft(&flow[a])
                    .iter()
                    .zip(&mass)
                    .map(|(f, m)| f / m)
                    .collect()
            });
            let bend = [0, 1].map(|a| self.slopes(&self.waves(v[a].iter().copied())));
            let t = [0, 1, 2].map(|c| soft(&tensor[c]));
            let mut out = Budget::default();
            for (q, &m) in mass.iter().enumerate() {
                let (vx, vy) = (v[0][q], v[1][q]);
                let (rxx, rxy, ryy) = (
                    t[0][q] - m * vx * vx,
                    t[1][q] - m * vx * vy,
                    t[2][q] - m * vy * vy,
                );
                let (xx, xy) = (bend[0][0][q].re, bend[0][1][q].re);
                let (yx, yy) = (bend[1][0][q].re, bend[1][1][q].re);
                out.held += m * (vx * vx + vy * vy) / 2.0 * da;
                out.up += ((rxx - ryy) / 2.0 * (xx - yy) + rxy * (xy + yx)) * da;
                out.pressure += (rxx + ryy) / 2.0 * (xx + yy) * da;
            }
            let work = |f: &Option<[Field; 2]>| -> f64 {
                f.as_ref().map_or(0.0, |f| {
                    let sum = |a: usize| -> f64 {
                        soft(&f[a]).iter().zip(&v[a]).map(|(f, v)| f * v).sum()
                    };
                    (sum(0) + sum(1)) * da
                })
            };
            (out.beams, out.looped) = (work(&beams), work(&steer));
            out
        };
        Ok(scales.iter().map(|k| one(*k)).collect())
    }

    /// ψ with vortices in it, each with the flow that the four walls of a box make of it, `side` wide around the middle of the grid.
    pub fn imprint(&self, psi: &[C64], vortices: &[Vortex], side: f64) -> Result<Vec<C64>> {
        self.grid.check("psi", psi.len())?;
        positive(&[("side", side)])?;
        let half = side / 2.0;
        let (cx, cy) = (middle(&self.grid.gx), middle(&self.grid.gy));
        let within = |g: &Grid, c: f64| -> Vec<f64> {
            g.x.iter().map(|x| (x - c).clamp(-half, half)).collect()
        };
        let (x, y) = (within(&self.grid.gx, cx), within(&self.grid.gy, cy));
        let soft = CORE * self.healing * self.healing;
        let mut out = psi.to_vec();
        for v in vortices {
            if v.sign.abs() != 1 {
                return invalid(format!("the sign of a vortex is 1 or -1, got {}", v.sign));
            }
            let (px, py) = (v.x - cx, v.y - cy);
            if !(px.abs() < half && py.abs() < half) {
                return invalid(format!(
                    "a vortex must be inside the box, got ({}, {})",
                    v.x, v.y
                ));
            }
            // The flow between four walls is that of the vortex and its mirror images, and of theirs: a lattice twice as wide.
            for (ix, iy, way) in [
                (px, py, v.sign),
                (-side - px, py, -v.sign),
                (px, -side - py, -v.sign),
                (-side - px, -side - py, v.sign),
            ] {
                let theta = Theta::new(&x, &y, ix, iy, 2.0 * side);
                for (q, p) in out.iter_mut().enumerate() {
                    let f = theta.at(q / y.len(), q % y.len());
                    let r = f.norm();
                    let f = if r > 0.0 { f / r } else { re(0.0) };
                    *p *= if way > 0 { f } else { f.conj() };
                }
            }
            for (q, p) in out.iter_mut().enumerate() {
                let r2 = (x[q / y.len()] - px).powi(2) + (y[q % y.len()] - py).powi(2);
                *p *= (r2 / (r2 + soft)).sqrt();
            }
        }
        Ok(out)
    }

    /// Lets ψ come to rest for a while in V at the chemical potential `mu`: steps of about 0.2ħ/mu in imaginary time.
    pub fn settle(&self, psi: &[C64], v: &[f64], time: f64) -> Result<Vec<C64>> {
        self.grid.check("psi", psi.len())?;
        self.grid.check("V", v.len())?;
        positive(&[("time", time)])?;
        let steps = (time * self.mu / (0.2 * self.hbar) + 0.5).floor().max(1.0);
        let step = time / steps / self.hbar;
        let kin = step * self.hbar * self.hbar / (2.0 * self.m);
        let press = |psi: &mut Field| {
            for (p, v) in psi.iter_mut().zip(v) {
                *p *= (-step / 2.0 * (v + self.g * p.norm_sqr() - self.mu)).exp();
            }
        };
        let mut psi = psi.to_vec();
        for _ in 0..steps as usize {
            press(&mut psi);
            let waves = self.forward(psi);
            psi = self.back(self.each(&waves, &self.k, |z, kx, ky| {
                z * (-kin * (kx * kx + ky * ky)).exp()
            }));
            press(&mut psi);
        }
        Ok(psi)
    }
}

/// θ₁(π(x + iy)/wide) for a square lattice, but for a constant factor: zero at every place of the lattice, once around in phase.
struct Theta {
    along: Vec<[C64; 8]>,
    up: Vec<[[f64; 2]; 8]>,
}
impl Theta {
    fn new(x: &[f64], y: &[f64], px: f64, py: f64, wide: f64) -> Theta {
        let term = |j: usize| (2 * j + 1) as f64 * PI / wide;
        Theta {
            along: x
                .iter()
                .map(|x| {
                    std::array::from_fn(|j| {
                        let sign = if j % 2 == 0 { 1.0 } else { -1.0 };
                        let (s, c) = (term(j) * (x - px)).sin_cos();
                        C64::new(s, c) * sign * (-PI * (j * (j + 1)) as f64).exp()
                    })
                })
                .collect(),
            up: y
                .iter()
                .map(|y| {
                    std::array::from_fn(|j| {
                        let a = term(j) * (y - py);
                        [a.cosh(), a.sinh()]
                    })
                })
                .collect(),
        }
    }
    fn at(&self, i: usize, j: usize) -> C64 {
        self.along[i]
            .iter()
            .zip(&self.up[j])
            .map(|(a, [cosh, sinh])| C64::new(a.re * cosh, a.im * sinh))
            .sum()
    }
}

/// A loop that looks at the density every `time` and answers with a potential that has, for each wave, 2mΓ(k)/(n₀k²) times how fast that
/// wave changes. Sound then fades as e^{−Γt}, and grows where Γ is below 0. No Γ is more than half the fastest fading.
pub struct Loop<'a> {
    gas: &'a Gas,
    gain: Vec<f64>,
    time: f64,
    most: f64,
    delay: usize,
    last: Option<Vec<f64>>,
    waiting: VecDeque<Vec<f64>>,
}

impl<'a> Loop<'a> {
    /// `rate` is Γ(k), asked for every wave but the one with k = 0, `most` the deepest potential, and `delay` counts looks.
    pub fn new(
        gas: &'a Gas,
        mut rate: impl FnMut(f64) -> f64,
        time: f64,
        most: f64,
        delay: usize,
    ) -> Result<Loop<'a>> {
        positive(&[("time", time), ("most", most)])?;
        let mut gain = Vec::with_capacity(gas.grid.size());
        for kx in &gas.k[0] {
            for ky in &gas.k[1] {
                let k2 = kx * kx + ky * ky;
                if gain.is_empty() {
                    gain.push(0.0);
                    continue;
                }
                let (asked, limit) = (rate(k2.sqrt()), gas.fastest_fading(k2.sqrt(), time)? / 2.0);
                if !asked.is_finite() {
                    return invalid("rate must be finite for every k above 0");
                }
                gain.push(2.0 * gas.m * asked.clamp(-limit, limit) / (gas.density * k2));
            }
        }
        Ok(Loop {
            gas,
            gain,
            time,
            most,
            delay,
            last: None,
            waiting: VecDeque::new(),
        })
    }

    /// The potential that answers a change of the density between two looks, without delay.
    pub fn answer(&self, last: &[f64], now: &[f64]) -> Result<Vec<f64>> {
        self.gas.grid.check("density", last.len())?;
        self.gas.grid.check("density", now.len())?;
        let both = now.iter().zip(last);
        let mut waves = self
            .gas
            .waves(both.map(|(now, last)| (now - last) / self.time));
        waves.iter_mut().zip(&self.gain).for_each(|(z, g)| *z *= g);
        let back = self.gas.back(waves);
        Ok(back
            .iter()
            .map(|z| z.re.clamp(-self.most, self.most))
            .collect())
    }

    /// The potential to go on with, after this look at the density. The first looks give none.
    pub fn look(&mut self, density: &[f64]) -> Result<Vec<f64>> {
        self.gas.grid.check("density", density.len())?;
        let none = || vec![0.0; density.len()];
        let push = match &self.last {
            Some(last) => self.answer(last, density)?,
            None => none(),
        };
        self.last = Some(density.to_vec());
        self.waiting.push_back(push);
        Ok(if self.waiting.len() > self.delay {
            self.waiting.pop_front().unwrap_or_else(none)
        } else {
            none()
        })
    }
}
