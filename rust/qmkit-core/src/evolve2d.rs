//! Strang split-step evolution on a periodic 2D grid (spec/api.md, `evolve2d`).

use std::sync::Arc;

use rustfft::{Fft, FftPlanner};

use crate::{evolve1d, invalid, positive, positive_int, Grid, Grid2D, Result, C64};

pub struct SplitStep {
    nx: usize,
    ny: usize,
    half_v: Vec<C64>,
    /// Between two steps: both half steps of the potential and the mask, in one factor.
    full_v: Vec<C64>,
    /// After the last step: half a step of the potential and the mask.
    last_v: Vec<C64>,
    /// 1 − mask², the share of the density each step absorbs. Empty without a mask.
    loss: Vec<f64>,
    kx: Vec<C64>,
    ky: Vec<C64>,
    fx: [Arc<dyn Fft<f64>>; 2],
    fy: [Arc<dyn Fft<f64>>; 2],
    gauge: Option<Gauge>,
    mask: Option<Vec<f64>>,
    /// dt/ħ, which turns a potential into a phase.
    pace: f64,
    /// g·dt/ħ, where the potential is V + g|ψ|².
    push: f64,
}

/// What a vector potential adds. Along one axis A is a pure gauge, so each axis is exact in the gauge that takes its own
/// component away; the state is kept in the x axis's.
struct Gauge {
    /// e^{iΛx/ħ}, which puts A_x back.
    x: Vec<C64>,
    /// From the x axis's gauge to the y axis's, e^{i(Λx − Λy)/ħ}.
    swap: Vec<C64>,
    /// e^{−i(p − mean)²dt/2mħ}/n of each line: half a step along x, one line for each y, and a whole one along y.
    kx: Vec<C64>,
    ky: Vec<C64>,
}

/// One axis of e^{−i dt (p − A)²/2mħ}: the gauge e^{iΛ/ħ}, laid out as `at(i, line)`, and the phases, line by line in FFT
/// order. Λ is the running integral of A less its mean, so that it is periodic, and the mean shifts p.
fn axis_kinetic(
    g: &Grid,
    a: &[f64],
    at: impl Fn(usize, usize) -> usize,
    [dt, m, hbar]: [f64; 3],
) -> (Vec<C64>, Vec<C64>) {
    let n = g.n;
    let lines = a.len() / n;
    let mut turn = vec![C64::new(0.0, 0.0); a.len()];
    let mut phase = Vec::with_capacity(a.len());
    for b in 0..lines {
        let v = |i: usize| a[at(i % n, b)];
        let link: Vec<f64> = (0..n)
            .map(|i| g.dx * (13.0 * (v(i) + v(i + 1)) - v(i + n - 1) - v(i + 2)) / 24.0)
            .collect();
        let mean = link.iter().sum::<f64>() / g.length;
        let mut run = 0.0;
        for (i, l) in link.iter().enumerate() {
            turn[at(i, b)] = C64::from_polar(1.0, (run - mean * g.dx * i as f64) / hbar);
            run += l;
        }
        phase.extend((0..n).map(|j| {
            let j = if j < n / 2 {
                j as f64
            } else {
                j as f64 - n as f64
            };
            let p = hbar * j * g.dk - mean;
            C64::from_polar(1.0 / n as f64, -p * p * dt / (2.0 * m * hbar))
        }));
    }
    (turn, phase)
}

/// e^{−iħk²dt/2m}/n on one axis, in FFT order.
fn kinetic(g: &Grid, dt: f64, m: f64, hbar: f64) -> Vec<C64> {
    let n = g.n as f64;
    (0..g.n)
        .map(|j| {
            let j = j as f64;
            let k = if j < n / 2.0 { j } else { j - n } * g.dk;
            C64::from_polar(1.0 / n, -hbar * k * k * dt / (2.0 * m))
        })
        .collect()
}

/// `out[j * n + i] = a[i * b + j]`, in blocks so that both sides stay in cache.
pub(crate) fn transpose(a: &[C64], out: &mut [C64], n: usize, b: usize) {
    const B: usize = 16;
    for i0 in (0..n).step_by(B) {
        for j0 in (0..b).step_by(B) {
            for i in i0..(i0 + B).min(n) {
                for j in j0..(j0 + B).min(b) {
                    out[j * n + i] = a[i * b + j];
                }
            }
        }
    }
}

fn multiply(psi: &mut [C64], f: &[C64]) {
    psi.iter_mut().zip(f).for_each(|(p, w)| *p *= w);
}

/// e^{iu}. With a step in time that is short enough to be right, u is small, and a few terms of the series do to the last digit.
#[inline(always)]
fn turn(u: f64) -> C64 {
    if u.abs() > 0.3 {
        return C64::from_polar(1.0, u);
    }
    let w = u * u;
    C64::new(
        1.0 - w / 2.0
            * (1.0
                - w / 12.0
                    * (1.0 - w / 30.0 * (1.0 - w / 56.0 * (1.0 - w / 90.0 * (1.0 - w / 132.0))))),
        u * (1.0
            - w / 6.0 * (1.0 - w / 20.0 * (1.0 - w / 42.0 * (1.0 - w / 72.0 * (1.0 - w / 110.0))))),
    )
}

/// The phases `f` and those of the push `by`·|ψ|². They leave |ψ|² as it is, so it is the same all along.
fn kick(psi: &mut [C64], f: &[C64], by: f64) {
    if by == 0.0 {
        return multiply(psi, f);
    }
    for (p, w) in psi.iter_mut().zip(f) {
        *p = *p * w * turn(-by * p.norm_sqr());
    }
}

impl SplitStep {
    pub fn new(
        grid: &Grid2D,
        v: &[f64],
        dt: f64,
        m: f64,
        hbar: f64,
        mask: Option<&[f64]>,
        a: Option<[&[f64]; 2]>,
    ) -> Result<Self> {
        positive(&[("m", m), ("hbar", hbar)])?;
        let (nx, ny) = (grid.gx.n, grid.gy.n);
        for n in [nx, ny] {
            if n < 2 || !n.is_power_of_two() {
                return invalid(format!(
                    "evolve2d needs a power of two along each axis, got {n}"
                ));
            }
        }
        grid.check("V", v.len())?;
        if let Some(mk) = mask {
            grid.check("mask", mk.len())?;
        }
        let gauge = match a {
            None => None,
            Some([ax, ay]) => {
                grid.check("A", ax.len())?;
                grid.check("A", ay.len())?;
                let (x, kx) = axis_kinetic(&grid.gx, ax, |i, j| i * ny + j, [dt / 2.0, m, hbar]);
                let (y, ky) = axis_kinetic(&grid.gy, ay, |j, i| i * ny + j, [dt, m, hbar]);
                let swap = x.iter().zip(&y).map(|(x, y)| x * y.conj()).collect();
                Some(Gauge { x, swap, kx, ky })
            }
        };
        let mut planner = FftPlanner::new();
        let mut made = SplitStep {
            nx,
            ny,
            half_v: Vec::new(),
            full_v: Vec::new(),
            last_v: Vec::new(),
            loss: mask.map_or(Vec::new(), |mk| mk.iter().map(|w| 1.0 - w * w).collect()),
            kx: kinetic(&grid.gx, dt, m, hbar),
            ky: kinetic(&grid.gy, dt, m, hbar),
            fx: [planner.plan_fft_forward(nx), planner.plan_fft_inverse(nx)],
            fy: [planner.plan_fft_forward(ny), planner.plan_fft_inverse(ny)],
            gauge,
            mask: mask.map(<[f64]>::to_vec),
            pace: dt / hbar,
            push: 0.0,
        };
        made.set_potential(v)?;
        Ok(made)
    }

    /// Atoms that push on each other: the potential is V + g|ψ|² from now on.
    pub fn with_push(mut self, g: f64) -> Result<Self> {
        if !g.is_finite() {
            return invalid(format!("g must be finite, got {g}"));
        }
        self.push = g * self.pace;
        Ok(self)
    }

    /// Another potential from now on. Nothing else has to be worked out again.
    pub fn set_potential(&mut self, v: &[f64]) -> Result<()> {
        let size = self.nx * self.ny;
        if v.len() != size {
            return invalid(format!("V needs {size} values, got {}", v.len()));
        }
        self.half_v.clear();
        self.half_v
            .extend(v.iter().map(|x| turn(-0.5 * x * self.pace)));
        self.full_v.clear();
        self.last_v.clear();
        match &self.mask {
            Some(mask) => {
                let both = self.half_v.iter().zip(mask);
                self.last_v.extend(both.clone().map(|(h, w)| h * w));
                self.full_v.extend(both.map(|(h, w)| h * h * w));
            }
            None => {
                self.last_v.extend_from_slice(&self.half_v);
                self.full_v.extend(self.half_v.iter().map(|h| h * h));
            }
        }
        Ok(())
    }

    /// `steps` steps. `absorbed`, if given, gains the density the mask removes: |ψ|²(1 − mask²) at every step.
    pub fn step(
        &self,
        psi: &[C64],
        steps: usize,
        absorbed: Option<&mut [f64]>,
    ) -> Result<Vec<C64>> {
        let mut a = psi.to_vec();
        let mut b = vec![C64::new(0.0, 0.0); a.len()];
        self.advance(&mut a, &mut b, steps, absorbed)?;
        Ok(a)
    }

    /// The same on ψ in place, for one that is kept from call to call. `b` is room to work in, as large as ψ.
    pub fn advance(
        &self,
        a: &mut [C64],
        b: &mut [C64],
        steps: usize,
        mut absorbed: Option<&mut [f64]>,
    ) -> Result<()> {
        positive_int("steps", steps as i64)?;
        let size = self.nx * self.ny;
        for len in [
            a.len(),
            b.len(),
            absorbed.as_ref().map_or(size, |a| a.len()),
        ] {
            if len != size {
                return invalid(format!("expected {size} values, got {len}"));
            }
        }
        // V commutes with the change of gauge, so that is made once at each end and not at every step.
        if let Some(g) = &self.gauge {
            a.iter_mut().zip(&g.x).for_each(|(p, w)| *p *= w.conj());
        }
        kick(a, &self.half_v, self.push / 2.0);
        // Two half steps of the push make a whole one, unless the mask comes between them.
        let apart = self.push != 0.0 && self.mask.is_some();
        for s in 1..=steps {
            match &self.gauge {
                Some(g) => self.kinetic_a(g, a, b),
                None => self.kinetic(a, b),
            }
            // The potential only turns phases, so |ψ|² here is already its value at the end of the step.
            if let Some(out) = absorbed.as_deref_mut() {
                for ((o, l), p) in out.iter_mut().zip(&self.loss).zip(&*a) {
                    *o += l * p.norm_sqr();
                }
            }
            if s < steps && !apart {
                kick(a, &self.full_v, self.push);
            } else {
                kick(a, &self.last_v, self.push / 2.0);
                if s < steps {
                    kick(a, &self.half_v, self.push / 2.0);
                }
            }
        }
        if let Some(g) = &self.gauge {
            multiply(a, &g.x);
        }
        Ok(())
    }

    fn kinetic(&self, a: &mut [C64], b: &mut [C64]) {
        // rustfft transforms every contiguous row of the buffer; x is contiguous only in the transposed one.
        self.fy[0].process(a);
        transpose(a, b, self.nx, self.ny);
        self.fx[0].process(b);
        for (row, w) in b.chunks_exact_mut(self.nx).zip(&self.ky) {
            row.iter_mut().zip(&self.kx).for_each(|(p, u)| *p *= u * w);
        }
        self.fx[1].process(b);
        transpose(b, a, self.ny, self.nx);
        self.fy[1].process(a);
    }

    /// The same with a vector potential: x/2, y, x/2.
    fn kinetic_a(&self, g: &Gauge, a: &mut [C64], b: &mut [C64]) {
        self.along_x(g, a, b);
        multiply(a, &g.swap);
        self.fy[0].process(a);
        multiply(a, &g.ky);
        self.fy[1].process(a);
        a.iter_mut().zip(&g.swap).for_each(|(p, w)| *p *= w.conj());
        self.along_x(g, a, b);
    }

    fn along_x(&self, g: &Gauge, a: &mut [C64], b: &mut [C64]) {
        transpose(a, b, self.nx, self.ny);
        self.fx[0].process(b);
        multiply(b, &g.kx);
        self.fx[1].process(b);
        transpose(b, a, self.ny, self.nx);
    }
}

/// The vector potential, times the charge, of a straight tube of uniform field: `flux` in units of h/q.
pub fn flux_tube(
    grid: &Grid2D,
    flux: f64,
    radius: f64,
    center: [f64; 2],
    hbar: f64,
) -> Result<[Vec<f64>; 2]> {
    positive(&[("radius", radius), ("hbar", hbar)])?;
    let mut out = [
        Vec::with_capacity(grid.size()),
        Vec::with_capacity(grid.size()),
    ];
    for x in grid.gx.x.iter().map(|x| x - center[0]) {
        for y in grid.gy.x.iter().map(|y| y - center[1]) {
            let w = hbar * flux / (x * x + y * y).max(radius * radius);
            out[0].push(-w * y);
            out[1].push(w * x);
        }
    }
    Ok(out)
}

/// The product of the 1D masks of the two axes.
pub fn absorbing_mask(grid: &Grid2D, width: [f64; 2]) -> Result<Vec<f64>> {
    let x = evolve1d::absorbing_mask(&grid.gx, width[0])?;
    let y = evolve1d::absorbing_mask(&grid.gy, width[1])?;
    Ok(x.iter()
        .flat_map(|a| y.iter().map(move |b| a * b))
        .collect())
}
