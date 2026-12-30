//! WebAssembly bindings for QMKit.
//!
//! A plain C ABI with no generated glue, in the style of SRKit's: the caller writes numbers into a shared input
//! buffer, calls `qmkit_call(op)`, and reads numbers back from a shared output buffer. Calls are stateless (a grid
//! or a well is sent again with every call; only the last watched system of `lindblad` is kept, for speed, and compared
//! with what is sent), so the module needs no handles and imports nothing; it instantiates
//! synchronously from bytes in a browser, a worker or Node. The hand-written loader `js/qmkit_wasm.js` wraps the
//! calls in objects with the same API as `js/qmkit.js`, so one test suite runs on both.
//!
//! * `qmkit_in(len)`: makes the input buffer `len` doubles long and returns its address.
//! * `qmkit_out()`, `qmkit_out_len()`: the results of the last call.
//! * `qmkit_err()`, `qmkit_err_len()`: the UTF-8 message of the last failure.
//! * `qmkit_call(op) -> status`: 0 ok, 2 invalid input (the message says which), 3 unknown op.
//!
//! The input layout of each op is documented on its function below. A grid is always the four slots
//! `kind (0 periodic, 1 dirichlet), n, length or x_min, center or x_max`, and a 2D grid is the six slots
//! `nx, length x, center x, ny, length y, center y`, with x as the first axis of every array. Integers travel as doubles and are
//! checked to be whole. There are no `unsafe` blocks: the exports hand out addresses of thread-local buffers.
// Comparisons are written `!(x > 0.0)` on purpose: unlike `x <= 0.0` they also reject a NaN.
#![allow(clippy::neg_cmp_op_on_partial_ord, clippy::nonminimal_bool)]

use std::cell::RefCell;

use qmkit_core::bragg::{self, Pulse, Shape, Tone};
use qmkit_core::cavity::JaynesCummings;
use qmkit_core::condensate::{self, Trap};
use qmkit_core::conventions::{self, Fourier as Convention};
use qmkit_core::cooling;
use qmkit_core::evolve1d::{absorbing_mask, Coupled, SplitStep};
use qmkit_core::evolve2d;
use qmkit_core::feedback::{self, Control, Oscillator};
use qmkit_core::field::Scalar;
use qmkit_core::fluid::{self, Gas, Loop, Vortex};
use qmkit_core::fourier::Box as FBox;
use qmkit_core::ghost::{Plane, Rect, Source};
use qmkit_core::hbt::{self, Source as Atoms};
use qmkit_core::hom::{self, Statistics};
use qmkit_core::hubbard::{self, Chain};
use qmkit_core::hydrogen::{Hydrogen, State};
use qmkit_core::lattice::Optical;
use qmkit_core::levels::{self, Pace};
use qmkit_core::lindblad::{self, Monitor, Runner, Stepper};
use qmkit_core::matrix::Eigh;
use qmkit_core::packets::FreeGaussian;
use qmkit_core::paths::{self, Free, Kinked};
use qmkit_core::phase_space::{self, Cat};
use qmkit_core::scatter::{Barrier, Piecewise, Step, Well};
use qmkit_core::superpose::{AnyWell, Superposition};
use qmkit_core::uncertainty::{self, Errors, Inputs};
use qmkit_core::units::Unit;
use qmkit_core::wells::{FiniteWell, Harmonic, InfiniteWell, Parity};
use qmkit_core::zeno::{self, Decay};
use qmkit_core::{
    bell, density, eraser, fermi, fock, frames, matrix, perturb, qubit, shor, solve1d, solve2d,
    spin, teleport, units, Error, Grid, Grid2D, Result, C64,
};

/// Bumped whenever an op is added or its meaning or layout changes.
pub const ABI_VERSION: u32 = 25;

thread_local! {
    static IN: RefCell<Vec<f64>> = const { RefCell::new(Vec::new()) };
    static OUT: RefCell<Vec<f64>> = const { RefCell::new(Vec::new()) };
    static ERR: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[no_mangle]
pub extern "C" fn qmkit_abi_version() -> u32 {
    ABI_VERSION
}

#[no_mangle]
pub extern "C" fn qmkit_in(len: usize) -> *mut f64 {
    IN.with(|b| {
        let mut b = b.borrow_mut();
        b.clear();
        b.resize(len, 0.0);
        b.as_mut_ptr()
    })
}

#[no_mangle]
pub extern "C" fn qmkit_out() -> *const f64 {
    OUT.with(|b| b.borrow().as_ptr())
}

#[no_mangle]
pub extern "C" fn qmkit_out_len() -> usize {
    OUT.with(|b| b.borrow().len())
}

#[no_mangle]
pub extern "C" fn qmkit_err() -> *const u8 {
    ERR.with(|b| b.borrow().as_ptr())
}

#[no_mangle]
pub extern "C" fn qmkit_err_len() -> usize {
    ERR.with(|b| b.borrow().len())
}

#[no_mangle]
pub extern "C" fn qmkit_call(op: u32) -> u32 {
    let input = IN.with(|b| b.borrow().clone());
    let result = dispatch(op, &input);
    match result {
        Some(Ok(out)) => {
            OUT.with(|b| *b.borrow_mut() = out);
            0
        }
        Some(Err(e)) => {
            ERR.with(|b| *b.borrow_mut() = e.0.into_bytes());
            2
        }
        None => 3,
    }
}

/// Runs one op on a slice of inputs; `None` for an unknown op. Public so native tests can drive the ABI.
pub fn dispatch(op: u32, input: &[f64]) -> Option<Result<Vec<f64>>> {
    let mut a = Args { v: input, i: 0 };
    let f = match op {
        1 => grid_axes,
        2 => grid_to_k,
        3 => grid_from_k,
        4 => grid_norm,
        5 => grid_normalize,
        6 => grid_overlap,
        7 => grid_moments,
        8 => grid_moments_k,
        9 => grid_integrate,
        10 => unit_system,
        12 => unit_convert,
        11 => grid_coverage,
        20 => infinite_well,
        21 => finite_well,
        22 => harmonic,
        30 => barrier,
        31 => well,
        32 => step,
        33 => piecewise,
        40 => gaussian,
        50 => box_pair,
        60 => superpose,
        70 => eigen,
        71 => shoot,
        72 => eigen_2d,
        73 => condensate_1d,
        80 => split_step,
        82 => coupled,
        81 => mask,
        90 => split_step_2d,
        91 => mask_2d,
        92 => grid2d_norm,
        93 => grid2d_overlap,
        94 => grid2d_marginals,
        95 => grid2d_moments,
        96 => grid2d_product,
        97 => flux_tube,
        100 => wigner,
        101 => cat,
        110 => hydrogen,
        120 => qubit_op,
        130 => bell_op,
        140 => eraser_op,
        150 => ghost_op,
        160 => paths_op,
        170 => hom_op,
        180 => frames_op,
        190 => lattice_op,
        200 => zeno_op,
        300 => grover_op,
        310 => shor_op,
        320 => ions_op,
        330 => hbt_op,
        340 => spin_op,
        350 => condensate_op,
        351 => slab_mode,
        360 => teleport_op,
        370 => bragg_op,
        400 => matrix_op,
        410 => density_op,
        420 => lindblad_op,
        430 => fock_op,
        440 => cavity_op,
        450 => levels_op,
        520 => perturb_op,
        460 => hubbard_op,
        470 => uncertainty_op,
        480 => conventions_op,
        490 => feedback_op,
        491 => filtered_moments,
        500 => fluid_op,
        510 => fermi_op,
        530 => cooling_op,
        540 => field_op,
        _ => return None,
    };
    let out = f(&mut a);
    // What is left over was pushed out of its place by a list given for a single number, so the result would answer another question.
    Some(if out.is_ok() && a.i < input.len() {
        bad("a list was given where a single number is wanted")
    } else {
        out
    })
}

fn bad<T>(msg: impl Into<String>) -> Result<T> {
    Err(Error(msg.into()))
}

/// A cursor over the input buffer.
struct Args<'a> {
    v: &'a [f64],
    i: usize,
}

impl<'a> Args<'a> {
    fn f(&mut self) -> Result<f64> {
        match self.v.get(self.i) {
            Some(&x) => {
                self.i += 1;
                Ok(x)
            }
            None => bad("input buffer too short"),
        }
    }
    fn whole(&mut self, name: &str) -> Result<i64> {
        let x = self.f()?;
        if x.fract() != 0.0 || !x.is_finite() || x.abs() > 9.0e15 {
            return bad(format!("{name} must be an integer, got {x}"));
        }
        Ok(x as i64)
    }
    /// A count of 1 or more.
    fn count(&mut self, name: &str) -> Result<usize> {
        let x = self.f()?;
        if x.fract() != 0.0 || !(x >= 1.0) || x > 9.0e15 {
            return bad(format!("{name} must be a positive integer, got {x}"));
        }
        Ok(x as usize)
    }
    /// An integer of 0 or more.
    fn nonneg(&mut self, name: &str) -> Result<usize> {
        let x = self.f()?;
        if x.fract() != 0.0 || !(x >= 0.0) || x > 9.0e15 {
            return bad(format!("{name} must be a non-negative integer, got {x}"));
        }
        Ok(x as usize)
    }
    /// A length that may be zero.
    fn len(&mut self) -> Result<usize> {
        let x = self.f()?;
        if x.fract() != 0.0 || !(x >= 0.0) || x > 9.0e15 {
            return bad("bad length in input buffer");
        }
        Ok(x as usize)
    }
    fn slice(&mut self, n: usize) -> Result<&'a [f64]> {
        if self.i + n > self.v.len() {
            return bad("input buffer too short");
        }
        let s = &self.v[self.i..self.i + n];
        self.i += n;
        Ok(s)
    }
    /// Text, as its length and the numbers of its letters.
    fn text(&mut self) -> Result<String> {
        let n = self.len()?;
        self.slice(n)?
            .iter()
            .map(|c| char::from_u32(*c as u32).ok_or(Error("bad text in input buffer".into())))
            .collect()
    }
    /// A unit system by the sizes of its units, NaN where they are open. Nothing else about it is known here.
    fn base(&mut self) -> Result<units::UnitSystem> {
        let scale = [self.f()?, self.f()?, self.f()?, self.f()?];
        Ok(units::UnitSystem {
            scale: (!scale[0].is_nan()).then_some(scale),
            ..units::NATURAL
        })
    }
    /// 0 and a unit system, or 1 and a unit as text.
    fn unit(&mut self) -> Result<std::result::Result<units::UnitSystem, String>> {
        Ok(if self.whole("unit")? == 0 {
            Ok(self.base()?)
        } else {
            Err(self.text()?)
        })
    }
    /// `count` rows of `long` numbers.
    fn rows(&mut self, count: usize, long: usize) -> Result<Vec<Vec<f64>>> {
        (0..count).map(|_| Ok(self.slice(long)?.to_vec())).collect()
    }
    /// The rest of the buffer.
    fn rest(&mut self) -> &'a [f64] {
        let s = &self.v[self.i.min(self.v.len())..];
        self.i = self.v.len();
        s
    }
    fn complex(&mut self, n: usize) -> Result<Vec<C64>> {
        let re = self.slice(n)?;
        let im = self.slice(n)?;
        Ok(re.iter().zip(im).map(|(&r, &i)| C64::new(r, i)).collect())
    }
    /// A count, and then so many complex numbers: a state, or a matrix by rows.
    fn numbers(&mut self) -> Result<Vec<C64>> {
        let n = self.len()?;
        self.complex(n)
    }
    /// A count, and then so many whole numbers.
    fn wholes(&mut self, name: &str) -> Result<Vec<i64>> {
        (0..self.len()?).map(|_| self.whole(name)).collect()
    }
    fn grid(&mut self) -> Result<Grid> {
        let kind = self.f()?;
        let n = self.count("n")?;
        let (p, q) = (self.f()?, self.f()?);
        if kind == 0.0 {
            Grid::periodic(n, p, q)
        } else {
            Grid::dirichlet(n, p, q)
        }
    }
    fn grid2d(&mut self) -> Result<Grid2D> {
        let (nx, lx, cx) = (self.count("n")?, self.f()?, self.f()?);
        let (ny, ly, cy) = (self.count("n")?, self.f()?, self.f()?);
        Grid2D::periodic([nx, ny], [lx, ly], [cx, cy])
    }
}

fn split(z: &[C64]) -> Vec<f64> {
    z.iter()
        .map(|c| c.re)
        .chain(z.iter().map(|c| c.im))
        .collect()
}

/// grid → dx, dk, x (n), k (n, periodic only).
fn grid_axes(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let mut out = vec![g.dx, g.dk];
    out.extend(&g.x);
    out.extend(&g.k);
    Ok(out)
}

/// grid, ψ re (n), ψ im (n) → φ re, φ im.
fn grid_to_k(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let psi = a.complex(g.n)?;
    Ok(split(&g.to_k(&psi)?))
}

fn grid_from_k(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let phi = a.complex(g.n)?;
    Ok(split(&g.from_k(&phi)?))
}

fn grid_norm(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let psi = a.complex(g.n)?;
    Ok(vec![g.norm(&psi)])
}

fn grid_normalize(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let psi = a.complex(g.n)?;
    Ok(split(&g.normalize(&psi)?))
}

/// grid, a re, a im, b re, b im → ⟨a|b⟩ re, im.
fn grid_overlap(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let p = a.complex(g.n)?;
    let q = a.complex(g.n)?;
    let o = g.overlap(&p, &q);
    Ok(vec![o.re, o.im])
}

fn grid_moments(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let psi = a.complex(g.n)?;
    let m = g.moments(&psi)?;
    Ok(vec![m.norm, m.mean, m.sigma])
}

fn grid_moments_k(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let phi = a.complex(g.n)?;
    let m = g.moments_k(&phi)?;
    Ok(vec![m.norm, m.mean, m.sigma])
}

fn grid_integrate(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let f = a.slice(g.n)?;
    Ok(vec![g.integrate(f)?])
}

/// grid, a, b → the sampled indicator function of [a, b] (n).
fn grid_coverage(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    g.coverage(a.f()?, a.f()?)
}

/// which, then for some of them more → hbar, h, c, m_e, k_B, m_u and the sizes of the units of mass, length, time and temperature in SI
/// units; NaN stands for what a system leaves open. 0 NATURAL, 1 SI, 2 EV_NM_FS, 3 ATOMIC, 4 LAB_ATOM; 5 the energy unit as text →
/// relativistic; 6 m, length and the four sizes of the base → scaled; 7 m, k and the same → recoil.
fn unit_system(a: &mut Args) -> Result<Vec<f64>> {
    let which = a.whole("which")?;
    let u = match which {
        0 => units::NATURAL,
        1 => units::SI,
        2 => units::EV_NM_FS,
        3 => units::ATOMIC,
        4 => units::LAB_ATOM,
        5 => units::relativistic(&a.text()?)?,
        6 | 7 => {
            let (m, by) = (a.f()?, a.f()?);
            let base = a.base()?;
            if which == 6 {
                units::scaled(m, by, &base)?
            } else {
                units::recoil(m, by, &base)?
            }
        }
        _ => return bad("unknown unit system"),
    };
    let own = [u.hbar, u.h, u.c, u.m_e, u.k_b, u.m_u.unwrap_or(f64::NAN)];
    Ok([&own[..], &u.scale.unwrap_or([f64::NAN; 4])].concat())
}

/// The quantity (0 and four exponents, or 1 and its name), what the values are in and what they are wanted in (each 0 and four sizes in SI
/// units, or 1 and a unit as text), then the values → the values.
fn unit_convert(a: &mut Args) -> Result<Vec<f64>> {
    let power = if a.whole("quantity")? == 0 {
        [a.f()?, a.f()?, a.f()?, a.f()?]
    } else {
        units::quantity(&a.text()?)?
    };
    let (source, target) = (a.unit()?, a.unit()?);
    let of = |unit: &std::result::Result<units::UnitSystem, String>| match unit {
        Ok(system) => units::factor(&power, Unit::System(system), Unit::System(&units::SI)),
        Err(text) => units::factor(&power, Unit::Named(text), Unit::System(&units::SI)),
    };
    let factor = of(&source)? / of(&target)?;
    Ok(a.rest().iter().map(|v| v * factor).collect())
}

/// L, m, hbar, what, then: 0 k(n), 1 energy(n), 2 psi(n, x…), 3 mean_x(n), 4 sigma_x(n), 5 sigma_p(n),
/// 6 x_matrix(i, j), 7 nothing (construct only).
fn infinite_well(a: &mut Args) -> Result<Vec<f64>> {
    let w = InfiniteWell::new(a.f()?, a.f()?, a.f()?)?;
    Ok(match a.whole("what")? {
        0 => vec![w.k(a.count("n")?)?],
        1 => vec![w.energy(a.count("n")?)?],
        2 => {
            let n = a.count("n")?;
            a.rest()
                .iter()
                .map(|&x| w.psi(n, x))
                .collect::<Result<_>>()?
        }
        3 => vec![w.mean_x(a.count("n")?)?],
        4 => vec![w.sigma_x(a.count("n")?)?],
        5 => vec![w.sigma_p(a.count("n")?)?],
        6 => vec![w.x_matrix(a.count("i")?, a.count("j")?)?],
        _ => vec![],
    })
}

/// V0, a, m, hbar, what, then: 0 → gamma0, count, and per state n, parity (0 even, 1 odd), E, gamma, l, kappa;
/// 1 energy(n); 2 psi(n, x…).
fn finite_well(a: &mut Args) -> Result<Vec<f64>> {
    let w = FiniteWell::new(a.f()?, a.f()?, a.f()?, a.f()?)?;
    Ok(match a.whole("what")? {
        0 => {
            let mut out = vec![w.gamma0, w.count() as f64];
            for s in w.bound_states() {
                let p = if s.parity == Parity::Even { 0.0 } else { 1.0 };
                out.extend([s.n as f64, p, s.e, s.gamma, s.l, s.kappa]);
            }
            out
        }
        1 => vec![w.energy(a.count("n")?)?],
        _ => {
            let n = a.count("n")?;
            a.rest()
                .iter()
                .map(|&x| w.psi(n, x))
                .collect::<Result<_>>()?
        }
    })
}

/// omega, m, hbar, what, then: 0 → x0; 1 energy(n); 2 psi(n, x…); 3 mean_x(n); 4 sigma_x(n); 5 sigma_p(n);
/// 6 x_matrix(i, j). Levels count from 0.
fn harmonic(a: &mut Args) -> Result<Vec<f64>> {
    let w = Harmonic::new(a.f()?, a.f()?, a.f()?)?;
    let what = a.whole("what")?;
    if what == 0 {
        return Ok(vec![w.x0]);
    }
    let n = a.nonneg(if what == 6 { "i" } else { "n" })?;
    Ok(match what {
        1 => vec![w.energy(n)],
        2 => a.rest().iter().map(|&x| w.psi(n, x)).collect(),
        3 => vec![w.mean_x(n)],
        4 => vec![w.sigma_x(n)],
        5 => vec![w.sigma_p(n)],
        _ => {
            let j = a.nonneg("j")?;
            vec![w.x_matrix(n, j)]
        }
    })
}

/// V0, a, m, hbar, what (0 T, 1 R, 2 T_wide, 3 construct only), E.
fn barrier(a: &mut Args) -> Result<Vec<f64>> {
    let b = Barrier::new(a.f()?, a.f()?, a.f()?, a.f()?)?;
    Ok(match a.whole("what")? {
        0 => vec![b.T(a.f()?)?],
        1 => vec![b.R(a.f()?)?],
        2 => vec![b.T_wide(a.f()?)?],
        _ => vec![],
    })
}

/// V0, a, m, hbar, what (0 T, 1 R, 3 construct only), E.
fn well(a: &mut Args) -> Result<Vec<f64>> {
    let w = Well::new(a.f()?, a.f()?, a.f()?, a.f()?)?;
    Ok(match a.whole("what")? {
        0 => vec![w.T(a.f()?)?],
        1 => vec![w.R(a.f()?)?],
        _ => vec![],
    })
}

/// V0, m, hbar, what (0 T, 1 R, 3 construct only), E.
fn step(a: &mut Args) -> Result<Vec<f64>> {
    let s = Step::new(a.f()?, a.f()?, a.f()?)?;
    Ok(match a.whole("what")? {
        0 => vec![s.T(a.f()?)?],
        1 => vec![s.R(a.f()?)?],
        _ => vec![],
    })
}

/// m, hbar, number of edges, edges…, V… (edges + 1), solve (0 construct only, 1 solve), E, x… →
/// r re, r im, t re, t im, T, R, ψ(x) re…, ψ(x) im….
fn piecewise(a: &mut Args) -> Result<Vec<f64>> {
    let (m, hbar) = (a.f()?, a.f()?);
    let ne = a.len()?;
    let edges = a.slice(ne)?.to_vec();
    let v = a.slice(ne + 1)?.to_vec();
    let p = Piecewise::new(edges, v, m, hbar)?;
    if a.whole("solve")? == 0 {
        return Ok(vec![]);
    }
    let s = p.solve(a.f()?)?;
    let psi: Vec<C64> = a.rest().iter().map(|&x| s.psi(x)).collect();
    let mut out = vec![s.r.re, s.r.im, s.t.re, s.t.im, s.T, s.R];
    out.extend(split(&psi));
    Ok(out)
}

/// sigma0, x0, k0, m, hbar, what, t, x or k…: 0 construct (→ sigma_k), 1 psi (→ re…, im…), 2 density,
/// 3 phi (→ re…, im…), 4 sigma(t), 5 mean_x(t).
fn gaussian(a: &mut Args) -> Result<Vec<f64>> {
    let g = FreeGaussian::new(a.f()?, a.f()?, a.f()?, a.f()?, a.f()?)?;
    let what = a.whole("what")?;
    let t = a.f().unwrap_or(0.0);
    Ok(match what {
        1 => split(&a.rest().iter().map(|&x| g.psi(x, t)).collect::<Vec<_>>()),
        2 => a.rest().iter().map(|&x| g.density(x, t)).collect(),
        3 => split(&a.rest().iter().map(|&k| g.phi(k, t)).collect::<Vec<_>>()),
        4 => vec![g.sigma(t)],
        5 => vec![g.mean_x(t)],
        _ => vec![g.sigma_k],
    })
}

/// a, what: 0 construct, 1 psi(x…), 2 phi(k…), 3 series_coeff(n, L).
fn box_pair(a: &mut Args) -> Result<Vec<f64>> {
    let b = FBox::new(a.f()?)?;
    Ok(match a.whole("what")? {
        1 => a.rest().iter().map(|&x| b.psi(x)).collect(),
        2 => a.rest().iter().map(|&k| b.phi(k)).collect(),
        3 => {
            let n = a.whole("n")?;
            vec![b.series_coeff(n, a.f()?)?]
        }
        _ => vec![],
    })
}

/// basis (0 infinite: L, m, hbar, 0; 1 finite: V0, a, m, hbar; 2 harmonic: omega, m, hbar, 0), normalize, count, c re…, c im…, what, then:
/// 0 → coeffs re…, coeffs im…, probabilities…, energies…, mean_energy, delta_energy;
/// 1 t, x… → ψ re…, ψ im…; 2 t, x… → density…; 3 t → mean_x; 4 i, j → beat_period;
/// 5 number of times, t…, x… → ψ re…, ψ im…, one row of x per time.
fn superpose(a: &mut Args) -> Result<Vec<f64>> {
    let kind = a.whole("basis")?;
    let p = [a.f()?, a.f()?, a.f()?, a.f()?];
    let basis = match kind {
        0 => AnyWell::Infinite(InfiniteWell::new(p[0], p[1], p[2])?),
        1 => AnyWell::Finite(FiniteWell::new(p[0], p[1], p[2], p[3])?),
        _ => AnyWell::Harmonic(Harmonic::new(p[0], p[1], p[2])?),
    };
    let normalize = a.f()? != 0.0;
    let nc = a.len()?;
    let c = a.complex(nc)?;
    let s = Superposition::new(basis, &c, normalize)?;
    Ok(match a.whole("what")? {
        0 => {
            let mut out = split(&s.coeffs);
            out.extend(&s.probabilities);
            out.extend(&s.energies);
            out.extend([s.mean_energy, s.delta_energy]);
            out
        }
        1 => {
            let t = a.f()?;
            let psi = a
                .rest()
                .iter()
                .map(|&x| s.psi(x, t))
                .collect::<Result<Vec<_>>>()?;
            split(&psi)
        }
        2 => {
            let t = a.f()?;
            a.rest()
                .iter()
                .map(|&x| s.density(x, t))
                .collect::<Result<_>>()?
        }
        3 => vec![s.mean_x(a.f()?)?],
        5 => {
            let nt = a.len()?;
            let t = a.slice(nt)?;
            split(&s.psi_map(a.rest(), t)?)
        }
        _ => vec![s.beat_period(a.nonneg("i")?, a.nonneg("j")?)?],
    })
}

/// grid, m, hbar, count, V (n) → energies (count), states (count × n).
fn eigen(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let (m, hbar) = (a.f()?, a.f()?);
    let count = a.count("count")?;
    let v = a.slice(g.n)?;
    let e = solve1d::eigen(v, &g, m, hbar, count)?;
    let mut out = e.energies;
    for s in e.states {
        out.extend(s);
    }
    Ok(out)
}

/// grid, E, m, hbar, V (n) → mismatch, ψ (n).
fn shoot(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let (e, m, hbar) = (a.f()?, a.f()?, a.f()?);
    let v = a.slice(g.n)?;
    let s = solve1d::shoot(v, &g, e, m, hbar)?;
    let mut out = vec![s.mismatch];
    out.extend(s.psi);
    Ok(out)
}

/// 2D grid, m, hbar, count, has region (0 or 1), V (nx·ny), region (nx·ny, if any) → energies (count), states (count × nx·ny).
fn eigen_2d(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    let (m, hbar) = (a.f()?, a.f()?);
    let count = a.count("count")?;
    let has_region = a.f()? != 0.0;
    let v = a.slice(g.size())?;
    let region = if has_region {
        Some(a.slice(g.size())?)
    } else {
        None
    };
    let e = solve2d::eigen(v, &g, region, m, hbar, count)?;
    Ok([e.energies, e.states.concat()].concat())
}

/// grid, g, m, hbar, V (n) → mu, energy, kinetic, potential, interaction, ψ (n).
fn condensate_1d(a: &mut Args) -> Result<Vec<f64>> {
    let grid = a.grid()?;
    let (g, m, hbar) = (a.f()?, a.f()?, a.f()?);
    let c = solve1d::condensate(a.rest(), &grid, g, m, hbar)?;
    let mut out = vec![c.mu, c.energy, c.kinetic, c.potential, c.interaction];
    out.extend(c.psi);
    Ok(out)
}

/// grid, dt, m, hbar, g, steps, has mask (0 or 1), mask (n, if any), how many levels, the entries of V row by row (re (n), im (n) each), the
/// waves (re (n), im (n) each) → the waves in the same order.
fn coupled(a: &mut Args) -> Result<Vec<f64>> {
    let grid = a.grid()?;
    let (dt, m, hbar, g) = (a.f()?, a.f()?, a.f()?, a.f()?);
    let steps = a.count("steps")?;
    let has_mask = a.f()? != 0.0;
    let mask = if has_mask {
        Some(a.slice(grid.n)?)
    } else {
        None
    };
    let levels = a.len()?;
    let mut waves = |count: usize| -> Result<Vec<C64>> {
        let each = (0..count).map(|_| a.complex(grid.n));
        Ok(each.collect::<Result<Vec<_>>>()?.concat())
    };
    let (v, psi) = (waves(levels * levels)?, waves(levels)?);
    let out = Coupled::new(&grid, &v, levels, dt, g, m, hbar, mask)?.step(&psi, steps)?;
    Ok(out.chunks_exact(grid.n).flat_map(split).collect())
}

/// grid, dt, m, hbar, g, steps, has mask (0 or 1), V (n), mask (n, if any), ψ re (n), ψ im (n) → ψ re, ψ im.
fn split_step(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let (dt, m, hbar, strength) = (a.f()?, a.f()?, a.f()?, a.f()?);
    let steps = a.count("steps")?;
    let has_mask = a.f()? != 0.0;
    let v = a.slice(g.n)?;
    let mk = if has_mask { Some(a.slice(g.n)?) } else { None };
    let psi = a.complex(g.n)?;
    let s = SplitStep::new(&g, v, dt, m, hbar, mk, strength)?;
    Ok(split(&s.step(&psi, steps)?))
}

/// grid, width → mask (n).
fn mask(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    absorbing_mask(&g, a.f()?)
}

/// 2D grid, dt, m, hbar, g, steps, has mask (0 or 1), has A (0 or 1), V (nx·ny), mask (nx·ny, if any), A_x, A_y (if any),
/// ψ re, ψ im → ψ re, ψ im, absorbed density (nx·ny, only with a mask).
fn split_step_2d(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    let size = g.size();
    let (dt, m, hbar, push) = (a.f()?, a.f()?, a.f()?, a.f()?);
    let steps = a.count("steps")?;
    let has_mask = a.f()? != 0.0;
    let has_a = a.f()? != 0.0;
    let v = a.slice(size)?;
    let mk = if has_mask { Some(a.slice(size)?) } else { None };
    let potential = if has_a {
        Some([a.slice(size)?, a.slice(size)?])
    } else {
        None
    };
    let psi = a.complex(size)?;
    let s = evolve2d::SplitStep::new(&g, v, dt, m, hbar, mk, potential)?.with_push(push)?;
    let mut absorbed = vec![0.0; if has_mask { size } else { 0 }];
    let track = if has_mask {
        Some(absorbed.as_mut_slice())
    } else {
        None
    };
    let mut out = split(&s.step(&psi, steps, track)?);
    out.extend(absorbed);
    Ok(out)
}

/// 2D grid, width x, width y → mask (nx·ny).
fn mask_2d(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    evolve2d::absorbing_mask(&g, [a.f()?, a.f()?])
}

/// 2D grid, ψ re, ψ im → norm.
fn grid2d_norm(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    let psi = a.complex(g.size())?;
    Ok(vec![g.norm(&psi)?])
}

/// 2D grid, a re, a im, b re, b im → ⟨a|b⟩ re, im.
fn grid2d_overlap(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    let (p, q) = (a.complex(g.size())?, a.complex(g.size())?);
    let o = g.overlap(&p, &q)?;
    Ok(vec![o.re, o.im])
}

/// 2D grid, ψ re, ψ im → density of x (nx), density of y (ny).
fn grid2d_marginals(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    let psi = a.complex(g.size())?;
    let (mut x, y) = g.marginals(&psi)?;
    x.extend(y);
    Ok(x)
}

/// 2D grid, ψ re, ψ im → norm, mean x, sigma x, mean y, sigma y.
fn grid2d_moments(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    let psi = a.complex(g.size())?;
    let m = g.moments(&psi)?;
    Ok(vec![m.norm, m.mean_x, m.sigma_x, m.mean_y, m.sigma_y])
}

/// 2D grid, f re, f im (nx), g re, g im (ny) → f(x)g(y) re, im (nx·ny).
fn grid2d_product(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    let (fx, fy) = (a.complex(g.gx.n)?, a.complex(g.gy.n)?);
    Ok(split(&g.product(&fx, &fy)?))
}

/// 2D grid, flux, radius, center x, center y, hbar → A_x, A_y (nx·ny each).
fn flux_tube(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid2d()?;
    let (flux, radius, center) = (a.f()?, a.f()?, [a.f()?, a.f()?]);
    Ok(evolve2d::flux_tube(&g, flux, radius, center, a.f()?)?.concat())
}

/// grid, hbar, ψ re (n), ψ im (n), p… → W, one row of p for each x.
fn wigner(a: &mut Args) -> Result<Vec<f64>> {
    let g = a.grid()?;
    let hbar = a.f()?;
    let psi = a.complex(g.n)?;
    phase_space::wigner(&psi, &g, a.rest(), hbar)
}

/// alpha re, alpha im, phase, kappa, omega, m, hbar, what, then: 0 → x0; and with t: 1 amplitude re, im; 2 coherence;
/// 3 mean_n; 4 purity; 5 density at x…; 6 number of x, x…, p… → W, one row of p for each x.
fn cat(a: &mut Args) -> Result<Vec<f64>> {
    let alpha = C64::new(a.f()?, a.f()?);
    let c = Cat::new(alpha, a.f()?, a.f()?, a.f()?, a.f()?, a.f()?)?;
    let what = a.whole("what")?;
    if what == 0 {
        return Ok(vec![c.x0]);
    }
    let t = a.f()?;
    Ok(match what {
        1 => {
            let b = c.amplitude(t);
            vec![b.re, b.im]
        }
        2 => vec![c.coherence(t)],
        3 => vec![c.mean_n(t)],
        4 => vec![c.purity(t)],
        5 => a.rest().iter().map(|&x| c.density(x, t)).collect(),
        _ => {
            let n = a.len()?;
            let x = a.slice(n)?;
            c.wigner(x, a.rest(), t)
        }
    })
}

/// Z, m, k, hbar, what, then: 0 → a; 1 energy(n); 2 radial(n, l, r…); 3 polar(l, m, u…); 4 n, l, m, x…, y…, z… (as
/// many of each) → ψ re…, ψ im…; 5 mean_r(n, l); 6 r_matrix(n, l, n, l); 7 two states n, l, m → ⟨x⟩, ⟨y⟩, ⟨z⟩ as re, im pairs.
fn hydrogen(a: &mut Args) -> Result<Vec<f64>> {
    let h = Hydrogen::new(a.f()?, a.f()?, a.f()?, a.f()?)?;
    let state =
        |a: &mut Args| -> Result<State> { Ok([a.whole("n")?, a.whole("l")?, a.whole("m")?]) };
    Ok(match a.whole("what")? {
        0 => vec![h.a],
        1 => vec![h.energy(a.whole("n")?)?],
        2 => h.radial(a.whole("n")?, a.whole("l")?, a.rest())?,
        3 => h.polar(a.whole("l")?, a.whole("m")?, a.rest())?,
        4 => {
            let s = state(a)?;
            let points = a.rest();
            let n = points.len() / 3;
            let (x, yz) = points.split_at(n);
            let (y, z) = yz.split_at(n);
            split(&h.psi(s, x, y, z)?)
        }
        5 => vec![h.mean_r(a.whole("n")?, a.whole("l")?)?],
        6 => vec![h.r_matrix(a.whole("n")?, a.whole("l")?, a.whole("n")?, a.whole("l")?)?],
        _ => h
            .position_matrix(state(a)?, state(a)?)?
            .iter()
            .flat_map(|v| [v.re, v.im])
            .collect(),
    })
}

/// what, then: 0 bloch(c0 re, im, c1 re, im); 1 rotate(x, y, z, omega, delta, phase, t); 2 rabi(omega, delta, t);
/// 3 ramsey(omega, delta, wait); 4 p1(x, y, z).
fn qubit_op(a: &mut Args) -> Result<Vec<f64>> {
    Ok(match a.whole("what")? {
        0 => qubit::bloch(C64::new(a.f()?, a.f()?), C64::new(a.f()?, a.f()?))?.to_vec(),
        1 => {
            let v = [a.f()?, a.f()?, a.f()?];
            qubit::rotate(v, a.f()?, a.f()?, a.f()?, a.f()?).to_vec()
        }
        2 => vec![qubit::rabi(a.f()?, a.f()?, a.f()?)],
        3 => vec![qubit::ramsey(a.f()?, a.f()?, a.f()?)?],
        _ => vec![qubit::p1([a.f()?, a.f()?, a.f()?])],
    })
}

/// what, then: 0 correlation(a, b, visibility); 1 probabilities(a, b, visibility) → ++, +−, −+, −−;
/// 2 local_correlation(a, b); 3 chsh(four correlations); 4 estimate(four rows of ++, +−, −+, −−) → E (4), sigma_E (4), S, sigma_S.
fn bell_op(a: &mut Args) -> Result<Vec<f64>> {
    let four = |a: &mut Args| -> Result<[f64; 4]> { Ok([a.f()?, a.f()?, a.f()?, a.f()?]) };
    Ok(match a.whole("what")? {
        0 => vec![bell::correlation(a.f()?, a.f()?, a.f()?)?],
        1 => bell::probabilities(a.f()?, a.f()?, a.f()?)?.to_vec(),
        2 => vec![bell::local_correlation(a.f()?, a.f()?)],
        3 => vec![bell::chsh(four(a)?)],
        _ => {
            let r = bell::estimate([four(a)?, four(a)?, four(a)?, four(a)?])?;
            [&r.e[..], &r.sigma_e, &[r.s, r.sigma_s]].concat()
        }
    })
}

/// what, then: 0 visibility(theta, coherence); 1 distinguishability(theta); or separation, width, wavelength, distance and: 2 → the
/// fringe spacing; 3 total(x…); 4 joint(theta, phase, coherence, x…) → every +, then every −.
fn eraser_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    match what {
        0 => return Ok(vec![eraser::visibility(a.f()?, a.f()?)?]),
        1 => return Ok(vec![eraser::distinguishability(a.f()?)]),
        _ => {}
    }
    let s = eraser::Slits::new(a.f()?, a.f()?, a.f()?, a.f()?)?;
    Ok(match what {
        2 => vec![s.fringe],
        3 => a.rest().iter().map(|&x| s.total(x)).collect(),
        _ => {
            let (theta, phase, coherence) = (a.f()?, a.f()?, a.f()?);
            eraser::visibility(theta, coherence)?;
            let both = a
                .rest()
                .iter()
                .map(|&x| s.joint(x, theta, phase, coherence))
                .collect::<Result<Vec<_>>>()?;
            let side = |i: usize| both.iter().map(move |v| v[i]);
            side(0).chain(side(1)).collect()
        }
    })
}

/// kind (0 entangled, 1 classical, 2 thermal), delta, spread, what, then: 0 → the product of spreads; or a plane (0 position, 1
/// momentum) and: 1 → weight, var, cov of each part; 2 joint(x1, y1, x2, y2); 3 beam(nx, x…, y…); 4 click(rectangles…);
/// 5 image(nx, x…, ny, y…, rectangles…). A rectangle is x0, x1, y0, y1.
fn ghost_op(a: &mut Args) -> Result<Vec<f64>> {
    let make = match a.whole("kind")? {
        0 => Source::entangled,
        1 => Source::classical,
        2 => Source::thermal,
        _ => return bad("unknown kind of source"),
    };
    let s = make(a.f()?, a.f()?)?;
    let what = a.whole("what")?;
    if what == 0 {
        return Ok(vec![s.product()]);
    }
    let plane = match a.whole("plane")? {
        0 => Plane::Position,
        1 => Plane::Momentum,
        _ => return bad("unknown plane"),
    };
    let object = |a: &mut Args| -> Result<Vec<Rect>> {
        let v = a.rest();
        if v.len() % 4 != 0 {
            return bad("a rectangle is four numbers");
        }
        Ok(v.chunks_exact(4)
            .map(|r| [r[0], r[1], r[2], r[3]])
            .collect())
    };
    Ok(match what {
        1 => s
            .parts(plane)
            .iter()
            .flat_map(|p| [p.weight, p.var, p.cov])
            .collect(),
        2 => vec![s.joint(plane, [a.f()?, a.f()?], [a.f()?, a.f()?])],
        3 => {
            let n = a.len()?;
            let x = a.slice(n)?;
            s.beam(plane, x, a.rest())
        }
        4 => vec![s.click(plane, &object(a)?)?],
        _ => {
            let n = a.len()?;
            let x = a.slice(n)?;
            let n = a.len()?;
            let y = a.slice(n)?;
            s.image(plane, &object(a)?, x, y)?
        }
    })
}

/// what, then: 0 mean_arrow(kinks, spread) → re, im; 1 action(dt, m, number of points, x…, V… if there is one); 2 t, m, hbar, a, b… →
/// every action, then the kernels' re…, im…; or t1, t2, m, hbar and: 3 → zone; 4 straight(a, b); 5 a, b, y… → every action, then the
/// arrows' re…, im…; 6 opening(a, b, y0, y1) → re, im.
fn paths_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    let with = |actions: Vec<f64>, z: Vec<C64>| [actions, split(&z)].concat();
    match what {
        0 => return Ok(split(&[paths::mean_arrow(a.whole("kinks")?, a.f()?)?])),
        1 => {
            let (dt, m, n) = (a.f()?, a.f()?, a.len()?);
            let x = a.slice(n)?;
            let v = a.rest();
            return Ok(vec![paths::action(x, dt, m, (!v.is_empty()).then_some(v))?]);
        }
        2 => {
            let k = Free::new(a.f()?, a.f()?, a.f()?)?;
            let from = a.f()?;
            let to = a.rest();
            return Ok(with(
                to.iter().map(|&b| k.action(from, b)).collect(),
                to.iter().map(|&b| k.kernel(from, b)).collect(),
            ));
        }
        _ => {}
    }
    let k = Kinked::new(a.f()?, a.f()?, a.f()?, a.f()?)?;
    if what == 3 {
        return Ok(vec![k.zone]);
    }
    let (from, to) = (a.f()?, a.f()?);
    Ok(match what {
        4 => vec![k.straight(from, to)],
        5 => {
            let y = a.rest();
            with(
                y.iter().map(|&y| k.action(from, y, to)).collect(),
                y.iter().map(|&y| k.arrow(from, y, to)).collect(),
            )
        }
        _ => split(&[k.opening(from, to, a.f()?, a.f()?)?]),
    })
}

/// what, then: 0 overlap(sigma, detuning, angle, purity, delay…); 1 probabilities(overlap, reflectivity, 0 for bosons or 1 for
/// fermions) → coincidence, first, second; 2 visibility(overlap, reflectivity); 3 classical(overlap, reflectivity).
fn hom_op(a: &mut Args) -> Result<Vec<f64>> {
    Ok(match a.whole("what")? {
        0 => {
            let (sigma, detuning, angle, purity) = (a.f()?, a.f()?, a.f()?, a.f()?);
            let delays = a.rest().iter();
            return delays
                .map(|&t| hom::overlap(t, sigma, detuning, angle, purity))
                .collect();
        }
        1 => {
            let (overlap, reflectivity) = (a.f()?, a.f()?);
            let statistics = match a.whole("statistics")? {
                0 => Statistics::Bosons,
                1 => Statistics::Fermions,
                _ => return bad("unknown statistics"),
            };
            hom::probabilities(overlap, reflectivity, statistics)?.to_vec()
        }
        2 => vec![hom::visibility(a.f()?, a.f()?)?],
        _ => vec![hom::classical(a.f()?, a.f()?)?],
    })
}

/// what, ψ re…, ψ im… (n·n each): 0 change → ψ re, ψ im; 1 purity.
fn frames_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    let n = (a.v.len() - a.i) / 2;
    let psi = a.complex(n)?;
    Ok(match what {
        0 => split(&frames::change(&psi)?),
        _ => vec![frames::purity(&psi)?],
    })
}

/// mass, c, hbar, what, then: 0 → gap; 1 frequency(k…); 2 velocity(k…); or a grid and: 3 evolve(t, φ, π) → φ, π; 4 energy(φ, π);
/// 5 ripple(t, ψ re, ψ im) → φ, π; 6 particle(t, ψ re, ψ im) → ψ re, ψ im, energy; 7 quanta(φ, π); 8 correlation; 9 zero_point;
/// 10 sample(normals).
fn field_op(a: &mut Args) -> Result<Vec<f64>> {
    let f = Scalar::new(a.f()?, a.f()?, a.f()?)?;
    let what = a.whole("what")?;
    match what {
        0 => return Ok(vec![f.gap]),
        1 => return Ok(a.rest().iter().map(|&k| f.frequency(k)).collect()),
        2 => return Ok(a.rest().iter().map(|&k| f.velocity(k)).collect()),
        _ => {}
    }
    let g = a.grid()?;
    Ok(match what {
        3 => {
            let t = a.f()?;
            let s = f.evolve(a.slice(g.n)?, a.slice(g.n)?, &g, t)?;
            [s.phi, s.pi].concat()
        }
        4 => f.energy(a.slice(g.n)?, a.slice(g.n)?, &g)?,
        5 => {
            let t = a.f()?;
            let s = f.ripple(&a.complex(g.n)?, &g, t)?;
            [s.phi, s.pi].concat()
        }
        6 => {
            let t = a.f()?;
            let p = f.particle(&a.complex(g.n)?, &g, t)?;
            [split(&p.psi), p.energy].concat()
        }
        7 => f.quanta(a.slice(g.n)?, a.slice(g.n)?, &g)?,
        8 => f.correlation(&g)?,
        9 => vec![f.zero_point(&g)?],
        _ => f.sample(a.slice(g.n)?, &g)?,
    })
}

/// depth, d, m, hbar, what, then: 0 → recoil, width, gap; 1 potential(x…); 2 energy(band, k…); 3 velocity(band, k…); 4 force →
/// bloch_period, swing, zener; or a grid and: 5 packet(x0, sigma, k0, band) → ψ re, ψ im; 6 populations(count, ψ re, ψ im).
fn lattice_op(a: &mut Args) -> Result<Vec<f64>> {
    let l = Optical::new(a.f()?, a.f()?, a.f()?, a.f()?)?;
    match a.whole("what")? {
        0 => Ok(vec![l.recoil, l.width, l.gap]),
        1 => Ok(a.rest().iter().map(|&x| l.potential(x)).collect()),
        2 => {
            let band = a.whole("band")?;
            a.rest().iter().map(|&k| l.energy(k, band)).collect()
        }
        3 => {
            let band = a.whole("band")?;
            a.rest().iter().map(|&k| l.velocity(k, band)).collect()
        }
        4 => {
            let force = a.f()?;
            Ok(vec![
                l.bloch_period(force)?,
                l.swing(force)?,
                l.zener(force)?,
            ])
        }
        5 => {
            let g = a.grid()?;
            let (x0, sigma, k0) = (a.f()?, a.f()?, a.f()?);
            Ok(split(&l.packet(&g, x0, sigma, k0, a.whole("band")?)?))
        }
        _ => {
            let g = a.grid()?;
            let count = a.whole("count")?;
            l.populations(&a.complex(g.n)?, &g, count)
        }
    }
}

/// items, marked, what, then: 0 → angle, best; 1 amplitudes(steps) → marked re, rest re, marked im, rest im; 2 success(steps);
/// 3 classical(looks).
fn grover_op(a: &mut Args) -> Result<Vec<f64>> {
    let s = qmkit_core::grover::Search::new(a.whole("items")?, a.whole("marked")?)?;
    Ok(match a.whole("what")? {
        0 => vec![s.angle, s.best as f64],
        1 => split(&s.amplitudes(a.f()?)?),
        2 => vec![s.success(a.f()?)?],
        _ => vec![s.classical(a.whole("looks")?)?],
    })
}

/// what, then: 0 power(base, exponent, modulus); 1 order(base, modulus); 2 qubits(modulus); 3 convergents(reading, qubits, modulus)
/// → numerator, denominator, …; 4 period(reading, qubits, base, modulus); 5 factors(base, period, modulus) → two or none;
/// 6 chance(base, modulus, qubits); or period, qubits and: 7 teeth(offset); 8 amplitude(reading, offset, teeth or 0 for all);
/// 9 probability(reading); 10 → every probability.
fn shor_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    let mut n = |name: &str| a.whole(name);
    let one = |v: i64| vec![v as f64];
    match what {
        0 => return Ok(one(shor::power(n("base")?, n("exponent")?, n("modulus")?)?)),
        1 => return Ok(one(shor::order(n("base")?, n("modulus")?)?)),
        2 => return Ok(one(shor::qubits(n("modulus")?)?)),
        3 => {
            let all = shor::convergents(n("reading")?, n("qubits")?, n("modulus")?)?;
            return Ok(all.iter().flatten().map(|&v| v as f64).collect());
        }
        4 => {
            return Ok(one(shor::period(
                n("reading")?,
                n("qubits")?,
                n("base")?,
                n("modulus")?,
            )?))
        }
        5 => {
            let pair = shor::factors(n("base")?, n("period")?, n("modulus")?)?;
            return Ok(pair.iter().flatten().map(|&v| v as f64).collect());
        }
        6 => return Ok(vec![shor::chance(n("base")?, n("modulus")?, n("qubits")?)?]),
        _ => {}
    }
    let r = shor::Register::new(n("period")?, n("qubits")?)?;
    Ok(match what {
        7 => one(r.teeth(n("offset")?)?),
        8 => split(&[r.amplitude(n("reading")?, n("offset")?, n("teeth")?)?]),
        9 => vec![r.probability(n("reading")?)?],
        _ => r.probabilities()?,
    })
}

/// what, then: 0 design(coupling, loops) → detuning, time; or coupling, detuning, nbar, heating and: 1 → radius, loop_time;
/// 2 displacement(t…) → every re, then im; 3 phase(t…); 4 blur(t…); 5 populations(t); 6 fidelity(t).
fn ions_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    if what == 0 {
        return Ok(qmkit_core::ions::design(a.f()?, a.whole("loops")?)?.to_vec());
    }
    let g = qmkit_core::ions::Gate::new(a.f()?, a.f()?, a.f()?, a.f()?)?;
    Ok(match what {
        1 => vec![g.radius, g.loop_time],
        2 => split(
            &a.rest()
                .iter()
                .map(|&t| g.displacement(t))
                .collect::<Vec<_>>(),
        ),
        3 => a.rest().iter().map(|&t| g.phase(t)).collect(),
        4 => a.rest().iter().map(|&t| g.blur(t)).collect(),
        5 => g.populations(a.f()?).to_vec(),
        _ => vec![g.fidelity(a.f()?)],
    })
}

/// what, then: 0 driven(n, angle); 1 population(n, angle); or rate, width, detuning and: 2 → golden, zeno_time; 3 t… → every
/// amplitude's re, then im; 4 watched(t, n); 5 watched_rate(interval).
fn zeno_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    match what {
        0 => return Ok(vec![zeno::driven(a.whole("n")?, a.f()?)?]),
        1 => return Ok(vec![zeno::population(a.whole("n")?, a.f()?)?]),
        _ => {}
    }
    let d = Decay::new(a.f()?, a.f()?, a.f()?)?;
    Ok(match what {
        2 => vec![d.golden, d.zeno_time],
        3 => split(&a.rest().iter().map(|&t| d.amplitude(t)).collect::<Vec<_>>()),
        4 => vec![d.watched(a.f()?, a.whole("n")?)?],
        _ => vec![d.watched_rate(a.f()?)?],
    })
}

/// what, then: 0 length(size, t, m, hbar); 1 length, source (0 bosons, 1 fermions, 2 coherent), blur, axes, distances… → g2 at
/// each; 2 filling(density, length, axes).
fn hbt_op(a: &mut Args) -> Result<Vec<f64>> {
    match a.whole("what")? {
        0 => Ok(vec![hbt::length(a.f()?, a.f()?, a.f()?, a.f()?)?]),
        1 => {
            let length = a.f()?;
            let source = match a.whole("statistics")? {
                0 => Atoms::Bosons,
                1 => Atoms::Fermions,
                2 => Atoms::Coherent,
                _ => return bad("unknown statistics"),
            };
            let (blur, axes) = (a.f()?, a.whole("axes")?);
            hbt::g2(0.0, length, source, blur, axes)?; // checks the numbers even with no distances
            a.rest()
                .iter()
                .map(|&d| hbt::g2(d, length, source, blur, axes))
                .collect()
        }
        _ => Ok(vec![hbt::filling(a.f()?, a.f()?, a.whole("axes")?)?]),
    }
}

/// What is left of the buffer as one state: its real parts, then its imaginary ones.
fn whole_state(a: &mut Args) -> Result<Vec<C64>> {
    let (re, im) = {
        let v = a.rest();
        v.split_at(v.len() / 2)
    };
    if re.len() != im.len() {
        return bad("a state needs as many imaginary parts as real ones");
    }
    Ok(re.iter().zip(im).map(|(&r, &i)| C64::new(r, i)).collect())
}

/// what, then: 0 rotation(j, angle) → rows; 1 kernel(j, s); 2 twisted(n, angle) → re, then im; 3 twist(n, angle) → mean, least,
/// most, tilt, wineland; 4 t, field (3), twist (9), re…, im… → the state evolved, re, then im; 5 re…, im… → arrow (3), spread (9);
/// 6 re…, im… → mean, least, most, tilt, wineland, fisher; 7 matrices(j) → those of x, y and z, each re, then im.
fn spin_op(a: &mut Args) -> Result<Vec<f64>> {
    Ok(match a.whole("what")? {
        0 => spin::rotation(a.f()?, a.f()?)?,
        1 => spin::kernel(a.f()?, a.f()?)?,
        2 => split(&spin::twisted(a.whole("n")?, a.f()?)?),
        3 => {
            let t = spin::twist(a.whole("n")?, a.f()?)?;
            vec![t.mean, t.least, t.most, t.tilt, t.wineland]
        }
        4 => {
            let t = a.f()?;
            let mut three = || Ok([a.f()?, a.f()?, a.f()?]);
            let field = three()?;
            let twist = [three()?, three()?, three()?];
            split(&spin::evolve(&whole_state(a)?, t, field, twist)?)
        }
        5 => {
            let m = spin::moments(&whole_state(a)?)?;
            m.arrow.into_iter().chain(m.spread.concat()).collect()
        }
        7 => each(&spin::matrices(a.f()?)?),
        _ => {
            let q = spin::squeezing(&whole_state(a)?)?;
            vec![q.mean, q.least, q.most, q.tilt, q.wineland, q.fisher]
        }
    })
}

/// height, coupling, areal density, k, profile (0 periodic, 1 sine), m, hbar → overlap, planar, mu, speed, omega.
fn slab_mode(a: &mut Args) -> Result<Vec<f64>> {
    let (height, coupling, density, k) = (a.f()?, a.f()?, a.f()?, a.f()?);
    let profile = match a.whole("profile")? {
        0 => condensate::AxialProfile::Periodic,
        1 => condensate::AxialProfile::Sine,
        _ => return bad("profile must be periodic or sine"),
    };
    let s = condensate::slab_mode(height, coupling, density, k, profile, a.f()?, a.f()?)?;
    Ok(vec![s.overlap, s.planar, s.mu, s.speed, s.omega])
}

/// what = 0, then order, z… → polylogarithms. Otherwise atoms, axial, radial, a, m, hbar and: 1 → omega, length, kTc, eta;
/// 2 fraction(t); 3 fugacity(t); 4 scales(flight); 5 cloud(t, flight); 6 core(t, flight); 7 t, flight, count of x, x…, y… → the
/// thermal columns, then the condensed ones; 8 chemical(share).
fn condensate_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    if what == 0 {
        let order = a.whole("order")?;
        condensate::polylog(order, 0.0)?;
        return a
            .rest()
            .iter()
            .map(|&z| condensate::polylog(order, z))
            .collect();
    }
    let trap = Trap::new(a.f()?, a.f()?, a.f()?, a.f()?, a.f()?, a.f()?)?;
    Ok(match what {
        1 => vec![trap.omega, trap.length, trap.ktc, trap.eta],
        2 => vec![trap.fraction(a.f()?)?],
        3 => vec![trap.fugacity(a.f()?)?],
        4 => trap.scales(a.f()?)?.to_vec(),
        5 => trap.cloud(a.f()?, a.f()?)?.to_vec(),
        6 => trap.core(a.f()?, a.f()?)?.to_vec(),
        7 => {
            let (t, flight) = (a.f()?, a.f()?);
            let n = a.count("x")?;
            let x = a.slice(n)?;
            let (mut thermal, core) = trap.column(x, a.rest(), t, flight)?;
            thermal.extend(core);
            thermal
        }
        _ => vec![trap.chemical(a.f()?)],
    })
}

/// what = 0, then order, u… → the Fermi–Dirac integral at each. Otherwise atoms, axial, radial, m, hbar and: 1 → omega, EF;
/// 2 chemical(t); 3 t, E… → occupation at each; 4 energy(t); 5 edge(flight); 6 cloud(t, flight); 7 t, flight, count of x, x…, y… →
/// the columns.
fn fermi_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    if what == 0 {
        let order = a.whole("order")?;
        fermi::integral(order, 0.0)?;
        return a
            .rest()
            .iter()
            .map(|&u| fermi::integral(order, u))
            .collect();
    }
    let trap = fermi::Trap::new(a.f()?, a.f()?, a.f()?, a.f()?, a.f()?)?;
    Ok(match what {
        1 => vec![trap.omega, trap.ef],
        2 => vec![trap.chemical(a.f()?)?],
        3 => {
            let t = a.f()?;
            trap.occupation(a.rest(), t)?
        }
        4 => vec![trap.energy(a.f()?)?],
        5 => trap.edge(a.f()?)?.to_vec(),
        6 => trap.cloud(a.f()?, a.f()?)?.to_vec(),
        _ => {
            let (t, flight) = (a.f()?, a.f()?);
            let n = a.count("x")?;
            let x = a.slice(n)?;
            trap.column(x, a.rest(), t, flight)?
        }
    })
}

/// what, then an arrow and: 0 quality → Bob's four arrows; 1 answer → the arrow put right. With no arrow: 2 fidelity(quality);
/// 3 intact(quality, qubits); 4 swap(first, second); 5 register(answers, a count and its numbers, then ψ re, ψ im).
fn teleport_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    match what {
        2 => return Ok(vec![teleport::fidelity(a.f()?)?]),
        3 => return Ok(vec![teleport::intact(a.f()?, a.whole("qubits")?)?]),
        4 => return Ok(teleport::swap(a.f()?, a.f()?)?.concat()),
        5 => {
            let answers = a.wholes("answers")?;
            let n = (a.v.len() - a.i) / 2;
            return Ok(split(&teleport::register(&a.complex(n)?, &answers)?));
        }
        _ => {}
    }
    let v = [a.f()?, a.f()?, a.f()?];
    Ok(match what {
        0 => teleport::arrows(v, a.f()?)?.concat(),
        _ => teleport::fix(v, a.whole("answer")?)?.to_vec(),
    })
}

/// what, then: 0 order, rabi → effective_rabi; 1 order, rabi, time, offsets… → two_level at each. Or order, rabi, width, shape (0
/// gaussian, 1 sine, 2 square, 3 sinc, 4 reburp), step, zeros, how many tones, the share, rate and phase of each, and: 2 → start, end,
/// area; 3 t… → envelope at each; 4 offset, t → every amplitude's re, then im, from order −(n − 1) up in steps of 2; 5 offsets… →
/// transfer at each; 6 offset, times… → the shares of all orders at each time; 7 t… → drive at each, re, then im.
fn bragg_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    let order = a.whole("order")?;
    let rabi = a.f()?;
    if what == 0 {
        return Ok(vec![bragg::effective_rabi(order, rabi)?]);
    }
    if what == 1 {
        let time = a.f()?;
        bragg::effective_rabi(order, rabi)?; // checks the numbers even with no offsets
        let at = |&q: &f64| bragg::two_level(order, rabi, time, q);
        return a.rest().iter().map(at).collect();
    }
    let width = a.f()?;
    let shape = match a.whole("shape")? {
        0 => Shape::Gaussian,
        1 => Shape::Sine,
        2 => Shape::Square,
        3 => Shape::Sinc,
        4 => Shape::Reburp,
        _ => return bad("unknown shape"),
    };
    let (step, zeros) = (a.f()?, a.f()?);
    let mut tones = Vec::new();
    for _ in 0..a.whole("tones")? {
        tones.push(Tone {
            share: a.f()?,
            rate: a.f()?,
            phase: a.f()?,
        });
    }
    let p = Pulse::new(order, rabi, width, shape, step, zeros, tones)?;
    match what {
        2 => Ok(vec![p.start, p.end, p.area]),
        3 => Ok(a.rest().iter().map(|&t| p.envelope(t)).collect()),
        4 => Ok(split(&p.amplitudes(a.f()?, a.f()?)?.1)),
        5 => a.rest().iter().map(|&q| p.transfer(q)).collect(),
        7 => Ok(split(
            &a.rest().iter().map(|&t| p.drive(t)).collect::<Vec<_>>(),
        )),
        _ => {
            let offset = a.f()?;
            Ok(p.trace(a.rest(), offset)?.1.concat())
        }
    }
}

/// One after the other, each with its re, then its im.
fn each(list: &[Vec<C64>]) -> Vec<f64> {
    list.iter().flat_map(|z| split(z)).collect()
}

/// A state or a matrix is a count, then so many re, then as many im; a matrix goes row by row. what, then: 0 H → eigenvalues, then the
/// matrix whose columns are the eigenvectors; 1 H, psi, hbar, times… → the state at each; 2 kron(A, B); 3 A times B; 4 the adjoint of A;
/// 5 how many terms, and for each a complex factor and a matrix → their sum.
fn matrix_op(a: &mut Args) -> Result<Vec<f64>> {
    Ok(match a.whole("what")? {
        0 => {
            let it = matrix::eigh(&a.numbers()?)?;
            let n = it.values.len();
            let by_rows: Vec<C64> = (0..n * n).map(|q| it.vectors[q % n][q / n]).collect();
            [it.values, split(&by_rows)].concat()
        }
        1 => {
            let (h, psi, hbar) = (a.numbers()?, a.numbers()?, a.f()?);
            each(&matrix::evolve(&h, &psi, a.rest(), hbar)?)
        }
        2 => split(&matrix::kron(&a.numbers()?, &a.numbers()?)?),
        3 => split(&matrix::multiply(&a.numbers()?, &a.numbers()?)?),
        4 => split(&matrix::dagger(&a.numbers()?)?),
        _ => {
            let terms = (0..a.len()?)
                .map(|_| Ok((C64::new(a.f()?, a.f()?), a.numbers()?)))
                .collect::<Result<Vec<_>>>()?;
            split(&matrix::sum(&terms)?)
        }
    })
}

/// Matrices as in `matrix_op`; levels count from 0. what, then: 0 level, order, within, H0, V → how many levels it is a series of, which, and for
/// each order the matrix among them, then for each order that of the states, whose columns are theirs; 1 strength, order, how many levels, how
/// many orders there are, then those matrices as 0 gives them → the energies, and the matrix of the states; 2 level, H0, V → the other levels,
/// the first-order amplitudes, the parts of the second-order energy; 3 the coefficients → radius, angle, error.
fn perturb_op(a: &mut Args) -> Result<Vec<f64>> {
    Ok(match a.whole("what")? {
        0 => {
            let (level, order, within) = (a.whole("level")?, a.whole("order")?, a.f()?);
            let it = perturb::expand(&a.numbers()?, &a.numbers()?, level, order, within)?;
            let mut out = vec![it.levels.len() as f64];
            out.extend(it.levels.iter().map(|&i| i as f64));
            out.extend(each(&it.h));
            out.extend(each(&it.states));
            out
        }
        1 => {
            let (strength, order) = (a.f()?, a.nonneg("order")?);
            let (size, orders) = (a.count("size")?, a.count("orders")?);
            let h = (0..orders)
                .map(|_| a.complex(size * size))
                .collect::<Result<Vec<_>>>()?;
            let long = a.len()?;
            let states = (0..orders)
                .map(|_| a.complex(long))
                .collect::<Result<Vec<_>>>()?;
            let it = perturb::Series {
                levels: (0..size).collect(),
                h,
                states,
            }
            .at(strength, order)?;
            [it.values, split(&it.vectors)].concat()
        }
        2 => {
            let level = a.whole("level")?;
            let it = perturb::mixing(&a.numbers()?, &a.numbers()?, level)?;
            let levels = it.levels.iter().map(|&i| i as f64).collect();
            [levels, split(&it.amplitudes), it.parts].concat()
        }
        _ => {
            let it = perturb::radius(a.rest())?;
            vec![it.radius, it.angle, it.error]
        }
    })
}

/// States and matrices as in `matrix_op`. what, then: 0 pure(psi); 1 rho, or 2 psi, then dims and keep, each a count and its numbers →
/// partial_trace, reduce; 3 expect(rho or psi, A) → re, im; 4 purity(rho); 5 entropy(rho, base); 6 concurrence(psi).
fn density_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    let v = a.numbers()?;
    Ok(match what {
        0 => split(&density::pure(&v)?),
        1 | 2 => {
            let mut places = |name: &str| -> Result<Vec<usize>> {
                let read = |&k: &i64| match usize::try_from(k) {
                    Ok(k) => Ok(k),
                    Err(_) => bad(format!("{name} must not be negative, got {k}")),
                };
                a.wholes(name)?.iter().map(read).collect()
            };
            let (dims, keep) = (places("dims")?, places("keep")?);
            split(&if what == 1 {
                density::partial_trace(&v, &dims, &keep)?
            } else {
                density::reduce(&v, &dims, &keep)?
            })
        }
        3 => split(&[density::expect(&v, &a.numbers()?)?]),
        4 => vec![density::purity(&v)?],
        5 => vec![density::entropy(&v, a.f()?)?],
        _ => vec![density::concurrence(&v)?],
    })
}

/// what, hbar, H, how many jumps, the jumps, all as in `matrix_op`, then: 0 rho, times… → ρ at each; 1 → the steady state; 2 rho, dt,
/// steps → ρ after them. A run goes piece by piece, because its random numbers come from outside: 3 psi → the state to start from; 4 psi,
/// now, until, least → 1 for a click, when, and the state there; 5 psi, pick → which jump, and the state after it; 6 psi, t → the state to
/// show at t. Only checks of the settings: 7. A watched system goes on with dt, the efficiencies as a count and so many numbers, and the drives
/// as the jumps, and then: 8 nothing more, to check them; 9 rho, noise and drive, each as a count and so many numbers → the records, and the
/// state; 10 rho, record and drive → the state.
fn lindblad_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    if (8..=10).contains(&what) {
        return monitor_op(what, a);
    }
    let (hbar, h) = (a.f()?, a.numbers()?);
    let jumps = (0..a.len()?)
        .map(|_| a.numbers())
        .collect::<Result<Vec<_>>>()?;
    Ok(match what {
        0 => {
            let rho = a.numbers()?;
            each(&lindblad::evolve(&h, &jumps, &rho, a.rest(), hbar)?)
        }
        1 => split(&lindblad::steady(&h, &jumps, hbar)?),
        2 => {
            let rho = a.numbers()?;
            let stepper = Stepper::new(&h, &jumps, a.f()?, hbar)?;
            split(&stepper.step(&rho, a.nonneg("steps")?)?)
        }
        7 => {
            Stepper::new(&h, &jumps, a.f()?, hbar)?;
            Vec::new()
        }
        _ => {
            let run = Runner::new(&h, &jumps, hbar)?;
            let psi = a.numbers()?;
            match what {
                3 => split(&run.start(&psi)?),
                4 => {
                    let at = run.drift(&psi, a.f()?, a.f()?, a.f()?);
                    let mut out = vec![f64::from(u8::from(at.clicked)), at.t];
                    out.extend(split(&at.psi));
                    out
                }
                5 => {
                    let (which, after) = run.click(&psi, a.f()?);
                    let mut out = vec![which as f64];
                    out.extend(split(&after));
                    out
                }
                _ => split(&run.seen(&psi, a.f()?)),
            }
        }
    })
}

thread_local! {
    /// The last watched system and the numbers that it was made of. Making one takes as long as several steps, and a run sends the
    /// same one with every step.
    static WATCHED: RefCell<Option<(Vec<f64>, Monitor)>> = const { RefCell::new(None) };
}

/// A count, and then so many numbers.
fn list<'a>(a: &mut Args<'a>) -> Result<&'a [f64]> {
    let n = a.len()?;
    a.slice(n)
}

fn monitor_op(what: i64, a: &mut Args) -> Result<Vec<f64>> {
    let start = a.i;
    a.f()?;
    a.numbers()?;
    let lists = |a: &mut Args| {
        (0..a.len()?)
            .map(|_| a.numbers())
            .collect::<Result<Vec<_>>>()
    };
    lists(a)?;
    a.f()?;
    list(a)?;
    lists(a)?;
    let made_of = &a.v[start..a.i];
    WATCHED.with_borrow_mut(|last| {
        if !last.as_ref().is_some_and(|(of, _)| of == made_of) {
            let mut b = Args { v: made_of, i: 0 };
            let (hbar, h, jumps) = (b.f()?, b.numbers()?, lists(&mut b)?);
            let (dt, efficiency, drives) = (b.f()?, list(&mut b)?, lists(&mut b)?);
            let it = Monitor::new(&h, &jumps, dt, efficiency, &drives, hbar)?;
            *last = Some((made_of.to_vec(), it));
        }
        let Some((_, it)) = last.as_ref() else {
            return bad("no watched system");
        };
        if what == 8 {
            return Ok(Vec::new());
        }
        let rho = a.numbers()?;
        let (one, drive) = (list(a)?, list(a)?);
        Ok(if what == 9 {
            let out = it.step(&rho, one, drive)?;
            [out.record, split(&out.state)].concat()
        } else {
            split(&it.follow(&rho, one, drive)?)
        })
    })
}

/// omega, gain, bandwidth, noise, m → xx, xv, xz, vv, vz, zz, potential, kinetic, total, inferred.
fn filtered_moments(a: &mut Args) -> Result<Vec<f64>> {
    let s = feedback::filtered_moments(a.f()?, a.f()?, a.f()?, a.f()?, a.f()?)?;
    Ok(vec![
        s.xx,
        s.xv,
        s.xz,
        s.vv,
        s.vz,
        s.zz,
        s.potential,
        s.kinetic,
        s.total,
        s.inferred,
    ])
}

/// strength, efficiency, heating, omega, m, hbar, what, and then: 0 → the settled xx, pp and xp, the purity and the floor; 1 nbar → the
/// thermal state; 2 a state → its energy; 3 dt → only a check; 4 dt, a state, noise, force → the state, and the record; 5 dt, a state,
/// record, force → the state; 6 gain, stiffness (NaN for its own) → both, the wander, the spread, and the energy. A state is x, p, xx, pp, xp.
fn feedback_op(a: &mut Args) -> Result<Vec<f64>> {
    let atom = Oscillator::new(a.f()?, a.f()?, a.f()?, a.f()?, a.f()?, a.f()?)?;
    let state = |a: &mut Args| -> Result<feedback::State> {
        Ok(feedback::State {
            x: a.f()?,
            p: a.f()?,
            spread: feedback::Spread {
                xx: a.f()?,
                pp: a.f()?,
                xp: a.f()?,
            },
        })
    };
    let of = |v: feedback::Spread| [v.xx, v.pp, v.xp];
    let out = |s: feedback::State| [vec![s.x, s.p], of(s.spread).to_vec()].concat();
    Ok(match a.whole("what")? {
        0 => [&of(atom.variances)[..], &[atom.purity, atom.floor]].concat(),
        1 => out(atom.thermal(a.f()?)?),
        2 => vec![atom.energy(&state(a)?)?],
        3 => {
            feedback::Stepper::new(atom, a.f()?)?;
            Vec::new()
        }
        4 => {
            let steps = feedback::Stepper::new(atom, a.f()?)?;
            let (after, record) = steps.step(&state(a)?, a.f()?, a.f()?)?;
            [out(after), vec![record]].concat()
        }
        5 => {
            let steps = feedback::Stepper::new(atom, a.f()?)?;
            out(steps.follow(&state(a)?, a.f()?, a.f()?)?)
        }
        _ => {
            let (gain, stiffness) = (a.f()?, a.f()?);
            let own = (!stiffness.is_nan()).then_some(stiffness);
            let c = Control::new(&atom, gain, own)?;
            let mut v = vec![c.gain, c.stiffness];
            v.extend(of(c.wander));
            v.extend(of(c.spread));
            v.push(c.energy);
            v
        }
    })
}

/// what, then: 0 a, omega, m, hbar → what a gas becomes that is squeezed flat; 1 2D grid, side, height, edge → the walls of a box; 2 a count, then x, y and
/// sign of each vortex → the share whose nearest neighbour turns the same way. 16 (sole candidate) and 18 (unique nearest) take two such lists, reach, has period, lengths → counts for both lists then
/// i, j, dx, dy for each link. 17 nx, ny, nt, periodic, phases → counts of ambiguous and masked cells, each list of x,y,t triples,
/// then each path as point count and x,y,t triples. The rest begin with a 2D grid, g, density, m, hbar: 3 → mu, healing, speed,
/// longest step; 4 k… → the frequency at each; 5 time, k… → the fastest fading at each; 6 has V, V, ψ → energy; 7 has inside, inside, ψ → k, then the four parts; 8 the
/// same → x, y and sign of each vortex; 9 a count, scales, has V, V, has loop, loop, ψ → held, up, pressure, beams and loop for each scale; 10 time, most, rate of every
/// wave but the first, the last density and this one → the loop's potential; 11 side, vortices as in 2, ψ → ψ; 12 time, V, ψ → ψ; 13 a count, k…, has
/// inside, inside, ψ → as 7, at these k; 14 k… → u, v and the static structure factor at each. 15 ψ → mass, px, py, vx, vy, kinetic, bulk, internal.
/// 19 short, long, prefer long → gap, remaining short and long counts.
/// 20 omega, rate, q, p, dt, steps → q, p, loss. 21 x1, y1, x2, y2, circulation, t → x1, y1, x2, y2, distance, omega.
fn fluid_op(a: &mut Args) -> Result<Vec<f64>> {
    fn field<'a>(a: &mut Args<'a>, size: usize) -> Result<Option<&'a [f64]>> {
        Ok(if a.f()? != 0.0 {
            Some(a.slice(size)?)
        } else {
            None
        })
    }
    fn listed(a: &mut Args) -> Result<Vec<Vortex>> {
        (0..a.len()?)
            .map(|_| {
                Ok(Vortex {
                    x: a.f()?,
                    y: a.f()?,
                    sign: a.whole("the sign of a vortex")?.clamp(-2, 2) as i32,
                })
            })
            .collect()
    }
    let what = a.whole("what")?;
    match what {
        0 => {
            let f = fluid::flat(a.f()?, a.f()?, a.f()?, a.f()?)?;
            return Ok(vec![f.thickness, f.strength, f.g]);
        }
        1 => {
            let g = a.grid2d()?;
            return fluid::walls(&g, a.f()?, a.f()?, a.f()?);
        }
        20 => {
            let mode = fluid::damped_mode(a.f()?, a.f()?, a.f()?, a.f()?, a.f()?, a.len()?)?;
            return Ok(vec![mode.q, mode.p, mode.loss]);
        }
        21 => {
            let pair = fluid::vortex_pair(a.f()?, a.f()?, a.f()?, a.f()?, a.f()?, a.f()?)?;
            return Ok(vec![
                pair.x1,
                pair.y1,
                pair.x2,
                pair.y2,
                pair.distance,
                pair.omega,
            ]);
        }
        2 => return Ok(vec![fluid::likeness(&listed(a)?)]),
        19 => {
            let mut slots = |name| {
                u32::try_from(a.whole(name)?).map_err(|_| Error(format!("{name} must fit in u32")))
            };
            let (short, long) = (slots("short")?, slots("long")?);
            let prefer_long = match a.whole("prefer_long")? {
                0 => false,
                1 => true,
                _ => return bad("prefer_long must be a boolean"),
            };
            let s = fluid::next_gap(short, long, prefer_long);
            return Ok(vec![s.gap.into(), s.short.into(), s.long.into()]);
        }
        16 | 18 => {
            let (before, after, reach) = (listed(a)?, listed(a)?, a.f()?);
            let period = if a.f()? != 0.0 {
                Some([a.f()?, a.f()?])
            } else {
                None
            };
            let match_vortices = if what == 16 {
                fluid::link
            } else {
                fluid::nearest
            };
            let found = match_vortices(&before, &after, reach, period)?;
            let counts = found
                .before
                .into_iter()
                .chain(found.after)
                .map(|n| n as f64);
            let links = found
                .links
                .into_iter()
                .flat_map(|e| [e.i as f64, e.j as f64, e.dx, e.dy]);
            return Ok(counts.chain(links).collect());
        }
        17 => {
            let shape = [a.count("nx")?, a.count("ny")?, a.count("nt")?];
            let periodic = a.f()? != 0.0;
            let lines = fluid::worldlines(a.rest(), shape, periodic)?;
            let mut out = vec![lines.ambiguous.len() as f64, lines.masked.len() as f64];
            for cell in lines.ambiguous.into_iter().chain(lines.masked) {
                out.extend(cell.map(|i| i as f64));
            }
            for path in lines.paths {
                out.push(path.len() as f64);
                out.extend(path.into_iter().flatten());
            }
            return Ok(out);
        }
        _ => {}
    }
    let gas = Gas::new(&a.grid2d()?, a.f()?, a.f()?, a.f()?, a.f()?)?;
    let size = gas.grid.size();
    Ok(match what {
        3 => vec![gas.mu, gas.healing, gas.speed, gas.longest_step],
        4 => a.rest().iter().map(|k| gas.frequency(*k)).collect(),
        5 => {
            let time = a.f()?;
            let ks = a.rest().iter();
            ks.map(|k| gas.fastest_fading(*k, time))
                .collect::<Result<_>>()?
        }
        6 => {
            let v = field(a, size)?;
            vec![gas.energy(&a.complex(size)?, v)?]
        }
        7 => {
            let inside = field(a, size)?;
            let s = gas.spectra(&a.complex(size)?, inside)?;
            [s.k, s.vortical, s.sound, s.pressure, s.squeezed].concat()
        }
        8 => {
            let inside = field(a, size)?;
            let found = gas.vortices(&a.complex(size)?, inside)?;
            let each = found.iter().map(|v| [v.x, v.y, f64::from(v.sign)]);
            each.flatten().collect()
        }
        9 => {
            let count = a.len()?;
            let scales = a.slice(count)?;
            let (v, steer) = (field(a, size)?, field(a, size)?);
            let each = gas.flux(&a.complex(size)?, scales, v, steer)?;
            let each = each
                .iter()
                .map(|b| [b.held, b.up, b.pressure, b.beams, b.looped]);
            each.flatten().collect()
        }
        10 => {
            let (time, most) = (a.f()?, a.f()?);
            let mut rates = a.slice(size - 1)?.iter();
            let rate = |_: f64| rates.next().copied().unwrap_or(f64::NAN);
            let watch = Loop::new(&gas, rate, time, most, 0)?;
            watch.answer(a.slice(size)?, a.slice(size)?)?
        }
        11 => {
            let (side, vortices) = (a.f()?, listed(a)?);
            split(&gas.imprint(&a.complex(size)?, &vortices, side)?)
        }
        13 => {
            let count = a.len()?;
            let k = a.slice(count)?;
            let inside = field(a, size)?;
            let s = gas.spectra_at(&a.complex(size)?, k, inside)?;
            [s.k, s.vortical, s.sound, s.pressure, s.squeezed].concat()
        }
        14 => {
            let ks = a.rest();
            let mut out = Vec::with_capacity(3 * ks.len());
            for &k in ks {
                let mode = gas.bogoliubov(k)?;
                out.extend([mode.u, mode.v, mode.structure]);
            }
            out
        }
        15 => {
            let t = gas.motion(&a.complex(size)?)?;
            vec![
                t.mass, t.px, t.py, t.vx, t.vy, t.kinetic, t.bulk, t.internal,
            ]
        }
        _ => {
            let (time, v) = (a.f()?, a.slice(size)?);
            split(&gas.settle(&a.complex(size)?, v, time)?)
        }
    })
}

/// what, then: 0 lower(size); 1 mean, n… → poisson at each; 2 alpha re, im, size → lost, then the amplitudes; 3 modes: a count and the
/// sizes → one matrix after the other; 4 theta, phase, sizes as in 3, psi → lost, then the state; 5 fermions(modes).
/// 6 mean_a, mean_b, joint → weight, intensity, offset.
fn fock_op(a: &mut Args) -> Result<Vec<f64>> {
    let cut = |it: fock::Cut| {
        let mut out = vec![it.lost];
        out.extend(split(&it.psi));
        out
    };
    Ok(match a.whole("what")? {
        0 => split(&fock::lower(a.whole("size")?)?),
        1 => {
            let mean = a.f()?;
            let n = (0..a.len()?)
                .map(|_| a.whole("n"))
                .collect::<Result<Vec<_>>>()?;
            fock::poisson(mean, &n)?
        }
        2 => cut(fock::coherent(C64::new(a.f()?, a.f()?), a.whole("size")?)?),
        3 => each(&fock::modes(&a.wholes("sizes")?)?),
        4 => {
            let (theta, phase, sizes) = (a.f()?, a.f()?, a.wholes("sizes")?);
            cut(fock::beam_splitter(&a.numbers()?, &sizes, theta, phase)?)
        }
        6 => {
            let beat = fock::beat_weight(a.f()?, a.f()?, a.f()?)?;
            vec![beat.weight, beat.intensity, beat.offset]
        }
        _ => each(&fock::fermions(a.whole("modes")?)?),
    })
}

/// what, g, delta, hbar, then: 0 n → rabi; 1 n → the two levels; 2 the amplitudes, t… → the chance to find the atom excited at each.
fn cavity_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    let it = JaynesCummings::new(a.f()?, a.f()?, a.f()?)?;
    match what {
        0 => Ok(vec![it.rabi(a.whole("n")?)?]),
        1 => Ok(it.levels(a.whole("n")?)?.to_vec()),
        _ => it.excited(&a.numbers()?, a.rest()),
    }
}

/// what, then: 0 detuning, saturation, gradient, waist, moment, gamma, k, hbar → damping, stiffness, kT; 1 the same, position, velocity → the six rates; 2 the same → the
/// force; 3 saturation, gamma, hbar → the coldest detuning and its kT.
fn cooling_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    if what == 3 {
        let (detuning, kt) = cooling::coldest(a.f()?, a.f()?, a.f()?)?;
        return Ok(vec![detuning, kt]);
    }
    let trap = cooling::Trap::new(cooling::Light {
        detuning: a.f()?,
        saturation: a.f()?,
        gradient: a.f()?,
        waist: a.f()?,
        moment: a.f()?,
        gamma: a.f()?,
        k: a.f()?,
        hbar: a.f()?,
    })?;
    if what == 0 {
        return Ok(vec![trap.damping, trap.stiffness, trap.kt]);
    }
    let position = [a.f()?, a.f()?, a.f()?];
    let velocity = [a.f()?, a.f()?, a.f()?];
    Ok(match what {
        1 => trap.rates(position, velocity)?.to_vec(),
        _ => trap.force(position, velocity)?.to_vec(),
    })
}

/// Levels and their states as `matrix_op` gives them: how many, the eigenvalues, and a matrix whose columns are the states.
fn levels_of(a: &mut Args) -> Result<Eigh> {
    let n = a.len()?;
    let values = a.slice(n)?.to_vec();
    let by_rows = a.complex(n * n)?;
    let vectors = (0..n)
        .map(|k| by_rows.iter().skip(k).step_by(n).copied().collect())
        .collect();
    Ok(Eigh { values, vectors })
}

/// H is a function on the caller's side, so its evolution goes step by step. what, then: 0 hbar, start, step (0 for none), times… → a pace of
/// four numbers, of which the first is the time since the last of the times (0 as each new way begins) and the second the next step's length, and the three shares of a step at which H is
/// wanted; 1 the pace, until (counted likewise), hbar, psi, the three matrices → 1 if the step counts, the pace after it, and the state it leads to, where the
/// length was the smaller of the pace's and until − now; 2 the levels at one place, as `levels_of` reads them, and at the next, and how
/// far apart equal ones may be → 1 if they are surely the same ones, the levels put in line, and the matrix of their states; 3 the levels at
/// one place, a count and the numbers, and at the next → how far apart equal ones may be, and 1 if two at the first place are.
fn levels_op(a: &mut Args) -> Result<Vec<f64>> {
    Ok(match a.whole("what")? {
        0 => {
            let (hbar, start, step) = (a.f()?, a.f()?, a.f()?);
            let p = Pace::new(a.rest(), hbar, start, (step != 0.0).then_some(step))?;
            [&[p.now, p.d, p.most, p.span][..], &levels::nodes()].concat()
        }
        1 => {
            let mut p = Pace {
                now: a.f()?,
                d: a.f()?,
                most: a.f()?,
                span: a.f()?,
            };
            let (until, hbar) = (a.f()?, a.f()?);
            let (psi, h) = (a.numbers()?, [a.numbers()?, a.numbers()?, a.numbers()?]);
            let (error, after) = levels::attempt([&h[0], &h[1], &h[2]], &psi, p.next(until), hbar)?;
            let counts = f64::from(u8::from(p.done(until, error)));
            [vec![counts, p.now, p.d, p.most, p.span], split(&after)].concat()
        }
        2 => {
            let (old, new) = (levels_of(a)?, levels_of(a)?);
            let (it, sure) = levels::line_up(&old, &new, a.f()?);
            let n = it.values.len();
            let by_rows: Vec<C64> = (0..n * n).map(|q| it.vectors[q % n][q / n]).collect();
            [vec![f64::from(u8::from(sure))], it.values, split(&by_rows)].concat()
        }
        _ => {
            let n = a.len()?;
            let (one, next) = (a.slice(n)?, a.rest());
            vec![
                levels::near(one, next),
                f64::from(u8::from(levels::has_equals(one))),
            ]
        }
    })
}

/// The function is on the caller's side, which asks it where this says and passes on what it gives. what, n, then: 0 n errors, n·n
/// correlations → their covariance matrix. Otherwise n values, 0 and n errors or 1 and a covariance matrix, and: 1 → how many of the points
/// that follow lie close by, where the function has to give a number, and the points, of n numbers each; 2 how many numbers the function
/// gives, how many points came first, whether the others follow (0 or 1), and what it gave at each → for each of its numbers sigma, then
/// sigma_error, then nonlinearity; for each input the contributions; the covariance; 3 how many samples, and numbers from 0 to 1, two for
/// two of the values, → the points; 5 → 1 and the values, checked: what 1 is where nothing but samples is asked for. And 4, with how many numbers the function gives in place of n, and what it gave at each sample → for each
/// of its numbers mean, then sigma, low, high and sigma_error; the covariance.
fn uncertainty_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    let n = a.len()?;
    if what == 0 {
        let errors = a.slice(n)?;
        return Ok(uncertainty::covariance(errors, &a.rows(n, n)?)?.concat());
    }
    if what == 4 {
        let rows: Vec<Vec<f64>> = a.rest().chunks(n.max(1)).map(<[f64]>::to_vec).collect();
        let s = uncertainty::statistics(&rows)?;
        let each = [s.mean, s.sigma, s.low, s.high, s.sigma_error].concat();
        return Ok([each, s.covariance.concat()].concat());
    }
    let values = a.slice(n)?;
    let inputs = if a.whole("matrix")? == 0 {
        Inputs::new(values, Errors::Independent(a.slice(n)?))?
    } else {
        Inputs::new(values, Errors::Covariance(&a.rows(n, n)?))?
    };
    Ok(match what {
        1 => {
            let near = inputs.beside();
            let count = near.len() as f64;
            [vec![count], near.concat(), inputs.probes().concat()].concat()
        }
        5 => [vec![1.0], inputs.values].concat(),
        2 => {
            let (outputs, first, more) = (a.count("outputs")?, a.len()?, a.len()?);
            let near = a.rows(first, outputs)?;
            let far: Vec<Vec<f64>> = a.rest().chunks(outputs).map(<[f64]>::to_vec).collect();
            let t = inputs.tangent(&near, (more > 0).then_some(&far[..]))?;
            let each = [t.sigma, t.sigma_error, t.nonlinearity].concat();
            [each, t.contributions.concat(), t.covariance.concat()].concat()
        }
        _ => {
            let count = a.count("samples")?;
            let mut draws = a.rest().iter().copied();
            inputs
                .samples(count, || draws.next().unwrap_or(f64::NAN))?
                .concat()
        }
    })
}

/// what, then: 0 quantity, source and target as text, values… → convert; 1 name as text, sign, hbar, factor and scale (NaN for the
/// named one's) → factor, scale, inverse, weight; 2 factor, scale, direction (0 from the library, 1 to it), n, the axis, re (n), im (n) →
/// the other axis, re, im; 3 size, layout as text, m, hbar, and what follows as in `infinite_well`, or 7 → left, right, shift; 4 V0, size,
/// layout and zero as text, m, hbar, and 0 → left, right, shift, lift, a, count; 1 n → energy; 2 n, x… → psi.
fn conventions_op(a: &mut Args) -> Result<Vec<f64>> {
    Ok(match a.whole("what")? {
        0 => {
            let (quantity, source, target) = (a.text()?, a.text()?, a.text()?);
            conventions::convert(a.rest(), &quantity, &source, &target)?
        }
        1 => {
            let (name, sign, hbar) = (a.text()?, a.whole("sign")?, a.f()?);
            let (factor, scale) = (a.f()?, a.f()?);
            let own = |v: f64| (!v.is_nan()).then_some(v);
            let f = Convention::named(&name, sign, hbar, own(factor), own(scale))?;
            vec![f.factor, f.scale, f.inverse, f.weight]
        }
        2 => {
            let f = Convention::new(a.f()?, a.f()?)?;
            let back = a.whole("direction")? == 1;
            let n = a.len()?;
            let (axis, phi) = (a.slice(n)?, a.complex(n)?);
            let (to, out): (Vec<f64>, Vec<C64>) = axis
                .iter()
                .zip(phi)
                .map(|(&x, p)| {
                    if back {
                        f.to_core(x, p)
                    } else {
                        f.from_core(x, p)
                    }
                })
                .unzip();
            [to, split(&out)].concat()
        }
        3 => {
            let (size, layout) = (a.f()?, a.text()?);
            let w = conventions::InfiniteWell::new(size, &layout, a.f()?, a.f()?)?;
            match a.whole("what")? {
                0 => vec![w.k(a.count("n")?)?],
                1 => vec![w.energy(a.count("n")?)?],
                2 => {
                    let n = a.count("n")?;
                    let xs = a.rest().iter();
                    xs.map(|&x| w.psi(n, x)).collect::<Result<_>>()?
                }
                3 => vec![w.mean_x(a.count("n")?)?],
                4 => vec![w.sigma_x(a.count("n")?)?],
                5 => vec![w.sigma_p(a.count("n")?)?],
                6 => vec![w.x_matrix(a.count("i")?, a.count("j")?)?],
                _ => vec![w.left, w.right, w.shift],
            }
        }
        _ => {
            let (v0, size, layout, zero) = (a.f()?, a.f()?, a.text()?, a.text()?);
            let w = conventions::FiniteWell::new(v0, size, &layout, &zero, a.f()?, a.f()?)?;
            match a.whole("what")? {
                0 => vec![w.left, w.right, w.shift, w.lift, w.core.a, w.count() as f64],
                1 => vec![w.energy(a.count("n")?)?],
                _ => {
                    let n = a.count("n")?;
                    let xs = a.rest().iter();
                    xs.map(|&x| w.psi(n, x)).collect::<Result<_>>()?
                }
            }
        }
    })
}

/// what = 0, then filling, mu… → lobe at each. Otherwise atoms, sites, J, U, ring (0 or 1), hbar and: 1 → the occupations, state by state;
/// 2 → the lowest energy, and its state; 3 psi, t… → the state at each; 4 psi → numbers; 5 psi → variance; 6 psi → coherence, a matrix;
/// 7 psi, k… → momentum at each.
fn hubbard_op(a: &mut Args) -> Result<Vec<f64>> {
    let what = a.whole("what")?;
    if what == 0 {
        let filling = a.whole("filling")?;
        return hubbard::lobe(a.rest(), filling);
    }
    let (atoms, sites) = (a.whole("atoms")?, a.whole("sites")?);
    let it = Chain::new(atoms, sites, a.f()?, a.f()?, a.f()? != 0.0, a.f()?)?;
    Ok(match what {
        1 => it.states.iter().flatten().map(|&n| n as f64).collect(),
        2 => {
            let g = it.ground();
            [vec![g.energy], g.psi].concat()
        }
        3 => each(&it.evolve(&a.numbers()?, a.rest())?),
        4 => it.numbers(&a.numbers()?)?,
        5 => it.variance(&a.numbers()?)?,
        6 => split(&it.coherence(&a.numbers()?)?),
        _ => it.momentum(&a.numbers()?, a.rest())?,
    })
}

#[cfg(test)]
mod tests {
    use super::dispatch;

    #[test]
    fn split_step_rejects_short_and_trailing_buffers() {
        let mut input = vec![0.0, 4.0, 4.0, 0.0, 0.01, 1.0, 1.0, 0.0, 1.0, 1.0];
        input.extend([0.0; 4]); // potential
        input.extend([0.5; 4]); // mask
        input.extend([1.0; 4]); // real state
        input.extend([1.0; 4]); // imaginary state
        assert!(dispatch(80, &input[..input.len() - 1]).unwrap().is_err());
        assert!(dispatch(80, &input).unwrap().is_ok());
        input.push(0.0);
        assert!(dispatch(80, &input).unwrap().is_err());
    }
}
