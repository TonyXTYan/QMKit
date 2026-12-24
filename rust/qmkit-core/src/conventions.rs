//! Textbook conventions, translated to and from the one that the library keeps (spec/conventions.md).

use std::f64::consts::{LN_2, PI, SQRT_2};

use crate::superpose::Basis;
use crate::wells;
use crate::{invalid, positive, Result, C64};

fn pick<T: Copy>(what: &str, name: &str, among: &[(&str, T)]) -> Result<T> {
    match among.iter().find(|a| a.0 == name) {
        Some(a) => Ok(a.1),
        None => {
            let names: Vec<&str> = among.iter().map(|a| a.0).collect();
            invalid(format!(
                "{what} must be one of {}, got {name}",
                names.join(", ")
            ))
        }
    }
}

type Table = Vec<(&'static str, (f64, i32))>;

/// What the names of a quantity stand for: the value is A·v^p, with v in the library's convention, which comes first.
fn table(quantity: &str) -> Result<Table> {
    let turn = 2.0 * PI;
    let all: [(&str, Table); 8] = [
        (
            "gaussian_width",
            vec![
                ("sigma", (1.0, 1)),
                ("amplitude", (SQRT_2, 1)),
                ("waist", (2.0, 1)),
                ("fwhm", (2.0 * (2.0 * LN_2).sqrt(), 1)),
                ("exponent", (0.25, -2)),
            ],
        ),
        ("size", vec![("width", (1.0, 1)), ("half_width", (0.5, 1))]),
        (
            "frequency",
            vec![
                ("angular", (1.0, 1)),
                ("cycles", (1.0 / turn, 1)),
                ("period", (turn, -1)),
            ],
        ),
        (
            "rabi",
            vec![
                ("full", (1.0, 1)),
                ("half", (0.5, 1)),
                ("cycles", (1.0 / turn, 1)),
            ],
        ),
        (
            "detuning",
            vec![
                ("light_minus_atom", (1.0, 1)),
                ("atom_minus_light", (-1.0, 1)),
            ],
        ),
        (
            "decay",
            vec![
                ("population", (1.0, 1)),
                ("amplitude", (0.5, 1)),
                ("lifetime", (1.0, -1)),
                ("half_life", (LN_2, -1)),
                ("linewidth", (1.0 / turn, 1)),
            ],
        ),
        (
            "lattice_depth",
            vec![("full", (1.0, 1)), ("cosine", (0.5, 1))],
        ),
        (
            "measurement",
            vec![
                ("jump", (1.0, 1)),
                ("double_commutator", (0.5, 1)),
                ("record", (4.0, 1)),
                ("noise", (0.25, -1)),
            ],
        ),
    ];
    let names: Vec<(&str, usize)> = all.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    let i = pick("quantity", quantity, &names)?;
    Ok(all[i].1.clone())
}

/// `values` of a `quantity` in the convention `source`, in the convention `target`.
pub fn convert(values: &[f64], quantity: &str, source: &str, target: &str) -> Result<Vec<f64>> {
    let names = table(quantity)?;
    let (a, p) = pick("source", source, &names)?;
    let (b, q) = pick("target", target, &names)?;
    values
        .iter()
        .map(|&v| {
            if source == target {
                Ok(v)
            } else if p == 1 && q == 1 {
                Ok(v * (b / a))
            } else if v > 0.0 {
                Ok(b * (v / a).powf(f64::from(q) / f64::from(p)))
            } else {
                invalid(format!("{quantity} must be positive here, got {v}"))
            }
        })
        .collect()
}

/// φ'(q) = factor ∫ψ(x) e^{−i·scale·q·x} dx, and ψ(x) = inverse ∫φ'(q) e^{+i·scale·q·x} dq. ∫|φ'|² dq times `weight` is 1.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Fourier {
    pub factor: f64,
    pub scale: f64,
    pub inverse: f64,
    pub weight: f64,
}

impl Fourier {
    pub fn new(factor: f64, scale: f64) -> Result<Self> {
        if !(factor > 0.0 && factor.is_finite()) {
            return invalid(format!("factor must be positive, got {factor}"));
        }
        if !(scale != 0.0 && scale.is_finite()) {
            return invalid(format!(
                "scale must be a finite number other than 0, got {scale}"
            ));
        }
        let inverse = scale.abs() / (2.0 * PI * factor);
        Ok(Fourier {
            factor,
            scale,
            inverse,
            weight: inverse / factor,
        })
    }

    /// A convention by its name. `sign` is that of i in the forward transform, and `hbar` counts for "momentum" alone. A `factor` or a
    /// `scale` takes the place of the named one's.
    pub fn named(
        name: &str,
        sign: i64,
        hbar: f64,
        factor: Option<f64>,
        scale: Option<f64>,
    ) -> Result<Self> {
        positive(&[("hbar", hbar)])?;
        if sign != 1 && sign != -1 {
            return invalid(format!("sign must be -1 or 1, got {sign}"));
        }
        let turn = 2.0 * PI;
        let names = [
            ("symmetric", (1.0 / turn.sqrt(), 1.0)),
            ("one_sided", (1.0, 1.0)),
            ("forward", (1.0 / turn, 1.0)),
            ("cycles", (1.0, turn)),
            ("momentum", (1.0 / (turn * hbar).sqrt(), 1.0 / hbar)),
        ];
        let (a, s) = pick("name", name, &names)?;
        Fourier::new(factor.unwrap_or(a), -(sign as f64) * scale.unwrap_or(s))
    }

    /// The library's φ at k: where that is on the axis q, and what it is there.
    pub fn from_core(&self, k: f64, phi: C64) -> (f64, C64) {
        (k / self.scale, phi * (self.factor * (2.0 * PI).sqrt()))
    }

    pub fn to_core(&self, q: f64, phi: C64) -> (f64, C64) {
        (q * self.scale, phi / (self.factor * (2.0 * PI).sqrt()))
    }
}

/// Where a well of width w starts, and its width, as shares of what the book calls its size.
fn layout_of(layout: &str) -> Result<(f64, f64)> {
    pick(
        "layout",
        layout,
        &[
            ("from_zero", (0.0, 1.0)),
            ("centred", (-0.5, 1.0)),
            ("half_width", (-1.0, 2.0)),
        ],
    )
}

/// An infinite well from `left` to `right`: x of the library is x + shift. The states of a centred one are cos for odd n and +sin for
/// even n, as books write them.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct InfiniteWell {
    pub core: wells::InfiniteWell,
    pub left: f64,
    pub right: f64,
    pub shift: f64,
    turned: bool,
}

impl InfiniteWell {
    pub fn new(size: f64, layout: &str, m: f64, hbar: f64) -> Result<Self> {
        let (start, width) = layout_of(layout)?;
        positive(&[("size", size)])?;
        let left = start * size;
        Ok(InfiniteWell {
            core: wells::InfiniteWell::new(width * size, m, hbar)?,
            left,
            right: left + width * size,
            shift: 0.0 - left,
            turned: layout != "from_zero",
        })
    }

    fn sign(&self, n: usize) -> f64 {
        if self.turned && n / 2 % 2 == 1 {
            -1.0
        } else {
            1.0
        }
    }

    pub fn k(&self, n: usize) -> Result<f64> {
        self.core.k(n)
    }

    pub fn energy(&self, n: usize) -> Result<f64> {
        self.core.energy(n)
    }

    pub fn psi(&self, n: usize, x: f64) -> Result<f64> {
        Ok(self.sign(n) * self.core.psi(n, x + self.shift)?)
    }

    pub fn mean_x(&self, n: usize) -> Result<f64> {
        Ok(self.core.mean_x(n)? - self.shift)
    }

    pub fn sigma_x(&self, n: usize) -> Result<f64> {
        self.core.sigma_x(n)
    }

    pub fn sigma_p(&self, n: usize) -> Result<f64> {
        self.core.sigma_p(n)
    }

    pub fn x_matrix(&self, i: usize, j: usize) -> Result<f64> {
        if i == j {
            return self.mean_x(i);
        }
        Ok(self.sign(i) * self.sign(j) * self.core.x_matrix(i, j)?)
    }
}

/// A finite well from `left` to `right`. `zero` says where the energy is 0: at the "rim" of the well, as in the library, or at its "bottom".
#[derive(Debug, Clone, PartialEq)]
pub struct FiniteWell {
    pub core: wells::FiniteWell,
    pub left: f64,
    pub right: f64,
    pub shift: f64,
    pub lift: f64,
}

impl FiniteWell {
    pub fn new(v0: f64, size: f64, layout: &str, zero: &str, m: f64, hbar: f64) -> Result<Self> {
        let (start, width) = layout_of(layout)?;
        let lift = pick("zero", zero, &[("rim", 0.0), ("bottom", 1.0)])?;
        positive(&[("size", size), ("V0", v0)])?;
        let left = start * size;
        Ok(FiniteWell {
            core: wells::FiniteWell::new(v0, width * size / 2.0, m, hbar)?,
            left,
            right: left + width * size,
            shift: -width * size / 2.0 - left,
            lift: lift * v0,
        })
    }

    pub fn count(&self) -> usize {
        self.core.count()
    }

    pub fn energy(&self, n: usize) -> Result<f64> {
        Ok(self.core.energy(n)? + self.lift)
    }

    pub fn psi(&self, n: usize, x: f64) -> Result<f64> {
        self.core.psi(n, x + self.shift)
    }
}

impl Basis for InfiniteWell {
    fn hbar(&self) -> f64 {
        self.core.hbar
    }
    fn energy(&self, n: usize) -> Result<f64> {
        InfiniteWell::energy(self, n)
    }
    fn psi(&self, n: usize, x: f64) -> Result<f64> {
        InfiniteWell::psi(self, n, x)
    }
    fn x_matrix(&self, i: usize, j: usize) -> Option<Result<f64>> {
        Some(InfiniteWell::x_matrix(self, i, j))
    }
}

impl Basis for FiniteWell {
    fn hbar(&self) -> f64 {
        self.core.hbar
    }
    fn energy(&self, n: usize) -> Result<f64> {
        FiniteWell::energy(self, n)
    }
    fn psi(&self, n: usize, x: f64) -> Result<f64> {
        FiniteWell::psi(self, n, x)
    }
}
