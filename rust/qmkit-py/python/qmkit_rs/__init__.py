"""QMKit, Rust track for Python: the API of the Python track `qmkit` (spec/api.md), computed by the Rust core.

Every number comes from `qmkit-core` through the private extension `_qmkit_rs`, which runs the same ops as the
wasm build. This package only converts arguments and results to and from NumPy.
"""

import copy
import math
from collections import deque
from dataclasses import dataclass
from numbers import Real

import numpy as np

from . import _qmkit_rs

_ABI = 25
if _qmkit_rs.ABI_VERSION != _ABI:
    raise ImportError(f"qmkit_rs: the extension (ABI {_qmkit_rs.ABI_VERSION}) does not match this wrapper (ABI {_ABI})")

__version__ = _qmkit_rs.__version__
__all__ = ["Grid", "Grid2D", "Hydrogen", "Superposition", "bell", "bragg", "cavity", "condensate", "conventions", "cooling", "density", "eraser", "evolve1d", "evolve2d",
           "feedback", "fermi", "field", "fluid", "fock", "fourier", "frames", "ghost", "grover", "hbt", "hom", "hubbard", "hydrogen", "ions", "lattice", "levels", "lindblad", "matrix",
           "packets", "paths", "perturb", "phase_space", "qubit", "scatter", "shor", "solve1d", "solve2d", "spin", "superpose", "teleport", "uncertainty", "units", "wells", "zeno"]

_OP = dict(grid_axes=1, to_k=2, from_k=3, norm=4, normalize=5, overlap=6, moments=7, moments_k=8, integrate=9,
           units=10, coverage=11, unit_convert=12, infinite=20, finite=21, harmonic=22, barrier=30, well=31, step=32, piecewise=33, gaussian=40, box=50,
           superpose=60, eigen=70, shoot=71, eigen_2d=72, condensate_1d=73, split_step=80, mask=81, coupled=82,
           split_step_2d=90, mask_2d=91, norm_2d=92, overlap_2d=93, marginals_2d=94, moments_2d=95, product_2d=96, flux_tube=97,
           wigner=100, cat=101, hydrogen=110, qubit=120, bell=130, eraser=140, ghost=150,
           paths=160, hom=170, frames=180, lattice=190, zeno=200,
           grover=300, shor=310, ions=320, hbt=330, spin=340, condensate=350, slab_mode=351, teleport=360, bragg=370,
           matrix=400, density=410, lindblad=420, fock=430, cavity=440, levels=450, hubbard=460, uncertainty=470, conventions=480, feedback=490, filtered_moments=491, fluid=500, fermi=510, perturb=520, cooling=530, field=540)


def _flat(parts, out):
    for p in parts:
        if isinstance(p, (list, tuple)):
            _flat(p, out)
        else:
            out.append(np.atleast_1d(np.asarray(p, dtype=float)).ravel())
    return out


def _call(op, *parts):
    data = np.concatenate(_flat(parts, [])) if parts else np.empty(0)
    raw = _qmkit_rs.call(_OP[op], np.ascontiguousarray(data, dtype="<f8").tobytes())
    return np.frombuffer(raw, dtype="<f8").copy()


def _one(op, *parts):
    return float(_call(op, *parts)[0])


def _halves(v):
    n = v.size // 2
    return v[:n] + 1j * v[n:]


def _int(name, v):
    if isinstance(v, bool) or int(v) != v:
        raise ValueError(f"{name} must be an integer, got {v!r}")
    return int(v)


def _single(v, size=1):
    if v.size != size:  # a list for a single number, such as the time, was read as more places
        raise ValueError("a list was given where a single number is wanted")
    return v


def _real_or_array(x, v):
    return float(_single(v)[0]) if np.ndim(x) == 0 else v.reshape(np.shape(x))


def _complex_or_array(x, v):
    z = _halves(_single(v, 2) if np.ndim(x) == 0 else v)
    return complex(z[0]) if np.ndim(x) == 0 else z.reshape(np.shape(x))


def _parts(psi):
    z = np.asarray(psi, dtype=complex).ravel()
    return [z.real, z.imag]


# --- units -------------------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class UnitSystem:
    name: str
    hbar: float
    h: float
    c: float
    m_e: float
    length: str
    time: str
    energy: str
    mass: str
    k_B: float = 1.0
    m_u: float | None = None
    temperature: str = "1"
    ones: tuple = ()
    scale: tuple | None = None


def _text(name, v):
    if not isinstance(v, str):
        raise ValueError(f"{name} must be text, got {v!r}")
    return [len(v), *map(ord, v)]


def _system_of(name, labels, ones, *which):
    v = [None if math.isnan(x) else x for x in _call("units", *which).tolist()]
    length, time, energy, mass, temperature = labels
    return UnitSystem(name, *v[:4], length, time, energy, mass, v[4], v[5], temperature, ones, None if v[6] is None else tuple(v[6:]))


def _base(base):
    if not isinstance(base, UnitSystem):
        raise ValueError(f"base must be a unit system, got {base!r}")
    return base.scale or (math.nan,) * 4


class _Units:
    UnitSystem = UnitSystem
    NATURAL = _system_of("natural", ("1", "1", "1", "1", "1"), ("hbar", "m"), 0)
    SI = _system_of("SI", ("m", "s", "J", "kg", "K"), (), 1)
    EV_NM_FS = _system_of("eV-nm-fs", ("nm", "fs", "eV", "eV fs^2/nm^2", "K"), (), 2)
    ATOMIC = _system_of("atomic", ("a0", "hbar/Eh", "Eh", "m_e", "K"), ("hbar", "m_e", "e", "4 pi eps0"), 3)
    LAB_ATOM = _system_of("lab-atom", ("um", "ms", "u um^2/ms^2", "u", "nK"), (), 4)

    @staticmethod
    def relativistic(energy):
        labels = (f"hbar c/{energy}", f"hbar/{energy}", energy, f"{energy}/c^2", f"{energy}/k_B")
        return _system_of(f"relativistic {energy}", labels, ("hbar", "c", "k_B"), 5, _text("energy", energy))

    @staticmethod
    def scaled(m, length, base=SI):
        labels = ("length", "m length^2/hbar", "hbar^2/(m length^2)", "m", "hbar^2/(m length^2 k_B)")
        return _system_of("scaled", labels, ("hbar", "m", "k_B"), 6, m, length, _base(base))

    @staticmethod
    def recoil(m, k, base=SI):
        return _system_of("recoil", ("1/k", "hbar/E_r", "E_r", "2 m", "E_r/k_B"), ("hbar", "k", "E_r", "k_B"), 7, m, k, _base(base))

    @staticmethod
    def convert(value, quantity, source, target):
        if isinstance(quantity, str):
            power = [1, _text("quantity", quantity)]
        else:
            power = [0, list(quantity)]
            if len(power[1]) != 4:
                raise ValueError("a quantity is a name or the exponents of mass, length, time and temperature")
        side = lambda unit: [1, _text("a unit", unit)] if isinstance(unit, str) else [0, _base(unit)]
        return _real_or_array(value, _call("unit_convert", power, side(source), side(target), np.asarray(value, dtype=float)))


units = _Units()


# --- Grid --------------------------------------------------------------------------------------------------------------
class Grid:
    """Build with `Grid.periodic` or `Grid.dirichlet`."""

    def __init__(self, kind, n, p, q):
        self.kind, self.n = kind, n
        self._hdr = [0.0 if kind == "periodic" else 1.0, float(n), float(p), float(q)]
        v = _call("grid_axes", self._hdr)
        self.dx = float(v[0])
        self.x = v[2:2 + n].copy()
        self.x.flags.writeable = False
        if kind == "periodic":
            self.length, self.dk = float(p), float(v[1])
            self.k = v[2 + n:2 + 2 * n].copy()
        else:
            self.x_min, self.x_max = float(p), float(q)

    @classmethod
    def periodic(cls, n, length, center=0.0):
        n = _positive_int("n", n)
        return cls("periodic", n, length, center)

    @classmethod
    def dirichlet(cls, n, x_min, x_max):
        n = _positive_int("n", n)
        return cls("dirichlet", n, x_min, x_max)

    def to_k(self, psi):
        return _halves(_call("to_k", self._hdr, _parts(psi)))

    def from_k(self, phi):
        return _halves(_call("from_k", self._hdr, _parts(phi)))

    def coverage(self, a, b):
        return _call("coverage", self._hdr, a, b)

    def integrate(self, f):
        f = np.asarray(f)
        if f.shape != (self.n,):
            raise ValueError(f"expected an array of shape {(self.n,)}, got {f.shape}")
        real = _one("integrate", self._hdr, f.real.astype(float))
        return complex(real, _one("integrate", self._hdr, f.imag.astype(float))) if np.iscomplexobj(f) else real

    def norm(self, psi):
        return _one("norm", self._hdr, _parts(psi))

    def normalize(self, psi):
        out = _halves(_call("normalize", self._hdr, _parts(psi)))
        return out if np.iscomplexobj(psi) else out.real

    def overlap(self, a, b):
        v = _call("overlap", self._hdr, _parts(a), _parts(b))
        return complex(v[0], v[1])

    def moments(self, psi):
        v = _call("moments", self._hdr, _parts(psi))
        return {"norm": float(v[0]), "mean": float(v[1]), "sigma": float(v[2])}

    def moments_k(self, phi):
        v = _call("moments_k", self._hdr, _parts(phi))
        return {"norm": float(v[0]), "mean": float(v[1]), "sigma": float(v[2])}

    def __repr__(self):
        return f"Grid.{self.kind}(n={self.n}, dx={self.dx:g})"


def _positive_int(name, v):
    if isinstance(v, bool) or int(v) != v or v < 1:
        raise ValueError(f"{name} must be a positive integer, got {v!r}")
    return int(v)


# --- Grid2D ------------------------------------------------------------------------------------------------------------
def _pair(v, name):
    if np.ndim(v) == 0:
        return v, v
    if len(v) != 2:
        raise ValueError(f"{name} must be a number or a pair")
    return v[0], v[1]


class Grid2D:
    """Build with `Grid2D.periodic`. Arrays have shape (nx, ny): x is the first axis."""

    kind = "periodic"

    def __init__(self, gx, gy):
        self.gx, self.gy = gx, gy
        self.nx, self.ny, self.dx, self.dy, self.x, self.y = gx.n, gy.n, gx.dx, gy.dx, gx.x, gy.x
        self.shape = (self.nx, self.ny)
        self.dA = self.dx * self.dy
        self._hdr = gx._hdr[1:] + gy._hdr[1:]

    @classmethod
    def periodic(cls, n, length, center=0.0):
        (nx, ny), (lx, ly), (cx, cy) = _pair(n, "n"), _pair(length, "length"), _pair(center, "center")
        return cls(Grid.periodic(nx, lx, cx), Grid.periodic(ny, ly, cy))

    def _check(self, f):
        f = np.asarray(f)
        if f.shape != self.shape:
            raise ValueError(f"expected an array of shape {self.shape}, got {f.shape}")
        return f

    def product(self, fx, fy):
        fx, fy = np.asarray(fx), np.asarray(fy)
        if fx.shape != (self.nx,) or fy.shape != (self.ny,):
            raise ValueError(f"product needs {self.nx} and {self.ny} values")
        out = _halves(_call("product_2d", self._hdr, _parts(fx), _parts(fy))).reshape(self.shape)
        return out if np.iscomplexobj(fx) or np.iscomplexobj(fy) else out.real

    def integrate(self, f):
        return np.sum(self._check(f)) * self.dA

    def norm(self, psi):
        return _one("norm_2d", self._hdr, _parts(self._check(psi)))

    def normalize(self, psi):
        nrm = self.norm(psi)
        if nrm == 0:
            raise ValueError("cannot normalise a zero wavefunction")
        return np.asarray(psi) / nrm

    def overlap(self, a, b):
        v = _call("overlap_2d", self._hdr, _parts(self._check(a)), _parts(self._check(b)))
        return complex(v[0], v[1])

    def marginals(self, psi):
        v = _call("marginals_2d", self._hdr, _parts(self._check(psi)))
        return {"x": v[:self.nx].copy(), "y": v[self.nx:].copy()}

    def moments(self, psi):
        v = _call("moments_2d", self._hdr, _parts(self._check(psi)))
        return dict(zip(("norm", "mean_x", "sigma_x", "mean_y", "sigma_y"), (float(q) for q in v)))

    def __repr__(self):
        return f"Grid2D.periodic(n={self.shape}, dx={self.dx:g}, dy={self.dy:g})"


# --- wells -------------------------------------------------------------------------------------------------------------
class InfiniteWell:
    """V = 0 on 0 < x < L, infinite outside."""

    n_min = 1

    def __init__(self, L, m=1.0, hbar=1.0):
        self._p = [L, m, hbar]
        _call("infinite", self._p, 7)
        self.L, self.m, self.hbar = float(L), float(m), float(hbar)

    def k(self, n):
        return _one("infinite", self._p, 0, n)

    def energy(self, n):
        return _one("infinite", self._p, 1, n)

    def psi(self, n, x):
        return _real_or_array(x, _call("infinite", self._p, 2, n, np.asarray(x, dtype=float)))

    def mean_x(self, n):
        return _one("infinite", self._p, 3, n)

    def sigma_x(self, n):
        return _one("infinite", self._p, 4, n)

    def sigma_p(self, n):
        return _one("infinite", self._p, 5, n)

    def x_matrix(self, i, j):
        return _one("infinite", self._p, 6, i, j)


class FiniteWell:
    """V = −V0 on −a < x < a, 0 outside; bound states have −V0 < E < 0."""

    n_min = 1

    def __init__(self, V0, a, m=1.0, hbar=1.0):
        self._p = [V0, a, m, hbar]
        v = _call("finite", self._p, 0)
        self.V0, self.a, self.m, self.hbar = float(V0), float(a), float(m), float(hbar)
        self.gamma0 = float(v[0])
        self.count = int(v[1])
        self._states = []
        for i in range(self.count):
            n, parity, E, g, l, kap = v[2 + 6 * i:8 + 6 * i]
            self._states.append({"n": int(n), "parity": "even" if parity == 0 else "odd", "E": float(E),
                                 "gamma": float(g), "l": float(l), "kappa": float(kap)})

    def bound_states(self):
        return [dict(s) for s in self._states]

    def energy(self, n):
        return _one("finite", self._p, 1, n)

    def psi(self, n, x):
        return _real_or_array(x, _call("finite", self._p, 2, n, np.asarray(x, dtype=float)))


class Harmonic:
    """V = ½mω²x². States count from n = 0."""

    n_min = 0

    def __init__(self, omega, m=1.0, hbar=1.0):
        self._p = [omega, m, hbar]
        self.x0 = _one("harmonic", self._p, 0)
        self.omega, self.m, self.hbar = float(omega), float(m), float(hbar)

    def energy(self, n):
        return _one("harmonic", self._p, 1, n)

    def psi(self, n, x):
        return _real_or_array(x, _call("harmonic", self._p, 2, n, np.asarray(x, dtype=float)))

    def mean_x(self, n):
        return _one("harmonic", self._p, 3, n)

    def sigma_x(self, n):
        return _one("harmonic", self._p, 4, n)

    def sigma_p(self, n):
        return _one("harmonic", self._p, 5, n)

    def x_matrix(self, i, j):
        return _one("harmonic", self._p, 6, i, j)


class _Wells:
    InfiniteWell = InfiniteWell
    FiniteWell = FiniteWell
    Harmonic = Harmonic

    @staticmethod
    def harmonic(omega, m=1.0, hbar=1.0):
        return Harmonic(omega, m, hbar)

    @staticmethod
    def infinite(L, m=1.0, hbar=1.0):
        return InfiniteWell(L, m, hbar)

    @staticmethod
    def finite(V0, a, m=1.0, hbar=1.0):
        return FiniteWell(V0, a, m, hbar)


wells = _Wells()


# --- scatter -----------------------------------------------------------------------------------------------------------
class Barrier:
    """V = +V0 on 0 < x < a."""

    def __init__(self, V0, a, m=1.0, hbar=1.0):
        self._p = [V0, a, m, hbar]
        _call("barrier", self._p, 3)
        self.V0, self.a, self.m, self.hbar = float(V0), float(a), float(m), float(hbar)

    def T(self, E):
        return _one("barrier", self._p, 0, E)

    def R(self, E):
        return _one("barrier", self._p, 1, E)

    def T_wide(self, E):
        return _one("barrier", self._p, 2, E)


class Well:
    """V = −V0 on −a < x < a, for E > 0."""

    def __init__(self, V0, a, m=1.0, hbar=1.0):
        self._p = [V0, a, m, hbar]
        _call("well", self._p, 3)
        self.V0, self.a, self.m, self.hbar = float(V0), float(a), float(m), float(hbar)

    def T(self, E):
        return _one("well", self._p, 0, E)

    def R(self, E):
        return _one("well", self._p, 1, E)


class Step:
    """V = V0 for x > 0 (V0 may be negative, a step down)."""

    def __init__(self, V0, m=1.0, hbar=1.0):
        self._p = [V0, m, hbar]
        _call("step", self._p, 3)
        self.V0, self.m, self.hbar = float(V0), float(m), float(hbar)

    def T(self, E):
        return _one("step", self._p, 0, E)

    def R(self, E):
        return _one("step", self._p, 1, E)


class Solution:
    def __init__(self, p, E, v):
        self._p, self._E = p, E
        self.r, self.t = complex(v[0], v[1]), complex(v[2], v[3])
        self.T, self.R = float(v[4]), float(v[5])

    def psi(self, x):
        v = _call("piecewise", self._p, 1, self._E, np.asarray(x, dtype=float))
        return _complex_or_array(x, v[6:])


class Piecewise:
    """V[j] on region j, regions split at `edges` (ascending); len(V) == len(edges) + 1."""

    def __init__(self, edges, V, m=1.0, hbar=1.0):
        self.edges = [float(e) for e in edges]
        self.V = [float(v) for v in V]
        if len(self.V) != len(self.edges) + 1 or not self.edges:
            raise ValueError("need at least one edge and len(V) == len(edges) + 1")
        self.m, self.hbar = float(m), float(hbar)
        self._p = [m, hbar, len(self.edges), self.edges, self.V]
        _call("piecewise", self._p, 0)

    def solve(self, E):
        return Solution(self._p, E, _call("piecewise", self._p, 1, E))


class _Scatter:
    Barrier, Well, Step, Piecewise, Solution = Barrier, Well, Step, Piecewise, Solution

    @staticmethod
    def barrier(V0, a, m=1.0, hbar=1.0):
        return Barrier(V0, a, m, hbar)

    @staticmethod
    def well(V0, a, m=1.0, hbar=1.0):
        return Well(V0, a, m, hbar)

    @staticmethod
    def step(V0, m=1.0, hbar=1.0):
        return Step(V0, m, hbar)

    @staticmethod
    def piecewise(edges, V, m=1.0, hbar=1.0):
        return Piecewise(edges, V, m, hbar)


scatter = _Scatter()


# --- packets -----------------------------------------------------------------------------------------------------------
class FreeGaussian:
    def __init__(self, sigma0, x0=0.0, k0=0.0, m=1.0, hbar=1.0):
        self._p = [sigma0, x0, k0, m, hbar]
        self.sigma_k = _one("gaussian", self._p, 0)
        self.sigma0, self.x0, self.k0 = float(sigma0), float(x0), float(k0)
        self.m, self.hbar = float(m), float(hbar)

    def psi(self, x, t=0.0):
        return _complex_or_array(x, _call("gaussian", self._p, 1, t, np.asarray(x, dtype=float)))

    def density(self, x, t=0.0):
        return _real_or_array(x, _call("gaussian", self._p, 2, t, np.asarray(x, dtype=float)))

    def phi(self, k, t=0.0):
        return _complex_or_array(k, _call("gaussian", self._p, 3, t, np.asarray(k, dtype=float)))

    def sigma(self, t=0.0):
        return _one("gaussian", self._p, 4, t)

    def mean_x(self, t=0.0):
        return _one("gaussian", self._p, 5, t)


class _Packets:
    FreeGaussian = FreeGaussian

    @staticmethod
    def free_gaussian(sigma0, x0=0.0, k0=0.0, m=1.0, hbar=1.0):
        return FreeGaussian(sigma0, x0, k0, m, hbar)


packets = _Packets()


# --- fourier -----------------------------------------------------------------------------------------------------------
class Box:
    """ψ = 1/√(2a) on −a < x < a."""

    def __init__(self, a):
        _call("box", a, 0)
        self.a = float(a)

    def psi(self, x):
        return _real_or_array(x, _call("box", self.a, 1, np.asarray(x, dtype=float)))

    def phi(self, k):
        return _real_or_array(k, _call("box", self.a, 2, np.asarray(k, dtype=float)))

    def series_coeff(self, n, L):
        return _one("box", self.a, 3, _int("n", n), L)


class _Fourier:
    Box = Box

    @staticmethod
    def box(a):
        return Box(a)


fourier = _Fourier()


# --- superpose ---------------------------------------------------------------------------------------------------------
class Superposition:
    def __init__(self, basis, coeffs, normalize=True):
        if isinstance(basis, InfiniteWell):
            head = [0, basis.L, basis.m, basis.hbar, 0]
        elif isinstance(basis, FiniteWell):
            head = [1, basis.V0, basis.a, basis.m, basis.hbar]
        elif isinstance(basis, Harmonic):
            head = [2, basis.omega, basis.m, basis.hbar, 0]
        else:
            raise ValueError("qmkit_rs superposes wells made by qmkit_rs")
        c = np.asarray(coeffs, dtype=complex).ravel()
        self._p = [head, 1.0 if normalize else 0.0, c.size, c.real, c.imag]
        v = _call("superpose", self._p, 0)
        n = c.size
        self.basis = basis
        self.n_min = basis.n_min
        self.coeffs = v[:n] + 1j * v[n:2 * n]
        self.probabilities = v[2 * n:3 * n].copy()
        self.energies = v[3 * n:4 * n].copy()
        self.mean_energy = float(v[4 * n])
        self.delta_energy = float(v[4 * n + 1])

    def psi(self, x, t=0.0):
        return _complex_or_array(x, _call("superpose", self._p, 1, t, np.asarray(x, dtype=float)))

    def density(self, x, t=0.0):
        return _real_or_array(x, _call("superpose", self._p, 2, t, np.asarray(x, dtype=float)))

    def psi_map(self, x, t):
        x, t = np.asarray(x, dtype=float), np.asarray(t, dtype=float)
        return _halves(_call("superpose", self._p, 5, t.size, t, x)).reshape(t.size, x.size)

    def mean_x(self, t=0.0):
        return _one("superpose", self._p, 3, t)

    def beat_period(self, i, j):
        return _one("superpose", self._p, 4, i, j)


def superpose(basis, coeffs, normalize=True):
    return Superposition(basis, coeffs, normalize)


# --- solve1d -----------------------------------------------------------------------------------------------------------
def _grid(grid):
    if not isinstance(grid, Grid):
        raise ValueError("pass a grid made by qmkit_rs")
    return grid._hdr


class _Solve1d:
    @staticmethod
    def eigen(V, grid, m=1.0, hbar=1.0, count=5):
        """Lowest `count` eigenpairs of −(ħ²/2m) d²/dx² + V with the three-point stencil."""
        count = _positive_int("count", count)
        v = _call("eigen", _grid(grid), m, hbar, count, np.asarray(V, dtype=float))
        n = grid.n
        return {"energies": v[:count].copy(), "states": [v[count + i * n:count + (i + 1) * n].copy()
                                                         for i in range(count)]}

    @staticmethod
    def shoot(V, grid, E, m=1.0, hbar=1.0):
        """Numerov from the left wall with ψ = 0 and unit slope."""
        v = _call("shoot", _grid(grid), E, m, hbar, np.asarray(V, dtype=float))
        return {"psi": v[1:].copy(), "mismatch": float(v[0])}

    @staticmethod
    def condensate(V, grid, g, m=1.0, hbar=1.0):
        """The state of least energy of a condensate with g|ψ|² added to V."""
        v = _call("condensate_1d", _grid(grid), g, m, hbar, np.asarray(V, dtype=float))
        return {"psi": v[5:].copy(), **dict(zip(("mu", "energy", "kinetic", "potential", "interaction"), map(float, v[:5])))}


solve1d = _Solve1d()


# --- solve2d -----------------------------------------------------------------------------------------------------------
class _Solve2d:
    @staticmethod
    def eigen(V, grid, region=None, m=1.0, hbar=1.0, count=5):
        """Lowest `count` eigenpairs of −(ħ²/2m)∇² + V with the five-point stencil, where `region` is positive, or on the whole grid."""
        if not isinstance(grid, Grid2D):
            raise ValueError("solve2d needs a Grid2D made by qmkit_rs")
        count = _positive_int("count", count)
        fields = [grid._check(np.asarray(f, dtype=float)) for f in (V, region) if f is not None]
        v = _call("eigen_2d", grid._hdr, m, hbar, count, float(region is not None), fields)
        return {"energies": v[:count].copy(), "states": list(v[count:].reshape((count,) + tuple(grid.shape)).copy())}


solve2d = _Solve2d()


# --- evolve1d ----------------------------------------------------------------------------------------------------------
class SplitStep:
    def __init__(self, grid, V, dt, m=1.0, hbar=1.0, mask=None, g=0.0):
        self._hdr = _grid(grid)
        self.grid, self.dt, self.m, self.hbar, self.g = grid, float(dt), float(m), float(hbar), float(g)
        self._v = np.asarray(V, dtype=float)
        if self._v.shape != (grid.n,):
            raise ValueError(f"V must have one value per grid point ({grid.n})")
        self._mask = None if mask is None else np.asarray(mask, dtype=float)
        if self._mask is not None and self._mask.shape != (grid.n,):
            raise ValueError(f"mask must have one value per grid point ({grid.n})")
        self.step(np.zeros(grid.n), 1)  # check the arguments now rather than at the first step

    def step(self, psi, steps=1):
        steps = _positive_int("steps", steps)
        psi = np.asarray(psi, dtype=complex)
        if psi.shape != (self.grid.n,):
            raise ValueError(f"psi must have one value per grid point ({self.grid.n})")
        mask = [0.0, self._v] if self._mask is None else [1.0, self._v, self._mask]
        return _halves(_call("split_step", self._hdr, self.dt, self.m, self.hbar, self.g, steps, mask, _parts(psi)))


class Coupled:
    def __init__(self, grid, V, dt, g=0.0, m=1.0, hbar=1.0, mask=None):
        self._hdr = _grid(grid)
        self.grid, self.dt, self.m, self.hbar, self.g, self.levels = grid, float(dt), float(m), float(hbar), float(g), len(V)
        if any(len(row) != self.levels for row in V):
            raise ValueError("V must have as many entries in each row as it has rows")
        entries = [np.asarray(entry, dtype=complex) for row in V for entry in row]
        if any(e.shape not in ((), (grid.n,)) for e in entries):
            raise ValueError(f"each entry of V must be a number or one value per grid point ({grid.n})")
        self._v = [_parts(np.broadcast_to(e, (grid.n,))) for e in entries]
        fields = None if mask is None else np.asarray(mask, dtype=float)
        if fields is not None and fields.shape != (grid.n,):
            raise ValueError(f"mask must have one value per grid point ({grid.n})")
        self._mask = [0.0] if fields is None else [1.0, fields]
        self.step(np.zeros((self.levels, grid.n)))

    def step(self, psi, steps=1):
        steps = _positive_int("steps", steps)
        psi = np.asarray(psi, dtype=complex)
        if psi.shape != (self.levels, self.grid.n):
            raise ValueError(f"psi must hold {self.levels} waves of {self.grid.n} values, got shape {psi.shape}")
        v = _call("coupled", self._hdr, self.dt, self.m, self.hbar, self.g, steps, self._mask, self.levels, self._v, [_parts(wave) for wave in psi])
        v = v.reshape(self.levels, 2, -1)
        return v[:, 0] + 1j * v[:, 1]


class _Evolve1d:
    SplitStep = SplitStep
    coupled = Coupled

    @staticmethod
    def split_step(grid, V, dt, m=1.0, hbar=1.0, mask=None, g=0.0):
        return SplitStep(grid, V, dt, m, hbar, mask, g)

    @staticmethod
    def absorbing_mask(grid, width):
        return _call("mask", _grid(grid), width)


evolve1d = _Evolve1d()


# --- evolve2d ----------------------------------------------------------------------------------------------------------
class SplitStep2D:
    def __init__(self, grid, V, dt, m=1.0, hbar=1.0, mask=None, A=None, g=0.0):
        if not isinstance(grid, Grid2D):
            raise ValueError("evolve2d needs a Grid2D made by qmkit_rs")
        self.grid, self.dt, self.m, self.hbar, self.g = grid, float(dt), float(m), float(hbar), float(g)
        self._v = grid._check(np.asarray(V, dtype=float))
        self._mask = None if mask is None else grid._check(np.asarray(mask, dtype=float))
        if A is not None and len(A) != 2:
            raise ValueError("A must be a pair of arrays")
        self._a = [] if A is None else [grid._check(np.asarray(a, dtype=float)) for a in A]
        self.step(np.zeros(grid.shape), 1)  # check the arguments now rather than at the first step

    def potential(self, V):
        other = copy.copy(self)
        other._v = self.grid._check(np.asarray(V, dtype=float))
        return other

    def step(self, psi, steps=1, absorbed=None):
        steps = _positive_int("steps", steps)
        g = self.grid
        if absorbed is not None:
            g._check(absorbed)
        fields = [self._v] + ([] if self._mask is None else [self._mask]) + self._a
        flags = [float(self._mask is not None), float(bool(self._a))]
        v = _call("split_step_2d", g._hdr, self.dt, self.m, self.hbar, self.g, steps, flags, fields, _parts(g._check(psi)))
        size = g.nx * g.ny
        if absorbed is not None and self._mask is not None:
            absorbed += v[2 * size:].reshape(g.shape)
        return _halves(v[:2 * size]).reshape(g.shape)


class _Evolve2d:
    SplitStep = SplitStep2D

    @staticmethod
    def split_step(grid, V, dt, m=1.0, hbar=1.0, mask=None, A=None, g=0.0):
        return SplitStep2D(grid, V, dt, m, hbar, mask, A, g)

    @staticmethod
    def absorbing_mask(grid, width):
        return _call("mask_2d", grid._hdr, list(_pair(width, "width"))).reshape(grid.shape)

    @staticmethod
    def flux_tube(grid, flux, radius, center=0.0, hbar=1.0):
        v = _call("flux_tube", grid._hdr, flux, radius, list(_pair(center, "center")), hbar)
        return tuple(v.reshape((2,) + tuple(grid.shape)))


evolve2d = _Evolve2d()


# --- phase space -------------------------------------------------------------------------------------------------------
class Cat:
    def __init__(self, alpha, phase=0.0, kappa=0.0, omega=1.0, m=1.0, hbar=1.0):
        self.alpha = complex(alpha)
        self.phase, self.kappa, self.omega, self.m, self.hbar = (float(v) for v in (phase, kappa, omega, m, hbar))
        self._p = [self.alpha.real, self.alpha.imag, self.phase, self.kappa, self.omega, self.m, self.hbar]
        self.x0 = _one("cat", self._p, 0)

    def amplitude(self, t=0.0):
        return complex(*_call("cat", self._p, 1, t))

    def coherence(self, t=0.0):
        return _one("cat", self._p, 2, t)

    def mean_n(self, t=0.0):
        return _one("cat", self._p, 3, t)

    def purity(self, t=0.0):
        return _one("cat", self._p, 4, t)

    def density(self, x, t=0.0):
        return _real_or_array(x, _call("cat", self._p, 5, t, np.asarray(x, dtype=float)))

    def wigner(self, x, p, t=0.0):
        x, p = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, p))
        return _call("cat", self._p, 6, t, x.size, x, p).reshape(x.size, p.size)


class _PhaseSpace:
    Cat = Cat
    cat = Cat

    @staticmethod
    def wigner(psi, grid, p, hbar=1.0):
        p = np.atleast_1d(np.asarray(p, dtype=float))
        if np.shape(psi) != (grid.n,):
            raise ValueError(f"expected {grid.n} values, got {np.shape(psi)}")
        return _call("wigner", _grid(grid), hbar, _parts(psi), p).reshape(grid.n, p.size)


phase_space = _PhaseSpace()


# --- hydrogen ----------------------------------------------------------------------------------------------------------
class Hydrogen:
    def __init__(self, Z=1.0, m=1.0, k=1.0, hbar=1.0):
        self.Z, self.m, self.k, self.hbar = float(Z), float(m), float(k), float(hbar)
        self._p = [self.Z, self.m, self.k, self.hbar]
        self.a = _one("hydrogen", self._p, 0)

    def energy(self, n):
        return _one("hydrogen", self._p, 1, n)

    def radial(self, n, l, r):
        return _real_or_array(r, _call("hydrogen", self._p, 2, n, l, np.asarray(r, dtype=float)))

    def polar(self, l, m, u):
        return _real_or_array(u, _call("hydrogen", self._p, 3, l, m, np.asarray(u, dtype=float)))

    def psi(self, state, x, y, z):
        x, y, z = np.broadcast_arrays(*(np.asarray(v, dtype=float) for v in (x, y, z)))
        return _complex_or_array(x, _call("hydrogen", self._p, 4, list(state), x, y, z))

    def mean_r(self, n, l):
        return _one("hydrogen", self._p, 5, n, l)

    def r_matrix(self, n1, l1, n2, l2):
        return _one("hydrogen", self._p, 6, n1, l1, n2, l2)

    def position_matrix(self, s1, s2):
        v = _call("hydrogen", self._p, 7, list(s1), list(s2))
        return tuple(complex(v[i], v[i + 1]) for i in (0, 2, 4))


def hydrogen(Z=1.0, m=1.0, k=1.0, hbar=1.0):
    return Hydrogen(Z, m, k, hbar)


# --- qubit and bell ----------------------------------------------------------------------------------------------------
class _Qubit:
    @staticmethod
    def bloch(c0, c1):
        c0, c1 = complex(c0), complex(c1)
        return tuple(float(v) for v in _call("qubit", 0, c0.real, c0.imag, c1.real, c1.imag))

    @staticmethod
    def rotate(v, omega, delta, phase, t):
        return tuple(float(c) for c in _call("qubit", 1, list(v), omega, delta, phase, t))

    @staticmethod
    def rabi(omega, delta, t):
        return _one("qubit", 2, omega, delta, t)

    @staticmethod
    def ramsey(omega, delta, wait):
        return _one("qubit", 3, omega, delta, wait)

    @staticmethod
    def p1(v):
        return _one("qubit", 4, list(v))


qubit = _Qubit()


class _Bell:
    @staticmethod
    def correlation(a, b, visibility=1.0):
        return _one("bell", 0, a, b, visibility)

    @staticmethod
    def probabilities(a, b, visibility=1.0):
        return dict(zip(("pp", "pm", "mp", "mm"), (float(v) for v in _call("bell", 1, a, b, visibility))))

    @staticmethod
    def local_correlation(a, b):
        return _one("bell", 2, a, b)

    @staticmethod
    def chsh(E):
        if len(E) != 4:
            raise ValueError("chsh needs four correlations")
        return _one("bell", 3, list(E))

    @staticmethod
    def estimate(counts):
        if len(counts) != 4 or any(len(row) != 4 for row in counts):
            raise ValueError("estimate needs four rows of four counts")
        v = [float(x) for x in _call("bell", 4, [list(row) for row in counts])]
        return {"E": v[:4], "sigma_E": v[4:8], "S": v[8], "sigma_S": v[9]}


bell = _Bell()


# --- the eraser and ghost imaging --------------------------------------------------------------------------------------
class Slits:
    def __init__(self, separation, width, wavelength=1.0, distance=1.0):
        self.separation, self.width, self.wavelength, self.distance = (float(v) for v in (separation, width, wavelength, distance))
        self._p = [self.separation, self.width, self.wavelength, self.distance]
        self.fringe = _one("eraser", 2, self._p)

    def total(self, x):
        return _real_or_array(x, _call("eraser", 3, self._p, np.asarray(x, dtype=float)))

    def joint(self, x, theta, phase=0.0, coherence=1.0):
        v = _call("eraser", 4, self._p, theta, phase, coherence, np.asarray(x, dtype=float))
        return {"plus": _real_or_array(x, v[:v.size // 2]), "minus": _real_or_array(x, v[v.size // 2:])}


class _Eraser:
    Slits = Slits
    slits = Slits

    @staticmethod
    def visibility(theta, coherence=1.0):
        return _one("eraser", 0, theta, coherence)

    @staticmethod
    def distinguishability(theta):
        return _one("eraser", 1, theta)


eraser = _Eraser()


def _plane(plane):
    if plane not in ("position", "momentum"):
        raise ValueError(f"plane must be 'position' or 'momentum', got {plane!r}")
    return int(plane == "momentum")


def _rects(rects):
    if np.ndim(rects) != 2 or np.shape(rects)[1] != 4:
        raise ValueError("an object is a list of rectangles [x0, x1, y0, y1]")
    return np.asarray(rects, dtype=float)


class Source:
    def __init__(self, kind, delta, spread):
        self._p = [kind, float(delta), float(spread)]
        self.product = _one("ghost", self._p, 0)

    def parts(self, plane):
        v = _call("ghost", self._p, 1, _plane(plane)).reshape(-1, 3)
        return [dict(zip(("weight", "var", "cov"), (float(x) for x in row))) for row in v]

    def joint(self, plane, first, second):
        return _one("ghost", self._p, 2, _plane(plane), list(first), list(second))

    def beam(self, plane, x, y):
        x, y = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, y))
        return _call("ghost", self._p, 3, _plane(plane), x.size, x, y).reshape(x.size, y.size)

    def click(self, plane, rects):
        return _one("ghost", self._p, 4, _plane(plane), _rects(rects))

    def image(self, plane, rects, x, y):
        x, y = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, y))
        return _call("ghost", self._p, 5, _plane(plane), x.size, x, y.size, y, _rects(rects)).reshape(x.size, y.size)


class _Ghost:
    Source = Source

    @staticmethod
    def entangled(delta, spread):
        return Source(0, delta, spread)

    @staticmethod
    def classical(delta, spread):
        return Source(1, delta, spread)

    @staticmethod
    def thermal(delta, spread):
        return Source(2, delta, spread)


ghost = _Ghost()


# --- paths -------------------------------------------------------------------------------------------------------------
class Free:
    def __init__(self, t, m=1.0, hbar=1.0):
        self.t, self.m, self.hbar = float(t), float(m), float(hbar)
        self._p = [self.t, self.m, self.hbar]
        _call("paths", 2, self._p, 0.0)            # checks the numbers

    def _all(self, a, b):
        v = _call("paths", 2, self._p, a, np.asarray(b, dtype=float))
        return v[:v.size // 3], v[v.size // 3:]

    def action(self, a, b):
        return _real_or_array(b, self._all(a, b)[0])

    def kernel(self, a, b):
        return _complex_or_array(b, self._all(a, b)[1])


class Kinked:
    def __init__(self, t1, t2, m=1.0, hbar=1.0):
        self.t1, self.t2, self.m, self.hbar = float(t1), float(t2), float(m), float(hbar)
        self._p = [self.t1, self.t2, self.m, self.hbar]
        self.zone = _one("paths", 3, self._p)
        self.whole = Free(t1 + t2, m, hbar)

    def straight(self, a, b):
        return _one("paths", 4, self._p, a, b)

    def _all(self, a, y, b):
        v = _call("paths", 5, self._p, a, b, np.asarray(y, dtype=float))
        return v[:v.size // 3], v[v.size // 3:]

    def action(self, a, y, b):
        return _real_or_array(y, self._all(a, y, b)[0])

    def arrow(self, a, y, b):
        return _complex_or_array(y, self._all(a, y, b)[1])

    def opening(self, a, b, y0, y1):
        return complex(*_call("paths", 6, self._p, a, b, y0, y1))


class _Paths:
    Free, Kinked = Free, Kinked
    free, kinked = Free, Kinked

    @staticmethod
    def action(x, dt, m=1.0, V=None):
        x = np.asarray(x, dtype=float)
        if x.ndim != 1:
            raise ValueError("a path is a 1D array of points")
        if V is not None and np.shape(V) != x.shape:
            raise ValueError(f"V must have one value per point of the path ({x.size})")
        return _one("paths", 1, dt, m, x.size, x, [] if V is None else V)

    @staticmethod
    def mean_arrow(kinks, spread):
        return complex(*_call("paths", 0, kinks, spread))


paths = _Paths()


# --- two particles at a beam splitter ----------------------------------------------------------------------------------
class _Hom:
    @staticmethod
    def overlap(delay, sigma, detuning=0.0, angle=0.0, purity=1.0):
        return _real_or_array(delay, _call("hom", 0, sigma, detuning, angle, purity, np.asarray(delay, dtype=float)))

    @staticmethod
    def probabilities(overlap, reflectivity=0.5, statistics="bosons"):
        if statistics not in ("bosons", "fermions"):
            raise ValueError(f"statistics must be 'bosons' or 'fermions', got {statistics!r}")
        v = _call("hom", 1, overlap, reflectivity, int(statistics == "fermions"))
        return dict(zip(("coincidence", "first", "second"), (float(x) for x in v)))

    @staticmethod
    def visibility(overlap, reflectivity=0.5):
        return _one("hom", 2, overlap, reflectivity)

    @staticmethod
    def classical(overlap, reflectivity=0.5):
        return _one("hom", 3, overlap, reflectivity)


hom = _Hom()


# --- quantum reference frames ------------------------------------------------------------------------------------------
def _square(psi):
    if np.ndim(psi) != 2 or np.shape(psi)[0] != np.shape(psi)[1]:
        raise ValueError(f"psi must be square with an even side, got shape {np.shape(psi)}")
    return _parts(psi)


class _Frames:
    @staticmethod
    def change(psi):
        return _halves(_call("frames", 0, _square(psi))).reshape(np.shape(psi))

    @staticmethod
    def purity(psi):
        return _one("frames", 1, _square(psi))


frames = _Frames()


# --- a lattice, and a force along it -----------------------------------------------------------------------------------
class Optical:
    def __init__(self, depth, d=1.0, m=1.0, hbar=1.0):
        self.depth, self.d, self.m, self.hbar = float(depth), float(d), float(m), float(hbar)
        self._p = [self.depth, self.d, self.m, self.hbar]
        self.recoil, self.width, self.gap = (float(v) for v in _call("lattice", self._p, 0))

    def potential(self, x):
        return _real_or_array(x, _call("lattice", self._p, 1, np.asarray(x, dtype=float)))

    def energy(self, k, band=0):
        return _real_or_array(k, _call("lattice", self._p, 2, band, np.asarray(k, dtype=float)))

    def velocity(self, k, band=0):
        return _real_or_array(k, _call("lattice", self._p, 3, band, np.asarray(k, dtype=float)))

    def bloch_period(self, force):
        return float(_call("lattice", self._p, 4, force)[0])

    def swing(self, force):
        return float(_call("lattice", self._p, 4, force)[1])

    def zener(self, force):
        return float(_call("lattice", self._p, 4, force)[2])

    def packet(self, grid, x0=0.0, sigma=1.0, k0=0.0, band=0):
        return _halves(_call("lattice", self._p, 5, _grid(grid), x0, sigma, k0, band))

    def populations(self, psi, grid, count=3):
        return _call("lattice", self._p, 6, _grid(grid), count, _parts(psi))


class _Lattice:
    Optical = Optical
    optical = Optical


lattice = _Lattice()


# --- Grover's search ----------------------------------------------------------------------------------------------------
class Search:
    def __init__(self, items, marked=1):
        self._p = [items, marked]
        angle, best = _call("grover", self._p, 0)
        self.items, self.marked, self.angle, self.best = int(items), int(marked), float(angle), int(best)

    def amplitudes(self, steps):
        marked, rest = _halves(_call("grover", self._p, 1, steps))
        return {"marked": complex(marked), "rest": complex(rest)}

    def success(self, steps):
        return _one("grover", self._p, 2, steps)

    def classical(self, looks):
        return _one("grover", self._p, 3, looks)


class _Grover:
    Search = Search
    search = Search


grover = _Grover()


# --- Shor's algorithm ----------------------------------------------------------------------------------------------------
class Register:
    def __init__(self, period, qubits):
        self._p = [period, qubits]
        _call("shor", 7, self._p, 0)
        self.period, self.qubits, self.size = int(period), int(qubits), 2 ** int(qubits)

    def teeth(self, offset=0):
        return int(_one("shor", 7, self._p, offset))

    def amplitude(self, reading, offset=0, teeth=None):
        return complex(*_call("shor", 8, self._p, reading, offset, 0 if teeth is None else _positive_int("teeth", teeth)))

    def probability(self, reading):
        return _one("shor", 9, self._p, reading)

    def probabilities(self):
        return _call("shor", 10, self._p)


class _Shor:
    Register = Register
    register = Register

    @staticmethod
    def power(base, exponent, modulus):
        return int(_one("shor", 0, base, exponent, modulus))

    @staticmethod
    def order(base, modulus):
        return int(_one("shor", 1, base, modulus))

    @staticmethod
    def qubits(modulus):
        return int(_one("shor", 2, modulus))

    @staticmethod
    def convergents(reading, qubits, modulus):
        return [(int(p), int(q)) for p, q in _call("shor", 3, reading, qubits, modulus).reshape(-1, 2)]

    @staticmethod
    def period(reading, qubits, base, modulus):
        return int(_one("shor", 4, reading, qubits, base, modulus))

    @staticmethod
    def factors(base, period, modulus):
        return [int(v) for v in _call("shor", 5, base, period, modulus)]

    def chance(self, base, modulus, qubits=None):
        return _one("shor", 6, base, modulus, self.qubits(modulus) if qubits is None else qubits)


shor = _Shor()


# --- two trapped ions ----------------------------------------------------------------------------------------------------
class Gate:
    def __init__(self, coupling, detuning, nbar=0.0, heating=0.0):
        self.coupling, self.detuning, self.nbar, self.heating = float(coupling), float(detuning), float(nbar), float(heating)
        self._p = [self.coupling, self.detuning, self.nbar, self.heating]
        self.radius, self.loop_time = (float(v) for v in _call("ions", 1, self._p))

    def displacement(self, t):
        return _complex_or_array(t, _call("ions", 2, self._p, t))

    def phase(self, t):
        return _real_or_array(t, _call("ions", 3, self._p, t))

    def blur(self, t):
        return _real_or_array(t, _call("ions", 4, self._p, t))

    def populations(self, t):
        return dict(zip(("both0", "odd", "both1"), (float(v) for v in _call("ions", 5, self._p, t))))

    def fidelity(self, t):
        return _one("ions", 6, self._p, t)


class _Ions:
    Gate = Gate
    gate = Gate

    @staticmethod
    def design(coupling, loops=1):
        return dict(zip(("detuning", "time"), (float(v) for v in _call("ions", 0, coupling, loops))))


ions = _Ions()


# --- the quantum Zeno effect -------------------------------------------------------------------------------------------
class Decay:
    def __init__(self, rate, width, detuning=0.0):
        self.rate, self.width, self.detuning = float(rate), float(width), float(detuning)
        self._p = [self.rate, self.width, self.detuning]
        self.golden, self.zeno_time = (float(v) for v in _call("zeno", 2, self._p))

    def amplitude(self, t):
        return complex(*_call("zeno", 3, self._p, t))

    def survival(self, t):
        return abs(self.amplitude(t)) ** 2

    def watched(self, t, n):
        return _one("zeno", 4, self._p, t, n)

    def watched_rate(self, interval):
        return _one("zeno", 5, self._p, interval)


class _Zeno:
    Decay = Decay
    decay = Decay

    @staticmethod
    def driven(n, angle=math.pi):
        return _one("zeno", 0, n, angle)

    @staticmethod
    def population(n, angle=math.pi):
        return _one("zeno", 1, n, angle)


zeno = _Zeno()


# --- a free field ------------------------------------------------------------------------------------------------------
class Scalar:
    def __init__(self, mass=0.0, c=1.0, hbar=1.0):
        self.mass, self.c, self.hbar = float(mass), float(c), float(hbar)
        self._p = [self.mass, self.c, self.hbar]
        self.gap = _one("field", self._p, 0)

    def frequency(self, k):
        return _real_or_array(k, _call("field", self._p, 1, np.asarray(k, dtype=float)))

    def velocity(self, k):
        return _real_or_array(k, _call("field", self._p, 2, np.asarray(k, dtype=float)))

    def _on(self, grid, what, *parts):
        return _call("field", self._p, what, _grid(grid), *parts)

    @staticmethod
    def _values(grid, **given):
        out = []
        for name, f in given.items():
            f = np.asarray(f, dtype=complex if name == "psi" else float)
            if f.shape != (grid.n,):
                raise ValueError(f"{name} must have one value per grid point ({grid.n}), got shape {f.shape}")
            out += _parts(f) if name == "psi" else [f]
        return out

    def evolve(self, phi, pi, grid, t):
        return dict(zip(("phi", "pi"), self._on(grid, 3, t, self._values(grid, phi=phi, pi=pi)).reshape(2, -1)))

    def energy(self, phi, pi, grid):
        return self._on(grid, 4, self._values(grid, phi=phi, pi=pi))

    def ripple(self, psi, grid, t=0.0):
        return dict(zip(("phi", "pi"), self._on(grid, 5, t, self._values(grid, psi=psi)).reshape(2, -1)))

    def particle(self, psi, grid, t=0.0):
        re, im, energy = self._on(grid, 6, t, self._values(grid, psi=psi)).reshape(3, -1)
        return {"psi": re + 1j * im, "energy": energy}

    def quanta(self, phi, pi, grid):
        return self._on(grid, 7, self._values(grid, phi=phi, pi=pi))

    def correlation(self, grid):
        return self._on(grid, 8)

    def zero_point(self, grid):
        return float(self._on(grid, 9)[0])

    def sample(self, normals, grid):
        return self._on(grid, 10, self._values(grid, normals=normals))


class _Field:
    Scalar = Scalar
    scalar = Scalar


field = _Field()


# --- atoms that arrive together or apart -------------------------------------------------------------------------------
class _Hbt:
    @staticmethod
    def length(size, t, m=1.0, hbar=1.0):
        return _one("hbt", 0, size, t, m, hbar)

    @staticmethod
    def g2(distance, length, statistics="bosons", blur=0.0, axes=1):
        kinds = ("bosons", "fermions", "coherent")
        if statistics not in kinds:
            raise ValueError(f"statistics must be one of {kinds}, got {statistics!r}")
        return _real_or_array(distance, _call("hbt", 1, length, kinds.index(statistics), blur, axes, np.asarray(distance, dtype=float)))

    @staticmethod
    def filling(density, length, axes=1):
        return _one("hbt", 2, density, length, axes)


hbt = _Hbt()


# --- a spin of any size ------------------------------------------------------------------------------------------------
class _Spin:
    @staticmethod
    def matrices(j):
        x, y, z = (_rows(v) for v in np.split(_call("spin", 7, j), 3))
        return {"x": x.real, "y": y, "z": z.real}

    @staticmethod
    def rotation(j, angle):
        v = _call("spin", 0, j, angle)
        return v.reshape(math.isqrt(v.size), -1)

    @staticmethod
    def kernel(j, s=0.0):
        return _call("spin", 1, j, s)

    @staticmethod
    def twisted(n, angle):
        return _halves(_call("spin", 2, n, angle))

    @staticmethod
    def twist(n, angle):
        return dict(zip(("mean", "least", "most", "tilt", "wineland"), (float(v) for v in _call("spin", 3, n, angle))))

    @staticmethod
    def evolve(state, t, field=(0, 0, 0), twist=((0, 0, 0), (0, 0, 0), (0, 0, 0))):
        if np.shape(field) != (3,) or np.shape(twist) != (3, 3) or np.ndim(state) != 1:
            raise ValueError("state is a list, field three numbers and twist three rows of three")
        return _halves(_call("spin", 4, t, field, twist, _parts(state)))

    @staticmethod
    def moments(state):
        if np.ndim(state) != 1:
            raise ValueError("a state is a list of numbers")
        v = _call("spin", 5, _parts(state))
        return {"arrow": v[:3], "spread": v[3:].reshape(3, 3)}

    @staticmethod
    def squeezing(state):
        if np.ndim(state) != 1:
            raise ValueError("a state is a list of numbers")
        return dict(zip(("mean", "least", "most", "tilt", "wineland", "fisher"), (float(v) for v in _call("spin", 6, _parts(state)))))


spin = _Spin()


# --- a condensate ------------------------------------------------------------------------------------------------------
class Trap:
    def __init__(self, atoms, axial, radial, a=0.0, m=1.0, hbar=1.0):
        self._p = [float(v) for v in (atoms, axial, radial, a, m, hbar)]
        self.atoms, self.axial, self.radial, self.a, self.m, self.hbar = self._p
        self.omega, self.length, self.kTc, self.eta = (float(v) for v in _call("condensate", 1, self._p))

    def chemical(self, share):
        return _one("condensate", 8, self._p, share)

    def fraction(self, t):
        return _one("condensate", 2, self._p, t)

    def fugacity(self, t):
        return _one("condensate", 3, self._p, t)

    def scales(self, flight):
        return _call("condensate", 4, self._p, flight)

    def cloud(self, t, flight=0.0):
        return _call("condensate", 5, self._p, t, flight)

    def core(self, t, flight=0.0):
        return _call("condensate", 6, self._p, t, flight)

    def column(self, x, y, t, flight=0.0):
        x, y = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, y))
        thermal, core = _call("condensate", 7, self._p, t, flight, x.size, x, y).reshape(2, x.size, y.size)
        return {"thermal": thermal, "core": core}


class _Condensate:
    @staticmethod
    def slab_mode(height, coupling, density, k, profile="periodic", m=1.0, hbar=1.0):
        if profile not in ("periodic", "sine"):
            raise ValueError("profile must be periodic or sine")
        v = _call("slab_mode", height, coupling, density, k, int(profile == "sine"), m, hbar)
        return dict(zip(("overlap", "planar", "mu", "speed", "omega"), v.tolist()))

    Trap = Trap
    trap = Trap

    @staticmethod
    def polylog(order, z):
        z = np.asarray(z, dtype=float)
        v = _call("condensate", 0, order, z)
        return float(v[0]) if z.ndim == 0 else v.reshape(z.shape)


condensate = _Condensate()


# --- a Fermi gas -------------------------------------------------------------------------------------------------------
class FermiTrap:
    def __init__(self, atoms, axial, radial, m=1.0, hbar=1.0):
        self._p = [float(v) for v in (atoms, axial, radial, m, hbar)]
        self.atoms, self.axial, self.radial, self.m, self.hbar = self._p
        self.omega, self.EF = (float(v) for v in _call("fermi", 1, self._p))

    def chemical(self, t):
        return _one("fermi", 2, self._p, t)

    def occupation(self, E, t):
        E = np.asarray(E, dtype=float)
        v = _call("fermi", 3, self._p, t, E)
        return float(v[0]) if E.ndim == 0 else v.reshape(E.shape)

    def energy(self, t):
        return _one("fermi", 4, self._p, t)

    def edge(self, flight=0.0):
        return _call("fermi", 5, self._p, flight)

    def cloud(self, t, flight=0.0):
        return _call("fermi", 6, self._p, t, flight)

    def column(self, x, y, t, flight=0.0):
        x, y = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, y))
        return _call("fermi", 7, self._p, t, flight, x.size, x, y).reshape(x.size, y.size)


class _Fermi:
    Trap = FermiTrap
    trap = FermiTrap

    @staticmethod
    def integral(order, u):
        u = np.asarray(u, dtype=float)
        v = _call("fermi", 0, order, u)
        return float(v[0]) if u.ndim == 0 else v.reshape(u.shape)


fermi = _Fermi()


# --- teleportation -----------------------------------------------------------------------------------------------------
def _arrow(v):
    if np.shape(v) != (3,):
        raise ValueError("a state is an arrow of three numbers, no longer than 1")
    return list(v)


class _Teleport:
    @staticmethod
    def arrows(v, quality=1.0):
        return _call("teleport", 0, _arrow(v), quality).reshape(4, 3)

    @staticmethod
    def fix(v, answer):
        return _call("teleport", 1, _arrow(v), answer)

    @staticmethod
    def fidelity(quality=1.0):
        return _one("teleport", 2, quality)

    @staticmethod
    def intact(quality=1.0, qubits=1):
        return _one("teleport", 3, quality, qubits)

    @staticmethod
    def register(psi, answers):
        if np.ndim(answers) != 1 or np.ndim(psi) != 1:
            raise ValueError("psi and answers must be lists")
        return _halves(_call("teleport", 5, len(answers), list(answers), _parts(psi)))

    @staticmethod
    def swap(first=1.0, second=1.0):
        return _call("teleport", 4, first, second).reshape(4, 3)


teleport = _Teleport()


# --- Bragg pulses ------------------------------------------------------------------------------------------------------
_SHAPES = ("gaussian", "sine", "square", "sinc", "reburp")


def _orders(n):
    return 2 * np.arange(n) - n + 1


class Pulse:
    def __init__(self, order, rabi, width, shape="gaussian", step=0.05, zeros=3, tones=((1, 0, 0),)):
        if shape not in _SHAPES:
            raise ValueError(f"shape must be one of {', '.join(_SHAPES)}, got {shape!r}")
        self.order, self.rabi, self.width, self.shape, self.step = order, float(rabi), float(width), shape, float(step)
        self.zeros, self.tones = float(zeros), [tuple(float(v) for v in it) for it in tones]
        if any(len(it) != 3 for it in self.tones):
            raise ValueError("tones must be one or more of (share, rate, phase)")
        self._p = [order, rabi, width, _SHAPES.index(shape), step, zeros, len(self.tones), *self.tones]
        self.start, self.end, self.area = (float(v) for v in _call("bragg", 2, self._p))

    def envelope(self, t):
        v = _call("bragg", 3, self._p, t)
        return float(v[0]) if np.ndim(t) == 0 else v.reshape(np.shape(t))

    def drive(self, t):
        v = _halves(_call("bragg", 7, self._p, t))
        return complex(v[0]) if np.ndim(t) == 0 else v.reshape(np.shape(t))

    def amplitudes(self, offset=0.0, t=None):
        psi = _halves(_call("bragg", 4, self._p, offset, self.end if t is None else t))
        return {"orders": _orders(psi.size), "psi": psi}

    def transfer(self, offset=0.0):
        v = _call("bragg", 5, self._p, offset)
        return float(v[0]) if np.ndim(offset) == 0 else v

    def trace(self, times, offset=0.0):
        n = self.amplitudes(offset, self.start)["orders"].size
        return {"orders": _orders(n), "rows": _call("bragg", 6, self._p, offset, times).reshape(-1, n)}


class _Bragg:
    Pulse = Pulse
    pulse = Pulse

    @staticmethod
    def effective_rabi(order, rabi):
        return _one("bragg", 0, order, rabi)

    @staticmethod
    def two_level(order, rabi, time, offset=0.0):
        v = _call("bragg", 1, order, rabi, time, offset)
        return float(v[0]) if np.ndim(offset) == 0 else v


bragg = _Bragg()


# --- small matrices ----------------------------------------------------------------------------------------------------
def _numbers(v, name, axes):
    """A state (one axis) or a square matrix (two) as the core reads it: a count, the real parts, the imaginary ones."""
    z = np.asarray(v, dtype=complex)
    if z.ndim not in axes or (z.ndim == 2 and z.shape[0] != z.shape[1]):
        what = "a square matrix" if axes == (2,) else "a list of amplitudes" if axes == (1,) else "a square matrix or a list of amplitudes"
        raise ValueError(f"{name} must be {what}, got shape {z.shape}")
    return [z.size, z.real, z.imag]


def _matrix(v, name="a matrix"):
    return _numbers(v, name, (2,))


def _state(v, name="psi"):
    return _numbers(v, name, (1,))


def _mixed(v):
    """A density matrix or a state. The core tells them apart by their lengths, which are the same where there is one level."""
    return _matrix(np.abs(np.reshape(v, (1, 1))) ** 2) if np.shape(v) == (1,) else _numbers(v, "rho", (1, 2))


def _rows(v):
    z = _halves(v)
    n = math.isqrt(z.size)
    return z.reshape(n, n)


class _MatrixOps:
    @staticmethod
    def eigh(H):
        v = _call("matrix", 0, _matrix(H, "H"))
        return {"values": v[:len(H)], "vectors": _rows(v[len(H):])}

    @staticmethod
    def evolve(H, psi, t, hbar=1.0):
        t = np.asarray(t, dtype=float)
        v = _call("matrix", 1, _matrix(H, "H"), _state(psi), hbar, t)
        v = v.reshape(t.size, 2, len(H))
        return (v[:, 0] + 1j * v[:, 1]).reshape(t.shape + (len(H),))

    @staticmethod
    def kron(A, B):
        return _rows(_call("matrix", 2, _matrix(A, "A"), _matrix(B, "B")))


matrix = _MatrixOps()


# --- density matrices --------------------------------------------------------------------------------------------------
def _counted(v):
    v = np.atleast_1d(np.asarray(v, dtype=float))
    return [v.size, v]


class _Density:
    @staticmethod
    def pure(psi):
        return _rows(_call("density", 0, _state(psi)))

    @staticmethod
    def partial_trace(rho, dims, keep):
        return _rows(_call("density", 1, _matrix(rho, "rho"), _counted(dims), _counted(keep)))

    @staticmethod
    def reduce(psi, dims, keep):
        return _rows(_call("density", 2, _state(psi), _counted(dims), _counted(keep)))

    @staticmethod
    def expect(rho, A):
        return complex(*_call("density", 3, _mixed(rho), _matrix(A, "A")))

    @staticmethod
    def purity(rho):
        return _one("density", 4, _matrix(rho, "rho"))

    @staticmethod
    def entropy(rho, base=2):
        return _one("density", 5, _matrix(rho, "rho"), base)

    @staticmethod
    def concurrence(psi):
        return _one("density", 6, _state(psi))


density = _Density()


# --- loss, heat and single runs ----------------------------------------------------------------------------------------
def _system(H, jumps, hbar):
    jumps = [_matrix(L, "each jump") for L in jumps]
    return [hbar, _matrix(H, "H"), len(jumps), jumps]


def _in_order(times):
    t = np.asarray(times, dtype=float)
    if t.ndim != 1 or not np.all(np.isfinite(t)) or np.any(t < 0) or np.any(np.diff(t) < 0):
        raise ValueError("times must be a list of times from 0 on that never go back")
    return t


def _drawn(random):
    v = random()
    if not 0 <= v < 1:
        raise ValueError(f"random must give numbers from 0 up to but not 1, got {v}")
    return v


class Stepper:
    def __init__(self, H, jumps, dt, hbar=1.0):
        self._p, self.dt = _system(H, jumps, hbar), dt
        _call("lindblad", 7, self._p, dt)

    def step(self, rho, steps=1):
        return _rows(_call("lindblad", 2, self._p, _mixed(rho), self.dt, steps))


def _several(value, name, size):
    """`size` real numbers with their count, or none of them, which are zeros."""
    v = np.zeros(size) if value is None else np.atleast_1d(np.asarray(value, dtype=float))
    if v.shape != (size,):
        raise ValueError(f"{name} must hold {size} numbers, got shape {v.shape}")
    return [size, v]


class Monitor:
    def __init__(self, H, jumps, dt, efficiency=1.0, drives=(), hbar=1.0):
        jumps, drives = list(jumps), [_matrix(F, "each drive") for F in drives]
        if np.ndim(efficiency) == 0:
            if not 0 <= efficiency <= 1:
                raise ValueError(f"efficiency must lie in [0, 1], got {efficiency}")
            efficiency = np.full(len(jumps), float(efficiency))
        self._p = np.concatenate(_flat([_system(H, jumps, hbar), dt, _several(efficiency, "efficiency", len(jumps)), len(drives), drives], []))
        self.dt, self._n, self._jumps, self._drives = dt, len(H), len(jumps), len(drives)
        _call("lindblad", 8, self._p)

    def step(self, rho, noise, drive=None):
        v = _call("lindblad", 9, self._p, _mixed(rho), _several(noise, "noise", self._jumps), _several(drive, "drive", self._drives))
        return {"state": self._shaped(v[self._jumps:]), "record": v[:self._jumps]}

    def follow(self, rho, record, drive=None):
        return self._shaped(_call("lindblad", 10, self._p, _mixed(rho), _several(record, "record", self._jumps), _several(drive, "drive", self._drives)))

    def _shaped(self, v):
        """A matrix, or a state where one came in and all is seen."""
        n = self._n
        return _rows(v) if v.size == 2 * n * n else _halves(v)


class _Lindblad:
    stepper = Stepper
    monitor = Monitor

    @staticmethod
    def evolve(H, jumps, rho, times, hbar=1.0):
        t, n = _in_order(times), len(H)
        v = _call("lindblad", 0, _system(H, jumps, hbar), _mixed(rho), t).reshape(t.size, 2, n, n)
        return v[:, 0] + 1j * v[:, 1]

    @staticmethod
    def steady(H, jumps, hbar=1.0):
        return _rows(_call("lindblad", 1, _system(H, jumps, hbar)))

    @staticmethod
    def trajectory(H, jumps, psi, times, random, hbar=1.0):
        p, t = _system(H, jumps, hbar), _in_order(times)
        psi, now = _halves(_call("lindblad", 3, p, _state(psi))), 0.0
        states, clicks, least = [], [], _drawn(random)
        for until in t:
            while True:
                v = _call("lindblad", 4, p, _state(psi), now, until, least)
                now, psi = float(v[1]), _halves(v[2:])
                if v[0] == 0:
                    break
                v = _call("lindblad", 5, p, _state(psi), _drawn(random))
                psi, least = _halves(v[1:]), _drawn(random)
                clicks.append({"t": now, "jump": int(v[0])})
            states.append(_halves(_call("lindblad", 6, p, _state(psi), until)))
        return {"states": np.array(states, dtype=complex).reshape(-1, len(H)), "clicks": clicks}


lindblad = _Lindblad()


# --- an oscillator that is watched and steered -------------------------------------------------------------------------
def _spread(v):
    return dict(zip(("xx", "pp", "xp"), v.tolist()))


def _gaussian(v):
    return dict(zip(("x", "p", "xx", "pp", "xp"), v.tolist()))


class WatchedOscillator:
    def __init__(self, strength, efficiency=1.0, heating=0.0, omega=1.0, m=1.0, hbar=1.0):
        self._p = [_known(float(v), k) for k, v in dict(strength=strength, efficiency=efficiency, heating=heating, omega=omega, m=m, hbar=hbar).items()]
        self.strength, self.efficiency, self.heating, self.omega, self.m, self.hbar = self._p
        v = self._ask(0)
        self.variances, self.purity, self.floor = _spread(v[:3]), float(v[3]), float(v[4])

    def _ask(self, *parts):
        return _call("feedback", self._p, *parts)

    def thermal(self, nbar=0.0):
        return _gaussian(self._ask(1, nbar))

    def energy(self, state):
        return float(self._ask(2, self._read(state))[0])

    def stepper(self, dt):
        return _WatchedStepper(self, dt)

    def control(self, gain, stiffness=None):
        return _Control(self, gain, stiffness)

    @staticmethod
    def _read(state):
        return [state[k] for k in ("x", "p", "xx", "pp", "xp")]


class _WatchedStepper:
    def __init__(self, atom, dt):
        atom._ask(3, dt)
        self.dt, self._atom = float(dt), atom

    def step(self, state, noise, force=0.0):
        v = self._atom._ask(4, self.dt, self._atom._read(state), noise, force)
        return {"state": _gaussian(v[:5]), "record": float(v[5])}

    def follow(self, state, record, force=0.0):
        return _gaussian(self._atom._ask(5, self.dt, self._atom._read(state), record, force))


class _Control:
    def __init__(self, atom, gain, stiffness=None):
        v = atom._ask(6, gain, math.nan if stiffness is None else _known(stiffness, "stiffness"))
        self.gain, self.stiffness, self.energy, self._m = float(v[0]), float(v[1]), float(v[8]), atom.m
        self.wander, self.spread = _spread(v[2:5]), _spread(v[5:8])

    def force(self, state):
        return -self.gain * state["p"] - self._m * self.stiffness * state["x"]


class _Feedback:
    @staticmethod
    def filtered_moments(omega, gain, bandwidth, noise, m=1.0):
        v = _call("filtered_moments", omega, gain, bandwidth, noise, m)
        return dict(zip(("xx", "xv", "xz", "vv", "vz", "zz", "potential", "kinetic", "total", "inferred"), v.tolist()))

    oscillator = WatchedOscillator


feedback = _Feedback()


# --- a flat quantum fluid -----------------------------------------------------------------------------------------------
def _listed(vortices):
    return [len(vortices), [[v["x"], v["y"], v["sign"]] for v in vortices]]


class FluidGas:
    def __init__(self, grid, g=1.0, density=1.0, m=1.0, hbar=1.0):
        if not isinstance(grid, Grid2D):
            raise ValueError("fluid needs a Grid2D made by qmkit_rs")
        self.grid, self.g, self.density, self.m, self.hbar = grid, float(g), float(density), float(m), float(hbar)
        self.mu, self.healing, self.speed, self.longest_step = self._ask(3).tolist()

    def _ask(self, what, *parts):
        return _call("fluid", what, self.grid._hdr, self.g, self.density, self.m, self.hbar, *parts)

    def _field(self, f):
        return [0.0] if f is None else [1.0, self.grid._check(np.asarray(f, dtype=float))]

    def _psi(self, psi):
        return _parts(self.grid._check(psi))

    def frequency(self, k):
        return _real_or_array(k, self._ask(4, k))

    def bogoliubov(self, k):
        modes = self._ask(14, k).reshape(-1, 3)
        return {name: _real_or_array(k, values) for name, values in zip(("u", "v", "structure"), modes.T)}

    def fastest_fading(self, k, time):
        return _real_or_array(k, self._ask(5, time, k))

    def energy(self, psi, V=None):
        return float(self._ask(6, self._field(V), self._psi(psi))[0])

    def motion(self, psi):
        return dict(zip(("mass", "px", "py", "vx", "vy", "kinetic", "bulk", "internal"), self._ask(15, self._psi(psi)).tolist()))

    def spectra(self, psi, inside=None):
        v = self._ask(7, self._field(inside), self._psi(psi)).reshape(5, -1)
        return dict(zip(("k", "vortical", "sound", "pressure", "squeezed"), v))

    def spectra_at(self, psi, k, inside=None):
        k = np.atleast_1d(np.asarray(k, dtype=float))
        v = self._ask(13, len(k), k, self._field(inside), self._psi(psi)).reshape(5, -1)
        return dict(zip(("k", "vortical", "sound", "pressure", "squeezed"), v))

    def vortices(self, psi, inside=None):
        v = self._ask(8, self._field(inside), self._psi(psi)).reshape(-1, 3)
        return [{"x": x, "y": y, "sign": int(sign)} for x, y, sign in v.tolist()]

    def flux(self, psi, scales, V=None, loop=None):
        scales = np.atleast_1d(np.asarray(scales, dtype=float))
        v = self._ask(9, len(scales), scales, self._field(V), self._field(loop), self._psi(psi)).reshape(-1, 5)
        return dict(zip(("held", "up", "pressure", "beams", "loop"), v.T))

    def loop(self, rate, time, most=math.inf, delay=0):
        return _FluidLoop(self, rate, time, most, delay)

    def imprint(self, psi, vortices, side):
        return _halves(self._ask(11, side, _listed(vortices), self._psi(psi))).reshape(self.grid.shape)

    def settle(self, psi, V, time):
        return _halves(self._ask(12, time, self.grid._check(np.asarray(V, dtype=float)), self._psi(psi))).reshape(self.grid.shape)


class _FluidLoop:
    def __init__(self, gas, rate, time, most, delay):
        if isinstance(delay, bool) or int(delay) != delay or delay < 0:
            raise ValueError(f"delay must be a whole number from 0, got {delay!r}")
        self.time, self.most, self.delay = float(time), float(most), int(delay)
        kx, ky = (2 * math.pi * np.fft.fftfreq(a.n, a.dx) for a in (gas.grid.gx, gas.grid.gy))
        k = np.hypot(kx[:, None], ky[None, :]).ravel()[1:]
        self._rates = np.array([rate(float(v)) for v in k], dtype=float) if callable(rate) else np.full(k.shape, float(rate))
        self._gas, self._last, self._waiting = gas, None, deque()
        self._answer(np.zeros(gas.grid.shape), np.zeros(gas.grid.shape))  # check the arguments now rather than at the second look

    def _answer(self, last, now):
        return self._gas._ask(10, self.time, self.most, self._rates, last, now).reshape(now.shape)

    def look(self, density):
        now = np.array(self._gas.grid._check(np.asarray(density, dtype=float)))
        last, self._last = self._last, now
        self._waiting.append(np.zeros(now.shape) if last is None else self._answer(last, now))
        return self._waiting.popleft() if len(self._waiting) > self.delay else np.zeros(now.shape)


class _Fluid:
    gas = FluidGas

    @staticmethod
    def flat(a, omega, m=1.0, hbar=1.0):
        return dict(zip(("thickness", "strength", "g"), _call("fluid", 0, a, omega, m, hbar).tolist()))

    @staticmethod
    def vortex_pair(x1, y1, x2, y2, circulation, t):
        args = (x1, y1, x2, y2, circulation, t)
        if not all(isinstance(v, Real) and not isinstance(v, (bool, np.bool_)) and math.isfinite(v) for v in args):
            raise ValueError("a vortex pair needs six finite real numbers")
        keys = ("x1", "y1", "x2", "y2", "distance", "omega")
        return dict(zip(keys, _call("fluid", 21, *args).tolist()))

    @staticmethod
    def damped_mode(omega, rate, q, p, dt, steps):
        if not all(isinstance(v, Real) and not isinstance(v, (bool, np.bool_)) and math.isfinite(v) for v in (omega, rate, q, p, dt, steps)):
            raise ValueError("a damped mode needs six finite real numbers")
        end_q, end_p, loss = _call("fluid", 20, omega, rate, q, p, dt, _int("steps", steps)).tolist()
        return {"q": end_q, "p": end_p, "loss": loss}

    @staticmethod
    def box(grid, side, height, edge=1.0):
        return _call("fluid", 1, grid._hdr, side, height, edge).reshape(grid.shape)

    @staticmethod
    def likeness(vortices):
        return _one("fluid", 2, _listed(vortices))

    @staticmethod
    def next_gap(short, long, prefer_long):
        if any(not isinstance(n, (int, np.integer)) or isinstance(n, bool) or not 0 <= n < 2**32 for n in (short, long)):
            raise ValueError("gap counts must be unsigned 32-bit integers")
        if not isinstance(prefer_long, (bool, np.bool_)):
            raise ValueError("prefer_long must be a boolean")
        gap, short, long = _call("fluid", 19, short, long, prefer_long)
        return dict(gap=int(gap), short=int(short), long=int(long))

    @staticmethod
    def worldlines(phases, shape, periodic=False):
        if np.shape(shape) != (3,) or any(isinstance(n, bool) or not isinstance(n, (int, np.integer)) for n in shape):
            raise ValueError("shape needs three integer lengths")
        if not isinstance(periodic, (bool, np.bool_)):
            raise ValueError("periodic must be a boolean")
        phase = np.asarray(phases)
        if phase.ndim != 1 or phase.dtype.kind not in "iuf":
            raise ValueError("phases must be a flat list of numbers")
        v = _call("fluid", 17, shape, periodic, phase)
        stop = 2 + 3 * int(v[0])
        at = stop + 3 * int(v[1])
        ambiguous = v[2:stop].astype(int).reshape(-1, 3).tolist()
        masked = v[stop:at].astype(int).reshape(-1, 3).tolist()
        paths = []
        while at < len(v):
            stop = at + 1 + 3 * int(v[at])
            paths.append(v[at+1:stop].reshape(-1, 3).tolist())
            at = stop
        return dict(paths=paths, ambiguous=ambiguous, masked=masked)

    @staticmethod
    def link(before, after, reach, period=None):
        return _Fluid._links(16, before, after, reach, period)

    @staticmethod
    def nearest(before, after, reach, period=None):
        return _Fluid._links(18, before, after, reach, period)

    @staticmethod
    def _links(what, before, after, reach, period):
        if period is not None and np.shape(period) != (2,):
            raise ValueError("period needs two lengths")
        v = _call("fluid", what, _listed(before), _listed(after), reach, [0] if period is None else [1, period])
        n, m = len(before), len(before) + len(after)
        links = [dict(i=int(i), j=int(j), dx=dx, dy=dy) for i, j, dx, dy in v[m:].reshape(-1, 4).tolist()]
        return dict(links=links, before=v[:n].astype(int).tolist(), after=v[n:m].astype(int).tolist())


fluid = _Fluid()


# --- number states -----------------------------------------------------------------------------------------------------
class _Fock:
    @staticmethod
    def beat_weight(mean_a, mean_b, joint):
        args = (mean_a, mean_b, joint)
        if not all(isinstance(v, Real) and not isinstance(v, (bool, np.bool_)) for v in args):
            raise ValueError("the number moments must be real")
        weight, intensity, offset = _call("fock", 6, *args).tolist()
        return dict(weight=weight, intensity=intensity, offset=offset)

    @staticmethod
    def lower(size):
        return _rows(_call("fock", 0, size)).real

    @staticmethod
    def poisson(mean, n):
        return _real_or_array(n, _call("fock", 1, mean, _counted(np.ravel(n))))

    @staticmethod
    def coherent(alpha, size):
        alpha = complex(alpha)
        v = _call("fock", 2, alpha.real, alpha.imag, size)
        return {"psi": _halves(v[1:]), "lost": float(v[0])}

    @staticmethod
    def modes(sizes):
        return [_rows(v).real for v in np.split(_call("fock", 3, _counted(sizes)), np.size(sizes))]

    @staticmethod
    def beam_splitter(psi, sizes, theta, phase=0.0):
        v = _call("fock", 4, theta, phase, _counted(sizes), _state(psi))
        return {"psi": _halves(v[1:]), "lost": float(v[0])}

    @staticmethod
    def fermions(modes):
        return [_rows(v).real for v in np.split(_call("fock", 5, modes), int(modes))]


fock = _Fock()


# --- an atom in a cavity -----------------------------------------------------------------------------------------------
class JaynesCummings:
    def __init__(self, g, delta=0.0, hbar=1.0):
        self.g, self.delta, self.hbar = float(g), float(delta), float(hbar)
        self.rabi(0)

    def rabi(self, n):
        return _one("cavity", 0, self.g, self.delta, self.hbar, n)

    def levels(self, n):
        return tuple(float(v) for v in _call("cavity", 1, self.g, self.delta, self.hbar, n))

    def excited(self, amplitudes, t):
        return _real_or_array(t, _call("cavity", 2, self.g, self.delta, self.hbar, _state(amplitudes, "amplitudes"), np.asarray(t, dtype=float)))


class _Cavity:
    jaynes_cummings = JaynesCummings


cavity = _Cavity()


# --- atoms in six beams of light -----------------------------------------------------------------------------------------
def _three(name, v):
    v = [float(a) for a in v]
    if len(v) != 3:
        raise ValueError(f"{name} must have three parts, got {len(v)}")
    return v


class LightTrap:
    def __init__(self, detuning, saturation, gradient=0.0, waist=math.inf, moment=1.0, gamma=1.0, k=1.0, hbar=1.0):
        self._p = p = [float(v) for v in (detuning, saturation, gradient, waist, moment, gamma, k, hbar)]
        self.damping, self.stiffness, self.kT = (float(v) for v in _call("cooling", 0, p))
        self.detuning, self.saturation, self.gradient, self.waist, self.moment, self.gamma, self.k, self.hbar = p

    def rates(self, position, velocity):
        return [float(v) for v in _call("cooling", 1, self._p, _three("position", position), _three("velocity", velocity))]

    def force(self, position, velocity):
        return [float(v) for v in _call("cooling", 2, self._p, _three("position", position), _three("velocity", velocity))]


class _Cooling:
    trap = LightTrap

    @staticmethod
    def coldest(saturation=0.0, gamma=1.0, hbar=1.0):
        detuning, kT = _call("cooling", 3, saturation, gamma, hbar)
        return {"detuning": float(detuning), "kT": float(kT)}


cooling = _Cooling()


# --- a few levels whose matrix changes ---------------------------------------------------------------------------------
class _Levels:
    @staticmethod
    def evolve(H, psi, times, hbar=1.0, start=0.0, step=None):
        t = np.asarray(times, dtype=float)
        if t.ndim != 1 or step is not None and not step > 0:
            raise ValueError("times must be a list, and step positive")
        psi = np.asarray(psi, dtype=complex)
        _call("matrix", 1, _matrix(np.eye(len(psi))), _state(psi), 1.0, 0.0)  # which checks it
        v = _call("levels", 0, hbar, start, step or 0.0, t)
        pace, nodes, out = v[:4], v[4:], []
        for time in t:
            pace[0], until = 0.0, time - start  # the pace counts from one of the times to the next
            while pace[0] < until:
                d = min(pace[1], until - pace[0])
                v = _call("levels", 1, pace, until, hbar, _state(psi), [_matrix(H(start + (pace[0] + d * s)), "H") for s in nodes])
                pace = v[1:5]
                if v[0]:
                    psi = _halves(v[5:])
            start = time
            out.append(psi)
        return np.array(out, dtype=complex).reshape(-1, len(psi))

    @staticmethod
    def follow(H, values):
        places = np.asarray(values, dtype=float)
        if places.ndim != 1 or len(places) == 0 or not np.all(np.isfinite(places)):
            raise ValueError("values must be a list of finite numbers")

        def at(x):
            return tuple(matrix.eigh(H(x)).values())

        def near(one, new):
            return _call("levels", 3, len(one[0]), one[0], new[0])

        def line_up(old, new, close):
            n = len(new[0])
            v = _call("levels", 2, [[n, w, _parts(u)] for w, u in (old, new)], close)
            return v[0] == 1, (v[1:n + 1], _rows(v[n + 1:]))

        def go(a, here, b, there, close):
            ahead = [(b, there)]
            while ahead:
                b, there = ahead[-1]
                sure, after = line_up(here, there, close)
                middle = (a + b) / 2
                if sure or not min(a, b) < middle < max(a, b):
                    a, here = b, after
                    ahead.pop()
                else:
                    ahead.append((middle, at(middle)))
            return here

        here = at(places[0])
        close, equal = near(here, here)
        if len(places) > 1 and equal:
            here = line_up(at(places[0] + 1e-4 * (places[1] - places[0])), here, close)[1]
        out = [here]
        for a, b in zip(places[:-1], places[1:]):
            there = at(b)
            out.append(go(a, out[-1], b, there, near(out[-1], there)[0]))
        return {"values": np.array([w for w, _ in out]), "vectors": np.array([u for _, u in out])}


levels = _Levels()


# --- perturbation theory -----------------------------------------------------------------------------------------------
class PerturbSeries:
    def __init__(self, levels, h, states):
        self.levels, self.h, self.states = levels, h, states
        self.order = len(h) - 1
        self.energies = np.trace(h, axis1=1, axis2=2).real

    def at(self, strength, order=None):
        size = len(self.levels)
        parts = lambda list_: [_parts(a) for a in list_]
        v = _call("perturb", 1, strength, self.order if order is None else order, size, self.order + 1, parts(self.h), self.states[0].size, parts(self.states))
        return {"values": v[:size], "vectors": _halves(v[size:]).reshape(-1, size)}


class _Perturb:
    @staticmethod
    def expand(H0, V, level, order=2, within=0.0):
        v = _call("perturb", 0, level, order, within, _matrix(H0, "H0"), _matrix(V, "V"))
        size, orders = int(v[0]), int(order) + 1
        rest, split = v[1 + size:], 2 * size * size * orders
        taken = lambda a: np.array([_halves(part).reshape(-1, size) for part in np.split(a, orders)])
        return PerturbSeries([int(k) for k in v[1:1 + size]], taken(rest[:split]), taken(rest[split:]))

    @staticmethod
    def mixing(H0, V, level):
        v = _call("perturb", 2, level, _matrix(H0, "H0"), _matrix(V, "V"))
        n = v.size // 4
        return {"levels": [int(k) for k in v[:n]], "amplitudes": _halves(v[n:3 * n]), "parts": v[3 * n:]}

    @staticmethod
    def radius(coefficients):
        return dict(zip(("radius", "angle", "error"), _call("perturb", 3, np.asarray(coefficients, dtype=float)).tolist()))


perturb = _Perturb()


# --- bosons on a few sites ---------------------------------------------------------------------------------------------
class Chain:
    def __init__(self, atoms, sites, J=1.0, U=0.0, ring=False, hbar=1.0):
        self.atoms, self.sites, self.J, self.U, self.ring, self.hbar = _int("atoms", atoms), _int("sites", sites), float(J), float(U), bool(ring), float(hbar)
        self._p = [self.atoms, self.sites, self.J, self.U, float(self.ring), self.hbar]
        self.states = self._ask(1).astype(int).reshape(-1, self.sites)
        self.states.flags.writeable = False

    def _ask(self, what, *parts):
        return _call("hubbard", what, self._p, *parts)

    def ground(self):
        v = self._ask(2)
        return {"energy": float(v[0]), "psi": v[1:]}

    def evolve(self, psi, t):
        t = np.asarray(t, dtype=float)
        v = self._ask(3, _state(psi), t).reshape(t.size, 2, -1)
        return (v[:, 0] + 1j * v[:, 1]).reshape(t.shape + (len(psi),))

    def numbers(self, psi):
        return self._ask(4, _state(psi))

    def variance(self, psi):
        return self._ask(5, _state(psi))

    def coherence(self, psi):
        return _rows(self._ask(6, _state(psi)))

    def momentum(self, psi, k):
        return _real_or_array(k, self._ask(7, _state(psi), np.asarray(k, dtype=float)))


class _Hubbard:
    chain = Chain

    @staticmethod
    def lobe(mu, filling=1):
        return _real_or_array(mu, _call("hubbard", 0, filling, np.asarray(mu, dtype=float)))


hubbard = _Hubbard()


# --- errors carried through a calculation --------------------------------------------------------------------------------
class _Uncertainty:
    """The function runs here; where to ask it, and what the answers say, comes from the core."""

    @staticmethod
    def covariance(errors, correlation):
        e, c = np.asarray(errors, dtype=float), np.asarray(correlation, dtype=float)
        if e.ndim != 1 or c.shape != (e.size, e.size):
            raise ValueError("correlation must be a square matrix, as large as errors is long, with 1 on its diagonal")
        return _call("uncertainty", 0, e.size, e, c).reshape(c.shape)

    @staticmethod
    def propagate(f, values, errors, *, method="auto", tolerance=0.1, samples=2000, random=None):
        if method not in ("auto", "derivative", "sampling"):
            raise ValueError(f'method must be "auto", "derivative" or "sampling", got {method!r}')
        if not tolerance >= 0:
            raise ValueError(f"tolerance must not be negative, got {tolerance!r}")
        samples = _int("samples", samples)
        if samples < 10:
            raise ValueError(f"samples must be a whole number from 10, got {samples!r}")
        x, e = np.atleast_1d(np.asarray(values, dtype=float)), np.atleast_1d(np.asarray(errors, dtype=float))
        n = x.size
        if x.ndim != 1 or e.shape not in ((n,), (n, n)):
            raise ValueError("errors must hold one number for each value, or be their covariance matrix")
        inputs, shape = [n, x, e.ndim - 1, e], []

        def ask(at):
            out = np.asarray(f(*at.tolist()))
            if np.iscomplexobj(out) or out.ndim > 1 or out.size == 0:
                raise ValueError("f must give a real number or a list of them")
            if (shape or [out.shape])[0] != out.shape:
                raise ValueError("f must give as many numbers each time")
            shape[:] = [out.shape]
            return np.atleast_1d(out.astype(float))

        def finite(at):
            out = ask(at)
            if not np.all(np.isfinite(out)):
                raise ValueError(f"f gives {out.tolist() if shape[0] else float(out[0])} at {at.tolist()}, which lies within the errors")
            return out

        points = _call("uncertainty", 5 if method == "sampling" else 1, *inputs)
        near, far = np.split(points[1:].reshape(-1, n), [int(points[0])])
        told = dict(nonlinearity=None, linear=None, contributions=None)
        centre = finite(near[0])
        q = centre.size
        list_ = lambda v: v if shape[0] else float(v[0])
        square = lambda v: v.reshape(q, q) if shape[0] else float(v[0])
        if method != "sampling":
            close = [centre] + [finite(at) for at in near[1:]]
            try:
                probes = [ask(at) for at in far]
            except (ValueError, ArithmeticError):  # f does not accept what lies within the errors
                probes = []
            v = _call("uncertainty", 2, *inputs, q, len(close), int(len(probes) == len(far)), close, probes)
            sigma, stray, share = v[:3 * q].reshape(3, q)
            each = v[3 * q:(3 + n) * q].reshape(n, q)
            linear = bool(np.all(share <= tolerance))
            told = dict(nonlinearity=list_(share), linear=linear, contributions=each if shape[0] else each[:, 0])
            if linear or method == "derivative":
                return dict(value=list_(centre), sigma=list_(sigma), low=list_(centre - sigma), high=list_(centre + sigma), mean=list_(centre),
                            method="derivative", sigma_error=list_(stray), **told, covariance=square(v[(3 + n) * q:]))
        random = random or np.random.default_rng().random
        draws = np.array([_drawn(random) for _ in range(2 * ((samples * n + 1) // 2))])
        at = _call("uncertainty", 3, *inputs, samples, draws).reshape(samples, n)
        v = _call("uncertainty", 4, q, [finite(p) for p in at])
        mean, sigma, low, high, known = v[:5 * q].reshape(5, q)
        return dict(value=list_(centre), sigma=list_(sigma), low=list_(low), high=list_(high), mean=list_(mean), method="sampling",
                    sigma_error=list_(known), **told, covariance=square(v[5 * q:]))


uncertainty = _Uncertainty()


# --- textbook conventions --------------------------------------------------------------------------------------------------
class _Convention:
    def __init__(self, v):
        self.factor, self.scale, self.inverse, self.weight = v.tolist()

    def _other(self, to, axis, phi):
        axis = np.asarray(axis, dtype=float)
        v = _call("conventions", 2, self.factor, self.scale, to, axis.size, axis, _parts(phi))
        out = _complex_or_array(axis, v[axis.size:])
        return _real_or_array(axis, v[:axis.size]), out if np.iscomplexobj(phi) else out.real

    def from_core(self, k, phi):
        return dict(zip(("q", "phi"), self._other(0, k, phi)))

    def to_core(self, q, phi):
        return dict(zip(("k", "phi"), self._other(1, q, phi)))


class _PlacedInfinite:
    n_min = 1

    def __init__(self, size, layout="from_zero", m=1.0, hbar=1.0):
        self._p = [3, size, _text("layout", layout), m, hbar]
        self.left, self.right, self.shift = self._ask(7).tolist()
        self.core, self.lift, self.m, self.hbar = InfiniteWell(self.right - self.left, m, hbar), 0.0, float(m), float(hbar)

    def _ask(self, *parts):
        return _call("conventions", self._p, *parts)

    def k(self, n):
        return float(self._ask(0, n)[0])

    def energy(self, n):
        return float(self._ask(1, n)[0])

    def psi(self, n, x):
        return _real_or_array(x, self._ask(2, n, np.asarray(x, dtype=float)))

    def mean_x(self, n):
        return float(self._ask(3, n)[0])

    def sigma_x(self, n):
        return float(self._ask(4, n)[0])

    def sigma_p(self, n):
        return float(self._ask(5, n)[0])

    def x_matrix(self, i, j):
        return float(self._ask(6, i, j)[0])


class _PlacedFinite:
    n_min = 1

    def __init__(self, V0, size, layout="half_width", zero="rim", m=1.0, hbar=1.0):
        self._p = [4, V0, size, _text("layout", layout), _text("zero", zero), m, hbar]
        self.left, self.right, self.shift, self.lift, a, count = self._ask(0).tolist()
        self.core, self.count, self.m, self.hbar = FiniteWell(V0, a, m, hbar), int(count), float(m), float(hbar)

    def _ask(self, *parts):
        return _call("conventions", self._p, *parts)

    def energy(self, n):
        return float(self._ask(1, n)[0])

    def psi(self, n, x):
        return _real_or_array(x, self._ask(2, n, np.asarray(x, dtype=float)))


class _Conventions:
    infinite_well = _PlacedInfinite
    finite_well = _PlacedFinite

    @staticmethod
    def convert(value, quantity, source, target):
        names = [_text(what, v) for what, v in (("quantity", quantity), ("source", source), ("target", target))]
        return _real_or_array(value, _call("conventions", 0, names, np.asarray(value, dtype=float)))

    @staticmethod
    def fourier(name="symmetric", sign=-1, hbar=1.0, factor=None, scale=None):
        own = lambda v, what: math.nan if v is None else _known(v, what)
        return _Convention(_call("conventions", 1, _text("name", name), sign, hbar, own(factor, "factor"), own(scale, "scale")))


def _known(v, what):
    if math.isnan(v):
        raise ValueError(f"{what} must be a number, got {v!r}")
    return v


conventions = _Conventions()
