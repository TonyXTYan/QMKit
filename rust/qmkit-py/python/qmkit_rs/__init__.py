"""QMKit, Rust track for Python: the API of the Python track `qmkit` (spec/api.md), computed by the Rust core.

Every number comes from `qmkit-core` through the private extension `_qmkit_rs`, which runs the same ops as the
wasm build. This package only converts arguments and results to and from NumPy.
"""

import math
from dataclasses import dataclass

import numpy as np

from . import _qmkit_rs

__version__ = _qmkit_rs.__version__
__all__ = ["Grid", "Grid2D", "Superposition", "evolve1d", "evolve2d", "fourier", "packets", "scatter", "solve1d",
           "superpose", "units", "wells"]

_OP = dict(grid_axes=1, to_k=2, from_k=3, norm=4, normalize=5, overlap=6, moments=7, moments_k=8, integrate=9,
           units=10, coverage=11, infinite=20, finite=21, harmonic=22, barrier=30, well=31, step=32, piecewise=33, gaussian=40, box=50,
           superpose=60, eigen=70, shoot=71, split_step=80, mask=81,
           split_step_2d=90, mask_2d=91, norm_2d=92, overlap_2d=93, marginals_2d=94, moments_2d=95, product_2d=96)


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


def _real_or_array(x, v):
    return float(v[0]) if np.ndim(x) == 0 else v.reshape(np.shape(x))


def _complex_or_array(x, v):
    z = _halves(v)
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


class _Units:
    def __init__(self):
        meta = [("NATURAL", "natural", "1", "1", "1", "1"), ("SI", "SI", "m", "s", "J", "kg"),
                ("EV_NM_FS", "eV-nm-fs", "nm", "fs", "eV", "eV fs^2/nm^2")]
        for i, (key, name, length, time, energy, mass) in enumerate(meta):
            hbar, h, c, m_e = (float(v) for v in _call("units", i))
            setattr(self, key, UnitSystem(name, hbar, h, c, m_e, length, time, energy, mass))
        self.UnitSystem = UnitSystem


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
        return _one("integrate", self._hdr, np.asarray(f, dtype=float))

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
    """V = ½mω²x². States count from n = 0, as the course does."""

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


solve1d = _Solve1d()


# --- evolve1d ----------------------------------------------------------------------------------------------------------
class SplitStep:
    def __init__(self, grid, V, dt, m=1.0, hbar=1.0, mask=None):
        self._hdr = _grid(grid)
        self.grid, self.dt, self.m, self.hbar = grid, float(dt), float(m), float(hbar)
        self._v = np.asarray(V, dtype=float).ravel()
        if self._v.size != grid.n:
            raise ValueError(f"V must have one value per grid point ({grid.n})")
        self._mask = None if mask is None else np.asarray(mask, dtype=float).ravel()
        self.step(np.zeros(grid.n), 1)  # check the arguments now rather than at the first step

    def step(self, psi, steps=1):
        steps = _positive_int("steps", steps)
        mask = [0.0, self._v] if self._mask is None else [1.0, self._v, self._mask]
        return _halves(_call("split_step", self._hdr, self.dt, self.m, self.hbar, steps, mask, _parts(psi)))


class _Evolve1d:
    SplitStep = SplitStep

    @staticmethod
    def split_step(grid, V, dt, m=1.0, hbar=1.0, mask=None):
        return SplitStep(grid, V, dt, m, hbar, mask)

    @staticmethod
    def absorbing_mask(grid, width):
        return _call("mask", _grid(grid), width)


evolve1d = _Evolve1d()


# --- evolve2d ----------------------------------------------------------------------------------------------------------
class SplitStep2D:
    def __init__(self, grid, V, dt, m=1.0, hbar=1.0, mask=None):
        if not isinstance(grid, Grid2D):
            raise ValueError("evolve2d needs a Grid2D made by qmkit_rs")
        self.grid, self.dt, self.m, self.hbar = grid, float(dt), float(m), float(hbar)
        self._v = grid._check(np.asarray(V, dtype=float))
        self._mask = None if mask is None else grid._check(np.asarray(mask, dtype=float))
        self.step(np.zeros(grid.shape), 1)  # check the arguments now rather than at the first step

    def step(self, psi, steps=1, absorbed=None):
        steps = _positive_int("steps", steps)
        g = self.grid
        if absorbed is not None:
            g._check(absorbed)
        mask = [0.0, self._v] if self._mask is None else [1.0, self._v, self._mask]
        v = _call("split_step_2d", g._hdr, self.dt, self.m, self.hbar, steps, mask, _parts(g._check(psi)))
        size = g.nx * g.ny
        if absorbed is not None and self._mask is not None:
            absorbed += v[2 * size:].reshape(g.shape)
        return _halves(v[:2 * size]).reshape(g.shape)


class _Evolve2d:
    SplitStep = SplitStep2D

    @staticmethod
    def split_step(grid, V, dt, m=1.0, hbar=1.0, mask=None):
        return SplitStep2D(grid, V, dt, m, hbar, mask)

    @staticmethod
    def absorbing_mask(grid, width):
        return _call("mask_2d", grid._hdr, list(_pair(width, "width"))).reshape(grid.shape)


evolve2d = _Evolve2d()
