"""Textbook conventions, translated to and from the one that the library keeps (spec/conventions.md)."""

import math

import numpy as np

from . import wells
from ._check import positive

_PI = math.pi

# For each quantity what the names stand for: the value is A·v^p, with v in the library's convention, which comes first.
_TABLES = {
    "gaussian_width": {"sigma": (1.0, 1), "amplitude": (math.sqrt(2), 1), "waist": (2.0, 1), "fwhm": (2 * math.sqrt(2 * math.log(2)), 1), "exponent": (0.25, -2)},
    "size": {"width": (1.0, 1), "half_width": (0.5, 1)},
    "frequency": {"angular": (1.0, 1), "cycles": (1 / (2 * _PI), 1), "period": (2 * _PI, -1)},
    "rabi": {"full": (1.0, 1), "half": (0.5, 1), "cycles": (1 / (2 * _PI), 1)},
    "detuning": {"light_minus_atom": (1.0, 1), "atom_minus_light": (-1.0, 1)},
    "decay": {"population": (1.0, 1), "amplitude": (0.5, 1), "lifetime": (1.0, -1), "half_life": (math.log(2), -1), "linewidth": (1 / (2 * _PI), 1)},
    "lattice_depth": {"full": (1.0, 1), "cosine": (0.5, 1)},
    "measurement": {"jump": (1.0, 1), "double_commutator": (0.5, 1), "record": (4.0, 1), "noise": (0.25, -1)},
}


def _pick(what, name, among):
    if not isinstance(name, str) or name not in among:
        raise ValueError(f"{what} must be one of {', '.join(among)}, got {name!r}")
    return among[name]


def convert(value, quantity, source, target):
    table = _pick("quantity", quantity, _TABLES)
    (a, p), (b, q) = _pick("source", source, table), _pick("target", target, table)
    v = np.asarray(value, dtype=float)
    if source == target:
        out = v
    elif p == 1 and q == 1:
        out = v * (b / a)
    else:
        if not np.all(v > 0):
            raise ValueError(f"{quantity} must be positive here, got {value!r}")
        out = b * (v / a) ** (q / p)
    return out if v.ndim else float(out)


def _plain(v):
    return v if np.ndim(v) else np.asarray(v).item()


class Fourier:
    """φ'(q) = factor ∫ψ(x) e^{−i·scale·q·x} dx, and ψ(x) = inverse ∫φ'(q) e^{+i·scale·q·x} dq."""

    def __init__(self, factor, scale):
        if not (factor > 0 and math.isfinite(factor)):
            raise ValueError(f"factor must be positive, got {factor!r}")
        if not (scale != 0 and math.isfinite(scale)):
            raise ValueError(f"scale must be a finite number other than 0, got {scale!r}")
        self.factor, self.scale = float(factor), float(scale)
        self.inverse = abs(self.scale) / (2 * _PI * self.factor)
        self.weight = self.inverse / self.factor

    def from_core(self, k, phi):
        return {"q": _plain(np.asarray(k, dtype=float) / self.scale), "phi": _plain(np.asarray(phi) * (self.factor * math.sqrt(2 * _PI)))}

    def to_core(self, q, phi):
        return {"k": _plain(np.asarray(q, dtype=float) * self.scale), "phi": _plain(np.asarray(phi) / (self.factor * math.sqrt(2 * _PI)))}


def fourier(name="symmetric", sign=-1, hbar=1.0, factor=None, scale=None):
    """A convention by its name, or by its own `factor` and `scale`."""
    positive(hbar=hbar)
    if sign not in (-1, 1):
        raise ValueError(f"sign must be -1 or 1, got {sign!r}")
    named = {
        "symmetric": (1 / math.sqrt(2 * _PI), 1.0),
        "one_sided": (1.0, 1.0),
        "forward": (1 / (2 * _PI), 1.0),
        "cycles": (1.0, 2 * _PI),
        "momentum": (1 / math.sqrt(2 * _PI * hbar), 1 / hbar),
    }
    a, s = _pick("name", name, named)
    return Fourier(a if factor is None else factor, -sign * (s if scale is None else scale))


# Where a well of width w starts, and its width, as shares of what the book calls its size.
_LAYOUTS = {"from_zero": (0.0, 1.0), "centred": (-0.5, 1.0), "half_width": (-1.0, 2.0)}


class _Placed:
    """A well of the library, seen from other axes: x_core = x + shift, E = E_core + lift, and a state may have the other sign."""

    n_min = 1

    def __init__(self, core, start, width, core_start, lift):
        self.core, self.left, self.right, self.lift = core, start, start + width, lift
        self.shift = core_start - start
        self.m, self.hbar = core.m, core.hbar

    def _sign(self, n):
        return 1.0

    def energy(self, n):
        return self.core.energy(n) + self.lift

    def psi(self, n, x):
        return self._sign(n) * self.core.psi(n, np.asarray(x, dtype=float) + self.shift)


class InfiniteWell(_Placed):
    """The states of a well that is centred are cos for odd n and +sin for even n, as books write them."""

    def __init__(self, size, layout="from_zero", m=1.0, hbar=1.0):
        start, width = _pick("layout", layout, _LAYOUTS)
        positive(size=size)
        super().__init__(wells.infinite(width * size, m, hbar), start * size, width * size, 0.0, 0.0)
        self._turned = layout != "from_zero"

    def _sign(self, n):
        return -1.0 if self._turned and n // 2 % 2 else 1.0

    def k(self, n):
        return self.core.k(n)

    def mean_x(self, n):
        return self.core.mean_x(n) - self.shift

    def sigma_x(self, n):
        return self.core.sigma_x(n)

    def sigma_p(self, n):
        return self.core.sigma_p(n)

    def x_matrix(self, i, j):
        return self.mean_x(i) if i == j else self._sign(i) * self._sign(j) * self.core.x_matrix(i, j)


class FiniteWell(_Placed):
    """`zero` says where the energy is 0: at the "rim" of the well, as in the library, or at its "bottom"."""

    def __init__(self, V0, size, layout="half_width", zero="rim", m=1.0, hbar=1.0):
        start, width = _pick("layout", layout, _LAYOUTS)
        lift = _pick("zero", zero, {"rim": 0.0, "bottom": 1.0})
        positive(size=size, V0=V0)
        super().__init__(wells.finite(V0, width * size / 2, m, hbar), start * size, width * size, -width * size / 2, lift * V0)
        self.count = self.core.count


infinite_well = InfiniteWell
finite_well = FiniteWell
