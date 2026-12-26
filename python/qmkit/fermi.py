"""A trapped Fermi gas of one spin state, at any temperature, and how it looks after a flight (spec/api.md, `fermi`)."""

import math

import numpy as np

from ._check import positive
from .condensate import ZETA2, _bisect, _flown, _li

_COLD = 1e-9  # Below this share of the Fermi temperature the gas is drawn at absolute zero: the difference is of the order t².


def _below(order, z):
    """−Li_s(−z) for z from 0 to 1. The odd terms of Li_s keep their sign and the even ones change it."""
    return _li(order, z) - 2.0 ** (1 - order) * _li(order, z * z)


def _fd(order, u):
    if u <= 0:
        return _below(order, math.exp(u))
    rest = _below(order, math.exp(-u))
    if order == 2:
        return ZETA2 + u * u / 2 - rest
    if order == 3:
        return u * (ZETA2 + u * u / 6) + rest
    return 0.7 * ZETA2 * ZETA2 + u * u / 2 * (ZETA2 + u * u / 12) - rest


def integral(order, u):
    """∫ xˢ⁻¹/(e^{x−u} + 1) dx over (s − 1)!, from 0 on, which is −Li_s(−eᵘ)."""
    if order not in (2, 3, 4):
        raise ValueError(f"order must be 2, 3 or 4, got {order}")
    v = np.asarray(u, dtype=float)
    if not np.all(np.isfinite(v)):
        raise ValueError(f"u must be a number, got {u}")
    out = np.array([_fd(order, float(x)) for x in v.ravel()]).reshape(v.shape)
    return float(out) if v.ndim == 0 else out


class Trap:
    def __init__(self, atoms, axial, radial, m=1.0, hbar=1.0):
        positive(atoms=atoms, axial=axial, radial=radial, m=m, hbar=hbar)
        self.atoms, self.axial, self.radial, self.m, self.hbar = map(float, (atoms, axial, radial, m, hbar))
        self.omega = (axial * radial * radial) ** (1 / 3)
        self.EF = hbar * self.omega * (6 * atoms) ** (1 / 3)

    def _t(self, t):
        if not (0 <= t < math.inf):
            raise ValueError(f"t must not be negative, got {t}")
        return float(t)

    def _level(self, t):
        """The chemical potential over the Fermi energy. It lies between that of a classical gas and 1."""
        if t < _COLD:
            return 1.0
        cube = 6 * t * t * t
        return _bisect(lambda x: cube * _fd(3, x / t) - 1, -t * math.log(cube), 1.0)

    def chemical(self, t):
        return self.EF * self._level(self._t(t))

    def occupation(self, E, t):
        """The share of a level of the energy E that is filled."""
        t, e = self._t(t), np.asarray(E, dtype=float) / self.EF
        if t == 0:
            out = 0.5 * (1 - np.sign(e - 1))
        else:
            out = 0.5 * (1 - np.tanh((e - self._level(t)) / (2 * t)))
        return float(out) if out.ndim == 0 else out

    def energy(self, t):
        """The mean energy of an atom, half of it in the trap's pull."""
        t = self._t(t)
        x = self._level(t)
        return self.EF * (0.75 if t < _COLD else 18 * t**4 * _fd(4, x / t))

    def _grown(self, flight):
        _flown(flight)
        return np.array([math.hypot(1, w * flight) / w for w in (self.axial, self.radial)])

    def edge(self, flight=0.0):
        """The Fermi radii, where the cloud ends at t = 0."""
        return math.sqrt(2 * self.EF / self.m) * self._grown(flight)

    def cloud(self, t, flight=0.0):
        """The cloud's two widths, as standard deviations."""
        return math.sqrt(self.energy(t) / (3 * self.m)) * self._grown(flight)

    def column(self, x, y, t, flight=0.0):
        x, y = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, y))
        t = self._t(t)
        ra, rr = self.edge(flight)
        r2 = (x[:, None] / ra) ** 2 + (y[None, :] / rr) ** 2
        level = 3 * self.atoms / (math.pi * ra * rr)
        if t < _COLD:
            return level * np.maximum(1 - r2, 0) ** 2
        return 2 * t * t * level * integral(2, (self._level(t) - r2) / t)


trap = Trap
