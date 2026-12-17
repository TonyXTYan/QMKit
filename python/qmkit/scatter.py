"""Transmission and reflection in 1D (spec/api.md, `scatter`). Incidence from the left with unit amplitude."""

import cmath
import math

import numpy as np

from ._check import positive


def _energy(E):
    if not (E > 0):
        raise ValueError(f"E must be positive, got {E!r}")


class Barrier:
    """V = +V0 on 0 < x < a."""

    def __init__(self, V0, a, m=1.0, hbar=1.0):
        positive(V0=V0, a=a, m=m, hbar=hbar)
        self.V0, self.a, self.m, self.hbar = float(V0), float(a), float(m), float(hbar)

    def T(self, E):
        _energy(E)
        V0, a, m, hb = self.V0, self.a, self.m, self.hbar
        if E < V0:
            s = math.sinh(math.sqrt(2 * m * (V0 - E)) / hb * a)
            return 1 / (1 + V0 * V0 * s * s / (4 * E * (V0 - E)))
        if E > V0:
            s = math.sin(math.sqrt(2 * m * (E - V0)) / hb * a)
            return 1 / (1 + V0 * V0 * s * s / (4 * E * (E - V0)))
        return 1 / (1 + m * V0 * a * a / (2 * hb * hb))

    def R(self, E):
        return 1 - self.T(E)

    def T_wide(self, E):
        _energy(E)
        if E >= self.V0:
            raise ValueError("T_wide needs E < V0")
        beta = math.sqrt(2 * self.m * (self.V0 - E)) / self.hbar
        return 16 * E * (self.V0 - E) / self.V0**2 * math.exp(-2 * beta * self.a)


class Well:
    """V = −V0 on −a < x < a, for E > 0."""

    def __init__(self, V0, a, m=1.0, hbar=1.0):
        positive(V0=V0, a=a, m=m, hbar=hbar)
        self.V0, self.a, self.m, self.hbar = float(V0), float(a), float(m), float(hbar)

    def T(self, E):
        _energy(E)
        s = math.sin(2 * self.a * math.sqrt(2 * self.m * (E + self.V0)) / self.hbar)
        return 1 / (1 + self.V0**2 * s * s / (4 * E * (E + self.V0)))

    def R(self, E):
        return 1 - self.T(E)


class Step:
    """V = V0 for x > 0 (V0 may be negative, a step down)."""

    def __init__(self, V0, m=1.0, hbar=1.0):
        positive(m=m, hbar=hbar)
        self.V0, self.m, self.hbar = float(V0), float(m), float(hbar)

    def T(self, E):
        _energy(E)
        if E <= self.V0:
            return 0.0
        k1, k2 = math.sqrt(E), math.sqrt(E - self.V0)      # the common factor √(2m)/ħ cancels
        return 4 * k1 * k2 / (k1 + k2) ** 2

    def R(self, E):
        return 1 - self.T(E)


def _sinc_d(q, d):
    """sin(qd)/q, smooth through q = 0."""
    z = q * d
    if abs(z) < 1e-4:
        return d * (1 - z * z / 6 + z**4 / 120)
    return cmath.sin(z) / q


def _propagate(q, d, psi, dpsi):
    c, s = cmath.cos(q * d), _sinc_d(q, d)
    return c * psi + s * dpsi, -q * q * s * psi + c * dpsi


class Solution:
    def __init__(self, r, t, T, R, k, kout, edges, V, qs, starts):
        self.r, self.t, self.T, self.R = r, t, T, R
        self._k, self._kout, self._edges, self._qs, self._starts = k, kout, edges, qs, starts

    def psi(self, x):
        arr = np.asarray(x, dtype=float)
        flat = arr.ravel()
        out = np.empty(flat.shape, dtype=complex)
        e = self._edges
        for i, xv in enumerate(flat):
            if xv < e[0]:
                u = xv - e[0]
                out[i] = cmath.exp(1j * self._k * u) + self.r * cmath.exp(-1j * self._k * u)
            elif xv >= e[-1]:
                out[i] = self.t * cmath.exp(1j * self._kout * (xv - e[-1]))
            else:
                j = int(np.searchsorted(e, xv, side="right"))          # region j lies in [e[j−1], e[j])
                p, _ = _propagate(self._qs[j], xv - e[j - 1], *self._starts[j - 1])
                out[i] = p
        return complex(out[0]) if arr.ndim == 0 else out.reshape(arr.shape)


class Piecewise:
    """V[j] on region j, regions split at `edges` (ascending); len(V) == len(edges) + 1."""

    def __init__(self, edges, V, m=1.0, hbar=1.0):
        positive(m=m, hbar=hbar)
        self.edges = [float(e) for e in edges]
        self.V = [float(v) for v in V]
        if len(self.V) != len(self.edges) + 1 or not self.edges:
            raise ValueError("need at least one edge and len(V) == len(edges) + 1")
        if any(b <= a for a, b in zip(self.edges, self.edges[1:])):
            raise ValueError("edges must be strictly increasing")
        self.m, self.hbar = float(m), float(hbar)

    def solve(self, E):
        if not (E > self.V[0]):
            raise ValueError("E must be above the potential on the incident (left) side")
        m, hb, e = self.m, self.hbar, self.edges
        qs = [cmath.sqrt(2 * m * (E - v)) / hb for v in self.V]
        k, kout = qs[0].real, qs[-1]
        M = [[1, 0], [0, 1]]
        for j in range(1, len(e)):
            q, d = qs[j], e[j] - e[j - 1]
            c, s = cmath.cos(q * d), _sinc_d(q, d)
            A = [[c, s], [-q * q * s, c]]
            M = [[A[0][0] * M[0][0] + A[0][1] * M[1][0], A[0][0] * M[0][1] + A[0][1] * M[1][1]],
                 [A[1][0] * M[0][0] + A[1][1] * M[1][0], A[1][0] * M[0][1] + A[1][1] * M[1][1]]]
        ik, iq = 1j * k, 1j * kout
        num = M[1][0] + ik * M[1][1] - iq * M[0][0] + kout * k * M[0][1]
        den = iq * M[0][0] + kout * k * M[0][1] - M[1][0] + ik * M[1][1]
        r = num / den
        starts = [(1 + r, ik * (1 - r))]
        for j in range(1, len(e)):
            starts.append(_propagate(qs[j], e[j] - e[j - 1], *starts[-1]))
        # t straight from the matching conditions (det M = 1), not from the propagated state, whose growing and
        # decaying parts cancel under a barrier and would leave t accurate only to absolute round-off.
        t = 2 * ik / den
        T = (kout.real / k) * abs(t) ** 2 if E > self.V[-1] else 0.0
        return Solution(r, t, T, abs(r) ** 2, k, kout, e, self.V, qs, starts)


def barrier(V0, a, m=1.0, hbar=1.0):
    return Barrier(V0, a, m, hbar)


def well(V0, a, m=1.0, hbar=1.0):
    return Well(V0, a, m, hbar)


def step(V0, m=1.0, hbar=1.0):
    return Step(V0, m, hbar)


def piecewise(edges, V, m=1.0, hbar=1.0):
    return Piecewise(edges, V, m, hbar)
