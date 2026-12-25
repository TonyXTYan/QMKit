"""Infinite and finite square wells (spec/api.md, `wells`)."""

import math

import numpy as np

from ._check import positive, positive_int
from ._recurrence import tame, whole

_PI = math.pi


def _vectorise(f, x):
    arr = np.asarray(x, dtype=float)
    out = f(arr)
    return float(out) if arr.ndim == 0 else out


class InfiniteWell:
    """V = 0 on 0 < x < L, infinite outside."""

    n_min = 1

    def __init__(self, L, m=1.0, hbar=1.0):
        positive(L=L, m=m, hbar=hbar)
        self.L, self.m, self.hbar = float(L), float(m), float(hbar)

    def k(self, n):
        positive_int(n=n)
        return n * _PI / self.L

    def energy(self, n):
        return (self.hbar * self.k(n)) ** 2 / (2 * self.m)

    def psi(self, n, x):
        kn, L = self.k(n), self.L
        return _vectorise(lambda a: np.where((a > 0) & (a < L), math.sqrt(2 / L) * np.sin(kn * a), 0.0), x)

    def mean_x(self, n):
        positive_int(n=n)
        return self.L / 2

    def sigma_x(self, n):
        positive_int(n=n)
        return self.L * math.sqrt(1 / 12 - 1 / (2 * (n * _PI) ** 2))

    def sigma_p(self, n):
        return self.hbar * self.k(n)

    def x_matrix(self, i, j):
        positive_int(i=i, j=j)
        if i == j:
            return self.L / 2
        if (i + j) % 2 == 0:
            return 0.0
        return -8 * self.L * i * j / (_PI**2 * (i * i - j * j) ** 2)


class FiniteWell:
    """V = −V0 on −a < x < a, 0 outside; bound states have −V0 < E < 0."""

    n_min = 1

    def __init__(self, V0, a, m=1.0, hbar=1.0):
        positive(V0=V0, a=a, m=m, hbar=hbar)
        self.V0, self.a, self.m, self.hbar = float(V0), float(a), float(m), float(hbar)
        self.gamma0 = self.a * math.sqrt(2 * self.m * self.V0) / self.hbar
        self._states = self._solve()
        self.count = len(self._states)

    def _solve(self):
        g0 = self.gamma0

        def even(g):
            return math.tan(g) - math.sqrt(max(g0 * g0 / (g * g) - 1, 0.0))

        def odd(g):
            return -1 / math.tan(g) - math.sqrt(max(g0 * g0 / (g * g) - 1, 0.0))

        gammas = []
        j = 0
        while j * _PI < g0:
            gammas.append((_bisect(even, j * _PI, min(j * _PI + _PI / 2, g0)), "even"))
            if j * _PI + _PI / 2 < g0:
                gammas.append((_bisect(odd, j * _PI + _PI / 2, min((j + 1) * _PI, g0)), "odd"))
            j += 1
        states = []
        for n, (g, parity) in enumerate(sorted(gammas), 1):
            l = g / self.a
            E = (self.hbar * l) ** 2 / (2 * self.m) - self.V0
            kappa = math.sqrt(max(-2 * self.m * E, 0.0)) / self.hbar
            if kappa < l:
                # Near the top of the well E is what is left of two numbers that nearly cancel. The slope at the wall says it to all digits.
                kappa = abs(l * math.tan(g)) if parity == "even" else abs(l / math.tan(g))
                E = -(self.hbar * kappa) ** 2 / (2 * self.m)
            states.append({"n": n, "parity": parity, "E": E, "gamma": g, "l": l, "kappa": kappa})
        return states

    def bound_states(self):
        return [dict(s) for s in self._states]

    def _state(self, n):
        positive_int(n=n)
        if n > self.count:
            raise ValueError(f"the well has {self.count} bound states, asked for n={n}")
        return self._states[n - 1]

    def energy(self, n):
        return self._state(n)["E"]

    def psi(self, n, x):
        s = self._state(n)
        a, l, kap = self.a, s["l"], s["kappa"]
        if s["parity"] == "even":
            norm = 1 / math.sqrt(a + math.sin(2 * l * a) / (2 * l) + math.cos(l * a) ** 2 / kap)
            edge = math.cos(l * a)
            return _vectorise(lambda x: norm * np.where(
                np.abs(x) < a, np.cos(l * x), edge * np.exp(-kap * (np.abs(x) - a))), x)
        norm = 1 / math.sqrt(a - math.sin(2 * l * a) / (2 * l) + math.sin(l * a) ** 2 / kap)
        edge = math.sin(l * a)
        return _vectorise(lambda x: norm * np.where(
            np.abs(x) < a, np.sin(l * x), np.sign(x) * edge * np.exp(-kap * (np.abs(x) - a))), x)


class Harmonic:
    """V = ½mω²x². States count from n = 0."""

    n_min = 0

    def __init__(self, omega, m=1.0, hbar=1.0):
        positive(omega=omega, m=m, hbar=hbar)
        self.omega, self.m, self.hbar = float(omega), float(m), float(hbar)
        self.x0 = math.sqrt(self.hbar / (self.m * self.omega))

    def energy(self, n):
        _nonneg_int(n=n)
        return self.hbar * self.omega * (n + 0.5)

    def psi(self, n, x):
        _nonneg_int(n=n)

        def f(x):
            xi = x / self.x0
            prev, cur, power = np.zeros_like(xi), np.ones_like(xi), -0.5 * xi * xi
            for j in range(1, int(n) + 1):
                prev, cur, power = tame(cur, math.sqrt(2 / j) * xi * cur - math.sqrt((j - 1) / j) * prev, power)
            return (math.pi * self.x0 * self.x0) ** -0.25 * whole(cur, power)
        return _vectorise(f, x)

    def mean_x(self, n):
        _nonneg_int(n=n)
        return 0.0

    def sigma_x(self, n):
        _nonneg_int(n=n)
        return self.x0 * math.sqrt(n + 0.5)

    def sigma_p(self, n):
        _nonneg_int(n=n)
        return self.hbar / self.x0 * math.sqrt(n + 0.5)

    def x_matrix(self, i, j):
        _nonneg_int(i=i, j=j)
        return self.x0 * math.sqrt(max(i, j) / 2) if abs(i - j) == 1 else 0.0


def _nonneg_int(**kw):
    for name, v in kw.items():
        if int(v) != v or v < 0:
            raise ValueError(f"{name} must be a non-negative integer, got {v!r}")


def _bisect(f, lo, hi):
    """Root of an increasing function on (lo, hi), f(lo) < 0 < f(hi), to the last bit."""
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if mid <= lo or mid >= hi:
            break
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def infinite(L, m=1.0, hbar=1.0):
    return InfiniteWell(L, m, hbar)


def finite(V0, a, m=1.0, hbar=1.0):
    return FiniteWell(V0, a, m, hbar)


def harmonic(omega, m=1.0, hbar=1.0):
    return Harmonic(omega, m, hbar)
