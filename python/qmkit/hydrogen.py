"""Hydrogen-like bound states (spec/api.md, `hydrogen`)."""

import math

import numpy as np

from ._check import positive
from ._recurrence import tame, whole


def _numbers(n, l, m=0):
    if any(isinstance(v, bool) or int(v) != v for v in (n, l, m)) or n < 1 or not 0 <= l < n or abs(m) > l:
        raise ValueError(f"need n >= 1, 0 <= l < n and |m| <= l, got {n}, {l}, {m}")
    return int(n), int(l), int(m)


class Hydrogen:
    def __init__(self, Z=1.0, m=1.0, k=1.0, hbar=1.0):
        positive(Z=Z, m=m, k=k, hbar=hbar)
        self.Z, self.m, self.k, self.hbar = float(Z), float(m), float(k), float(hbar)
        self.a = hbar * hbar / (m * k * Z)

    def energy(self, n):
        n, _, _ = _numbers(n, 0)
        return -self.k * self.Z / (2 * self.a * n * n)

    def radial(self, n, l, r):
        n, l, _ = _numbers(n, l)
        rho = 2 * np.asarray(r, dtype=float) / (n * self.a)
        prev, now, power = np.zeros_like(rho), np.ones_like(rho), -rho / 2
        # rho^l √(n(n−l−1)!/(n+l)!), a factor at a time.
        for j in range(1, l + 1):
            prev, now, power = tame(prev, now * rho / math.sqrt(n * n - j * j), power)
        # Times the associated Laguerre polynomial L_q^{2l+1}, by its recurrence in q.
        for q in range(n - l - 1):
            prev, now, power = tame(now, ((2 * q + 2 * l + 2 - rho) * now - (q + 2 * l + 1) * prev) / (q + 1), power)
        out = math.sqrt((2 / (n * self.a)) ** 3 / 2) / n * whole(now, power)
        return float(out) if np.ndim(r) == 0 else out

    def polar(self, l, m, u):
        _, l, m = _numbers(l + 1, l, m)
        c = np.asarray(u, dtype=float)
        s = np.sqrt(np.maximum(1 - c * c, 0))
        q = abs(m)
        prev, now, power = np.zeros_like(c), np.ones_like(c), np.zeros_like(c)
        for j in range(1, q + 1):
            prev, now, power = tame(prev, -now * s * math.sqrt((2 * j + 1) / (2 * j)), power)
        for j in range(q + 1, l + 1):
            back = math.sqrt(((j - 1) ** 2 - q * q) / (4 * (j - 1) ** 2 - 1))
            prev, now, power = tame(now, math.sqrt((4 * j * j - 1) / (j * j - q * q)) * (c * now - back * prev), power)
        now = whole(now, power) / math.sqrt(4 * math.pi)
        if m < 0 and q % 2:
            now = -now
        return float(now) if np.ndim(u) == 0 else now

    def psi(self, state, x, y, z):
        n, l, m = _numbers(*state)
        x, y, z = np.broadcast_arrays(*(np.asarray(v, dtype=float) for v in (x, y, z)))
        r = np.sqrt(x * x + y * y + z * z)
        u = np.divide(z, r, out=np.ones_like(r), where=r > 0)
        out = self.radial(n, l, r) * self.polar(l, m, u) * np.exp(1j * m * np.arctan2(y, x))
        return complex(out) if out.ndim == 0 else out

    def mean_r(self, n, l):
        n, l, _ = _numbers(n, l)
        return self.a * (3 * n * n - l * (l + 1)) / 2

    def r_matrix(self, n1, l1, n2, l2):
        n1, l1, _ = _numbers(n1, l1)
        n2, l2, _ = _numbers(n2, l2)
        n = max(n1, n2)
        # In ln r the product swings with up to n1 + n2, and the points have to be closer than one swing. Here at least three fall into each.
        per = max(64, n)
        first, last = -10 * per, math.ceil(per * math.log(n * (4 * n + 80)))
        r = self.a * np.exp(np.arange(first, last + 1) / per)
        return float(np.sum(self.radial(n1, l1, r) * self.radial(n2, l2, r) * r**4) / per)

    def position_matrix(self, s1, s2):
        n1, l1, m1 = _numbers(*s1)
        n2, l, m = _numbers(*s2)
        if abs(l1 - l) != 1 or abs(m1 - m) > 1:
            return (0j, 0j, 0j)
        up = l1 == l + 1
        den = (2 * l + 1) * (2 * l + 3) if up else (2 * l - 1) * (2 * l + 1)
        R = self.r_matrix(n1, l1, n2, l)
        if m1 == m:
            top = (l + 1) ** 2 - m * m if up else l * l - m * m
            return (0j, 0j, complex(R * math.sqrt(top / den)))
        if m1 == m + 1:   # from (x + iy)/r
            w = -math.sqrt((l + m + 1) * (l + m + 2) / den) if up else math.sqrt((l - m) * (l - m - 1) / den)
            return (complex(R * w / 2), complex(0, -R * w / 2), 0j)
        w = math.sqrt((l - m + 1) * (l - m + 2) / den) if up else -math.sqrt((l + m) * (l + m - 1) / den)
        return (complex(R * w / 2), complex(0, R * w / 2), 0j)


def hydrogen(Z=1.0, m=1.0, k=1.0, hbar=1.0):
    return Hydrogen(Z, m, k, hbar)
