"""The definitions of Oscillator, HydrogenWaves, Harmonics, FiniteWell, Closed and SpinKernel, written out as they stand in Lean. See `../model.py`."""
import numpy as np

from model import *                                                              # noqa: F401,F403


class Oscillator:                                # Oscillator.lean
    def loop(xi, n):
        prev, cur = 0.0, 1.0
        for i in range(n):
            prev, cur = cur, np.sqrt(2 / (i + 1)) * xi * cur - np.sqrt(i / (i + 1)) * prev
        return prev, cur

    def psi(x0, n, x):
        return (np.pi * x0 * x0) ** -(1 / 4) * (Oscillator.loop(x / x0, n)[1] * np.exp(-(1 / 2) * (x / x0) * (x / x0)))

    def energy(hbar, omega, n):
        return hbar * omega * (n + 1 / 2)

    def xMatrix(x0, i, j):
        return x0 * np.sqrt(max(i, j) / 2) if abs(i - j) == 1 else 0.0


class Hydrogen:                                  # HydrogenWaves.lean
    def lead(n, rho, l):
        out = 1.0
        for j in range(l):
            out = out * rho / np.sqrt(n * n - (j + 1) * (j + 1))
        return out

    def climb(l, rho, start, q):
        prev, now = 0.0, start
        for p in range(q):
            prev, now = now, ((2 * p + 2 * l + 2 - rho) * now - (p + 2 * l + 1) * prev) / (p + 1)
        return prev, now

    def bohr(Z, m, k, hbar):
        return hbar * hbar / (m * k * Z)

    def energy(Z, k, a, n):
        return -k * Z / (2 * a * n * n)

    def radial(a, n, l, r):
        rho = 2 * r / (n * a)
        return np.sqrt((2 / (n * a)) ** 3 / 2) / n * (Hydrogen.climb(l, rho, Hydrogen.lead(n, rho, l), n - l - 1)[1] * np.exp(-rho / 2))


class Harmonics:                                 # Harmonics.lean
    def sine(c):
        return np.sqrt(np.maximum(1 - c * c, 0))

    def first(c, q):
        out = np.ones_like(c)
        for k in range(q):
            out = -out * Harmonics.sine(c) * np.sqrt((2 * (k + 1) + 1) / (2 * (k + 1)))
        return out

    def back(q, j):
        return np.sqrt((j**2 - q * q) / (4 * j**2 - 1) + 0.0)

    def loop(q, c, i):
        prev, now = 0.0, Harmonics.first(c, q)
        for p in range(i):
            j = q + p + 1
            prev, now = now, np.sqrt((4 * j * j - 1) / (j * j - q * q)) * (c * now - Harmonics.back(q, q + p) * prev)
        return prev, now

    def polar(l, m, c):
        now = Harmonics.loop(abs(m), c, l - abs(m))[1] / np.sqrt(4 * np.pi)
        return -now if m < 0 and abs(m) % 2 == 1 else now

    def positionMatrix(R, l1, m1, l, m):
        if abs(l1 - l) != 1 or 1 < abs(m1 - m):
            return [0, 0, 0]
        up = l1 == l + 1
        den = (2 * l + 1) * (2 * l + 3) if up else (2 * l - 1) * (2 * l + 1)
        if m1 == m:
            return [0, 0, R * np.sqrt(((l + 1) ** 2 - m * m if up else l * l - m * m) / den)]
        if m1 == m + 1:
            w = -np.sqrt((l + m + 1) * (l + m + 2) / den) if up else np.sqrt((l - m) * (l - m - 1) / den)
            return [R * w / 2, -R * w / 2 * 1j, 0]
        w = np.sqrt((l - m + 1) * (l - m + 2) / den) if up else -np.sqrt((l + m) * (l + m - 1) / den)
        return [R * w / 2, R * w / 2 * 1j, 0]

    def ball(l, m, u, phi):
        return Harmonics.polar(l, m, u) * np.exp(1j * m * phi)


class FiniteWell:                                # FiniteWell.lean
    def halve(f, s):
        mid = 0.5 * (s[0] + s[1])
        if mid <= s[0] or s[1] <= mid:
            return s
        return (mid, s[1]) if f(mid) < 0 else (s[0], mid)

    def bisect(f, lo, hi, k):
        s = (lo, hi)
        for _ in range(k):
            s = FiniteWell.halve(f, s)
        return 0.5 * (s[0] + s[1])

    def even(g0, g):
        return np.tan(g) - np.sqrt(max(g0 * g0 / (g * g) - 1, 0))

    def odd(g0, g):
        return -1 / np.tan(g) - np.sqrt(max(g0 * g0 / (g * g) - 1, 0))

    def side(g0, q):
        return lambda g: (FiniteWell.even if q % 2 == 0 else FiniteWell.odd)(g0, g)

    def low(q):
        return (q // 2) * np.pi if q % 2 == 0 else (q // 2) * np.pi + np.pi / 2

    def high(g0, q):
        return min((q // 2) * np.pi + np.pi / 2, g0) if q % 2 == 0 else min(((q // 2) + 1) * np.pi, g0)

    def count(g0):
        return sum(1 + (j * np.pi + np.pi / 2 < g0) for j in range(int(np.ceil(g0 / np.pi))))

    def gamma0(V0, a, m, hbar):
        return a * np.sqrt(2 * m * V0) / hbar

    def energy(V0, a, m, hbar, g):
        return (hbar * (g / a)) ** 2 / (2 * m) - V0

    def kappa(V0, a, m, hbar, g):
        return np.sqrt(max(-2 * m * FiniteWell.energy(V0, a, m, hbar, g), 0)) / hbar

    def psi(a, q, l, kap, x):
        fade = np.exp(-kap * (np.abs(x) - a))
        if q % 2 == 0:
            return 1 / np.sqrt(a + np.sin(2 * l * a) / (2 * l) + np.cos(l * a) ** 2 / kap) * np.where(np.abs(x) < a, np.cos(l * x), np.cos(l * a) * fade)
        return 1 / np.sqrt(a - np.sin(2 * l * a) / (2 * l) + np.sin(l * a) ** 2 / kap) * np.where(np.abs(x) < a, np.sin(l * x), np.sign(x) * np.sin(l * a) * fade)


class Closed:                                    # Closed.lean
    def s2(s0, m, hb, t):
        return s0 * s0 + 1j * hb * t / (2 * m)

    def packet(s0, x0, k0, m, hb, t, x):
        s2 = Closed.s2(s0, m, hb, t)
        return ((2 * np.pi) ** -(1 / 4) * np.sqrt(s0)) / s2 ** (1 / 2) * np.exp(1j * k0 * (x - x0) - 1j * hb * k0 * k0 * t / (2 * m) - (x - x0 - hb * k0 / m * t) ** 2 / (4 * s2))

    def packetPhi(s0, x0, k0, m, hb, t, k):
        return (2 * s0 * s0 / np.pi) ** (1 / 4) * np.exp(-s0 * s0 * (k - k0) ** 2 - 1j * k * x0 - 1j * hb * k * k * t / (2 * m))

    def sigma(s0, m, hb, t):
        return s0 * np.sqrt(1 + hb * t / (2 * m * s0**2) * (hb * t / (2 * m * s0**2)))

    def meanX(x0, k0, m, hb, t):
        return x0 + hb * k0 * t / m

    def box(a, x):
        return np.where(np.abs(x) < a, 1 / np.sqrt(2 * a), 0.0)

    def boxPhi(a, k):
        return np.sqrt(a / np.pi) * np.array([1 - v * a * (v * a) / 6 if abs(v * a) < 1e-6 else np.sin(v * a) / (v * a) for v in np.atleast_1d(k)])

    def seriesCoeff(a, n, L):
        return np.sqrt(2 * np.pi / L) * Closed.boxPhi(a, 2 * np.pi * n / L)[0]

    def normalised(c):
        return c / np.sqrt(np.sum(np.abs(c) ** 2))

    def psi(phi, E, hb, c, t, x):
        """`phi[i]` is a function of x."""
        return sum(c[i] * phi[i](x) * np.exp(-1j * E[i] * t / hb) for i in range(len(c)) if c[i] != 0)

    def psiMap(phi, E, hb, c, t, x):
        return sum((np.exp(-1j * (t * E[i]) / hb) * c[i]) * phi[i](x) for i in range(len(c)) if c[i] != 0)

    def meanEnergy(E, c):
        return np.sum(np.abs(c) ** 2 * E)

    def deltaEnergy(E, c):
        return np.sqrt(max(np.sum(np.abs(c) ** 2 * (E - Closed.meanEnergy(E, c)) ** 2), 0))

    def meanPlace(E, hb, X, c, t):
        n = range(len(c))
        return sum(np.conj(c[i]) * c[j] * X(i, j) * np.exp(1j * (E[i] - E[j]) * t / hb) for i in n for j in n if c[i] != 0 and c[j] != 0).real

    def beatPeriod(E, hb, i, j):
        return 2 * np.pi * hb / abs(E[i] - E[j])


class SpinKernel:                                # SpinKernel.lean
    def down(n, i):
        return (n - i) * (i + 1)

    def back(n, i):
        return i * (n - i + 1)

    def share(n, k):
        out = 1.0
        for p in range(k):
            out *= np.sqrt((n - p) / (n + p + 2))
        return out

    def fromTop(n, k, i):
        before, t = 0.0, SpinKernel.share(n, k) * np.sqrt((2 * k + 1) / (n + 1))
        for p in range(i):
            before, t = t, ((SpinKernel.down(n, p) + SpinKernel.back(n, p) - k * (k + 1)) * t - SpinKernel.back(n, p) * before) / SpinKernel.down(n, p)
        return t

    def multipole(n, k, i):
        return SpinKernel.fromTop(n, k, i) if i <= n // 2 else (-1) ** k * SpinKernel.fromTop(n, k, n - i)

    def kernel(n, s, i):
        return sum(SpinKernel.multipole(n, k, i) * (np.sqrt((2 * k + 1) / (n + 1)) * SpinKernel.share(n, k) ** -s) for k in range(n + 1))
