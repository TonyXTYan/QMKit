"""The definitions of Galaxy.lean, written out as they stand in Lean. See `../model.py`."""
import numpy as np

GN = 1.3271244e20 / 3.0856775814913673e19 / 1e6  # kpc (km/s)^2 for each solar mass
KPC = 3.0856775814913673e19


def fading(x): return (1 + x) * np.exp(-x)


def faded(r, m, shells, G=GN):
    """`faded_le` with its sum: shells as (mass, radius)."""
    inner = sum(M * np.sinh(m * s) / (m * s) for M, s in shells if s < r)
    outer = sum(M * np.exp(-m * s) / (m * s) for M, s in shells if s > r)
    x = m * r
    return G / r * (fading(x) * inner - (x * np.cosh(x) - np.sinh(x)) * outer)


def mean(r, s, m, n=4000):
    """mean_yukawa's left side, by the midpoint rule: the potential of a shell."""
    u = -1 + (np.arange(n) + .5) * 2 / n
    d = np.sqrt(r * r + s * s - 2 * r * s * u)
    return np.mean(np.exp(-m * d) / d)


def cusp(x): return np.log1p(x) - x / (1 + x)


def part(n, u):
    return np.arctan(u) if n == 0 else u * (1 / (1 + u * u))**n / (2 * n) + (2 * n - 1) / (2 * n) * part(n - 1, u)


def lump(u): return part(6, u) - part(7, u)


def boost(a, m, M): return 1 + a * (1 - m / M)


def rolled(x): return np.cosh(x / 2) / np.sinh(x / 2) + x / 2 / np.sinh(x / 2)**2


def mond(g, a): return g / (1 - np.exp(-np.sqrt(g / a)))
