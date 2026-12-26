"""The definitions of Field, written out as they stand in Lean. See `../model.py`."""
import numpy as np

from model import *                                                              # noqa: F401,F403


class Scalar:
    def __init__(self, m, c, hbar):
        self.m, self.c, self.hbar = m, c, hbar
        self.gap = m * c**2 / hbar

    def freq(self, k):
        return np.sqrt((self.c * k) ** 2 + self.gap**2)

    def speed(self, k):
        return self.c**2 * k / self.freq(k)

    def root(self, w):
        return np.sqrt(self.hbar / 2 / w)


def over(w, t):
    return t if w == 0 else np.sin(w * t) / w


def turn(w, a, b, t):
    return a * np.cos(w * t) + b * over(w, t)


def push(w, a, b, t):
    return b * np.cos(w * t) - a * (w * np.sin(w * t))


def field(f, g, a, b, t):
    """`field` and `rate` at the points of the grid, with the measure of `evolve_eq`."""
    waves = np.exp(1j * np.outer(g.x, g.k)) * g.dk / np.sqrt(2 * np.pi)
    w = f.freq(g.k)
    return waves @ [turn(*q, t) for q in zip(w, a, b)], waves @ [push(*q, t) for q in zip(w, a, b)]


def fromK(g, a):
    """`Sums.fromK_eq`."""
    return g.dk / np.sqrt(2 * np.pi) * np.exp(1j * np.outer(g.x, g.k)) @ a


def density(f, g, phi, pi):
    """The summand on the left of `energy_whole`."""
    slope = fromK(g, 1j * g.k * g.toK(phi))
    return (abs(pi) ** 2 + f.c**2 * abs(slope) ** 2 + f.gap**2 * abs(phi) ** 2) / 2


def alike(f, g):
    """The right side of `correlation_eq`. A massless field's wave at k = 0 has the root 0, as one that is left out."""
    r = np.array([f.root(w) if w > 0 else 0 for w in f.freq(g.k)])
    return np.array([np.sum(r**2 * np.exp(1j * g.k * g.dx * d)) / g.L for d in range(g.n)])


def share(f, g, z):
    """What `sample` makes of the numbers `z`: `share` summed over them."""
    r = np.array([f.root(w) if w > 0 else 0 for w in f.freq(g.k)])
    M = np.exp(1j * np.outer(g.x, g.k)) * r @ np.exp(-1j * np.outer(g.k, g.x)) / (g.n * np.sqrt(g.dx))
    return M @ z


def atRest(f, g):
    return f.hbar / 2 * np.sum(f.freq(g.k))
