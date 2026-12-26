"""The definitions of Statistics, FermiTrap, TrapLine and Mixture, written out as they stand in Lean. See `../model.py`."""
import math

import numpy as np

X, W = np.polynomial.legendre.leggauss(80)


# --- Statistics.lean and FermiTrap.lean ---------------------------------------------------------------------------------------------------
def fermi(x): return 1 / (np.exp(x) + 1)


def f(s, u):
    """`f2_is` to `f4_is` with the sums over the energies done first: the share of energies x at which s of them add up to x is x^(s-1)/(s-1)!."""
    ends = [0, *(max(u, 0) + np.array([-20, -8, -3, 0, 3, 8, 20, 45]))]
    ends = [e for e in ends if e >= 0]
    return sum((b - a) / 2 * np.sum(W * y ** (s - 1) * fermi(y - u)) for a, b in zip(ends, ends[1:]) for y in [(a + b) / 2 + (b - a) / 2 * X]) / math.factorial(s - 1)


def level(t):
    """The x of `level_root`, by halving between the two ends that it names."""
    if t == 0:
        return 1.0
    lo, hi = -t * np.log(6 * t**3), 1.0
    for _ in range(60):
        x = (lo + hi) / 2
        lo, hi = (x, hi) if 6 * t**3 * f(3, x / t) < 1 else (lo, x)
    return (lo + hi) / 2


def energy(t, x): return 18 * t**4 * f(4, x / t) if t else .75


def column(N, a, b, t, x, p, q):
    r2 = (p / a) ** 2 + (q / b) ** 2
    return 2 * t**2 * (3 * N / (np.pi * a * b)) * f(2, (x - r2) / t) if t else 3 * N / (np.pi * a * b) * max(1 - r2, 0) ** 2


# --- TrapLine.lean ------------------------------------------------------------------------------------------------------------------------
def draw(q, k, u): return int(np.floor(np.log(1 - u) / (k * np.log(q))))


def climbed(c):
    """`climb` of TrapLine: the list whose i-th step up is c[i], lowest first."""
    return np.cumsum(c)


def raised(g): return g + np.arange(len(g))


def fillings(n, q, levels, apart):
    """The mean number in each level over all lists of `sum_bosons` or `sum_fermions` below a level where nothing is left."""
    held, all_ = np.zeros(levels), 0.0

    def go(start, left, taken, e):
        nonlocal all_
        if not left:
            w = q**e
            all_ += w
            for i in taken:
                held[i] += w
            return
        for i in range(start, levels):
            go(i + apart, left - 1, [*taken, i], e + i)
    go(0, n, [], 0)
    return held / all_


# --- Mixture.lean -------------------------------------------------------------------------------------------------------------------------
def mixes(b, c): return 2 * b / (3 * c * c)
def climb(q, top): return top * (1 / 2 - np.sin(np.arcsin(1 - 2 * (3 * q / top**2)) / 3))
def cost(b, c, f_, s, k, n): return 3 / 5 * k**5 + b * n * n / 2 + c * k**3 * n - f_ * k**3 - s * n
def spins(c): return 2 / (3 * abs(c))
