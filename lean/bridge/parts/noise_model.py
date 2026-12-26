"""The definitions of Noise, NoiseRuns and NoiseCloud, written out as they stand in Lean. See `../model.py`."""
import numpy as np


# --- Noise.lean


def fades(rate, rest, q, t): return rest + np.exp(-rate * t) * (q - rest)


def dephased(r, rate, axis, t): return np.array([v if k == axis else fades(rate, 0, v, t) for k, v in enumerate(r)])


def depolarised(r, rate, t): return fades(rate, 0, np.array(r), t)


def damped(r, rate, w, t): return np.array([fades(rate / 2, 0, r[0], t), fades(rate / 2, 0, r[1], t), fades(rate, 1 - 2 * w, r[2], t)])


def leak(r, lost, w, u, v):
    """Which of the four of `leak_whole` it is goes by two numbers from 0 to 1."""
    x, y, z = r
    zero, one, k = (1 + z) / 2, (1 - z) / 2, np.sqrt(1 - lost)
    if u < (1 - w) * lost * one: return np.array([0, 0, 1.])
    if u > 1 - w * lost * zero: return np.array([0, 0, -1.])
    cold, hot = (1 - w) * (1 - lost * one), w * (1 - lost * zero)
    if v * (cold + hot) < cold: return np.array([x * k, y * k, zero - one * (1 - lost)]) / (1 - lost * one)
    return np.array([x * k, y * k, zero * (1 - lost) - one]) / (1 - lost * zero)


# --- NoiseRuns.lean


def turn(u, r, c, s): return r * c + np.cross(u, r) * s + u * (u @ r * (1 - c))            # turn_eq


def shrink(v): return (1 + 2 * (1 - v) * np.exp(-v / 2)) / 3


def newton(a, v): return v + (shrink(v) - np.exp(-a)) / (np.exp(-v / 2) * (1 - v / 3))


def shake(a):                                                                               # four_steps
    v = a
    for _ in range(4): v = newton(a, v)
    return v


# --- NoiseCloud.lean


def thick(n, q): return np.where(q > 0, np.sqrt(np.maximum(q, 0))**(2 * n + 1), 0)


def share(g, h, x, y):                                                                      # seen_through
    p, q, r = g @ g, g @ h, h @ h
    return (r * x**2 - 2 * q * x * y + p * y**2) / (p * r - q**2)
