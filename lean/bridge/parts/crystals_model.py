"""The definitions of Crystals, written out as they stand in Lean. See `../model.py`."""
import numpy as np


def waves(a, b, c, k0, K): return np.outer(K, K) - np.diag(K @ K - k0**2 * np.array([a, b, c]))


def lead(u, v, th): return np.cos(th)**2 * (u - v) + v


def extra(u, v, th, k0, x, y):
    s, c = np.sin(th), np.cos(th)
    return (np.sqrt((s * c * (u - v) * x)**2 - lead(u, v, th) * ((s**2 * (u - v) + v) * x**2 + v * y**2 - k0**2)) - s * c * (u - v) * x) / lead(u, v, th)


def third(a, b, c, k0, way, x, y):
    B = b * y**2 + c * x**2 + a * (y**2 + x**2) - k0**2 * a * (b + c)
    D = (y**2 + x**2) * (b * y**2 + c * x**2) - k0**2 * (b * (a + c) * y**2 + c * (a + b) * x**2) + k0**4 * a * b * c
    return np.sqrt((way * np.sqrt(B**2 - 4 * a * D) - B) / (2 * a))


def pure(f): return ((f @ f.T)**2).sum() / (f**2).sum()**2


def both_pass(a, b, V): return ((np.cos(a) * np.sin(b))**2 + (np.sin(a) * np.cos(b))**2 + 2 * V * np.cos(a) * np.sin(b) * np.sin(a) * np.cos(b)) / 2
