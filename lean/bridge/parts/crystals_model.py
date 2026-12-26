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


def extra_fall(u, v, th, k0, x, y):
    A = lead(u, v, th); t = u * v * x**2 + A * v * y**2; r = np.sqrt(A) * k0
    return (t / (r + np.sqrt(r**2 - t)) + np.sin(th) * np.cos(th) * (u - v) * x) / A


def third_fall(a, b, c, k0, way, x, y):
    g, F, G, z = k0**2 * a * (c - b), (a - b) * y**2, (a - c) * x**2, third(a, b, c, k0, way, 0, 0)
    more = 2 * g * (F - G) - (F + G)**2
    w = way / (2 * a) * more / (g + np.sqrt(g**2 - more)) + (a + b) / (2 * a) * y**2 + (a + c) / (2 * a) * x**2
    return w / (z + np.sqrt(z**2 - w))


def pure(f): return ((f @ f.T)**2).sum() / (f**2).sum()**2


def both_pass(a, b, V): return ((np.cos(a) * np.sin(b))**2 + (np.sin(a) * np.cos(b))**2 + 2 * V * np.cos(a) * np.sin(b) * np.sin(a) * np.cos(b)) / 2
