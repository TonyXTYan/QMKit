"""Fourier pairs for the course (spec/api.md, `fourier`)."""

import math

import numpy as np

from ._check import positive


class Box:
    """ψ = 1/√(2a) on −a < x < a."""

    def __init__(self, a):
        positive(a=a)
        self.a = float(a)

    def psi(self, x):
        arr = np.asarray(x, dtype=float)
        out = np.where(np.abs(arr) < self.a, 1 / math.sqrt(2 * self.a), 0.0)
        return float(out) if arr.ndim == 0 else out

    def phi(self, k):
        a = self.a
        arr = np.asarray(k, dtype=float)
        z = arr * a
        small = np.abs(z) < 1e-6
        safe = np.where(small, 1.0, z)
        out = math.sqrt(a / math.pi) * np.where(small, 1 - z * z / 6, np.sin(safe) / safe)
        return float(out) if arr.ndim == 0 else out

    def series_coeff(self, n, L):
        if L < 2 * self.a:
            raise ValueError("the period L must cover the box, L >= 2a")
        if int(n) != n:
            raise ValueError("n must be an integer")
        return math.sqrt(2 * math.pi / L) * self.phi(2 * math.pi * n / L)


def box(a):
    return Box(a)
