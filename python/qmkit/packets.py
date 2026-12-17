"""The free Gaussian packet in closed form (spec/conventions.md, section 5)."""

import math

import numpy as np

from ._check import positive


class FreeGaussian:
    def __init__(self, sigma0, x0=0.0, k0=0.0, m=1.0, hbar=1.0):
        positive(sigma0=sigma0, m=m, hbar=hbar)
        self.sigma0, self.x0, self.k0 = float(sigma0), float(x0), float(k0)
        self.m, self.hbar = float(m), float(hbar)
        self.sigma_k = 1 / (2 * self.sigma0)

    def _scalar(self, x, f):
        arr = np.asarray(x, dtype=float)
        out = f(arr)
        return complex(out) if arr.ndim == 0 else out

    def psi(self, x, t=0.0):
        s0, x0, k0, m, hb = self.sigma0, self.x0, self.k0, self.m, self.hbar
        s2 = s0 * s0 + 1j * hb * t / (2 * m)
        pref = (2 * math.pi) ** -0.25 * math.sqrt(s0) / np.sqrt(s2)
        v = hb * k0 / m

        def f(x):
            return pref * np.exp(1j * k0 * (x - x0) - 1j * hb * k0 * k0 * t / (2 * m) - (x - x0 - v * t) ** 2 / (4 * s2))
        return self._scalar(x, f)

    def density(self, x, t=0.0):
        return np.abs(self.psi(x, t)) ** 2 if np.ndim(x) else abs(self.psi(x, t)) ** 2

    def phi(self, k, t=0.0):
        s0, x0, k0, m, hb = self.sigma0, self.x0, self.k0, self.m, self.hbar
        pref = (2 * s0 * s0 / math.pi) ** 0.25
        return self._scalar(k, lambda k: pref * np.exp(-s0 * s0 * (k - k0) ** 2 - 1j * k * x0 - 1j * hb * k * k * t / (2 * m)))

    def sigma(self, t=0.0):
        tau = self.hbar * t / (2 * self.m * self.sigma0**2)
        return self.sigma0 * math.sqrt(1 + tau * tau)

    def mean_x(self, t=0.0):
        return self.x0 + self.hbar * self.k0 * t / self.m


def free_gaussian(sigma0, x0=0.0, k0=0.0, m=1.0, hbar=1.0):
    return FreeGaussian(sigma0, x0, k0, m, hbar)
