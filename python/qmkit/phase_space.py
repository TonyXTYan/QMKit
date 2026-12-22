"""Wigner functions, and a damped oscillator cat state in closed form (spec/api.md, `phase_space`)."""

import math

import numpy as np

from ._check import positive


def wigner(psi, grid, p, hbar=1.0):
    """W(x_i, p_j) on the grid's points and the momenta `p`, shape (grid.n, len(p))."""
    if grid.kind != "periodic":
        raise ValueError("wigner needs a periodic grid")
    positive(hbar=hbar)
    psi = np.asarray(psi, dtype=complex)
    if psi.shape != (grid.n,):
        raise ValueError(f"expected {grid.n} values, got {psi.shape}")
    p = np.atleast_1d(np.asarray(p, dtype=float))
    if np.any(np.abs(p) > math.pi * hbar / (2 * grid.dx) * (1 + 1e-12)):
        raise ValueError("|p| must not exceed pi hbar / (2 dx)")
    n = grid.n
    out = np.empty((n, p.size))
    for i in range(n):
        reach = min(i, n - 1 - i)
        s = np.arange(-reach, reach + 1)
        pairs = np.conj(psi[i + s]) * psi[i - s]
        out[i] = (np.exp(2j * np.multiply.outer(p, s * grid.dx) / hbar) @ pairs).real
    return out * grid.dx / (math.pi * hbar)


class Cat:
    def __init__(self, alpha, phase=0.0, kappa=0.0, omega=1.0, m=1.0, hbar=1.0):
        positive(omega=omega, m=m, hbar=hbar)
        if not kappa >= 0:
            raise ValueError(f"kappa must not be negative, got {kappa}")
        self.alpha, self.phase, self.kappa = complex(alpha), float(phase), float(kappa)
        self.omega, self.m, self.hbar = float(omega), float(m), float(hbar)
        self.x0 = math.sqrt(hbar / (m * omega))
        self._c = math.exp(-2 * abs(self.alpha) ** 2) * math.cos(phase)
        if not 1 + self._c > 0:
            raise ValueError("an odd cat needs a non-zero alpha")

    def amplitude(self, t=0.0):
        return self.alpha * np.exp(complex(-self.kappa * t / 2, -self.omega * t))

    def coherence(self, t=0.0):
        return math.exp(2 * abs(self.alpha) ** 2 * math.expm1(-self.kappa * t))

    def wigner(self, x, p, t=0.0):
        xi = np.atleast_1d(np.asarray(x, dtype=float))[:, None] / self.x0
        eta = np.atleast_1d(np.asarray(p, dtype=float))[None, :] * self.x0 / self.hbar
        b = math.sqrt(2) * self.amplitude(t)
        lumps = (np.exp(-(xi - b.real) ** 2) * np.exp(-(eta - b.imag) ** 2)
                 + np.exp(-(xi + b.real) ** 2) * np.exp(-(eta + b.imag) ** 2))
        between = np.exp(-xi**2) * np.exp(-eta**2) * np.cos(self.phase + 2 * (eta * b.real - xi * b.imag))
        return (lumps + 2 * self.coherence(t) * between) / (2 * (1 + self._c) * math.pi * self.hbar)

    def density(self, x, t=0.0):
        xi = np.asarray(x, dtype=float) / self.x0
        b = math.sqrt(2) * self.amplitude(t)
        # The product of the two Gaussians' amplitudes, e^{−ξ²−ξ₀²}, is what the fringes ride on.
        f = (np.exp(-(xi - b.real) ** 2) + np.exp(-(xi + b.real) ** 2)
             + 2 * self.coherence(t) * np.exp(-xi**2 - b.real**2) * np.cos(self.phase - 2 * xi * b.imag))
        f = f / (2 * (1 + self._c) * math.sqrt(math.pi) * self.x0)
        return float(f) if np.ndim(x) == 0 else f

    def mean_n(self, t=0.0):
        return math.exp(-self.kappa * t) * abs(self.alpha) ** 2 * (1 - self._c) / (1 + self._c)

    def purity(self, t=0.0):
        s = math.exp(-2 * abs(self.amplitude(t)) ** 2)
        g = self.coherence(t) * complex(math.cos(self.phase), math.sin(self.phase))
        return (2 * ((1 + g * s) ** 2).real + 2 * abs(s + g) ** 2) / (4 * (1 + self._c) ** 2)


def cat(alpha, phase=0.0, kappa=0.0, omega=1.0, m=1.0, hbar=1.0):
    return Cat(alpha, phase, kappa, omega, m, hbar)
