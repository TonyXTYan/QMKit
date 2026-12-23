"""Uniform 1D grids with measure-aware transforms (spec/conventions.md, sections 2 and 3)."""

import math

import numpy as np

from ._check import positive, positive_int

_SQRT_2PI = math.sqrt(2 * math.pi)


class Grid:
    """Build with `Grid.periodic` or `Grid.dirichlet`."""

    def __init__(self, kind, n, dx, x):
        self.kind, self.n, self.dx, self.x = kind, n, dx, x
        if kind == "periodic":
            self.length = n * dx
            self.dk = 2 * math.pi / self.length
            self.k = (np.arange(n) - n // 2) * self.dk
            self._phase = np.exp(-1j * self.k * x[0])
        self.x.flags.writeable = False

    @classmethod
    def periodic(cls, n, length, center=0.0):
        positive_int(n=n)
        positive(length=length)
        dx = length / n
        return cls("periodic", int(n), dx, center - length / 2 + dx * np.arange(n))

    @classmethod
    def dirichlet(cls, n, x_min, x_max):
        positive_int(n=n)
        positive(width=x_max - x_min)
        dx = (x_max - x_min) / (n + 1)
        g = cls("dirichlet", int(n), dx, x_min + dx * np.arange(1, n + 1))
        g.x_min, g.x_max = float(x_min), float(x_max)
        return g

    def _periodic_only(self):
        if self.kind != "periodic":
            raise ValueError("transforms need a periodic grid")

    def to_k(self, psi):
        """φ(k_m) = (dx/√2π) Σ_j ψ_j e^{−ik_m x_j}, on the ascending axis `self.k`."""
        self._periodic_only()
        return np.fft.fftshift(np.fft.fft(np.asarray(psi, dtype=complex))) * self._phase * (self.dx / _SQRT_2PI)

    def from_k(self, phi):
        """Inverse of `to_k`: ψ_j = (dk/√2π) Σ_m φ_m e^{ik_m x_j}."""
        self._periodic_only()
        return np.fft.ifft(np.fft.ifftshift(np.asarray(phi, dtype=complex) / self._phase)) * (
            self.n * self.dk / _SQRT_2PI)

    def coverage(self, a, b):
        """The indicator function of [a, b], sampled so that sums against it are ∫_a^b to third order in dx."""
        positive(width=b - a)

        def ramp(u):
            u = np.clip(u, -1.0, 1.0)
            return np.where(u < 0, 0.5 * (1 + u) ** 2, 1 - 0.5 * (1 - u) ** 2)

        def hat(s):
            return ramp((b - self.x) / self.dx - s) - ramp((a - self.x) / self.dx - s)

        # Hat-function weights are exact for linear integrands; the second difference removes their next error, in dx².
        return (14 * hat(0) - hat(-1) - hat(1)) / 12

    def integrate(self, f):
        f = np.asarray(f)
        if f.shape != (self.n,):
            raise ValueError(f"expected an array of shape {(self.n,)}, got {f.shape}")
        return np.sum(f) * self.dx

    def norm(self, psi):
        return math.sqrt(float(np.sum(np.abs(psi) ** 2)) * self.dx)

    def normalize(self, psi):
        nrm = self.norm(psi)
        if nrm == 0:
            raise ValueError("cannot normalise a zero wavefunction")
        return np.asarray(psi) / nrm

    def overlap(self, a, b):
        return complex(np.sum(np.conj(a) * b) * self.dx)

    @staticmethod
    def _moments(axis, density, step):
        total = float(np.sum(density)) * step
        if total == 0:
            raise ValueError("zero density")
        mean = float(np.sum(axis * density)) * step / total
        var = float(np.sum((axis - mean) ** 2 * density)) * step / total
        return {"norm": math.sqrt(total), "mean": mean, "sigma": math.sqrt(max(var, 0.0))}

    def moments(self, psi):
        return self._moments(self.x, np.abs(psi) ** 2, self.dx)

    def moments_k(self, phi):
        self._periodic_only()
        return self._moments(self.k, np.abs(phi) ** 2, self.dk)

    def __repr__(self):
        return f"Grid.{self.kind}(n={self.n}, dx={self.dx:g})"
