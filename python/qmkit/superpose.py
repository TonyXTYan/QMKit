"""Superpositions of energy eigenstates (spec/api.md, `superpose`)."""

import math

import numpy as np


class Superposition:
    def __init__(self, basis, coeffs, normalize=True):
        c = np.asarray(coeffs, dtype=complex).ravel()
        total = float(np.sum(np.abs(c) ** 2))
        if c.size == 0 or total == 0:
            raise ValueError("need at least one non-zero coefficient")
        self.basis = basis
        self.coeffs = c / math.sqrt(total) if normalize else c
        self.probabilities = np.abs(self.coeffs) ** 2
        self.n_min = getattr(basis, "n_min", 1)
        self.energies = np.array([basis.energy(n) for n in range(self.n_min, self.n_min + c.size)])
        self.mean_energy = float(np.sum(self.probabilities * self.energies))
        self.delta_energy = math.sqrt(max(float(np.sum(self.probabilities * (self.energies - self.mean_energy) ** 2)), 0.0))

    def psi(self, x, t=0.0):
        arr = np.asarray(x, dtype=float)
        out = np.zeros(arr.shape, dtype=complex)
        for n, (cn, En) in enumerate(zip(self.coeffs, self.energies), self.n_min):
            if cn != 0:
                out = out + cn * np.asarray(self.basis.psi(n, arr)) * np.exp(-1j * En * t / self.basis.hbar)
        return complex(out) if arr.ndim == 0 else out

    def density(self, x, t=0.0):
        return np.abs(self.psi(x, t)) ** 2 if np.ndim(x) else abs(self.psi(x, t)) ** 2

    def psi_map(self, x, t):
        """Ψ(x_i, t_r) as an array of shape (len(t), len(x)), one row per time."""
        x, t = np.asarray(x, dtype=float), np.asarray(t, dtype=float)
        keep = [i for i, c in enumerate(self.coeffs) if c != 0]
        states = np.array([self.basis.psi(i + self.n_min, x) for i in keep])
        phases = np.exp(-1j * np.multiply.outer(t, self.energies[keep]) / self.basis.hbar)
        return (phases * self.coeffs[keep]) @ states

    def mean_x(self, t=0.0):
        if not hasattr(self.basis, "x_matrix"):
            raise ValueError("mean_x needs a basis with x_matrix")
        c, E, hb = self.coeffs, self.energies, self.basis.hbar
        total = 0j
        for i in range(c.size):
            for j in range(c.size):
                if c[i] != 0 and c[j] != 0:
                    total += np.conj(c[i]) * c[j] * self.basis.x_matrix(i + self.n_min, j + self.n_min) * np.exp(1j * (E[i] - E[j]) * t / hb)
        return float(total.real)

    def beat_period(self, i, j):
        dE = abs(self.basis.energy(i) - self.basis.energy(j))
        if dE == 0:
            raise ValueError("equal energies have no beat")
        return 2 * math.pi * self.basis.hbar / dE


def superpose(basis, coeffs, normalize=True):
    return Superposition(basis, coeffs, normalize)
