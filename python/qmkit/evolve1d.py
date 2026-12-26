"""Strang split-step evolution on a periodic 1D grid (spec/api.md, `evolve1d`)."""

import math

import numpy as np

from ._check import positive, positive_int
from ._operator import HERMITIAN


def _strength(g):
    if not math.isfinite(g):
        raise ValueError(f"g must be finite, got {g}")
    return float(g)


class SplitStep:
    def __init__(self, grid, V, dt, m=1.0, hbar=1.0, mask=None, g=0.0):
        if grid.kind != "periodic":
            raise ValueError("split_step needs a periodic grid")
        positive(m=m, hbar=hbar)
        self.g = _strength(g)
        V = np.asarray(V, dtype=float)
        if V.shape != (grid.n,):
            raise ValueError(f"V must have one value per grid point ({grid.n})")
        self.grid, self.dt, self.m, self.hbar = grid, float(dt), float(m), float(hbar)
        self._half_v = np.exp(-0.5j * V * dt / hbar)
        k = 2 * math.pi * np.fft.fftfreq(grid.n, grid.dx)
        self._kin = np.exp(-1j * hbar * k * k * dt / (2 * m))
        self._mask = None if mask is None else np.asarray(mask, dtype=float)
        if self._mask is not None and self._mask.shape != (grid.n,):
            raise ValueError(f"mask must have one value per grid point ({grid.n})")

    def step(self, psi, steps=1):
        positive_int(steps=steps)
        psi = np.array(psi, dtype=complex)
        if psi.shape != (self.grid.n,):
            raise ValueError(f"psi must have one value per grid point ({self.grid.n})")
        for _ in range(steps):
            psi *= self._half(psi)
            psi = np.fft.ifft(np.fft.fft(psi) * self._kin)
            psi *= self._half(psi)
            if self._mask is not None:
                psi *= self._mask
        return psi

    def _half(self, psi):
        """Half a step of V + g|ψ|². It turns phases only, so |ψ|² is the same all along it."""
        return self._half_v * np.exp((-0.5j * self.g * self.dt / self.hbar) * np.abs(psi) ** 2) if self.g else self._half_v


def split_step(grid, V, dt, m=1.0, hbar=1.0, mask=None, g=0.0):
    return SplitStep(grid, V, dt, m, hbar, mask, g)


class Coupled:
    def __init__(self, grid, V, dt, g=0.0, m=1.0, hbar=1.0, mask=None):
        self._free = SplitStep(grid, np.zeros(grid.n), dt, m, hbar, mask, g)
        levels = len(V)
        if levels == 0 or any(len(row) != levels for row in V):
            raise ValueError("V must have as many entries in each row as it has rows")
        at = np.empty((grid.n, levels, levels), dtype=complex)
        for i, row in enumerate(V):
            for j, entry in enumerate(row):
                if np.shape(entry) not in ((), (grid.n,)):
                    raise ValueError(f"each entry of V must be a number or one value per grid point ({grid.n})")
                at[:, i, j] = entry
        flipped = at.conj().transpose(0, 2, 1)
        if not np.all(np.isfinite(at)):
            raise ValueError("V must hold finite numbers")
        if np.max(np.abs(at - flipped)) > HERMITIAN * np.max(np.abs(at)):
            raise ValueError("V must be Hermitian")
        w, u = np.linalg.eigh((at + flipped) / 2)
        self.grid, self.dt, self.g, self.m, self.hbar, self.levels = grid, self._free.dt, self._free.g, self._free.m, self._free.hbar, levels
        self._half_v = np.einsum("nik,nk,njk->ijn", u, np.exp(-0.5j * w * dt / hbar), u.conj())

    def step(self, psi, steps=1):
        positive_int(steps=steps)
        psi = np.array(psi, dtype=complex)
        if psi.shape != (self.levels, self.grid.n):
            raise ValueError(f"psi must hold {self.levels} waves of {self.grid.n} values, got shape {psi.shape}")
        for _ in range(steps):
            psi = self._half(psi)
            psi = np.fft.ifft(np.fft.fft(psi) * self._free._kin)
            psi = self._half(psi)
            if self._free._mask is not None:
                psi *= self._free._mask
        return psi

    def _half(self, psi):
        out = np.einsum("ijn,jn->in", self._half_v, psi)
        return out * np.exp((-0.5j * self.g * self.dt / self.hbar) * np.sum(np.abs(psi) ** 2, axis=0)) if self.g else out


def coupled(grid, V, dt, g=0.0, m=1.0, hbar=1.0, mask=None):
    return Coupled(grid, V, dt, g, m, hbar, mask)


def absorbing_mask(grid, width):
    positive(width=width)
    left = grid.x[0]
    right = left + grid.n * grid.dx
    d = np.minimum(grid.x - left, right - grid.x)
    s = np.clip(1 - d / width, 0.0, 1.0)
    return np.cos(0.5 * math.pi * s) ** 0.125
