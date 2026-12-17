"""Strang split-step evolution on a periodic 1D grid (spec/api.md, `evolve1d`)."""

import math

import numpy as np

from ._check import positive, positive_int


class SplitStep:
    def __init__(self, grid, V, dt, m=1.0, hbar=1.0, mask=None):
        if grid.kind != "periodic":
            raise ValueError("split_step needs a periodic grid")
        positive(m=m, hbar=hbar)
        V = np.asarray(V, dtype=float)
        if V.shape != (grid.n,):
            raise ValueError(f"V must have one value per grid point ({grid.n})")
        self.grid, self.dt, self.m, self.hbar = grid, float(dt), float(m), float(hbar)
        self._half_v = np.exp(-0.5j * V * dt / hbar)
        k = 2 * math.pi * np.fft.fftfreq(grid.n, grid.dx)
        self._kin = np.exp(-1j * hbar * k * k * dt / (2 * m))
        self._mask = None if mask is None else np.asarray(mask, dtype=float)

    def step(self, psi, steps=1):
        positive_int(steps=steps)
        psi = np.array(psi, dtype=complex)
        for _ in range(steps):
            psi *= self._half_v
            psi = np.fft.ifft(np.fft.fft(psi) * self._kin)
            psi *= self._half_v
            if self._mask is not None:
                psi *= self._mask
        return psi


def split_step(grid, V, dt, m=1.0, hbar=1.0, mask=None):
    return SplitStep(grid, V, dt, m, hbar, mask)


def absorbing_mask(grid, width):
    positive(width=width)
    left = grid.x[0]
    right = left + grid.n * grid.dx
    d = np.minimum(grid.x - left, right - grid.x)
    s = np.clip(1 - d / width, 0.0, 1.0)
    return np.cos(0.5 * math.pi * s) ** 0.125
