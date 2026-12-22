"""Strang split-step evolution on a periodic 2D grid (spec/api.md, `evolve2d`)."""

import math

import numpy as np

from . import evolve1d
from ._check import positive, positive_int
from .grid2d import Grid2D, pair


class SplitStep:
    def __init__(self, grid, V, dt, m=1.0, hbar=1.0, mask=None):
        if not isinstance(grid, Grid2D):
            raise ValueError("evolve2d needs a Grid2D")
        positive(m=m, hbar=hbar)
        for n in grid.shape:
            if n < 2 or n & (n - 1):
                raise ValueError(f"evolve2d needs a power of two along each axis, got {n}")
        V = grid._check(np.asarray(V, dtype=float))
        self.grid, self.dt, self.m, self.hbar = grid, float(dt), float(m), float(hbar)
        self._half_v = np.exp(-0.5j * V * dt / hbar)
        kx, ky = (2 * math.pi * np.fft.fftfreq(g.n, g.dx) for g in (grid.gx, grid.gy))
        kin = [np.exp(-1j * hbar * k * k * dt / (2 * m)) for k in (kx, ky)]
        self._kin = np.multiply.outer(*kin)
        self._mask = None if mask is None else grid._check(np.asarray(mask, dtype=float))

    def step(self, psi, steps=1, absorbed=None):
        positive_int(steps=steps)
        psi = np.array(self.grid._check(psi), dtype=complex)
        if absorbed is not None:
            self.grid._check(absorbed)
        for _ in range(steps):
            psi *= self._half_v
            psi = np.fft.ifft2(np.fft.fft2(psi) * self._kin)
            psi *= self._half_v
            if self._mask is not None:
                if absorbed is not None:
                    absorbed += np.abs(psi) ** 2 * (1 - self._mask ** 2)
                psi *= self._mask
        return psi


def split_step(grid, V, dt, m=1.0, hbar=1.0, mask=None):
    return SplitStep(grid, V, dt, m, hbar, mask)


def absorbing_mask(grid, width):
    wx, wy = pair(width, "width")
    return grid.product(evolve1d.absorbing_mask(grid.gx, wx), evolve1d.absorbing_mask(grid.gy, wy))
