"""Strang split-step evolution on a periodic 2D grid (spec/api.md, `evolve2d`)."""

import copy
import math

import numpy as np

from . import evolve1d
from ._check import positive, positive_int
from .grid2d import Grid2D, pair


def _axis_kinetic(g, A, axis, dt, m, hbar):
    """e^{−i dt (p − A)²/2mħ} along one axis: undo the gauge, turn each k, put the gauge back.

    The gauge e^{iΛ/ħ} has to be periodic, so Λ is the running integral of A less its mean, and the mean shifts p.
    """
    A = np.moveaxis(A, axis, 0)
    link = g.dx * (13 * (A + np.roll(A, -1, 0)) - np.roll(A, 1, 0) - np.roll(A, -2, 0)) / 24
    mean = link.sum(0) / g.length
    run = np.concatenate([np.zeros((1,) + link.shape[1:]), np.cumsum(link, 0)[:-1]])
    lam = run - np.multiply.outer(g.dx * np.arange(g.n), mean)
    p = hbar * (2 * math.pi * np.fft.fftfreq(g.n, g.dx))[:, None] - mean
    turn, phase = np.exp(1j * lam / hbar), np.exp(-1j * p * p * dt / (2 * m * hbar))
    return np.moveaxis(turn, 0, axis), np.moveaxis(phase, 0, axis), axis


class SplitStep:
    def __init__(self, grid, V, dt, m=1.0, hbar=1.0, mask=None, A=None, g=0.0):
        if not isinstance(grid, Grid2D):
            raise ValueError("evolve2d needs a Grid2D")
        positive(m=m, hbar=hbar)
        if not math.isfinite(g):
            raise ValueError(f"g must be finite, got {g}")
        for n in grid.shape:
            if n < 2 or n & (n - 1):
                raise ValueError(f"evolve2d needs a power of two along each axis, got {n}")
        self.grid, self.dt, self.m, self.hbar, self.g = grid, float(dt), float(m), float(hbar), float(g)
        self._put(V)
        kx, ky = (2 * math.pi * np.fft.fftfreq(g.n, g.dx) for g in (grid.gx, grid.gy))
        kin = [np.exp(-1j * hbar * k * k * dt / (2 * m)) for k in (kx, ky)]
        self._kin = np.multiply.outer(*kin)
        self._gauge = None
        if A is not None:
            Ax, Ay = (grid._check(np.asarray(a, dtype=float)) for a in A)
            self._gauge = (_axis_kinetic(grid.gx, Ax, 0, dt / 2, m, hbar), _axis_kinetic(grid.gy, Ay, 1, dt, m, hbar))
        self._mask = None if mask is None else grid._check(np.asarray(mask, dtype=float))

    def _put(self, V):
        self._half_v = np.exp(-0.5j * self.grid._check(np.asarray(V, dtype=float)) * self.dt / self.hbar)

    def potential(self, V):
        """The same steps in another potential."""
        other = copy.copy(self)
        other._put(V)
        return other

    def _half(self, psi):
        """Half a step of V + g|ψ|². It turns phases only, so |ψ|² is the same all along it."""
        psi *= self._half_v
        if self.g:
            psi *= np.exp(-0.5j * self.g * self.dt / self.hbar * np.abs(psi) ** 2)
        return psi

    def _kinetic(self, psi):
        if self._gauge is None:
            return np.fft.ifft2(np.fft.fft2(psi) * self._kin)
        x, y = self._gauge
        for turn, phase, axis in (x, y, x):
            psi = turn * np.fft.ifft(np.fft.fft(np.conj(turn) * psi, axis=axis) * phase, axis=axis)
        return psi

    def step(self, psi, steps=1, absorbed=None):
        positive_int(steps=steps)
        psi = np.array(self.grid._check(psi), dtype=complex)
        if absorbed is not None:
            self.grid._check(absorbed)
        for _ in range(steps):
            psi = self._half(self._kinetic(self._half(psi)))
            if self._mask is not None:
                if absorbed is not None:
                    absorbed += np.abs(psi) ** 2 * (1 - self._mask ** 2)
                psi *= self._mask
        return psi


def split_step(grid, V, dt, m=1.0, hbar=1.0, mask=None, A=None, g=0.0):
    return SplitStep(grid, V, dt, m, hbar, mask, A, g)


def flux_tube(grid, flux, radius, center=0.0, hbar=1.0):
    positive(radius=radius, hbar=hbar)
    cx, cy = pair(center, "center")
    x, y = grid.x[:, None] - cx, grid.y[None, :] - cy
    w = hbar * flux / np.maximum(x * x + y * y, radius * radius)
    return -w * y, w * x


def absorbing_mask(grid, width):
    wx, wy = pair(width, "width")
    return grid.product(evolve1d.absorbing_mask(grid.gx, wx), evolve1d.absorbing_mask(grid.gy, wy))
