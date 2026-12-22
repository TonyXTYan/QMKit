"""Uniform periodic 2D grids (spec/api.md, `Grid2D`). Arrays have shape (nx, ny): x is the first axis."""

import math

import numpy as np

from .grid import Grid


def pair(v, name):
    if np.ndim(v) == 0:
        return v, v
    if len(v) != 2:
        raise ValueError(f"{name} must be a number or a pair")
    return v[0], v[1]


class Grid2D:
    """Build with `Grid2D.periodic`. `gx` and `gy` are the 1D grids of the two axes."""

    kind = "periodic"

    def __init__(self, gx, gy):
        self.gx, self.gy = gx, gy
        self.nx, self.ny, self.dx, self.dy, self.x, self.y = gx.n, gy.n, gx.dx, gy.dx, gx.x, gy.x
        self.shape = (self.nx, self.ny)
        self.dA = self.dx * self.dy

    @classmethod
    def periodic(cls, n, length, center=0.0):
        (nx, ny), (lx, ly), (cx, cy) = pair(n, "n"), pair(length, "length"), pair(center, "center")
        return cls(Grid.periodic(nx, lx, cx), Grid.periodic(ny, ly, cy))

    def _check(self, f):
        f = np.asarray(f)
        if f.shape != self.shape:
            raise ValueError(f"expected an array of shape {self.shape}, got {f.shape}")
        return f

    def product(self, fx, fy):
        """f(x) g(y) on the grid."""
        return self._check(np.multiply.outer(np.asarray(fx), np.asarray(fy)))

    def integrate(self, f):
        return np.sum(self._check(f)) * self.dA

    def norm(self, psi):
        return math.sqrt(float(np.sum(np.abs(self._check(psi)) ** 2)) * self.dA)

    def normalize(self, psi):
        nrm = self.norm(psi)
        if nrm == 0:
            raise ValueError("cannot normalise a zero wavefunction")
        return np.asarray(psi) / nrm

    def overlap(self, a, b):
        return complex(np.sum(np.conj(self._check(a)) * self._check(b)) * self.dA)

    def marginals(self, psi):
        """The densities of x and of y alone, `{x, y}`: |ψ|² summed over the other axis with its measure."""
        d = np.abs(self._check(psi)) ** 2
        return {"x": d.sum(axis=1) * self.dy, "y": d.sum(axis=0) * self.dx}

    def moments(self, psi):
        m = self.marginals(psi)
        mx = Grid._moments(self.x, m["x"], self.dx)
        my = Grid._moments(self.y, m["y"], self.dy)
        return {"norm": mx["norm"], "mean_x": mx["mean"], "sigma_x": mx["sigma"],
                "mean_y": my["mean"], "sigma_y": my["sigma"]}

    def __repr__(self):
        return f"Grid2D.periodic(n={self.shape}, dx={self.dx:g}, dy={self.dy:g})"
