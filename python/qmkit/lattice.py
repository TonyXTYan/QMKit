"""A particle in a sine-squared lattice: its bands, and what a constant force does (spec/api.md, `lattice`)."""

import math

import numpy as np

from ._check import positive

WAVES = 12                                         # plane waves k + 2πj/d with |j| up to this
EDGE = 1e-9                                        # as a share of the zone: rounding must not put −π/d at the other edge, where its plane waves are numbered one further on


class Optical:
    def __init__(self, depth, d=1.0, m=1.0, hbar=1.0):
        positive(d=d, m=m, hbar=hbar)
        if not depth >= 0:
            raise ValueError(f"depth must not be negative, got {depth}")
        self.depth, self.d, self.m, self.hbar = float(depth), float(d), float(m), float(hbar)
        self.recoil = (math.pi * hbar / d) ** 2 / (2 * m)
        edge = self.energy(math.pi / d, 0)
        self.width = edge - self.energy(0.0, 0)
        self.gap = self.energy(math.pi / d, 1) - edge

    def potential(self, x):
        out = self.depth * np.sin(math.pi * np.asarray(x, dtype=float) / self.d) ** 2
        return float(out) if np.ndim(x) == 0 else out

    def _solve(self, k):
        """Energies and plane-wave amplitudes, lowest band first, at one crystal momentum."""
        G = 2 * math.pi / self.d
        k = k - G * math.floor(k / G + 0.5 + EDGE)  # into −π/d ≤ k < π/d
        q = k + G * np.arange(-WAVES, WAVES + 1)
        t = self.depth / 4
        H = np.diag((self.hbar * q) ** 2 / (2 * self.m) + self.depth / 2) - t * np.eye(q.size, k=1) - t * np.eye(q.size, k=-1)
        w, c = np.linalg.eigh(H)
        return q, w, c

    def _band(self, band):
        if int(band) != band or not 0 <= band <= WAVES:
            raise ValueError(f"band must be a whole number from 0 to {WAVES}, got {band!r}")
        return int(band)

    def energy(self, k, band=0):
        n = self._band(band)
        out = np.array([self._solve(v)[1][n] for v in np.atleast_1d(np.asarray(k, dtype=float))])
        return float(out[0]) if np.ndim(k) == 0 else out

    def velocity(self, k, band=0):
        n = self._band(band)

        def at(v):
            q, _, c = self._solve(v)
            return self.hbar / self.m * float(np.sum(q * c[:, n] ** 2))
        out = np.array([at(v) for v in np.atleast_1d(np.asarray(k, dtype=float))])
        return float(out[0]) if np.ndim(k) == 0 else out

    def bloch_period(self, force):
        return 2 * math.pi * self.hbar / (self._force(force) * self.d)

    def swing(self, force):
        return self.width / self._force(force)

    def zener(self, force):
        return math.exp(-self.gap**2 * self.m * self.d / (4 * self.hbar**2 * self._force(force)))

    @staticmethod
    def _force(force):
        positive(force=abs(force))
        return abs(force)

    def _cells(self, grid):
        if grid.kind != "periodic":
            raise ValueError("lattice states need a periodic grid")
        M = round(grid.length / self.d)
        if M < 1 or abs(grid.length / self.d - M) > 1e-9 * M:
            raise ValueError("the grid must hold a whole number of lattice periods")
        half = grid.n // 2
        for r in range(-(M // 2), M - M // 2):     # crystal momentum r·dk, and where its plane waves sit on grid.k
            at = r + half + M * np.arange(-WAVES, WAVES + 1)
            yield r * grid.dk, at, (at >= 0) & (at < grid.n)

    def packet(self, grid, x0=0.0, sigma=1.0, k0=0.0, band=0):
        positive(sigma=sigma)
        n = self._band(band)
        G = 2 * math.pi / self.d
        phi = np.zeros(grid.n, dtype=complex)
        for k, at, on in self._cells(grid):
            u = k - k0 - G * math.floor((k - k0) / G + 0.5)
            c = self._solve(k)[2][:, n]
            c = -c if c[np.argmax(np.abs(c) > 1e-6 * np.max(np.abs(c)))] < 0 else c
            phi[at[on]] = math.exp(-(sigma * u) ** 2) * np.exp(-1j * k * x0) * c[on]
        return grid.normalize(grid.from_k(phi))

    def populations(self, psi, grid, count=3):
        if int(count) != count or not 1 <= count <= WAVES + 1:
            raise ValueError(f"count must be a whole number from 1 to {WAVES + 1}, got {count!r}")
        phi = grid.to_k(psi)
        out = np.zeros(int(count))
        for k, at, on in self._cells(grid):
            c = self._solve(k)[2][:, :int(count)]
            out += np.abs(c[on].T @ phi[at[on]]) ** 2
        return out * grid.dk


optical = Optical
