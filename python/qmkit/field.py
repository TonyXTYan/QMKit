"""A free real scalar field on a line: its waves, its particles and its vacuum (spec/api.md, `field`)."""

import math

import numpy as np

from ._check import positive


def _periodic(grid):
    if grid.kind != "periodic":
        raise ValueError("a field needs a periodic grid")
    return grid


def _real(name, f, grid):
    f = np.asarray(f, dtype=float)
    if f.shape != (grid.n,):
        raise ValueError(f"{name} must have one value per grid point ({grid.n}), got shape {f.shape}")
    return f


class Scalar:
    def __init__(self, mass=0.0, c=1.0, hbar=1.0):
        positive(c=c, hbar=hbar)
        if not (mass >= 0 and math.isfinite(mass)):
            raise ValueError(f"mass must be zero or positive, got {mass!r}")
        self.mass, self.c, self.hbar = float(mass), float(c), float(hbar)
        self.gap = self.mass * self.c**2 / self.hbar

    def frequency(self, k):
        out = np.hypot(self.c * np.asarray(k, dtype=float), self.gap)
        return float(out) if np.ndim(k) == 0 else out

    def velocity(self, k):
        """The group velocity c²k/ω, and 0 for a massless field at k = 0, where it has two."""
        q = np.asarray(k, dtype=float)
        w = np.asarray(self.frequency(q))
        out = np.divide(self.c**2 * q, w, out=np.zeros_like(w), where=w > 0)
        return float(out) if np.ndim(k) == 0 else out

    def evolve(self, phi, pi, grid, t):
        """φ and π = ∂φ/∂t a time `t` later, exactly: every wave turns at its own ω."""
        _periodic(grid)
        a, b = grid.to_k(_real("phi", phi, grid)), grid.to_k(_real("pi", pi, grid))
        w = self.frequency(grid.k)
        cos, sin = np.cos(w * t), np.sin(w * t)
        over = np.divide(sin, w, out=np.full(grid.n, float(t)), where=w > 0)
        return {"phi": grid.from_k(a * cos + b * over).real, "pi": grid.from_k(b * cos - a * w * sin).real}

    def energy(self, phi, pi, grid):
        """The energy density ½(π² + c²(∂φ/∂x)² + ω₀²φ²)."""
        phi, pi = _real("phi", phi, _periodic(grid)), _real("pi", pi, grid)
        slope = grid.from_k(1j * grid.k * grid.to_k(phi))
        return 0.5 * (pi**2 + self.c**2 * np.abs(slope) ** 2 + self.gap**2 * phi**2)

    def _root(self, grid):
        """√(ħ/2ω) for each wave. A massless field has none at k = 0, and that one is left out."""
        w = self.frequency(_periodic(grid).k)
        return np.sqrt(np.divide(self.hbar / 2, w, out=np.zeros(grid.n), where=w > 0)), w

    def _wave(self, psi, grid, t):
        root, w = self._root(grid)
        a = grid.to_k(psi) * np.exp(-1j * w * t) * (w > 0)                 # a massless field has no particles without a momentum
        return a, root * a, w

    def ripple(self, psi, grid, t=0.0):
        """The mean field of the coherent state whose particles all have the wavefunction `psi`, Σ|ψ|² dx of them on average."""
        _, u, w = self._wave(psi, grid, t)
        return {"phi": 2 * grid.from_k(u).real, "pi": 2 * grid.from_k(-1j * w * u).real}

    def particle(self, psi, grid, t=0.0):
        """One particle: its wavefunction at `t`, and the energy density above that of the vacuum."""
        a, u, w = self._wave(psi, grid, t)
        parts = [w * u, self.c * grid.k * u, self.gap * u]
        return {"psi": grid.from_k(a), "energy": sum(np.abs(grid.from_k(p)) ** 2 for p in parts)}

    def quanta(self, phi, pi, grid):
        """The mean number of particles in each wave of `grid.k`."""
        root, w = self._root(grid)
        a = (w * grid.to_k(_real("phi", phi, grid)) + 1j * grid.to_k(_real("pi", pi, grid))) * root / self.hbar
        return np.abs(a) ** 2 * grid.dk

    def correlation(self, grid):
        """⟨φ(x)φ(x + j dx)⟩ in the vacuum, for each j."""
        root, _ = self._root(grid)
        return grid.from_k(root**2 * np.exp(-1j * grid.k * grid.x[0])).real / math.sqrt(2 * math.pi)

    def zero_point(self, grid):
        """Σ ½ħω over the waves of the grid."""
        return 0.5 * self.hbar * float(np.sum(self.frequency(_periodic(grid).k)))

    def sample(self, normals, grid):
        """A field drawn from the vacuum, made of one standard normal number for each point."""
        root, _ = self._root(grid)
        return grid.from_k(root * grid.to_k(_real("normals", normals, grid))).real / math.sqrt(grid.dx)


scalar = Scalar
