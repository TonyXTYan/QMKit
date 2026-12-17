"""Numerical 1D eigenstates on a Dirichlet grid (spec/api.md, `solve1d`)."""

import numpy as np

from ._check import positive, positive_int


def _dirichlet(grid, V):
    if grid.kind != "dirichlet":
        raise ValueError("solve1d needs a Dirichlet grid")
    V = np.asarray(V, dtype=float)
    if V.shape != (grid.n,):
        raise ValueError(f"V must have one value per grid point ({grid.n})")
    return V


def _fix_sign(v):
    big = np.abs(v) > 1e-6 * np.max(np.abs(v))
    return -v if v[np.argmax(big)] < 0 else v


def eigen(V, grid, m=1.0, hbar=1.0, count=5):
    """Lowest `count` eigenpairs of −(ħ²/2m) d²/dx² + V with the three-point stencil."""
    V = _dirichlet(grid, V)
    positive(m=m, hbar=hbar)
    positive_int(count=count)
    if count > grid.n:
        raise ValueError("count is larger than the number of grid points")
    t = hbar * hbar / (2 * m * grid.dx * grid.dx)
    H = np.diag(V + 2 * t) - t * np.eye(grid.n, k=1) - t * np.eye(grid.n, k=-1)
    w, v = np.linalg.eigh(H)
    states = [_fix_sign(v[:, i] / np.sqrt(np.sum(v[:, i] ** 2) * grid.dx)) for i in range(count)]
    return {"energies": w[:count].copy(), "states": states}


def shoot(V, grid, E, m=1.0, hbar=1.0):
    """Numerov from the left wall with ψ = 0 and unit slope; V at the walls is taken as its nearest interior value."""
    V = _dirichlet(grid, V)
    positive(m=m, hbar=hbar)
    h2 = grid.dx * grid.dx / 12
    g = 2 * m * (np.concatenate([[V[0]], V, [V[-1]]]) - E) / (hbar * hbar)
    psi = np.zeros(grid.n + 2)
    psi[1] = grid.dx
    for j in range(1, grid.n + 1):
        psi[j + 1] = (2 * (1 + 5 * h2 * g[j]) * psi[j] - (1 - h2 * g[j - 1]) * psi[j - 1]) / (1 - h2 * g[j + 1])
    return {"psi": psi[1:-1], "mismatch": float(psi[-1])}
