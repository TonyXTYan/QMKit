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


FLOOR = 1e-26  # the energy still to be gained, as a share of all there is, at which the search ends


def condensate(V, grid, g, m=1.0, hbar=1.0):
    """The state of least energy with g|ψ|² added to V: conjugate gradients on the unit sphere, each step led by the energy's own curvature."""
    if grid.kind != "periodic":
        raise ValueError("condensate needs a periodic grid")
    V = np.asarray(V, dtype=float)
    n, dx = grid.n, grid.dx
    if n < 4:
        raise ValueError("condensate needs at least 4 points")
    if V.shape != (n,) or not np.all(np.isfinite(V)):
        raise ValueError(f"V must have one finite value per grid point ({n})")
    positive(m=m, hbar=hbar)
    if not np.isfinite(g):
        raise ValueError(f"g must be finite, got {g}")

    def dot(a, b):
        return float(a @ b) * dx

    def unit(f):
        return f / np.sqrt(dot(f, f))

    low = V.min()
    W = V - low
    k = 2 * np.pi * np.fft.rfftfreq(n, dx)
    cost = hbar * hbar * k * k / (2 * m)
    # The kinetic energy as a matrix: its rows are one row, moved along.
    K = np.fft.irfft(cost, n)[np.subtract.outer(np.arange(n), np.arange(n)) % n]

    def H(f):
        return np.fft.irfft(np.fft.rfft(f) * cost, n) + W * f

    # The start is what an even push everywhere makes of the empty system: it is large where a particle likes to be.
    least_cost = hbar * hbar / (2 * m * grid.length**2)
    psi = np.linalg.solve(K + np.diag(W + least_cost), np.ones(n))
    if g < 0:  # drawn together at one place, or an even spread would never break up
        lowest = np.flatnonzero(W == 0)
        far = np.abs(grid.x - grid.x[lowest[np.argmin(np.abs(lowest - n // 2))]])
        far = np.minimum(far, grid.length - far)
        psi = psi * (1 - far / (4 * grid.length)) / np.cosh(np.minimum(m * abs(g) / (2 * hbar * hbar) * far, 300))  # the first factor breaks a tie also where g is tiny
    psi = unit(np.abs(psi))
    before, least, waited = None, np.inf, 0
    while True:
        h, rho = H(psi), psi * psi
        a, q0 = dot(psi, h), dot(rho, rho)
        mu = a + g * q0
        r = h + g * rho * psi - mu * psi
        r = r - dot(psi, r) * psi
        scale = least_cost + a + abs(g) * q0
        shift = max(np.sqrt(dot(r, r)), 1e-12 * scale)
        while True:
            M = K + np.diag(W + (3 * g if g > 0 else g) * rho - mu + shift)
            try:
                np.linalg.cholesky(M)
                break
            except np.linalg.LinAlgError:
                shift *= 4
        z, y = np.linalg.solve(M, np.array([r, psi]).T).T
        z = z - dot(psi, z) / dot(psi, y) * y
        z = z - dot(psi, z) * psi
        gain = dot(r, z)
        waited = 0 if gain < least / 2 else waited + 1
        least = min(least, gain)
        if gain <= FLOOR * scale or waited >= 20 and gain <= 1e-16 * scale:
            break
        if waited >= 500:
            raise ValueError("no state of least energy was found")
        d = -z
        if before is not None:
            old, was, way = before
            d = d + max(0.0, dot(r - old, z) / was) * way
            d = d - dot(psi, d) * psi
            if dot(d, r) >= 0:
                d = -z
        before, size = (r, gain, d), np.sqrt(dot(d, d))
        u = d / size
        # The energy along the great circle ψ cos θ + u sin θ, and the lowest place on it.
        e, slope0 = dot(u, H(u)), dot(u, r)
        q1, q2, q3, q4 = (dot(psi ** (4 - j), u**j) for j in (1, 2, 3, 4))

        def slope(t):
            c, s = np.cos(t), np.sin(t)
            return ((e - a) * c * s + slope0 * (c * c - s * s)
                    + g * (q1 * s * s * (1 - 4 * c * c) + c * s * (3 * q2 * (c * c - s * s) - q0 * c * c + q4 * s * s) + q3 * s * s * (3 * c * c - s * s)))

        bend = e - a + g * (3 * q2 - q0)
        lo, hi = 0.0, min(-2 * slope0 / bend, 1.0) if bend > 0 else 0.1
        while slope(hi) < 0 and hi < np.pi:
            lo, hi = hi, 2 * hi
        while lo < (middle := (lo + hi) / 2) < hi:
            lo, hi = (middle, hi) if slope(middle) < 0 else (lo, middle)
        psi = unit(np.cos(hi) * psi + np.sin(hi) * u)
    psi = psi if psi.sum() > 0 else -psi
    kinetic, potential, interaction = dot(psi, H(psi) - W * psi), dot(V, psi * psi), g / 2 * dot(psi * psi, psi * psi)
    return {"psi": psi, "mu": kinetic + potential + 2 * interaction, "energy": kinetic + potential + interaction,
            "kinetic": kinetic, "potential": potential, "interaction": interaction}
