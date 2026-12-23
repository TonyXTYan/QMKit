"""Eigenstates of one particle on a 2D grid, between walls of any shape (spec/api.md, `solve2d`)."""

import numpy as np

from ._check import positive, positive_int
from .grid2d import Grid2D
from .solve1d import _fix_sign

NEAR_WALL = 1e-4  # a point counts as at least this share of a step away from a wall


def _pieces(inside):
    """The points inside, as (i, j) arrays, one pair for each connected piece."""
    left = inside.copy()
    for first in zip(*np.nonzero(inside)):
        if not left[first]:
            continue
        left[first] = False
        points = [first]
        for i, j in points:
            for to in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if min(to) >= 0 and to[0] < left.shape[0] and to[1] < left.shape[1] and left[to]:
                    left[to] = False
                    points.append(to)
        yield np.array(points).T


def _diagonal(V, inside, region, t):
    """V and, for each of the four ways out of a point, ħ²/2m dx² over the share of a step that a wall leaves."""
    out = np.array(V)
    for axis in 0, 1:
        for way in 1, -1:
            share = np.ones(V.shape)
            if region is not None:
                there = np.roll(region, -way, axis)
                wall = inside & ~(there > 0)
                share[wall] = np.maximum(region[wall] / (region[wall] - there[wall]), NEAR_WALL)
            out += t[axis] / share
    return out


class _Inverse:
    """Solves with one piece's matrix less `shift`: Cholesky's elimination, a whole row of the grid at a time."""

    def __init__(self, i, j, diagonal, shift, far, near):
        self.far, self.rows, self.links, self.inverses = far, [], [], []
        for row in range(i.min(), i.max() + 1):
            at = np.nonzero(i == row)[0]
            A = np.diag(diagonal[at] - shift)
            beside = j[at][:, None] - j[at][None, :]
            A[np.abs(beside) == 1] = -near
            if self.rows:
                here, before = np.nonzero(j[at][:, None] == j[self.rows[-1]][None, :])
                A[np.ix_(here, here)] -= far**2 * self.inverses[-1][np.ix_(before, before)]
                self.links.append((here, before))
            self.rows.append(at)
            self.inverses.append(np.linalg.inv(A))

    def __call__(self, B):
        X = np.array(B)
        for k, (here, before) in enumerate(self.links):
            X[self.rows[k + 1][here]] += self.far * (self.inverses[k][before] @ X[self.rows[k]])
        for k in range(len(self.rows) - 1, -1, -1):
            if k < len(self.links):
                here, before = self.links[k]
                X[self.rows[k][before]] += self.far * X[self.rows[k + 1][here]]
            X[self.rows[k]] = self.inverses[k] @ X[self.rows[k]]
        return X


def _lowest(i, j, diagonal, t, shift, count):
    """The lowest eigenpairs of one piece: of its whole matrix if it is small, or else by Lanczos on the inverse, four vectors at a time."""
    n = len(i)
    if np.ptp(j) > np.ptp(i):
        i, j, t = j, i, t[::-1]
    if n <= max(200, 4 * count):
        apart = np.abs(i[:, None] - i[None, :]), np.abs(j[:, None] - j[None, :])
        H = np.diag(diagonal) - t[0] * ((apart[0] == 1) & (apart[1] == 0)) - t[1] * ((apart[0] == 0) & (apart[1] == 1))
        w, v = np.linalg.eigh(H)
        return w[:count], v[:, :count]
    solve = _Inverse(i, j, diagonal, shift, *t)
    Q, middle, below = [np.linalg.qr(np.random.default_rng(1).normal(size=(n, 4)))[0]], [], []
    while True:
        W = solve(Q[-1])
        middle.append(Q[-1].T @ W)
        basis = np.hstack(Q)
        for _ in range(2):  # twice for the sake of rounding
            W -= basis @ (basis.T @ W)
        after, on = np.linalg.qr(W)
        blocks, m = len(Q), 4 * len(Q)
        last = m + 8 > n
        if last or (m >= 2 * count + 16 and blocks % 2 == 0):
            T = np.zeros((m, m))  # the inverse on the basis
            for k in range(blocks):
                at = slice(4 * k, 4 * k + 4)
                T[at, at] = (middle[k] + middle[k].T) / 2
                if k + 1 < blocks:
                    to = slice(4 * k + 4, 4 * k + 8)
                    T[to, at], T[at, to] = below[k], below[k].T
            w, s = np.linalg.eigh(T)
            w, s = w[:-count - 1:-1], s[:, :-count - 1:-1]
            if last or np.all(np.linalg.norm(on @ s[-4:], axis=0) < 1e-9 * w):  # what the last block hands on to the next
                return shift + 1 / w, basis @ s
        Q.append(after)
        below.append(on)


def eigen(V, grid, region=None, m=1.0, hbar=1.0, count=5):
    """Lowest `count` eigenpairs of −(ħ²/2m)∇² + V with the five-point stencil, where `region` is positive, or on the whole grid."""
    if not isinstance(grid, Grid2D):
        raise ValueError("solve2d needs a Grid2D")
    V = grid._check(np.asarray(V, dtype=float))
    positive(m=m, hbar=hbar)
    positive_int(count=count)
    inside = np.ones(grid.shape, bool)
    if region is not None:
        region = grid._check(np.asarray(region, dtype=float))
        inside = region > 0
    inside[0] = inside[:, 0] = False  # the seam, where the grid closes on itself, is a wall
    if count > inside.sum():
        raise ValueError("count is larger than the number of grid points inside")
    t = hbar * hbar / (2 * m * grid.dx**2), hbar * hbar / (2 * m * grid.dy**2)
    diagonal = _diagonal(V, inside, region, t)
    found = []
    for i, j in _pieces(inside):
        w, v = _lowest(i, j, diagonal[i, j], t, V[i, j].min(), min(count, len(i)))
        found += [(w[k], i, j, v[:, k]) for k in range(len(w))]
    found.sort(key=lambda it: it[0])
    states = []
    for _, i, j, v in found[:count]:
        psi = np.zeros(grid.shape)
        psi[i, j] = v / np.sqrt(np.sum(v**2) * grid.dA)
        states.append(_fix_sign(psi.ravel()).reshape(grid.shape))
    return {"energies": np.array([it[0] for it in found[:count]]), "states": states}
