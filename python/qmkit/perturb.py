"""Perturbation theory to any order for a small Hermitian matrix H0 + strength·V (spec/api.md, `perturb`)."""

import math

import numpy as np

from ._check import count_of
from ._operator import hermitian
from .matrix import _fix_phase

SAME = 1e-9    # levels closer than this share of the largest distance between two count as equal
MOST = 200     # the highest order
LEAST = 8      # and the lowest that says how far a series reaches


def _set_up(H0, V, level):
    H0 = hermitian(H0, "H0")
    V = hermitian(V, "V")
    if len(V) != len(H0):
        raise ValueError(f"V must have {len(H0)} rows, got {len(V)}")
    count_of(0, len(H0) - 1, level=level)
    levels, u = np.linalg.eigh(H0)
    u = _fix_phase(u)
    return levels, u, u.conj().T @ V @ u, SAME * (levels[-1] - levels[0])


def _product(a, b):
    """The coefficients of a product of two series of matrices, as far as both go."""
    return [sum(a[j] @ b[k - j] for j in range(k + 1)) for k in range(len(a))]


class Series:
    """What `expand` gives: `levels`, `order`, `energies`, `h` and `states`."""

    def __init__(self, levels, h, states):
        self.levels, self.h, self.states = levels, h, states
        self.order = len(h) - 1
        self.energies = np.trace(h, axis1=1, axis2=2).real

    def at(self, strength, order=None):
        order = self.order if order is None else order
        count_of(0, self.order, order=order)
        if not math.isfinite(strength):
            raise ValueError("strength must be finite")
        h, states = self.h[order], self.states[order]
        for k in range(order - 1, -1, -1):
            h, states = self.h[k] + strength * h, self.states[k] + strength * states
        values, turn = np.linalg.eigh(hermitian(h, "the sum"))
        vectors = states @ turn
        return {"values": values, "vectors": _fix_phase(vectors / np.linalg.norm(vectors, axis=0))}


def expand(H0, V, level, order=2, within=0.0):
    levels, u, v, same = _set_up(H0, V, level)
    count_of(0, MOST, order=order)
    if not within >= 0:
        raise ValueError(f"within must not be negative, got {within}")
    n = len(levels)
    first = last = level
    while first > 0 and (levels[level] - levels[first - 1] <= within or levels[first] - levels[first - 1] <= same):
        first -= 1
    while last < n - 1 and (levels[last + 1] - levels[level] <= within or levels[last + 1] - levels[last] <= same):
        last += 1
    own = np.arange(first, last + 1)
    rest = np.setdiff1d(np.arange(n), own)
    size = len(own)
    with np.errstate(over="ignore", invalid="ignore"):  # numbers that are too large are told below
        # Bloch's way: (H0 + sV)Ω = Ωa, where Ω is 1 among the levels themselves. What Ω has of the others goes order by order.
        gap = levels[own][None, :] - levels[rest][:, None]
        omega, a = [np.eye(n, dtype=v.dtype)[:, own]], [np.diag(levels[own]).astype(v.dtype)]
        for k in range(1, order + 1):
            pushed = v @ omega[k - 1]
            a.append(pushed[own])
            for j in range(1, k):
                pushed = pushed - omega[j] @ a[k - j]
            wave = np.zeros((n, size), dtype=v.dtype)
            wave[rest] = pushed[rest] / gap
            omega.append(wave)
        # Ω†Ω = x² with x Hermitian. Then Ωx⁻¹ has orthonormal columns, and x a x⁻¹ is Hermitian, in every order.
        overlap = _product([w.conj().T for w in omega], omega)
        x, y = [np.eye(size, dtype=v.dtype)], [np.eye(size, dtype=v.dtype)]
        for k in range(1, order + 1):
            x.append((overlap[k] - sum(x[j] @ x[k - j] for j in range(1, k))) / 2)
            y.append(-sum(x[j] @ y[k - j] for j in range(1, k + 1)))
        h = np.array(_product(_product(x, a), y))
        states = np.array([u @ w for w in _product(omega, y)])
    if not (np.all(np.isfinite(h)) and np.all(np.isfinite(states))):
        raise ValueError("the coefficients are too large for numbers: take a lower order or a smaller V")
    return Series(own.tolist(), (h + np.conj(np.swapaxes(h, 1, 2))) / 2, states)


def mixing(H0, V, level):
    levels, _, v, same = _set_up(H0, V, level)
    others = np.flatnonzero(np.arange(len(levels)) != level)
    gap = levels[level] - levels[others]
    if np.any(np.abs(gap) <= same):
        raise ValueError("another level has the same energy: `expand` takes them together")
    return {"levels": others.tolist(), "amplitudes": v[others, level] / gap, "parts": np.abs(v[others, level]) ** 2 / gap}


def _nearest(c):
    """The nearest singular points, r·e^{±iφ}, of a series whose coefficients c_k go as k^{−3/2}·cos(kφ + …)/r^k, as they do near a square root."""
    last = len(c) - 1
    h = max(3, last // 4)
    size = np.abs(c)
    before, after = size[last - 2 * h + 1:last - h + 1].max(), size[last - h + 1:].max()
    if after == 0:
        return math.inf, 0.0
    # The power goes out first, so that the numbers left are of one size.
    grows = (math.log(after) - math.log(before)) / h if before > 0 else 0.0
    k = np.arange(last - 2 * h, last + 1)
    with np.errstate(over="ignore", under="ignore"):
        a = np.maximum(k, 1) ** 1.5 * (c[k] / after) * np.exp(-grows * (k - last))
    # a_k = s a_{k−1} − q a_{k−2}, by least squares
    now, one, two = a[2:], a[1:-1], -a[:-2]
    aa, ab, bb, ay, by = one @ one, one @ two, two @ two, one @ now, two @ now
    det = aa * bb - ab * ab
    if det > 1e-12 * (aa + bb) ** 2:
        s, q = (ay * bb - by * ab) / det, (aa * by - ab * ay) / det
    else:
        s, q = (ay / aa if aa > 0 else 0.0), 0.0
    under = s * s / 4 - q
    if under < 0:
        root, angle = math.sqrt(q), math.atan2(math.sqrt(-under), s / 2)
    else:
        root, angle = abs(s) / 2 + math.sqrt(under), 0.0 if s >= 0 else math.pi
    return (math.exp(-grows) / root if root > 0 else math.inf), angle


def radius(coefficients):
    c = np.asarray(coefficients, dtype=float)
    if c.ndim != 1 or not np.all(np.isfinite(c)) or len(c) <= LEAST:
        raise ValueError(f"coefficients must be a list of finite numbers, those of the orders 0 to {LEAST} at least")
    top = np.abs(c[1:]).max()
    # A series in the square of the strength: two pairs of points, so take the square for the variable.
    even = len(c) > 2 * LEAST and np.all(np.abs(c[1::2]) <= 1e-12 * top)
    short = len(c) - len(c) // 6
    whole, less = (c[::2], c[:short:2]) if even else (c, c[:short])
    (r, angle), (other, _) = _nearest(whole), _nearest(less)
    if even:
        r, other, angle = math.sqrt(r), math.sqrt(other), angle / 2
    return {"radius": r, "angle": angle, "error": abs(r - other) if math.isfinite(r) and math.isfinite(other) else (0.0 if r == other else math.inf)}
