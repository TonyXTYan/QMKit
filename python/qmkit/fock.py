"""Number states: counting quanta in one mode or several (spec/api.md, `fock`)."""

import math
from numbers import Real

import numpy as np

from ._check import count_of
from ._operator import state
from ._recurrence import tame, whole
from .spin import MOST, grow

MODES = 8  # the most fermion modes, which make 256 states


def beat_weight(mean_a, mean_b, joint):
    """Symmetrised beat weight for distinct modes, given ⟨Na⟩, ⟨Nb⟩ and ⟨Na Nb⟩."""
    args = (mean_a, mean_b, joint)
    if not all(isinstance(v, Real) and not isinstance(v, (bool, np.bool_)) and math.isfinite(v) and v >= 0 for v in args):
        raise ValueError("the number moments must be finite and non-negative")
    mean_a, mean_b, joint = map(float, args)
    if (mean_a == 0 or mean_b == 0) and joint != 0:
        raise ValueError("an empty mode requires a zero joint moment")
    # Halve small moments together to keep subnormals, large means apart to avoid overflow.
    if max(mean_a, mean_b, joint) < 1:
        weight = (2 * joint + (mean_a + mean_b)) / 2
    else:
        weight = joint + (mean_a / 2 + mean_b / 2)
    if not math.isfinite(weight):
        raise ValueError("the beat weight is outside the finite range")
    return dict(weight=weight, intensity=weight + 0.25, offset=0.25)


def lower(size):
    count_of(1, size=size)
    return np.diag(np.sqrt(np.arange(1, int(size), dtype=float)), 1)


def _amplitudes(root, count):
    """e^{−root²/2} rootⁿ/√n! for n below `count`."""
    out = np.empty(count)
    now, power = 1.0, -root * root / 2
    for n in range(count):
        out[n] = whole(now, power)
        _, now, power = tame(0.0, now * root / math.sqrt(n + 1), power)
    return out


def poisson(mean, n):
    if not (mean >= 0 and math.isfinite(mean)):
        raise ValueError(f"mean must not be negative, got {mean}")
    places = np.asarray(n)
    if np.any(places < 0) or np.any(places != np.floor(places)):
        raise ValueError(f"n must be whole numbers from 0, got {n}")
    if places.size == 0:
        return np.zeros(places.shape)
    out = _amplitudes(math.sqrt(mean), int(places.max()) + 1)[places.astype(int)] ** 2
    return float(out) if places.ndim == 0 else out


def coherent(alpha, size):
    count_of(1, size=size)
    alpha, size = complex(alpha), int(size)
    mean = abs(alpha) ** 2
    if not math.isfinite(mean):
        raise ValueError(f"alpha must be finite, got {alpha}")
    sizes = _amplitudes(abs(alpha), size + 1)
    if mean < size:  # what is cut off, term by term, so that a small share keeps its digits
        lost, term, n = 0.0, sizes[size] ** 2, size
        while term > 1e-17 * lost:
            lost, n = lost + term, n + 1
            term *= mean / n
    else:
        lost = max(1 - float(np.sum(sizes[:size] ** 2)), 0.0)
    return {"psi": sizes[:size] * np.exp(1j * np.angle(alpha) * np.arange(size)), "lost": float(lost)}


def _sizes(sizes):
    sizes = [sizes] if np.ndim(sizes) == 0 else list(sizes)
    for s in sizes:
        count_of(1, sizes=s)
    if not sizes:
        raise ValueError("sizes must name at least one mode")
    return [int(s) for s in sizes]


def modes(sizes):
    sizes = _sizes(sizes)
    return [np.kron(np.kron(np.eye(math.prod(sizes[:j])), lower(s)), np.eye(math.prod(sizes[j + 1:]))) for j, s in enumerate(sizes)]


def beam_splitter(psi, sizes, theta, phase=0.0):
    sizes = _sizes(sizes)
    if len(sizes) != 2 or sum(sizes) - 2 > MOST:
        raise ValueError(f"sizes must be those of two modes, for at most {MOST} quanta together, got {sizes}")
    first, second = sizes
    psi = state(psi, size=first * second).reshape(first, second)
    c, s = math.cos(theta), math.sin(theta)
    out, lost, d = np.zeros((first, second), complex), 0.0, np.ones((1, 1))
    # Two modes that hold `total` quanta are a spin total/2, with m half the difference, and the mixing turns it about an axis across z.
    for total in range(first + second - 1):
        if total:
            d = grow(d, c, s)
        n = np.arange(total + 1)  # the quanta in the second mode
        fits = (n < second) & (total - n < first)
        part = psi[total - n[fits], n[fits]]
        if not np.any(part):
            continue
        turn = np.exp(1j * (phase + math.pi / 2) * n)
        mixed = np.conj(turn) * (d[:, fits] @ (turn[fits] * part))
        out[total - n[fits], n[fits]] = mixed[fits]
        lost += float(np.sum(np.abs(mixed[~fits]) ** 2))
    return {"psi": out.ravel(), "lost": lost}


def fermions(modes):
    count_of(1, MODES, modes=modes)
    modes, sign, one = int(modes), np.diag([1.0, -1.0]), np.eye(2)
    out = []
    for j in range(modes):
        c = np.ones((1, 1))
        for k in range(modes):  # a minus for every fermion in a mode before this one
            c = np.kron(c, sign if k < j else lower(2) if k == j else one)
        out.append(c + 0.0)  # no −0
    return out
