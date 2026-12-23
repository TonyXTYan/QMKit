"""A spin of any size: turning it, squeezing it, and its picture on a sphere (spec/api.md, `spin`)."""

import math

import numpy as np

MOST = 400  # the largest 2j


def _twice(j):
    n = 2 * j
    if not (n == int(n) and 0 <= n <= MOST):
        raise ValueError(f"j must be 0, 1/2, 1, … up to {MOST // 2}, got {j}")
    return int(n)


def grow(d, c, s):
    """The matrix for a spin one half larger: a spin of k halves is k spins of one half, symmetrised, and this adds one more."""
    k = len(d)
    up = np.sqrt(np.arange(k, 0, -1))      # √(j + m) for the rows and columns that have a parent with this half up
    down = np.sqrt(np.arange(1, k + 1))    # √(j − m) for those with it down
    new = np.zeros((k + 1, k + 1))
    new[:-1, :-1] += c * np.outer(up, up) * d
    new[1:, :-1] += s * np.outer(down, up) * d
    new[:-1, 1:] -= s * np.outer(up, down) * d
    new[1:, 1:] += c * np.outer(down, down) * d
    return new / k


def matrices(j):
    n = _twice(j)
    beside = np.sqrt(np.arange(1.0, n + 1) * np.arange(n, 0, -1)) / 2  # half of √(j(j+1) − m(m+1))
    up, down = np.diag(beside, 1), np.diag(beside, -1)
    return {"x": up + down, "y": 1j * (down - up), "z": np.diag(n / 2 - np.arange(n + 1.0))}


def rotation(j, angle):
    c, s = math.cos(angle / 2), math.sin(angle / 2)
    d = np.ones((1, 1))
    for _ in range(_twice(j)):
        d = grow(d, c, s)
    return d


def kernel(j, s=0.0):
    n = _twice(j)
    if not -1 <= s <= 1:
        raise ValueError(f"s must lie from -1 to 1, got {s}")
    m = np.arange(n // 2 + 1)                   # from the top down to the middle; the rest follows by symmetry
    down, back = (n - m) * (m + 1.0), m * (n - m + 1.0)
    out = np.zeros(n + 1)
    share = 1.0                                 # ⟨j j; k 0 | j j⟩, how much of its k-th multipole a sharp arrow has
    for k in range(n + 1):
        # The k-th multipole along the axis, from its own difference equation in m. From the top inwards it loses no digits.
        t = np.empty(len(m))
        t[0] = share * math.sqrt((2 * k + 1) / (n + 1))
        for i in range(len(m) - 1):
            t[i + 1] = ((down[i] + back[i] - k * (k + 1)) * t[i] - (back[i] * t[i - 1] if i else 0)) / down[i]
        t *= math.sqrt((2 * k + 1) / (n + 1)) * share ** -s
        out[:len(m)] += t
        out[len(m):] += (-1) ** k * t[: n + 1 - len(m)][::-1]
        share *= math.sqrt((n - k) / (n + k + 2))
    return out


def _count(n):
    if n != int(n) or not 2 <= n <= 1000:
        raise ValueError(f"n must be a whole number from 2 to 1000, got {n}")
    return int(n)


def twisted(n, angle):
    n = _count(n)
    size = np.empty(n + 1)
    size[0] = 2.0 ** (-n / 2)
    for k in range(n):
        size[k + 1] = size[k] * math.sqrt((n - k) / (k + 1))
    m = n / 2 - np.arange(n + 1)
    return size * np.exp(-1j * angle * m * m)


def twist(n, angle):
    n = _count(n)
    a = 1 - math.cos(2 * angle) ** (n - 2)
    b = 4 * math.sin(angle) * math.cos(angle) ** (n - 2)
    root = math.hypot(a, b)
    q = (n - 1) / 4
    mean = math.cos(angle) ** (n - 1)
    square = mean * mean
    # 1 + q(a − root), written so that nothing is lost where the two nearly cancel. For two spins it is 1 − |sin|, which vanishes along with the mean.
    if n == 2:
        least = square / (1 + abs(math.sin(angle)))
    else:
        least = 1 - q * b * b / (a + root) if a + root > 0 else 1.0
    return {"mean": mean, "least": least, "most": 1 + q * (a + root), "tilt": math.atan2(b, a) / 2 if root > 0 else math.pi / 4,
            "wineland": least / square if square > 0 else math.inf}


def _state(state):
    psi = np.asarray(state, dtype=complex)
    if psi.ndim != 1 or not 2 <= len(psi) <= 1001:
        raise ValueError(f"a state is a list of 2 to 1001 numbers, got the shape {psi.shape}")
    return psi, len(psi) - 1


def _ladder(n):
    """What J₊ makes of the state k + 1 places from the top, for k from 0."""
    k = np.arange(n)
    return np.sqrt((k + 1.0) * (n - k))


def evolve(state, t, field=(0, 0, 0), twist=((0, 0, 0), (0, 0, 0), (0, 0, 0))):
    psi, n = _state(state)
    b, x = np.asarray(field, dtype=float), np.asarray(twist, dtype=float)
    if b.shape != (3,) or x.shape != (3, 3) or not (np.isfinite(b).all() and np.isfinite(x).all() and np.isfinite(t)):
        raise ValueError("field is three finite numbers, twist three rows of three, and t a finite time")
    if (x != x.T).any():
        raise ValueError("twist must be symmetric")
    m = n / 2 - np.arange(n + 1)
    r = _ladder(n)
    # H joins a state to its next two neighbours at most.
    flat = x[2, 2] * m**2 + (x[0, 0] + x[1, 1]) / 2 * (n / 2 * (n / 2 + 1) - m**2) + b[2] * m
    one = r * (complex(b[0], -b[1]) + complex(x[0, 2], -x[1, 2]) * (2 * m[1:] + 1)) / 2
    two = r[:-1] * r[1:] * complex(x[0, 0] - x[1, 1], -2 * x[0, 1]) / 4
    middle = (flat.max() + flat.min()) / 2
    flat = flat - middle
    reach = np.abs(flat)
    for off in (one, two):
        if len(off):
            reach[: len(off)] += np.abs(off)
            reach[-len(off):] += np.abs(off)
    phase = reach.max() * abs(t)
    if phase > 1e5:
        raise ValueError("t is too long: over 100000 radians for the fastest part of the state")
    steps = max(1, math.ceil(phase / 2))
    dt = t / steps
    for _ in range(steps):
        term, size = psi, np.linalg.norm(psi)
        for k in range(1, 60):
            new = flat * term
            new[:-1] += one * term[1:]
            new[1:] += one.conj() * term[:-1]
            if n > 1:
                new[:-2] += two * term[2:]
                new[2:] += two.conj() * term[:-2]
            term = new * (-1j * dt / k)
            psi = psi + term
            if np.linalg.norm(term) <= 1e-17 * size:
                break
    return psi * np.exp(-1j * middle * t)


def moments(state):
    psi, n = _state(state)
    size = np.linalg.norm(psi)
    if not (size > 0 and np.isfinite(size)):
        raise ValueError("the zero state has no moments")
    psi = psi / size
    r = _ladder(n)
    up, down = np.zeros(n + 1, dtype=complex), np.zeros(n + 1, dtype=complex)
    up[:-1], down[1:] = r * psi[1:], r * psi[:-1]
    turned = np.array([(up + down) / 2, (up - down) / 2j, (n / 2 - np.arange(n + 1)) * psi])
    arrow = (turned @ psi.conj()).real
    # What is left of J ψ across ψ: its products are the covariances, with nothing large to cancel.
    rest = turned - arrow[:, None] * psi
    spread = (rest.conj() @ rest.T).real
    return {"arrow": arrow / (n / 2), "spread": (spread + spread.T) / 2 / (n / 4)}


def squeezing(state):
    it = moments(state)
    arrow, v = it["arrow"], it["spread"]
    mean = float(np.linalg.norm(arrow))
    u = arrow / mean if mean > 1e-9 else np.array([1.0, 0, 0])
    flat = math.hypot(u[0], u[1])
    a = np.array([-u[1], u[0], 0]) / flat if flat > 1e-9 else np.array([0, 1.0, 0])
    b = np.cross(u, a)
    aa, bb, ab = a @ v @ a, b @ v @ b, a @ v @ b
    root = math.hypot((aa - bb) / 2, ab)
    least = max((aa + bb) / 2 - root, 0.0)
    return {"mean": mean, "least": float(least), "most": float((aa + bb) / 2 + root), "tilt": math.atan2(2 * ab, aa - bb) / 2,
            "wineland": float(least / mean**2) if mean > 1e-9 else math.inf, "fisher": float(np.linalg.eigvalsh(v)[-1])}
