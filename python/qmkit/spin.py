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


def rotation(j, angle):
    c, s = math.cos(angle / 2), math.sin(angle / 2)
    d = np.ones((1, 1))
    for _ in range(_twice(j)):
        d = grow(d, c, s)
    return d


def kernel(j):
    n = _twice(j)
    m = n / 2 - np.arange(n + 1)
    p = [np.full(n + 1, 1 / math.sqrt(n + 1))]
    out = p[0] / math.sqrt(n + 1)
    # The polynomials in m that are orthonormal over its values, each made from the one before and cleaned twice.
    for k in range(1, n + 1):
        v = m * p[-1]
        for _ in range(2):
            for q in p:
                v = v - np.dot(q, v) * q
        v = v / math.sqrt(np.dot(v, v))
        p.append(v)
        out = out + math.sqrt((2 * k + 1) / (n + 1)) * v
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
