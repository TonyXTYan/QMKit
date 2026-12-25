"""The definitions of Recurrence, SpinTurn, SpinTwist and Fock, written out as they stand in Lean. See `../model.py`."""
from math import comb as choose, erf, lgamma

import numpy as np

from model import *                                                              # noqa: F401,F403


# needs, at the top of model.py: from math import comb as choose, erf, lgamma
# --- Recurrence.lean, SpinTurn.lean, SpinTwist.lean and Fock.lean
def beside(n, i): return np.sqrt((i + 1) * (n - i)) / 2


def spinMatrices(n):
    """`up`, `down` and `level`, put together as Jx, Jy and Jz."""
    a, b = np.indices((n + 1, n + 1))
    up = np.where(b == a + 1, beside(n, np.minimum(a, n)), 0)
    down = np.where(a == b + 1, beside(n, np.minimum(b, n)), 0)
    return up + down, 1j * (down - up), np.diag(n / 2 - np.arange(n + 1))


def grown(c, s, n):
    """`grow`, `n` times over, entry by entry."""
    d = np.ones((1, 1))
    for k in range(1, n + 1):
        new, r = np.zeros((k + 1, k + 1)), np.sqrt
        for a in range(k + 1):
            for b in range(k + 1):
                new[a, b] = ((c * r(k - a) * r(k - b) * d[a, b] if a < k and b < k else 0) + (s * r(a) * r(k - b) * d[a - 1, b] if a and b < k else 0)
                             - (s * r(k - a) * r(b) * d[a, b - 1] if a < k and b else 0) + (c * r(a) * r(b) * d[a - 1, b - 1] if a and b else 0)) / k
        d = new
    return d


def turned(n, angle):
    """The right-hand side of `turn_eq`: the exponential of the angle times down - up."""
    values, v = np.linalg.eigh(spinMatrices(n)[1])
    return ((v * np.exp(-1j * angle * values)) @ v.conj().T).real


def twisted(n, chi):
    """`sizes_sq` with the phases of `twisted`."""
    m = n / 2 - np.arange(n + 1)
    return np.sqrt([float(F(choose(n, k), 2**n)) for k in range(n + 1)]) * np.exp(-1j * chi * m * m)


def spinMoments(n, psi):
    """The right-hand sides of `moments_eq`."""
    v, J = psi / np.sqrt(np.sum(abs(psi)**2)), spinMatrices(n)
    mean = np.array([np.vdot(v, A @ v).real for A in J])
    return mean / (n / 2), np.array([[(np.vdot(v, (A @ B + B @ A) @ v).real / 2 - a * b) / (n / 4) for B, b in zip(J, mean)] for A, a in zip(J, mean)])


def hypot(x, y): return np.sqrt(x**2 + y**2)


def squeezing(w, v):
    mean = np.sqrt(np.sum(w**2))
    u = w / mean if mean > 1e-9 else np.array([1., 0, 0])
    f = hypot(u[0], u[1])
    a = np.array([-u[1] / f, u[0] / f, 0]) if f > 1e-9 else np.array([0, 1., 0])
    b = np.array([u[1] * a[2] - u[2] * a[1], u[2] * a[0] - u[0] * a[2], u[0] * a[1] - u[1] * a[0]])
    along = lambda p, q: sum(p[i] * v[i, j] * q[j] for i in range(3) for j in range(3))
    aa, bb, ab = along(a, a), along(b, b), along(a, b)
    root = hypot((aa - bb) / 2, ab)
    return [mean, max((aa + bb) / 2 - root, 0), (aa + bb) / 2 + root, np.arctan2(2 * ab, aa - bb) / 2]


def twist(n, chi):
    """`twist_least` for the least of the three ways, and the rest of `twist`."""
    a, b, q = 1 - np.cos(2 * chi)**(n - 2), 4 * np.sin(chi) * np.cos(chi)**(n - 2), (n - 1) / 4
    root = hypot(a, b)
    return [np.cos(chi)**(n - 1), 1 + q * (a - root), 1 + q * (a + root), np.arctan2(b, a) / 2 if root > 0 else np.pi / 4]


def lower(size):
    return np.array([[np.sqrt(y) if y == x + 1 else 0. for y in range(size)] for x in range(size)])


def poisson(mean, n):
    """`poisson_eq`."""
    return np.exp(n * np.log(mean) - mean - lgamma(n + 1)) if mean else float(n == 0)


def coherentState(alpha, size):
    """`coherent_eq`, and `beyond`."""
    mean = abs(alpha)**2
    return (np.array([np.sqrt(poisson(mean, n)) * np.exp(1j * n * np.angle(alpha)) for n in range(size)]),
            sum(poisson(mean, n) for n in range(size, size + int(mean + 60 * np.sqrt(mean + 1)) + 60)))


def kron(p, A, B):
    n = len(A) * p
    return np.array([[A[x // p, y // p] * B[x % p, y % p] for y in range(n)] for x in range(n)])


def mode(sizes, j):
    after = int(np.prod(sizes[j + 1:]))
    return kron(after, kron(sizes[j], np.eye(int(np.prod(sizes[:j]))), lower(sizes[j])), np.eye(after))


def fermion(n, j):
    """`string` of `factor`."""
    out = np.ones((1, 1))
    for k in range(n):
        out = kron(2, out, np.diag([1., -1.]) if k < j else lower(2) if k == j else np.eye(2))
    return out


def beamSplitter(first, second, theta, phi, psi):
    """`split_exact`: the exponential of `exchange` on each total, by its eigenvalues, and what does not fit."""
    out, lost = np.zeros((first, second), complex), 0.0
    for total in range(first + second - 1):
        H = np.zeros((total + 1, total + 1), complex)
        for m in range(total + 1):
            for n in range(total + 1):
                H[m, n] = (np.exp(1j * phi) * np.sqrt((total - m) * n) if n == m + 1 else 0) + (np.exp(-1j * phi) * np.sqrt((total - n) * m) if m == n + 1 else 0)
        values, v = np.linalg.eigh(H)
        came = np.array([psi[total - n, n] if n < second and total - n < first else 0 for n in range(total + 1)])
        went = (v * np.exp(-1j * theta * values)) @ (v.conj().T @ came)
        for n in range(total + 1):
            if n < second and total - n < first:
                out[total - n, n] = went[n]
            else:
                lost += abs(went[n])**2
    return out, lost


def tame(before, now, power):
    size = max(abs(before), abs(now))
    return (before / size, now / size, power + np.log(size)) if size > 1e100 or 0 < size < 1e-100 else (before, now, power)


def whole(now, power): return now * np.exp(power / 2) * np.exp(power / 2)
