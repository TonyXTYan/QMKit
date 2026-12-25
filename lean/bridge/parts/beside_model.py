"""The definitions of FreeFlight, RiceMele, PumpSteps, PumpIndex, PumpMesh, Kutta, Stirap, StirapRun, StirapBooks and Contracts, written out as they stand in Lean. See `../model.py`."""
import numpy as np

from model import *                                                              # noqa: F401,F403


# FreeFlight.lean: gx and gy are Grids of `model.py`
def toK2(gx, gy, psi):
    """The right-hand side of `toK2_eq`."""
    return gx.dx * gy.dx / (2 * np.pi) * np.einsum("ij,ai,bj->ab", psi, np.exp(-1j * np.outer(gx.k, gx.x)), np.exp(-1j * np.outer(gy.k, gy.x)))


def fromK2(gx, gy, phi):
    """The right-hand side of `fromK2_eq`."""
    return gx.dk * gy.dk / (2 * np.pi) * np.einsum("ab,ai,bj->ij", phi, np.exp(1j * np.outer(gx.k, gx.x)), np.exp(1j * np.outer(gy.k, gy.x)))


def flown(gx, gy, m, hb, t, psi):
    return fromK2(gx, gy, turn(-(hb * t / (2 * m)) * np.add.outer(gx.k ** 2, gy.k ** 2), toK2(gx, gy, psi)))


def farPhi(gx, gy, s, psi):
    return toK2(gx, gy, turn(np.add.outer(gx.x ** 2, gy.x ** 2) / (2 * s), psi))


def kernel(m, hb, t, a, b):
    """`Paths.kernel`."""
    return np.sqrt(m / (2 * np.pi * hb * t)) * np.exp(1j * (m * (b - a) ** 2 / (2 * t) / hb - np.pi / 4))


def spreads(gx, gy, m, hb, psi, t, x, y):
    """The sum of the propagators of open space, which `detector_fresnel` says that `detector` is, at the places x and y."""
    return np.einsum("ij,ia,jb->ab", psi, kernel(m, hb, t, gx.x[:, None], x[None]), kernel(m, hb, t, gy.x[:, None], y[None])) * gx.dx * gy.dx


def score(gx, gy, s, psi):
    distance = np.sum(np.abs(np.abs(farPhi(gx, gy, s, psi)) ** 2 - np.abs(toK2(gx, gy, psi)) ** 2) * (gx.dk * gy.dk) / 2)
    return max(0, min(1, 1 - distance))


def painted(z, chosen, w):
    a = np.angle(z)
    return abs(z) * np.exp(1j * (a + w * np.angle(np.cos(chosen - a) + 1j * np.sin(chosen - a))))


# RiceMele.lean, PumpSteps.lean and PumpMesh.lean: p is (J, δ, Δ, b)
def cross(a, b): return np.array([a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]])
def inner(p, th): return p[0] + p[1] * np.cos(th)
def outer(p, th): return p[0] - p[1] * np.cos(th)
def field(p, k, th): return np.array([inner(p, th) + outer(p, th) * np.cos(k), outer(p, th) * np.sin(k), p[2] * np.sin(th) + p[3]])
def speed(p, k, th): return np.array([-outer(p, th) * np.sin(k), outer(p, th) * np.cos(k), 0])
def size(v): return np.sqrt(v @ v)


def rotate(s, d, t):
    m = size(d)
    if m == 0:
        return s
    a = 1 / m * d
    return np.cos(2 * m * t) * s + np.sin(2 * m * t) * cross(a, s) + (a @ s * (1 - np.cos(2 * m * t))) * a


def lifted(s, d): return (1 + s @ d / size(d)) / 2 if size(d) > 1e-12 else .5
def bowl(p, x): return 4 * p[1] ** 2 * (1 - x ** 2) + (p[2] * x + p[3]) ** 2


def gap(p):
    A = p[2] * p[2] - 4 * p[1] * p[1]
    low = min(bowl(p, -1), bowl(p, 1))
    return 2 * np.sqrt(max(0, min(low, bowl(p, max(-1, min(1, -p[2] * p[3] / A)))) if A > 0 else low))


def ideal(p, way): return way if abs(p[3]) < p[2] else 0


def ran(p, w, nk, hs):
    """`ran`: the spins, q and the time after steps of the lengths hs."""
    ks = [-np.pi + 2 * np.pi * j / nk for j in range(nk)]
    spins, q, t = [-1 / size(field(p, k, 0)) * field(p, k, 0) for k in ks], 0.0, 0.0
    for h in hs:
        c = w * (t + h / 2)
        half = [rotate(s, field(p, k, c), h / 2) for s, k in zip(spins, ks)]
        q += h * sum(s @ speed(p, k, c) for s, k in zip(half, ks)) / nk
        spins, t = [rotate(s, field(p, k, c), h / 2) for s, k in zip(half, ks)], t + h
    return ks, spins, q, t


def lower(d):
    x, y, z = 1 / size(d) * d
    if z >= 0:
        a = np.sqrt((1 + z) / 2)
        return np.array([-x / (2 * a) + 1j * y / (2 * a), a])
    a = np.sqrt((1 - z) / 2)
    return np.array([a, -x / (2 * a) - 1j * y / (2 * a)])


def meshIndex(u):
    """`meshIndex`, for the states u[j][l]."""
    m, n, over, total = len(u), len(u[0]), lambda a, b: np.angle(np.vdot(a, b)), 0.0
    for j in range(m):
        for l in range(n):
            a, b, c, d = u[j][l], u[(j + 1) % m][l], u[(j + 1) % m][(l + 1) % n], u[j][(l + 1) % n]
            r = over(a, b) + over(b, c) + over(c, d) + over(d, a)
            total += np.angle(np.cos(r) + 1j * np.sin(r))
    return total / (2 * np.pi)


# Kutta.lean, Stirap.lean, StirapRun.lean and StirapBooks.lean
def slope(P, S, D, d, G, v):
    p, s = P * .5, S * .5
    return np.array([p * v[3], -p * v[2], p * v[1] + D * v[3] + s * v[5] - G / 2 * v[2], -p * v[0] - D * v[2] - s * v[4] - G / 2 * v[3], s * v[3] + d * v[5], -s * v[2] - d * v[4]])


def dark(P, S):
    scale = max(abs(P), abs(S)); p, s = P / scale, S / scale; n = np.sqrt(p ** 2 + s ** 2)
    return np.array([s / n, 0, -p / n])


def pump(A, d, w, x): return A * np.exp(-.5 * ((x - d / 2) / w) ** 2)
def stokes(A, d, w, x): return A * np.exp(-.5 * ((x + d / 2) / w) ** 2)


def kutta(A, t, h, y):
    k1 = A(t, y); k2 = A(t + h / 2, y + h / 2 * k1); k3 = A(t + h / 2, y + h / 2 * k2); k4 = A(t + h, y + h * k3)
    return y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)


def evolved(T, A, d, w, D, dd, G, N):
    """`evolved`, `exposure` and `missed` at every step."""
    course = lambda t, v: slope(pump(A, d, w, t / T - .5), stokes(A, d, w, t / T - .5), D, dd, G, v)
    middle = lambda v: v[2] ** 2 + v[3] ** 2
    y, exposure = [np.array([1., 0, 0, 0, 0, 0])], [0.0]
    for i in range(N):
        y.append(kutta(course, i * (T / N), T / N, y[-1]))
        exposure.append(exposure[-1] + .5 * (T / N) * ((0 if i == 0 else middle(y[-2])) + middle(y[-1])))
    return y, exposure, [abs(v @ v + G * e - 1) for v, e in zip(y, exposure)]


# Contracts.lean
def clamp(v): return max(0, min(1, v))
def courier(F, m, T, A, D, P): return 1000 * min(1, F) * max(0, 1 - m) * min(1, D / T) * min(1, P / max(A, 1e-12)) * (.65 + .35 * clamp(1 - T / D))
def spare(a, b): return max(0, 1 - a / b)
def conveyor(time, deadline, error, tolerance, excitation, most): return 100 + 100 * spare(time, deadline) + 50 * spare(error, tolerance) + 50 * spare(excitation, most)


def find(s, t, lo, hi):
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if s[mid] > t else (mid, hi)
    return lo, hi
