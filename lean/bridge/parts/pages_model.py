"""The definitions of Patchy, SternGerlach, Galton, Photons, Fermions, Readings, Tones, Calming, Turned, Swings, Hunts, HomLines, Hills, Pages and Pulling, written out as they stand in Lean. See `../model.py`."""
from itertools import product
from math import comb as choose

import numpy as np

from spin_model import spinMatrices, turned as turn

PI = np.pi


# --- Patchy.lean
def pattern(f, h, w, k=0):
    """The chance to be found in place at every look that works, for one pattern."""
    if not w:
        return h(k + 1)
    return f(k + 1) * pattern(f, h, w[1:]) if w[0] else pattern(f, h, w[1:], k + 1)


def odds(miss, w): return np.prod([1 - miss if v else miss for v in w])
def mean(miss, f, h, m): return sum(odds(miss, w) * pattern(f, h, w) for w in product((True, False), repeat=m))


# --- SternGerlach.lean
def beam(n, angle, m):
    """The projector on beam `m` of a magnet at an angle."""
    v = turn(n, angle)[:, m]
    return np.outer(v, v)


def filter(n, rho, angle, after):
    """What a magnet leaves of the density matrix."""
    if after == "rejoin":
        return rho
    P = [beam(n, angle, m) for m in range(n + 1 if after == "look" else 1)]
    return sum(p @ rho @ p for p in P)


# --- Galton.lean: the ways of row `n`, `(j, false)` at the place `2j` and `(j, true)` at `2j + 1`
def peg(on, back, psi):
    """One row of pegs on amplitudes."""
    out = np.zeros(len(psi) + 2, complex)
    out[:-2:2] = on * psi[::2] + 1j * back * psi[1::2]
    out[3::2] = on * psi[1::2] + 1j * back * psi[::2]
    return out


def row(on, back, kept, f, rho):
    """The pegs on the columns and with the conjugate on the rows, what is noted, and the phases of a rough board."""
    half = np.array([peg(on, back, c) for c in rho.T]).T
    whole = np.array([peg(on, back, r.conj()).conj() for r in half])
    return np.exp(1j * (f[:, None] - f)) * np.where(np.eye(len(f)) > 0, 1, kept) * whole


def rowUnseen(on, back, kept, f, a): return np.exp(1j * f) * np.sqrt(kept) * peg(on, back, a)


# --- Photons.lean
def scaled(p): return p / np.sum(p)
def yes(period, shift, wrong, n): return wrong + (1 - 2 * wrong) * np.cos(PI * (n - shift) / period)**2
def negMulLog(x): return np.where(x > 0, -x * np.log(np.where(x > 0, x, 1)), 0)
def bits(x): return (negMulLog(x) + negMulLog(1 - x)) / np.log(2)
def worth(p, q): return bits(np.sum(p * q)) - np.sum(p * bits(q))
def thinned(p, stay, m): return sum(p[n] * (choose(n, m) * stay**m * (1 - stay)**(n - m)) for n in range(m, len(p)))
def more(p): return np.array([n * p[n - 1] if n else 0 for n in range(len(p))])
def fewer(p): return np.array([(n + 1) * p[n + 1] if n + 1 < len(p) else 0 for n in range(len(p))])


# --- Fermions.lean
def wave(side, modes, x, y): return np.exp(1j * (2 * PI / side * (modes[:, 0] * x + modes[:, 1] * y)))
def rest(e, v): return v - sum((np.vdot(d, v) * d for d in e), 0 * v)
def used(e, v): return sum(abs(np.vdot(d, v))**2 for d in e)


# --- Readings.lean
def along(n, a, k): return 1j**np.arange(n + 1) * turn(n, PI / 2 - a)[:, k]


def kraus(s, r, m): return np.exp(-(s * (m - r / s)**2) / 4) / (2 * PI * s)**.25


# --- Tones.lean: a pulse as `(ll, ul, uu, lu)`
def later(m, theta): return m[0], m[1] * np.exp(-1j * theta), m[2], m[3] * np.exp(1j * theta)


def pair(m, k, s, t):
    """The amplitude of the pair `(|l, l⟩ + |u, u⟩)/√2` to come out in the states `s` and `t`."""
    return ((m[1] if s else m[0]) * (k[1] if t else k[0]) + (m[2] if s else m[3]) * (k[2] if t else k[3])) / np.sqrt(2)


def imprint(ul, lu, near):
    half = np.angle(lu * np.conj(ul)) / 2
    return half + PI * np.floor((near - half) / PI + 1 / 2)


# --- Calming.lean
def breath(K, M, T): return np.sqrt((6 * K + 2 * M + 2 * T) / (2 * T))
def kick(s): return 1 / (8 * np.sqrt(PI) * s**3)


def slope(f, dx):
    """`slope` at every place of a ring."""
    return sum(w / dx * (np.roll(f, -k) - np.roll(f, k)) for k, w in ((1, 4 / 5), (2, -1 / 5), (3, 4 / 105), (4, -1 / 280)))


# --- Turned.lean
def search(marks, f, v):
    """A step on all places: the right ones get the phase of `f`, and then what differs from the mean the opposite one."""
    w = np.where(marks, f * v, v)
    return w.mean() + np.conj(f) * (w - w.mean())


# --- Swings.lean
def rate(delta, k): return np.sqrt(delta**2 + 4 * (k + 1))


def swing(delta, k, t):
    """`turn`: the excited atom with `k` photons first, and the one at rest with one more."""
    r = rate(delta, k); c, s = np.cos(r * t / 2), np.sin(r * t / 2) * delta / r
    beta = -2 * np.sin(r * t / 2) * np.sqrt(k + 1) / r
    return np.array([[c + 1j * s, 1j * beta], [1j * beta, c - 1j * s]])


def revival(delta, n): return PI * np.sqrt(4 * (n + 1) + delta * delta)


# --- Hunts.lean
gold = (np.sqrt(5) - 1) / 2


def keep(f, u, v, s):
    """One round of a hunt for a dip."""
    a, b = u(*s), v(*s)
    return (s[0], b) if f(a) < f(b) else (a, s[1])


# --- HomLines.lean
fwhm = 2 * np.sqrt(2 * np.log(2))
def square(x): return 1. if x == 0 else (np.sin(fwhm * x / 2) / (fwhm * x / 2))**2
def decay(x): return np.exp(-fwhm * abs(x))


# --- Hills.lean
def lower(n): return np.diag(np.sqrt(np.arange(1., n)), 1)
def place(n): return (lower(n) + lower(n).T) / np.sqrt(2)
def push(n): return -1j * (lower(n) - lower(n).T) / np.sqrt(2)


# --- Pages.lean
def carry(v, s):
    c, k = np.cos(2 * PI * s / 3), np.sin(2 * PI * s / 3) / (np.sqrt(3) / 2)
    return c * v[0] + k * (-v[0] + v[1] + v[0] / 2), c * v[1] + k * (-v[0] + v[1] / 2)


def about(v, k, angle):
    """`turned` in Pages.lean: an arrow turned about the axis `k`."""
    return v * np.cos(angle) + np.cross(k, v) * np.sin(angle) + k * (1 - np.cos(angle)) * (k @ v)


signs = np.array([[1, 1, 1], [-1, -1, 1], [1, -1, -1], [-1, 1, -1]])                 # `turns` in Teleport.lean
axes = np.array([[0, 0, 0], [0, 0, 1], [1, 0, 0], [0, 1, 0]])


def held(v, quality, slip, answer):
    arrow = quality * signs[answer] * v
    return arrow if answer == 0 else about(arrow, axes[answer], PI + slip)


ORBITS = {"bowtie": (2, 2), "horizontal": (1, 1), "vertical": (1, 0)}                # `bounces` and `foci`
def half(orbit, w): return np.exp(1j * PI * w) * (-1)**ORBITS[orbit][0] * (-1j)**ORBITS[orbit][1]


def jitter(depth, size): return np.sqrt(depth) / size
def psi(c, E, t): return c * np.exp(-1j * E * t)


spread = .6 * (np.arange(13) - 6.)
weight = np.exp(-(spread * spread) / 2)
def kept(m, noise): return np.sum(weight * np.cos(m * noise * spread)) / np.sum(weight)
def four(v): return max(abs(sum(v) - 2 * x) for x in v)
def chsh(q, one, two): return max(four((one[i], one[(i + q) % (4 * q)], two[i], two[(i + q) % (4 * q)])) for i in range(4 * q))


# --- Pulling.lean
def room(rho, i, j):
    """`middle` and `radius`, with the rest of the matrix in its eigenvectors."""
    others = [k for k in range(len(rho)) if k not in (i, j)]
    d, V = np.linalg.eigh(rho[np.ix_(others, others)]) if others else (np.zeros(0), np.zeros((0, 0)))
    C = rho[np.ix_([i, j], others)] @ V; held = d > 1e-10
    left = [rho[r, r].real - np.sum(abs(c[held])**2 / d[held]) for r, c in zip((i, j), C)]
    return np.sum(C[0, held] * C[1, held].conj() / d[held]), np.sqrt(max(left[0], 0) * max(left[1], 0))


def alone(m, r, z): return m + (r / abs(z - m) if r < abs(z - m) else 1) * (z - m)


def weighed(rho, i, p):
    was = rho[i, i].real; scale = np.sqrt([p / was if k == i else (1 - p) / (1 - was) for k in range(len(rho))])
    return rho * np.outer(scale, scale)


def unread(result, rho): return np.where(np.equal.outer(result, result), rho, 0)


def turnedOver(s):
    """`m` in `concurrence`, from the square root of the state."""
    return s.T @ np.diag([-1, 1, 1, -1]) @ s[::-1]
