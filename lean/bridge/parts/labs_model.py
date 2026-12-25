"""The definitions of Clouds, ClockSchemes, SlitExist, BallPairs and CollapseSums, written out as they stand in Lean. See `../model.py`."""
import numpy as np

from model import *                                                              # noqa: F401,F403


# --- Clouds.lean, SlitExist.lean, ClockSchemes.lean, BallPairs.lean and CollapseSums.lean: more of the labs' own formulas


def quad(f, a, b, n=60, parts=8):
    """An integral that Lean has as such, by Gauss and Legendre's rule on some equal parts."""
    u, w = np.polynomial.legendre.leggauss(n)
    h = (b - a) / parts
    return sum(h / 2 * np.sum(w * f(a + h * (k + (u + 1) / 2))) for k in range(parts))


def steep(r, t): return (np.exp(2 * r) * np.cos(t) + 1j * np.sin(t)) / (np.cos(t) + 1j * np.exp(2 * r) * np.sin(t))


def cloud(r, t, y):
    """The wave of the squeezed ion, with the factor `front`."""
    front = (np.exp(2 * r) / np.pi)**.25 * np.exp(-.5j * quad(lambda u: steep(r, u), 0, t, parts=40))
    return front * np.exp(-steep(r, t) * y**2 / 2)


def cloudsMeet(r, t, u):
    """The left side of `clouds_overlap`."""
    y = np.linspace(-9, 9, 4001) * np.exp(r)
    return abs(np.sum(cloud(r, t, y).conj() * cloud(r, u, y))) * (y[1] - y[0])


def codeVelocity(sigma, c, y, t, near):
    s = 4 * sigma**2
    a, b, u = s / (s**2 + 4 * t * t), -2 * t / (s**2 + 4 * t * t), y - c
    r = np.exp(-a * (u * u - near))
    p, q = r * np.cos(-b * u * u), r * np.sin(-b * u * u)
    re, im, dre, dim = p.sum(), q.sum(), -(2 * u * (a * p - b * q)).sum(), -(2 * u * (a * q + b * p)).sum()
    return (dim * re - dre * im) / (re * re + im * im)


def shareAt(sigma, c, t):
    """`share` of SlitExist.lean at the time t, on a fine list of places: `|ψ|²` added up from far below, over the whole."""
    reach = np.max(np.abs(c)) + 9 * (sigma**2 + t * t / (4 * sigma**2))**.5
    y = np.linspace(-reach, reach, 40001)
    d = np.abs(sum(np.exp(-(y - m)**2 / (4 * sigma**2 + 2j * t)) for m in c))**2
    sums = np.concatenate([[0], np.cumsum((d[1:] + d[:-1]) / 2)])
    return y, sums / sums[-1]


def placeOf(sigma, c, t, u):
    """The one place that `place_exists` gives."""
    y, s = shareAt(sigma, c, t)
    return np.interp(u, s, y)


def pulse(w, nu, t): return (2 / (np.pi**.5 * w))**.5 * np.exp(-2 * t**2 / w**2 - 2j * np.pi * nu * t)


def latePulse(w, nu, d):
    """The left side of `late_pulse`."""
    t = np.linspace(-6, 6, 2001) * w + d / 2
    return np.sum(pulse(w, nu, t).conj() * pulse(w, nu, t - d)) * (t[1] - t[0])


def pace(g, C, z, v): return (g * z - v**2 / 2) / C**2


def side(g, C, gap, top, apex, a, b):
    fall = lambda t: top - g * (t - apex)**2 / 2
    return quad(lambda t: pace(g, C, fall(t) + gap / 2, -g * (t - apex)) - pace(g, C, fall(t) - gap / 2, -g * (t - apex)), a, b)


def closing(g, C, gap, top, apex, last, w):
    def f(t):
        z, near, v = top - g * (t - apex)**2 / 2, gap / 2 - w / 2 * (t - last), -g * (t - apex)
        return pace(g, C, z + near, v - w / 2) - pace(g, C, z - near, v + w / 2)
    return quad(f, last, last + gap / w)


def trip(v, T, t): return v if t < T else -v if t < 2 * T else v if t < 3 * T else -v
def path1(one, v, T, t): return trip(v, T, t) if one or t < 2 * T else 0
def path0(one, v, T, t): return 0 if one or t < 2 * T else trip(v, T, t)


def twinLead(one, C, v, T, t):
    """The left side of `twin_lead`: the same all along each leg."""
    ends = [min(k * T, t) for k in range(5)]
    return sum((b - a) * (pace(0, C, 0, path1(one, v, T, (a + b) / 2)) - pace(0, C, 0, path0(one, v, T, (a + b) / 2))) for a, b in zip(ends, ends[1:]) if b > a)


def pairs(a, s): return 3 * (s / a)**2 * (1 - .75 * (s / a) + (s / a)**3 / 16) / a


def ballShare(a, d):
    """`share` of BallPairs.lean, with the mean over the directions as an integral, as `mean_pairs` has it."""
    c, w = np.polynomial.legendre.leggauss(40)
    f = lambda s: -np.exp(-s**2 / 4) * (np.expm1((2 * s[:, None] * d * c - d**2) / 4) @ w) / 2
    return quad(lambda s: pairs(a, s) * f(s), 0, min(2 * a, 24), parts=12)


def erfCode(a, eps=1e-17):
    """The loop of `erf`, with where it stops."""
    term, total, n = a, a, 1
    while term > eps * total:
        term *= 2 * a * a / (2 * n + 1)
        total += term
        n += 1
    return 2 / np.pi**.5 * np.exp(-a * a) * total, n - 1
