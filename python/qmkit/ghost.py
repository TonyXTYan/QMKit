"""Ghost imaging with pairs of particles: entangled, sharing a place only, or thermal light (spec/api.md, `ghost`)."""

import math

import numpy as np

from ._check import positive

PLANES = ("position", "momentum")
_erf = np.vectorize(math.erf, otypes=[float])


def _gauss(x, var):
    return np.exp(-x * x / (2 * var)) / math.sqrt(2 * math.pi * var)


def _rects(rects):
    r = np.asarray(rects, dtype=float)
    if r.ndim != 2 or r.shape[0] < 1 or r.shape[1] != 4 or not (np.all(r[:, 0] < r[:, 1]) and np.all(r[:, 2] < r[:, 3])):
        raise ValueError("an object is a list of rectangles [x0, x1, y0, y1] with x0 < x1 and y0 < y1")
    return r


class Source:
    """`parts` maps each plane to its Gaussian parts: (weight, variance on each side, covariance), the same along x and y."""

    def __init__(self, position, momentum):
        self._parts = {"position": position, "momentum": momentum}
        minus = sum(w * 2 * (v - c) for w, v, c in position)
        plus = sum(w * 2 * (v + c) for w, v, c in momentum)
        self.product = math.sqrt(minus * plus)

    def parts(self, plane):
        if plane not in PLANES:
            raise ValueError(f"plane must be one of {PLANES}, got {plane!r}")
        return [{"weight": w, "var": v, "cov": c} for w, v, c in self._parts[plane]]

    def joint(self, plane, first, second):
        total = 0.0
        for p in self.parts(plane):
            left, slope = p["var"] - p["cov"] ** 2 / p["var"], p["cov"] / p["var"]
            total += p["weight"] * math.prod(float(_gauss(a, p["var"]) * _gauss(b - slope * a, left)) for a, b in zip(first, second))
        return total

    def beam(self, plane, x, y):
        x, y = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, y))
        return sum(p["weight"] * np.outer(_gauss(x, p["var"]), _gauss(y, p["var"])) for p in self.parts(plane))

    def click(self, plane, rects):
        r = _rects(rects)
        total = 0.0
        for p in self.parts(plane):
            e = _erf(r / math.sqrt(2 * p["var"]))
            total += p["weight"] * float(np.sum((e[:, 1] - e[:, 0]) * (e[:, 3] - e[:, 2]))) / 4
        return total

    def image(self, plane, rects, x, y):
        r = _rects(rects)
        x, y = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, y))
        out = np.zeros((x.size, y.size))
        for p in self.parts(plane):
            slope, width = p["cov"] / p["var"], math.sqrt(2 * (p["var"] - p["cov"] ** 2 / p["var"]))

            def side(q, lo, hi):
                e = _erf((np.stack([lo, hi])[:, :, None] - slope * q) / width)
                return _gauss(q, p["var"]) * (e[1] - e[0]) / 2

            out += p["weight"] * side(x, r[:, 0], r[:, 1]).T @ side(y, r[:, 2], r[:, 3])
        return out


def entangled(delta, spread):
    positive(delta=delta, spread=spread)
    d, s = delta**2, spread**2
    return Source([(1.0, s + d / 4, s - d / 4)], [(1.0, 1 / (16 * s) + 1 / (4 * d), 1 / (16 * s) - 1 / (4 * d))])


def classical(delta, spread):
    positive(delta=delta, spread=spread)
    d, s = delta**2, spread**2
    if d > 4 * s:
        raise ValueError("classical pairs need delta <= 2 spread")
    return Source([(1.0, s + d / 4, s - d / 4)], [(1.0, 1 / (2 * d), 0.0)])


def thermal(delta, spread):
    positive(delta=delta, spread=spread)

    def parts(var, grain):
        minus, plus = 2 * var * grain / (2 * var + grain), var / 2   # of the bunched pairs: x₁ − x₂ and (x₁ + x₂)/2
        r = minus / (2 * var)
        return [(1 / (1 + r), var, 0.0), (r / (1 + r), plus + minus / 4, plus - minus / 4)]

    d, var = delta**2, spread**2
    k = 1 / (4 * var) + 1 / (2 * d)
    return Source(parts(var, d), parts(k, d * k / var))
