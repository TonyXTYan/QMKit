"""The path integral of a free particle, one kink or many (spec/api.md, `paths`)."""

import math

import numpy as np

from ._check import positive


def _fresnel(x):
    """C(x) + iS(x), the integral of e^{iπu²/2} from 0 to x."""
    a = abs(x)
    if a == math.inf:
        out = 0.5 + 0.5j
    elif a < 1.6:                                  # the Taylor series, whose terms stay of order one here
        z = 0.5j * math.pi * a * a
        term, out, n = 1 + 0j, 1 + 0j, 0
        while abs(term) > 1e-18:
            n += 1
            term *= z / n
            out += term / (2 * n + 1)
        out *= a
    else:                                          # the continued fraction of the complementary error function
        b = 1 - 1j * math.pi * a * a
        c, d = 1e300, 1 / b
        h, n = d, -1
        for _ in range(200):
            n += 2
            step = -n * (n + 1)
            b += 4
            d = 1 / (step * d + b)
            c = b + step / c
            h *= c * d
            if abs(c * d - 1) < 1e-16:
                break
        q = math.pi * a * a / 2
        out = (0.5 + 0.5j) * (1 - complex(math.cos(q), math.sin(q)) * complex(a, -a) * h)
    return -out if x < 0 else out


def _out(x, v):
    return complex(v) if np.ndim(x) == 0 else v


class Free:
    def __init__(self, t, m=1.0, hbar=1.0):
        positive(t=t, m=m, hbar=hbar)
        self.t, self.m, self.hbar = float(t), float(m), float(hbar)

    def action(self, a, b):
        return self.m * (b - a) ** 2 / (2 * self.t)

    def kernel(self, a, b):
        size = math.sqrt(self.m / (2 * math.pi * self.hbar * self.t))
        turn = np.asarray(self.action(a, b), dtype=float) / self.hbar - math.pi / 4
        return _out(turn, size * np.exp(1j * turn))


class Kinked:
    """Straight from a at time 0 to y at t1, then straight to b at t1 + t2."""

    def __init__(self, t1, t2, m=1.0, hbar=1.0):
        positive(t1=t1, t2=t2)
        self.first, self.second, self.whole = Free(t1, m, hbar), Free(t2, m, hbar), Free(t1 + t2, m, hbar)
        self.t1, self.t2, self.m, self.hbar = float(t1), float(t2), float(m), float(hbar)
        self._stiff = m * (t1 + t2) / (t1 * t2)    # S = S_straight + ½ stiff (y − y_straight)²
        self.zone = math.sqrt(2 * math.pi * hbar / self._stiff)

    def straight(self, a, b):
        return (a * self.t2 + b * self.t1) / (self.t1 + self.t2)

    def action(self, a, y, b):
        return self.first.action(a, y) + self.second.action(y, b)

    def arrow(self, a, y, b):
        size = math.sqrt(self.m / (2 * math.pi * self.hbar * self.t1) * self.m / (2 * math.pi * self.hbar * self.t2))
        turn = np.asarray(self.action(a, y, b), dtype=float) / self.hbar - math.pi / 2
        return _out(turn, size * np.exp(1j * turn))

    def opening(self, a, b, y0, y1):
        if not y0 < y1:
            raise ValueError("an opening needs y0 < y1")
        scale, at = math.sqrt(2) / self.zone, self.straight(a, b)
        return complex(self.whole.kernel(a, b) * (_fresnel((y1 - at) * scale) - _fresnel((y0 - at) * scale)) / (1 + 1j))


def action(x, dt, m=1.0, V=None):
    positive(dt=dt, m=m)
    x = np.asarray(x, dtype=float)
    if x.ndim != 1 or x.size < 2:
        raise ValueError("a path needs at least two points")
    out = m / (2 * dt) * float(np.sum(np.diff(x) ** 2))
    if V is None:
        return out
    V = np.asarray(V, dtype=float)
    if V.shape != x.shape:
        raise ValueError(f"V must have one value per point of the path ({x.size})")
    return out - dt * float(np.sum(V[1:] + V[:-1])) / 2


def mean_arrow(kinks, spread):
    if int(kinks) != kinks or kinks < 0:
        raise ValueError(f"kinks must be a whole number from 0, got {kinks!r}")
    positive(spread=spread)
    return complex(1, -spread) ** (-kinks / 2)


free, kinked = Free, Kinked
