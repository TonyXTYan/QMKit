"""The definitions of Cooling, written out as they stand in Lean. See `../model.py`."""
import math

import numpy as np

SIDE, SPIN, SLOPE, UP = (1, -1), (-1, -1, 1), (-.5, -.5, 1), (1, 0, -1)


def share(t):
    return ((1 + t) ** 2 / 4, (1 - t**2) / 2, (1 - t) ** 2 / 4)


def taken(g, L, D):
    """All parts at once."""
    apart = (D[:, None] - D[None, :]) ** 2
    return g / 2 * L / (1 + (L / (1 + 4 * apart / (1 + L.sum() / 2))).sum(1) + 4 * D**2)


class Setting:
    def __init__(self, d, s, gradient, w, moment, g, k, hb):
        self.d, self.s, self.gradient, self.w, self.moment, self.g, self.k, self.hb = d, s, gradient, w, moment, g, k, hb
        full = 1 + 6 * s + 4 * (d / g) ** 2
        self.damping = -8 * hb * k**2 * s * (d / g) / full**2
        self.stiffness = self.damping * moment * gradient / (hb * k)
        self.kT = hb * g * full / (-8 * (d / g))
        self.best = -g * math.sqrt(1 + 6 * s) / 2, hb * g * math.sqrt(1 + 6 * s) / 2

    def rates(self, x, v):
        field = [self.moment * self.gradient / (self.hb * self.g) * SLOPE[a] * x[a] for a in range(3)]
        size = math.sqrt(sum(b * b for b in field))
        along = [float(a == 2) if size == 0 else field[a] / size for a in range(3)]
        L, D = [], []
        for a in range(3):
            bright = self.s * math.exp(-self.w * sum(x[i] ** 2 for i in range(3) if i != a))
            for side in SIDE:
                for q in range(3):
                    L.append(bright * share(side * (SPIN[a] * along[a]))[q])
                    D.append(self.d / self.g - (side * (self.k / self.g * v[a]) + UP[q] * size))
        return taken(self.g, np.array(L), np.array(D)).reshape(6, 3).sum(1)

    def force(self, x, v):
        r = self.rates(x, v)
        return [self.hb * self.k * (r[2 * a] - r[2 * a + 1]) for a in range(3)]
