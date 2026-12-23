"""Watching a state so often that it stays: the quantum Zeno effect (spec/api.md, `zeno`)."""

import cmath
import math

from ._check import positive, positive_int


def driven(n, angle=math.pi):
    positive_int(n=n)
    return math.cos(angle / (2 * n)) ** (2 * n)


def population(n, angle=math.pi):
    positive_int(n=n)
    return (1 + math.cos(angle / n) ** n) / 2


def _fraction(x):
    """(1 − e^{−x})/x, and the same less 1. Each keeps its digits, the one for large x and the other for small x."""
    if abs(x) > 1:
        whole = (1 - cmath.exp(-x)) / x
        return whole, whole - 1
    total = term = -x / 2
    k = 2
    while abs(term) > 1e-17 * abs(total):
        k += 1
        term *= -x / k
        total += term
    return 1 + total, total


def _log_tail(y):
    """log(1 + y) − y for y up to 0.3, to its last digits for small y too."""
    power = -y * y
    total = term = power / 2
    k = 2
    while abs(term) > 1e-17 * abs(total):
        k += 1
        power *= -y
        term = power / k
        total += term
    return total


class Decay:
    def __init__(self, rate, width, detuning=0.0):
        positive(rate=rate, width=width)
        self.rate, self.width, self.detuning = float(rate), float(width), float(detuning)
        self.golden = rate / (1 + (detuning / width) ** 2)
        self.zeno_time = math.sqrt(2 / (rate * width))

    def _slow(self, t):
        # With a = (μ − D)/2 the amplitude is e^{−at}(1 + at·(1 − e^{−Dt})/(Dt)), which cannot overflow and has no trouble at D = 0. In a slow
        # decay a is a small difference of large numbers, so it is written as rate·width/(μ + D). In one that swings fast it is not,
        # and there its phase has to keep in step with D's. Returns at, that fraction, and it less 1.
        mu = complex(self.width, -self.detuning)
        pull = self.rate * self.width
        d = cmath.sqrt(mu * mu - 2 * pull)
        a = pull / (mu + d) if 2 * pull < abs(mu) ** 2 else (mu - d) / 2
        return a * t, *_fraction(d * t)

    def amplitude(self, t):
        at, fraction, _ = self._slow(t)
        return cmath.exp(-at) * (1 + at * fraction)

    def survival(self, t):
        return abs(self.amplitude(t)) ** 2

    def _log_survival(self, t):
        # Not the logarithm of survival(t), which has no digits left once that rounds to 1.
        at, fraction, tail = self._slow(t)
        y = at * fraction
        if y == -1:
            return -math.inf
        return 2 * (cmath.log(1 + y) - at if max(abs(at), abs(y)) > 0.3 else at * tail + _log_tail(y)).real

    def watched(self, t, n):
        positive_int(n=n)
        return math.exp(n * self._log_survival(t / n))

    def watched_rate(self, interval):
        positive(interval=interval)
        return -self._log_survival(interval) / interval


decay = Decay
