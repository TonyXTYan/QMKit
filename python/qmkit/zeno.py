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


class Decay:
    def __init__(self, rate, width, detuning=0.0):
        positive(rate=rate, width=width)
        self.rate, self.width, self.detuning = float(rate), float(width), float(detuning)
        self.golden = rate / (1 + (detuning / width) ** 2)
        self.zeno_time = math.sqrt(2 / (rate * width))

    def amplitude(self, t):
        mu = complex(self.width, -self.detuning)
        d = cmath.sqrt(mu * mu - 2 * self.rate * self.width)
        z = d * t / 2
        # Written with e^{−(μ ∓ d)t/2}, which cannot overflow; near d = 0 the ratio sinh(z)/d goes over to t/2.
        up, down = cmath.exp(-(mu - d) * t / 2), cmath.exp(-(mu + d) * t / 2)
        ratio = cmath.exp(-mu * t / 2) * t / 2 * (1 + z * z / 6 * (1 + z * z / 20)) if abs(z) < 1e-2 else (up - down) / (2 * d)
        return (up + down) / 2 + mu * ratio

    def survival(self, t):
        return abs(self.amplitude(t)) ** 2

    def watched(self, t, n):
        positive_int(n=n)
        return self.survival(t / n) ** n

    def watched_rate(self, interval):
        positive(interval=interval)
        s = self.survival(interval)
        return -math.log(s) / interval if s > 0 else math.inf


decay = Decay
