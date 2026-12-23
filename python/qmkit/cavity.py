"""An atom of two levels in a cavity, after Jaynes and Cummings (spec/api.md, `cavity`)."""

import math

import numpy as np

from ._check import count_of, positive
from ._operator import state


class JaynesCummings:
    def __init__(self, g, delta=0.0, hbar=1.0):
        positive(g=g, hbar=hbar)
        self.g, self.delta, self.hbar = float(g), float(delta), float(hbar)

    def rabi(self, n):
        count_of(0, n=n)
        return math.hypot(self.delta, 2 * self.g * math.sqrt(n + 1))

    def levels(self, n):
        half = self.hbar * self.rabi(n) / 2
        return (-half, half)

    def excited(self, amplitudes, t):
        weight = np.abs(state(amplitudes, "amplitudes")) ** 2
        strong = 4 * self.g**2 * np.arange(1, weight.size + 1)
        square = self.delta**2 + strong
        t = np.asarray(t, dtype=float)
        out = np.sum(weight) - np.sin(np.multiply.outer(t, np.sqrt(square)) / 2) ** 2 @ (weight * strong / square)
        return float(out) if t.ndim == 0 else out


def jaynes_cummings(g, delta=0.0, hbar=1.0):
    return JaynesCummings(g, delta, hbar)
