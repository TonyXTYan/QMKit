"""Two trapped ions entangled through the motion they share, after Mølmer and Sørensen (spec/api.md, `ions`)."""

import math

import numpy as np

from ._check import positive, positive_int


def _like(t, v):
    return v.item() if np.ndim(t) == 0 else v


class Gate:
    def __init__(self, coupling, detuning, nbar=0.0, heating=0.0):
        positive(coupling=coupling, detuning=abs(detuning))
        for name, v in (("nbar", nbar), ("heating", heating)):
            if not v >= 0:
                raise ValueError(f"{name} must not be negative, got {v}")
        self.coupling, self.detuning, self.nbar, self.heating = float(coupling), float(detuning), float(nbar), float(heating)
        self.radius = self.coupling / abs(self.detuning)
        self.loop_time = 2 * math.pi / abs(self.detuning)

    def displacement(self, t):
        return _like(t, np.asarray(-self.coupling / self.detuning * (np.exp(1j * self.detuning * np.asarray(t, dtype=float)) - 1)))

    def phase(self, t):
        turn = self.detuning * np.asarray(t, dtype=float)
        return _like(t, np.asarray(self.radius**2 * (turn - np.sin(turn))))

    def blur(self, t):
        v = np.asarray(t, dtype=float)
        turn = self.detuning * v
        size = 4 * (self.radius * np.sin(turn / 2)) ** 2
        return _like(t, np.asarray(size * (self.nbar + 0.5) + 2 * self.heating * self.radius**2 * (v - np.sin(turn) / self.detuning)))

    def populations(self, t):
        b = self.blur(t)
        even, swing = (3 + math.exp(-4 * b)) / 8, math.exp(-b) * math.cos(self.phase(t)) / 2
        return {"both0": even + swing, "odd": (1 - math.exp(-4 * b)) / 4, "both1": even - swing}

    def fidelity(self, t):
        b = self.blur(t)
        return (3 + math.exp(-4 * b) + 4 * math.exp(-b) * math.sin(abs(self.phase(t)))) / 8


gate = Gate


def design(coupling, loops=1):
    positive(coupling=coupling)
    positive_int(loops=loops)
    detuning = 2 * coupling * math.sqrt(loops)
    return {"detuning": detuning, "time": 2 * math.pi * loops / detuning}
