"""A quantum eraser: a double slit whose partner particle carries a record of the path (spec/api.md, `eraser`)."""

import math

import numpy as np

from ._check import positive


def _coherence(c):
    if not 0 <= c <= 1:
        raise ValueError(f"coherence must lie in [0, 1], got {c}")
    return c


def visibility(theta, coherence=1.0):
    return _coherence(coherence) * abs(math.sin(theta))


def distinguishability(theta):
    return abs(math.cos(theta))


class Slits:
    def __init__(self, separation, width, wavelength=1.0, distance=1.0):
        positive(separation=separation, width=width, wavelength=wavelength, distance=distance)
        if width > separation:
            raise ValueError("the slits overlap: width must not exceed separation")
        self.separation, self.width = float(separation), float(width)
        self.wavelength, self.distance = float(wavelength), float(distance)
        self.fringe = self.wavelength * self.distance / self.separation

    def total(self, x):
        s = self.width / (self.wavelength * self.distance)
        out = s * np.sinc(s * np.asarray(x, dtype=float)) ** 2
        return float(out) if np.ndim(x) == 0 else out

    def joint(self, x, theta, phase=0.0, coherence=1.0):
        half = self.total(x) / 2
        turn = 2 * math.pi * np.asarray(x, dtype=float) / self.fringe - phase
        wave = half * (_coherence(coherence) * math.sin(theta) * np.cos(turn))
        plus, minus = half + wave, half - wave
        return {"plus": float(plus), "minus": float(minus)} if np.ndim(x) == 0 else {"plus": plus, "minus": minus}


slits = Slits
