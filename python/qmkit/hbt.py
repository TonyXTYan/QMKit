"""Atoms that arrive together or apart, after Hanbury Brown and Twiss (spec/api.md, `hbt`)."""

import math

import numpy as np

from ._check import positive, positive_int

SIGNS = {"bosons": 1, "fermions": -1, "coherent": 0}


def length(size, t, m=1.0, hbar=1.0):
    positive(size=size, t=t, m=m, hbar=hbar)
    return hbar * t / (m * size)


def g2(distance, length, statistics="bosons", blur=0.0, axes=1):
    positive(length=length)
    positive_int(axes=axes)
    if not blur >= 0:
        raise ValueError(f"blur must not be negative, got {blur}")
    if statistics not in SIGNS:
        raise ValueError(f"statistics must be one of {tuple(SIGNS)}, got {statistics!r}")
    wide = length**2 + 4 * blur**2
    out = 1 + SIGNS[statistics] * (length / math.sqrt(wide)) ** axes * np.exp(-np.asarray(distance, dtype=float) ** 2 / wide)
    return float(out) if np.ndim(distance) == 0 else out


def filling(density, length, axes=1):
    positive(density=density, length=length)
    positive_int(axes=axes)
    return density * (math.sqrt(2 * math.pi) * length) ** axes
