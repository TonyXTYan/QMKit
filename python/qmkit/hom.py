"""Two particles meeting at a beam splitter, after Hong, Ou and Mandel (spec/api.md, `hom`)."""

import math

import numpy as np

from ._check import positive

SIGNS = {"bosons": 1, "fermions": -1}


def _share(**kw):
    for name, v in kw.items():
        if not (np.all(np.asarray(v) >= 0) and np.all(np.asarray(v) <= 1)):
            raise ValueError(f"{name} must lie in [0, 1], got {v}")


def overlap(delay, sigma, detuning=0.0, angle=0.0, purity=1.0):
    positive(sigma=sigma, purity=purity)
    _share(purity=purity)
    out = purity * math.cos(angle) ** 2 * np.exp(-(purity * sigma * np.asarray(delay, dtype=float)) ** 2 - (detuning / sigma) ** 2 / 4)
    return float(out) if np.ndim(delay) == 0 else out


def probabilities(overlap, reflectivity=0.5, statistics="bosons"):
    _share(overlap=overlap, reflectivity=reflectivity)
    if statistics not in SIGNS:
        raise ValueError(f"statistics must be one of {tuple(SIGNS)}, got {statistics!r}")
    R, T, s = reflectivity, 1 - reflectivity, SIGNS[statistics] * overlap
    return {"coincidence": R * R + T * T - 2 * R * T * s, "first": R * T * (1 + s), "second": R * T * (1 + s)}


def visibility(overlap, reflectivity=0.5):
    _share(overlap=overlap, reflectivity=reflectivity)
    R, T = reflectivity, 1 - reflectivity
    return 2 * R * T * overlap / (R * R + T * T)


def classical(overlap, reflectivity=0.5):
    _share(overlap=overlap, reflectivity=reflectivity)
    return 1 - 2 * reflectivity * (1 - reflectivity) * overlap
