"""Sending a qubit's state with a shared pair and two bits (spec/api.md, `teleport`)."""

import numpy as np

# What each of Alice's four answers has done to Bob's arrow: nothing, or half a turn about z, x or y.
TURNS = np.array([[1, 1, 1], [-1, -1, 1], [1, -1, -1], [-1, 1, -1]], dtype=float)


def _arrow(v):
    v = np.asarray(v, dtype=float)
    if v.shape != (3,) or not float(np.dot(v, v)) <= 1 + 1e-9:
        raise ValueError("a state is an arrow of three numbers, no longer than 1")
    return v


def _quality(q):
    if not 0 <= q <= 1:
        raise ValueError(f"quality must lie in [0, 1], got {q}")
    return q


def arrows(v, quality=1.0):
    return _quality(quality) * TURNS * _arrow(v)


def fix(v, answer):
    if answer not in (0, 1, 2, 3):
        raise ValueError(f"answer must be 0, 1, 2 or 3, got {answer}")
    return TURNS[answer] * _arrow(v)


def fidelity(quality=1.0):
    return (1 + _quality(quality)) / 2
