"""Sending a qubit's state, or that of many, with a shared pair and two bits for each (spec/api.md, `teleport`)."""

import numpy as np

from ._check import count_of

# What each of Alice's four answers has done to Bob's arrow: nothing, or half a turn about z, x or y.
TURNS = np.array([[1, 1, 1], [-1, -1, 1], [1, -1, -1], [-1, 1, -1]], dtype=float)
ALIKE = np.array([1, -1, 1])  # how the two of |00⟩ + |11⟩ come out along x, y and z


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


def intact(quality=1.0, qubits=1):
    count_of(1, qubits=qubits)
    return ((1 + 3 * _quality(quality)) / 4) ** qubits


def register(psi, answers):
    psi, answers = np.asarray(psi, dtype=complex), np.asarray(answers)
    if answers.ndim != 1 or not len(answers) or not np.all(np.isin(answers, (0, 1, 2, 3))):
        raise ValueError("answers must be a list of 0, 1, 2 or 3, one for each qubit")
    if psi.shape != (2 ** len(answers),):
        raise ValueError(f"psi must hold 2^{len(answers)} amplitudes for {len(answers)} answers, got the shape {psi.shape}")
    for k, answer in enumerate(answers):                                              # the first qubit is the slowest place
        zero, one = (part[:, 0] for part in np.split(psi.reshape(2**k, 2, -1), 2, axis=1))
        psi = np.stack([(zero, one), (zero, -one), (one, zero), (-1j * one, 1j * zero)][int(answer)], axis=1)
    return psi.ravel()


def swap(first=1.0, second=1.0):
    return _quality(first) * _quality(second) * TURNS * ALIKE
