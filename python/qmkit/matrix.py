"""Small Hermitian matrices: levels and states, evolution, and products of systems (spec/api.md, `matrix`)."""

import numpy as np

from ._check import positive
from ._operator import hermitian, matrix, state

ALIKE = 1e-6  # entries whose sizes differ by less than this share count as equally large


def _fix_phase(vectors):
    """Turns each column until the first of its largest entries is real and positive."""
    size = np.abs(vectors)
    first = np.argmax(size > (1 - ALIKE) * size.max(axis=0), axis=0)
    lead = vectors[first, np.arange(vectors.shape[1])]
    return vectors * (np.conj(lead) / np.abs(lead))


def eigh(H):
    values, vectors = np.linalg.eigh(hermitian(H, "H"))
    return {"values": values, "vectors": _fix_phase(vectors)}


def evolve(H, psi, t, hbar=1.0):
    H = hermitian(H, "H")
    psi = state(psi, size=len(H))
    positive(hbar=hbar)
    t = np.asarray(t, dtype=float)
    values, vectors = np.linalg.eigh(H)
    phases = np.exp(-1j * np.multiply.outer(t, values) / hbar)
    return (phases * (vectors.conj().T @ psi)) @ vectors.T


def kron(A, B):
    return np.kron(matrix(A, "A"), matrix(B, "B"))
