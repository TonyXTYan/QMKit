"""Reading states and square matrices, for the modules on small systems."""

import numpy as np

HERMITIAN = 1e-10  # how far a matrix may be from its adjoint, as a share of its largest entry


def matrix(value, name, size=None):
    """A square complex matrix of finite numbers, with `size` rows where that is given."""
    a = np.array(value, dtype=complex)
    if a.ndim != 2 or a.shape[0] != a.shape[1] or a.shape[0] == 0:
        raise ValueError(f"{name} must be a square matrix, got shape {a.shape}")
    if size is not None and a.shape[0] != size:
        raise ValueError(f"{name} must have {size} rows, got {a.shape[0]}")
    if not np.all(np.isfinite(a)):
        raise ValueError(f"{name} must hold finite numbers")
    return a


def hermitian(value, name, size=None):
    a = matrix(value, name, size)
    if np.max(np.abs(a - a.conj().T)) > HERMITIAN * np.max(np.abs(a)):
        raise ValueError(f"{name} must be Hermitian")
    return (a + a.conj().T) / 2


def state(value, name="psi", size=None):
    """A state as a flat complex array of finite numbers that are not all zero."""
    v = np.array(value, dtype=complex)
    if v.ndim != 1 or v.size == 0:
        raise ValueError(f"{name} must be a list of amplitudes, got shape {v.shape}")
    if size is not None and v.size != size:
        raise ValueError(f"{name} must have {size} amplitudes, got {v.size}")
    if not np.all(np.isfinite(v)):
        raise ValueError(f"{name} must hold finite numbers")
    if np.sum(np.abs(v) ** 2) == 0:
        raise ValueError(f"{name} must not be zero")
    return v


def times_of(value, name="times"):
    t = np.asarray(value, dtype=float)
    if t.ndim != 1 or not np.all(np.isfinite(t)) or np.any(t < 0) or np.any(np.diff(t) < 0):
        raise ValueError(f"{name} must be a list of times from 0 on that never go back")
    return t
