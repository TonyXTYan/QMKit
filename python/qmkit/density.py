"""Density matrices, and one part of a state (spec/api.md, `density`)."""

import math

import numpy as np

from ._check import positive_int
from ._operator import hermitian, matrix, state


def pure(psi):
    psi = state(psi)
    return np.outer(psi, psi.conj())


def _split(size, dims, keep):
    """The sizes of the parts, and the places of the kept ones and of the others."""
    dims = [dims] if np.ndim(dims) == 0 else list(dims)
    for d in dims:
        positive_int(dims=d)
    if math.prod(dims) != size:
        raise ValueError(f"dims {dims} make {math.prod(dims)} states, not {size}")
    keep = [keep] if np.ndim(keep) == 0 else list(keep)
    if not keep or len(set(keep)) != len(keep) or not all(k in range(len(dims)) for k in keep):
        raise ValueError(f"keep must name parts from 0 to {len(dims) - 1}, each once, got {keep}")
    return dims, keep, [k for k in range(len(dims)) if k not in keep]


def reduce(psi, dims, keep):
    psi = state(psi)
    dims, keep, rest = _split(psi.size, dims, keep)
    table = psi.reshape(dims).transpose(keep + rest).reshape(math.prod(dims[k] for k in keep), -1)
    return table @ table.conj().T


def partial_trace(rho, dims, keep):
    rho = matrix(rho, "rho")
    dims, keep, rest = _split(len(rho), dims, keep)
    n, others = math.prod(dims[k] for k in keep), math.prod(dims[k] for k in rest)
    order = keep + rest
    table = rho.reshape(dims + dims).transpose(order + [k + len(dims) for k in order]).reshape(n, others, n, others)
    return np.trace(table, axis1=1, axis2=3)


def expect(rho, A):
    """Of a matrix `rho`, or of a state."""
    A = matrix(A, "A")
    if np.ndim(rho) == 1:
        psi = state(rho, size=len(A))
        return complex(np.vdot(psi, A @ psi))
    return complex(np.sum(matrix(rho, "rho", len(A)) * A.T))


def _whole(rho):
    """A density matrix over its trace, which must be above zero."""
    rho = hermitian(rho, "rho")
    total = np.trace(rho).real
    if not total > 0:
        raise ValueError("rho must have a positive trace")
    return rho / total


def purity(rho):
    return float(np.sum(np.abs(_whole(rho)) ** 2))


def entropy(rho, base=2):
    if not (base > 0 and base != 1):
        raise ValueError(f"base must be positive and not 1, got {base}")
    p = np.linalg.eigvalsh(_whole(rho))
    p = p[p > 0]
    return abs(float(np.sum(p * np.log(p)))) / math.log(base)


def concurrence(psi):
    a, b, c, d = state(psi, size=4)
    return float(2 * abs(a * d - b * c) / (abs(a) ** 2 + abs(b) ** 2 + abs(c) ** 2 + abs(d) ** 2))
