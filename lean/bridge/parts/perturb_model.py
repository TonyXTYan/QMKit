"""The definitions of Perturbation, written out as they stand in Lean. See `../model.py`."""
import numpy as np


def bloch(e, V, own, N):
    """`Bloch`: Ω and a, entry by entry, up to the order N."""
    n, p = len(e), len(own)
    omega = [np.array([[1.0 if i == j else 0.0 for j in own] for i in range(n)], dtype=complex)]; a = [np.diag([e[j] for j in own]).astype(complex)]
    for k in range(N):
        VO = V @ omega[k]
        a.append(np.array([[VO[own[i], j] for j in range(p)] for i in range(p)]))
        rest = sum((omega[m + 1] @ a[k - m] for m in range(k)), np.zeros((n, p)))
        omega.append(np.array([[0 if i in own else (VO[i, j] - rest[i, j]) / (e[own[j]] - e[i]) for j in range(p)] for i in range(n)]))
    return omega, a


def product(A, B):
    """The coefficients of `ser A * ser B`."""
    return [sum(A[u] @ B[k - u] for u in range(k + 1)) for k in range(len(A))]


def root(G):
    """`Root`: x and y."""
    p = len(G[0]); x, y = [np.eye(p, dtype=complex)], [np.eye(p, dtype=complex)]
    for k in range(len(G) - 1):
        x.append((G[k + 1] - sum((x[m + 1] @ x[k - m] for m in range(k)), np.zeros((p, p)))) / 2)
        y.append(-sum(x[m + 1] @ y[k - m] for m in range(k + 1)))
    return x, y


def upTo(M, N, s):
    return sum(s**k * M[k] for k in range(N + 1))


def twoLevels(b, v, s):
    q = np.sqrt((1 + b * s) ** 2 + 4 * s**2 * v**2)
    return (1 + b * s - q) / 2, (1 + b * s + q) / 2


def meet(b, v):
    return -1 / (b + 2j * v)
