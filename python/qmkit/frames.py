"""Jumping onto a quantum particle: quantum reference frames for positions (spec/api.md, `frames`)."""

import numpy as np


def _square(psi):
    psi = np.asarray(psi)
    if psi.ndim != 2 or psi.shape[0] != psi.shape[1] or psi.shape[0] < 2 or psi.shape[0] % 2:
        raise ValueError(f"psi must be square with an even side, got shape {psi.shape}")
    return psi


def change(psi):
    psi = _square(psi)
    n = psi.shape[0]
    b, c = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")     # x_i = (i − n/2) dx
    return psi[(-c) % n, (b - c + n // 2) % n]                        # ψ(x_a = −c, x_b = b − c)


def purity(psi):
    psi = _square(psi)
    total = float(np.sum(np.abs(psi) ** 2))
    if total == 0:
        raise ValueError("the zero state has no purity")
    return float(np.sum(np.abs(psi @ psi.conj().T) ** 2)) / total**2
