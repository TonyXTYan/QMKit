"""Bosons that hop between a few sites and repel each other there (spec/api.md, `hubbard`)."""

import math

import numpy as np

from ._check import count_of, positive
from ._operator import state

MOST = 10000  # states
LONGEST = 200  # sites
REACH = 3.0   # the largest exponent that one power series takes


def _occupations(atoms, sites):
    """All ways to put the atoms on the sites, those with the most on the first site first."""
    if sites == 1:
        return [(atoms,)]
    return [(n, *rest) for n in range(atoms, -1, -1) for rest in _occupations(atoms - n, sites - 1)]


class Chain:
    def __init__(self, atoms, sites, J=1.0, U=0.0, ring=False, hbar=1.0):
        count_of(1, atoms=atoms, sites=sites)
        positive(hbar=hbar)
        if not (math.isfinite(J) and J >= 0 and math.isfinite(U)):
            raise ValueError("J and U must be finite, and J not negative")
        if sites > LONGEST:
            raise ValueError(f"at most {LONGEST} sites, got {sites}")
        if math.comb(atoms + sites - 1, atoms) > MOST:
            raise ValueError(f"more than {MOST} states")
        self.atoms, self.sites, self.J, self.U, self.ring, self.hbar = int(atoms), int(sites), float(J), float(U), bool(ring), float(hbar)
        self.states = n = np.array(_occupations(self.atoms, self.sites))
        self.states.flags.writeable = False
        self._place = {s: i for i, s in enumerate(map(tuple, n.tolist()))}
        self._levels = self.U / 2 * np.sum(n * (n - 1), axis=1)
        bonds = [(i, i + 1) for i in range(self.sites - 1)] + ([(self.sites - 1, 0)] if ring and self.sites > 2 else [])
        hops = [self._hop(i, j) for a, b in bonds for i, j in ((a, b), (b, a))]
        self._to, self._from, self._by = (np.concatenate(v) for v in zip(*hops)) if hops else (np.zeros(0, int), np.zeros(0, int), np.zeros(0))

    def _hop(self, i, j):
        """a_i†a_j: which state goes to which, and by how much. For i = j that is how many atoms there are."""
        n = self.states
        start = np.flatnonzero(n[:, j])
        after = n[start].copy()
        after[:, j] -= 1
        by = np.sqrt(n[start, j] * (after[:, i] + 1.0))
        after[:, i] += 1
        return np.array([self._place[s] for s in map(tuple, after.tolist())], dtype=int), start, by

    def _act(self, psi, levels):
        out = levels * psi
        moved = self.J * self._by * psi[self._from]
        out = out - np.bincount(self._to, moved.real, len(psi))
        return out - 1j * np.bincount(self._to, moved.imag, len(psi)) if np.iscomplexobj(psi) else out

    def ground(self):
        """Lanczos, from the even sum of all states: with J > 0 the ground state is positive everywhere, so that sum has something of it."""
        size = len(self.states)
        v = np.full(size, 1 / math.sqrt(size))
        basis, along, beside = [v], [], []
        reach = np.abs(self._levels).max() + 4 * self.J * self.atoms
        while True:
            w = self._act(basis[-1], self._levels)
            along.append(float(w @ basis[-1]))
            for _ in range(2):
                w = w - np.array(basis).T @ (np.array(basis) @ w)
            beside.append(float(np.linalg.norm(w)))
            T = np.diag(along) + np.diag(beside[:-1], 1) + np.diag(beside[:-1], -1)
            values, vectors = np.linalg.eigh(T)
            if beside[-1] * abs(vectors[-1, 0]) <= 1e-15 * reach or len(basis) == size:
                psi = np.array(basis).T @ vectors[:, 0]
                psi = psi / np.linalg.norm(psi) * (1 if psi.sum() > 0 else -1)
                return {"energy": float(values[0]), "psi": psi}
            basis.append(w / beside[-1])

    def evolve(self, psi, t):
        at = self._state(psi).astype(complex)
        times = np.asarray(t, dtype=float)
        if not np.all(np.isfinite(times)):
            raise ValueError("t must be finite")
        middle = (self._levels.max() + self._levels.min()) / 2
        levels = self._levels - middle
        rate = np.max(np.abs(levels) + np.bincount(self._to, self.J * self._by, len(at))) / self.hbar
        out, now = np.empty((times.size, len(at)), dtype=complex), 0.0
        for i in np.argsort(times, axis=None, kind="stable"):
            until = times.flat[i]
            parts = math.ceil(rate * abs(until - now) / REACH)
            for _ in range(parts):
                term, k, small = at, 0, 0
                while small < 2:
                    k += 1
                    term = self._act(term, levels) * (-1j * (until - now) / (self.hbar * parts * k))
                    at = at + term
                    small = small + 1 if np.abs(term).max() <= 1e-17 * np.abs(at).max() else 0
            now = until
            out[i] = at * np.exp(-1j * middle * now / self.hbar)
        return out.reshape(times.shape + (len(at),))

    def _state(self, psi):
        return state(psi, size=len(self.states))

    def _weights(self, psi):
        w = np.abs(self._state(psi)) ** 2
        return w / w.sum()

    def numbers(self, psi):
        return self._weights(psi) @ self.states

    def variance(self, psi):
        w = self._weights(psi)
        return w @ (self.states - w @ self.states) ** 2

    def coherence(self, psi):
        psi = self._state(psi)
        psi = psi / np.linalg.norm(psi)
        out = np.diag(self.numbers(psi)).astype(complex)
        for i in range(self.sites):
            for j in range(i):
                to, start, by = self._hop(i, j)
                out[i, j] = np.sum(np.conj(psi[to]) * by * psi[start])
                out[j, i] = np.conj(out[i, j])
        return out

    def momentum(self, psi, k):
        c = self.coherence(psi)
        k = np.asarray(k, dtype=float)
        apart = np.subtract.outer(np.arange(self.sites), np.arange(self.sites))
        out = np.sum(np.exp(1j * np.multiply.outer(k, apart)) * c, axis=(-2, -1)).real / self.sites
        return float(out) if k.ndim == 0 else out


def chain(atoms, sites, J=1.0, U=0.0, ring=False, hbar=1.0):
    return Chain(atoms, sites, J, U, ring, hbar)


def lobe(mu, filling=1):
    count_of(1, filling=filling)
    mu = np.asarray(mu, dtype=float)
    inside = (mu >= filling - 1) & (mu <= filling)
    out = np.where(inside, (filling - mu) * (mu - filling + 1) / np.where(inside, 1 + mu, 1.0), 0.0)
    return float(out) if mu.ndim == 0 else out
