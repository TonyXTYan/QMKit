"""A few levels whose matrix changes, in time or along any other line (spec/api.md, `levels`)."""

import math

import numpy as np

from ._check import positive
from ._operator import hermitian, state
from .matrix import _fix_phase

ERROR = 1e-10   # how far a step may be off
REACH = 3.0     # the largest exponent that one power series takes
CLOSE = 1e-9    # levels closer than this share of the largest one count as equal
CLEAR = 0.75    # a state goes on in the one that holds at least this share of it
NODE = math.sqrt(0.15)  # the outer two of Gauss's three places, from the middle of a step


def _swap(a, b):
    """−i[a, b], Hermitian if both are."""
    c = a @ b
    return -1j * (c - c.conj().T)


def _exponent(H, d, hbar):
    """The Hermitian O for which e^{−iO} is the step, to sixth order in d and to fourth (Magnus; Blanes, Casas, Oteo and Ros 2009)."""
    first, middle, last = (np.asarray(h) / hbar for h in H)
    a, b, c = d * middle, math.sqrt(15) * d / 3 * (last - first), 10 * d / 3 * (last - 2 * middle + first)
    ab = _swap(a, b)
    mean = a + c / 12
    return mean + _swap(-20 * a - c + ab, b - _swap(a, 2 * c + ab) / 60) / 240, mean - ab / 12


def _turn(O, psi):
    """e^{−iO}ψ as a power series, summed until its terms no longer count."""
    levels = np.diag(O).real
    middle = (levels.max() + levels.min()) / 2
    O = O - middle * np.eye(len(O))
    parts = max(1, math.ceil(np.abs(O).sum(axis=1).max() / REACH))
    for _ in range(parts):
        term, k, small = psi, 0, 0
        while small < 2:
            k += 1
            term = O @ term * (-1j / (k * parts))
            psi = psi + term
            small = small + 1 if np.abs(term).max() <= 1e-17 * np.abs(psi).max() else 0
    return psi * np.exp(-1j * middle)


def evolve(H, psi, times, hbar=1.0, start=0.0, step=None):
    psi = state(psi)
    positive(hbar=hbar)
    t = np.asarray(times, dtype=float)
    if t.ndim != 1 or not np.all(np.isfinite(t)) or not np.isfinite(start) or np.any(np.diff(t, prepend=start) < 0):
        raise ValueError("times must be a list of times from the start on that never go back")
    if step is not None:
        positive(step=step)
    span = t[-1] - start if len(t) else 0.0
    most = step or span / 100
    if step is not None and span + step == span:
        raise ValueError("step is too short to count beside the time from the start to the last of the times")
    d, out = most, []
    size = np.linalg.norm(psi)
    for time in t:
        # The way to each time counts from the one before, because a short step added to a large time would be rounded, or lost.
        now, until = 0.0, time - start
        while now < until:
            rest = until - now
            h = min(d, rest)
            here = [hermitian(H(start + (now + h * s)), "H", len(psi)) for s in (0.5 - NODE, 0.5, 0.5 + NODE)]
            fine, rough = _exponent(here, h, hbar)
            error = np.linalg.norm((fine - rough) @ psi) / size
            if not np.isfinite(error):
                raise ValueError("H is too large")
            change = min(4.0, max(0.2, 0.9 * (ERROR / error) ** 0.2)) if error > 0 else 4.0
            if error > ERROR and h > 1e-13 * span:
                d = h * change
                continue
            psi = _turn(fine, psi)
            if h == rest:
                now = until
                if change >= 1:
                    continue  # it was cut short by the time asked for, which says nothing about the next
            else:
                now += h
            d = min(most, h * change)
        start = time
        out.append(psi)
    return np.array(out, dtype=complex).reshape(-1, len(psi))


def _line_up(old, values, vectors, close):
    """The levels at a new place, each put where the state goes on that it holds most of. Equal ones are mixed until they fit."""
    n = len(values)
    first = np.concatenate([[True], np.diff(values) > close])
    groups = np.split(np.arange(n), np.flatnonzero(first)[1:])
    shares = np.array([np.sum(np.abs(vectors[:, g].conj().T @ old) ** 2, axis=0) for g in groups])
    room, takes, clear = [len(g) for g in groups], [[] for _ in groups], 1.0
    for _ in range(n):
        g, line = np.unravel_index(np.argmax(shares), shares.shape)
        clear = min(clear, shares[g, line])
        takes[g].append(line)
        shares[:, line] = -1
        room[g] -= 1
        if room[g] == 0:
            shares[g] = -1
    w, u = np.empty(n), np.empty((n, n), dtype=complex)
    for g, lines in zip(groups, takes):
        lines.sort()
        w[lines] = values[g]
        for i, line in enumerate(lines):
            v = vectors[:, g] @ (vectors[:, g].conj().T @ old[:, line])
            for other in lines[:i]:
                v = v - u[:, other] * np.vdot(u[:, other], v)
            u[:, line] = v / np.linalg.norm(v)
    return w, u, clear


def _keeps_order(a, b, close):
    """Whether no two levels have changed places."""
    x, y = np.subtract.outer(a, a), np.subtract.outer(b, b)
    return np.all((x * y >= 0) | (np.abs(x) <= close) | (np.abs(y) <= close))


def follow(H, values):
    places = np.asarray(values, dtype=float)
    if places.ndim != 1 or len(places) == 0 or not np.all(np.isfinite(places)):
        raise ValueError("values must be a list of finite numbers")

    def at(x):
        return np.linalg.eigh(hermitian(H(x), "H"))

    def go(a, here, b, there, close):
        # The places still ahead, the nearest last. H may jump, and only numbers with none between them end the search then: a thousand halvings.
        ahead = [(b, there)]
        while ahead:
            b, there = ahead[-1]
            w, u, clear = _line_up(here[1], *there, close)
            middle = (a + b) / 2
            if clear >= CLEAR and _keeps_order(here[0], w, close) or not min(a, b) < middle < max(a, b):
                a, here = b, (w, u)
                ahead.pop()
            else:  # two of them may have met on the way, or only come near each other: look closer
                ahead.append((middle, at(middle)))
        return here

    w, u = at(places[0])
    u = _fix_phase(u)
    close = CLOSE * np.abs(w).max()
    if len(places) > 1 and np.any(np.diff(w) <= close):  # equal at the start: what they are just after tells them apart
        w, u, _ = _line_up(_fix_phase(at(places[0] + 1e-4 * (places[1] - places[0]))[1]), w, u, close)
    out = [(w, u)]
    for a, b in zip(places[:-1], places[1:]):
        there = at(b)
        out.append(go(a, out[-1], b, there, CLOSE * max(np.abs(out[-1][0]).max(), np.abs(there[0]).max())))
    return {"values": np.array([w for w, _ in out]), "vectors": np.array([u for _, u in out])}
