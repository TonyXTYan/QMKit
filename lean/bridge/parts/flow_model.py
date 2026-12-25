"""The definitions of Series, SeriesUse, Master, Steady, SteadyCount, Runs, Bragg, Magnus, MagnusOrder, MagnusError and Lines, written out as they stand in Lean. See `../model.py`."""
import math

import numpy as np

from model import *                                                              # noqa: F401,F403


# --- Series.lean ---------------------------------------------------------------------------------------------------------------------


def series(act, c, v, largest):
    """`Series.series`: the sum up to the place where two terms in a row were small, beside the sum so far or the largest of all sums."""
    total, last, k, small, top = v, v, 0, 0, 0.0
    while small < 2:
        k += 1
        last = c / k * act(last)
        total = total + last
        top = max(top, np.max(np.abs(total))) if largest else np.max(np.abs(total))
        small = small + 1 if np.max(np.abs(last)) <= 1e-17 * top else 0
    return total


def rowsum(O):
    return max(sum(abs(x) for x in row) for row in O)


def byParts(H, m, t, N, psi):
    K = H - m * np.eye(len(H))
    for _ in range(N):
        psi = series(lambda v: K @ v, -1j * t / N, psi, False)
    return np.exp(-1j * m * t) * psi


def turnLevels(O, psi):
    d = np.diag(O).real; m = (d.max() + d.min()) / 2
    return byParts(O, m, 1, max(1, math.ceil(rowsum(O - m * np.eye(len(O))) / 3)), psi)


def hopM(levels, into, start, by):
    H = np.diag(np.asarray(levels, dtype=complex))
    for i, j, x in zip(into, start, by):
        H[i, j] -= x
    return H


def chain(levels, into, start, by, T, hbar, psi):
    """What `chain_error` is about, with the middle that the code takes."""
    m = (max(levels) + min(levels)) / 2
    rate = max(abs(levels[i] - m) + sum(x for k, x in zip(into, by) if k == i) for i in range(len(levels))) / hbar
    return byParts(hopM(levels, into, start, by), m, T / hbar, math.ceil(rate * abs(T) / 3), psi)


def J(n):
    """`Spin.Jx`, `Spin.Jy` and `Spin.Jz`."""
    up = np.zeros((n + 1, n + 1), complex)
    for a in range(n):
        up[a, a + 1] = np.sqrt((a + 1) * (n - a)) / 2
    return up + up.T, 1j * (up.T - up), np.diag([n / 2 - a for a in range(n + 1)]).astype(complex)


def spinEvolve(n, b, x, t, psi):
    """`Series.spinEvolve` on `spinH`, with the middle of `flat`; the row sums of `reach` are those of the matrix."""
    j = J(n)
    H = sum(b[i] * j[i] for i in range(3)) + sum(x[i][k] * j[i] @ j[k] for i in range(3) for k in range(3))
    d = np.diag(H).real; m = (d.max() + d.min()) / 2
    K = H - m * np.eye(n + 1); N = max(1, math.ceil(rowsum(K) * abs(t) / 2))
    for _ in range(N):
        last, start = psi, np.sqrt(np.sum(np.abs(psi)**2))
        for k in range(1, 60):                                                                # series59
            last = -1j * t / N / k * (K @ last)
            psi = psi + last
            if np.sqrt(np.sum(np.abs(last)**2)) <= 1e-17 * start:
                break
    return np.exp(-1j * m * t) * psi


# --- Master.lean, Steady.lean, SteadyCount.lean --------------------------------------------------------------------------------------


def loss(jumps, n):
    return sum((L.conj().T @ L for L in jumps), np.zeros((n, n), complex))


def genG(H, jumps, hbar):
    return -1j / hbar * H - loss(jumps, len(H)) / 2


def gen(H, jumps, hbar):
    G = genG(H, jumps, hbar)
    return lambda rho: G @ rho + rho @ G.conj().T + sum((L @ rho @ L.conj().T for L in jumps), np.zeros_like(rho))


def masterSize(H, jumps, hbar):
    return rowsum(H) / hbar + rowsum(loss(jumps, len(H))) / 2


def middleOut(H):
    d = np.diag(H).real
    return H - np.eye(len(H)) * (d.max() + d.min()) / 2


def flowCode(H, jumps, hbar, t, rho):
    N = math.ceil(2 * masterSize(H, jumps, hbar) * abs(t) / 3)
    for _ in range(N):
        rho = series(gen(H, jumps, hbar), t / N, rho, True)
    return rho


def big(H, jumps, hbar):
    G, n = genG(H, jumps, hbar), len(H)
    return np.array([[G[a, c] * (b == d) + (a == c) * np.conj(G[b, d]) + sum(L[a, c] * np.conj(L[b, d]) for L in jumps) for c in range(n) for d in range(n)]
                     for a in range(n) for b in range(n)])


def realM(H, jumps, hbar):
    L, n = big(H, jumps, hbar), len(H)
    up = np.array([[(L[a, c * n + d] + L[a, d * n + c] + 1j * (L[a, c * n + d] - L[a, d * n + c])) / 2 for c in range(n) for d in range(n)] for a in range(n * n)])
    return up.real + up.imag


def combine(f, x):
    return (10 * (f(x / 10) - f(x / 100)) - (f(x) - f(x / 10))) / (9 * math.log(10))


def steady(H, jumps, hbar):
    """`mean`, turn by turn, from the first of the code's two starts, and what `count` comes to."""
    n = len(H); eps = 2e-10 * masterSize(H, jumps, hbar); M = realM(H, jumps, hbar)
    a = np.sqrt(np.arange(1, n + 1)); rho = np.diag(a / a.sum()).astype(complex)
    for _ in range(3):
        y = np.linalg.solve(eps * np.eye(n * n) - M, (rho.real + rho.imag).ravel()).reshape(n, n)    # turn_solves, less the factor ε
        y = y / np.trace(y)
        rho = (y + y.T) / 2 + 1j * (y - y.T) / 2                                                 # readBack
    count = combine(lambda e: np.linalg.slogdet(e * np.eye(n * n) - M)[1], 0.05 * eps)
    return rho, count


# --- Runs.lean ----------------------------------------------------------------------------------------------------------------------


def quiet(G, psi, s):
    w, v = np.linalg.eig(G)
    return v @ (np.exp(s * w) * np.linalg.solve(v, psi))


def which(w, x):
    return sum(np.sum(w[:i + 1]) <= x for i in range(len(w)))


def run(H, jumps, psi, t, numbers, hbar):
    """One run up to `t`: `quiet` between the clicks, `halve` on the whole of the time that is left, `which` for the jump."""
    G, numbers, now, clicks = genG(H, jumps, hbar), iter(numbers), 0.0, []
    psi = psi / np.linalg.norm(psi)
    least = next(numbers)
    while True:
        there = lambda s: np.sum(np.abs(quiet(G, psi, s * (t - now)))**2)
        if there(1) > least:
            end = quiet(G, psi, t - now)
            return end / np.linalg.norm(end), clicks
        lo, hi = 0.0, 1.0
        for _ in range(52):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if least < there(mid) else (lo, mid)
        after = [L @ quiet(G, psi, hi * (t - now)) for L in jumps]
        w = np.array([np.sum(np.abs(v)**2) for v in after])
        j = which(w, next(numbers) * w.sum())
        psi, now = after[j] / np.linalg.norm(after[j]), now + hi * (t - now)
        clicks += [now, j]
        least = next(numbers)


# --- Bragg.lean ---------------------------------------------------------------------------------------------------------------------

A0, A1, A2, B0, B1 = 0.0792036964311957, 0.353172906049774, -0.0420650803577195, 0.209515106613362, -0.143851773179818
free = [A0, A1, A2, 1 - 2 * (A0 + A1 + A2), A2, A1, A0]
light = [B0, B1, 0.5 - B0 - B1, 0.5 - B0 - B1, B1, B0]
reburp = [a / 6.24 for a in (0.48, 1.03, 1.09, 1.59, 0.86, 0.44, 0.27, 0.17, 0.1, 0.08, 0.04, 0.04, 0.01, 0.02, 0, 0.02)]
rise = dict(gaussian=lambda w, z, t: math.exp(-t * t / (2 * w * w)), sine=lambda w, z, t: math.cos(math.pi * t / w)**2, square=lambda w, z, t: 1.0,
            sinc=lambda w, z, t: math.sin(math.pi * 2 * z * t / w) / (math.pi * 2 * z * t / w) if t else 1.0,
            reburp=lambda w, z, t: sum(a * math.cos(2 * math.pi * n * t / w) for n, a in enumerate(reburp)))


def tonesAt(tones, t):
    return sum(share * np.exp(-1j * (rate * t + phase)) for share, rate, phase in tones)


def pull(n, d):
    return np.array([[d / 2 if a == b + 1 else np.conj(d) / 2 if b == a + 1 else 0 for b in range(n)] for a in range(n)], dtype=complex)


def carry(E, rabi, most, t0, t1, up, tones, c):
    """`allExact` of `carry`: free phases, and `e^{-ig·pull(l)}` for the light, from its eigenvectors."""
    N = max(math.ceil((t1 - t0) / most - 1e-9), 1); dt = (t1 - t0) / N
    for k in range(N):
        t = t0 + k * dt
        for a, b in zip(free, light):
            c, t = np.exp(-1j * a * dt * E) * c, t + a * dt
            w, v = np.linalg.eigh(pull(len(c), tonesAt(tones, t)))
            c = v @ (np.exp(-1j * rabi * up(t) * b * dt * w) * (v.conj().T @ c))
        c = np.exp(-1j * free[6] * dt * E) * c
    return c


def effectiveRabi(rabi, order):
    return rabi**order / (8**(order - 1) * math.factorial(order - 1)**2)


def twoLevel(order, w, time, offset):
    total = w * w + (4 * order * offset)**2
    return (w * w / total if total > 0 else 0) * math.sin(math.sqrt(total) * time / 2)**2


# --- Magnus.lean --------------------------------------------------------------------------------------------------------------------


def swap(a, b):
    return -1j * (a @ b - (a @ b).conj().T)


def exponent(first, middle, last, d):
    a, b, c = d * middle, math.sqrt(15) * d / 3 * (last - first), 10 * d / 3 * (last - 2 * middle + first)
    ab = swap(a, b)
    return a + c / 12 + swap(-20 * a - c + ab, b - swap(a, 2 * c + ab) / 60) / 240, a + c / 12 - ab / 12


def change(goal, error):
    return min(4, max(0.2, 0.9 * (goal / error)**0.2)) if error > 0 else 4


def evolve(H, psi, t, hbar):
    """`turn` until `now` is `t`, with the step of `go` for each that is taken."""
    now, d, most, norm = 0.0, t / 100, t / 100, np.linalg.norm(psi)
    while now < t:
        rest = t - now; h = min(d, rest)
        fine, rough = exponent(*(H(now + h / 2 + s * h) / hbar for s in (-math.sqrt(0.15), 0, math.sqrt(0.15))), h)
        error = np.linalg.norm((fine - rough) @ psi) / norm; c = change(1e-10, error)
        if error > 1e-10 and h > 1e-13 * t:
            d = h * c
            continue
        psi = turnLevels(fine, psi)
        now, d = (t, d if c >= 1 else min(most, h * c)) if h == rest else (now + h, min(most, h * c))
    return psi


# --- Lines.lean ---------------------------------------------------------------------------------------------------------------------


def lineUp(old, values, vectors, close):
    """`Turn` until all lines have a group, then `made` for each group."""
    n, groups = len(values), [[0]]
    for k in range(1, n):
        if values[k] - values[k - 1] > close:
            groups.append([])
        groups[-1].append(k)
    held = lambda g, x: sum(np.vdot(vectors[:, k], x) * vectors[:, k] for k in g)
    share = [[sum(abs(np.vdot(vectors[:, k], old[:, l]))**2 for k in g) for l in range(n)] for g in groups]
    took = [None] * n
    for _ in range(n):
        _, g, l = max((share[g][l], -g, -l) for g in range(len(groups)) for l in range(n) if took[l] is None and took.count(g) < len(groups[g]))
        took[-l] = -g
    w, u = np.empty(n), np.empty((n, n), complex)
    for g, group in enumerate(groups):
        done = []
        for i, l in enumerate(l for l in range(n) if took[l] == g):
            v = held(group, old[:, l])
            for x in done:
                v = v - np.vdot(x, v) * x                                                      # takeOff
            done.append(v / np.linalg.norm(v))                                                 # whole
            w[l], u[:, l] = values[group[i]], done[-1]
    return w, u
