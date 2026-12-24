"""Small systems that lose, gain or dephase: the master equation, and single runs of it (spec/api.md, `lindblad`)."""

import math

import numpy as np

from ._check import positive
from ._operator import hermitian, matrix, state, times_of

REACH = 3.0  # the largest norm of a step's exponent: far enough to be quick, short enough that no digits cancel
SLOW = 1e-10  # the rate, over the fastest, that tells what stays from what goes
LESS = 0.05, 0.005, 0.0005  # three smaller ε, a tenth of each other, to count the steady states by, as shares of the first


class _Generator:
    """dρ/dt = Gρ + ρG† + Σ LρL†, with G = −iH/ħ − ½ΣL†L."""

    def __init__(self, H, jumps, hbar):
        positive(hbar=hbar)
        H = hermitian(H, "H")
        self.n = len(H)
        self.jumps = [matrix(L, "each jump", self.n) for L in jumps]
        with np.errstate(over="ignore", invalid="ignore"):  # what is too large is refused below
            loss = sum((L.conj().T @ L for L in self.jumps), np.zeros((self.n, self.n), complex))
        levels = np.diag(H).real
        H = H - np.eye(self.n) * (levels.max() + levels.min()) / 2  # this changes no density matrix, and shortens the series
        self.size = np.abs(H).sum(axis=1).max() / hbar + np.abs(loss).sum(axis=1).max() / 2
        if not math.isfinite(self.size):
            raise ValueError("H and the jumps are too large")
        self.G = -1j * H / hbar - loss / 2
        self.shift = (levels.max() + levels.min()) / 2 / hbar

    def __call__(self, rho):
        out = self.G @ rho + rho @ self.G.conj().T
        for L in self.jumps:
            out += L @ rho @ L.conj().T
        return out


def _series(act, v, t):
    """The terms (t·act)^k v / k! until they no longer count."""
    terms, total = [v], v
    size = small = 0
    while small < 2:  # one term may vanish and the next not
        v = act(v) * (t / len(terms))
        terms.append(v)
        total = total + v
        size = max(size, np.abs(total).max())
        small = small + 1 if np.abs(v).max() <= 1e-17 * size else 0
    return terms, total


def _along(act, size, v, t):
    """e^(t·act) on v, in steps short enough for the series. `size` is a bound on the norm of `act`."""
    steps = math.ceil(size * abs(t) / REACH)
    for _ in range(steps):
        v = _series(act, v, t / steps)[1]
    return v


def _flow(gen, rho, t):
    return _along(gen, 2 * gen.size, rho, t)


def _start(rho, n):
    if np.ndim(rho) != 1:
        return matrix(rho, "rho", n)
    psi = state(rho, "rho", n)
    return np.outer(psi, psi.conj())


def evolve(H, jumps, rho, times, hbar=1.0):
    gen = _Generator(H, jumps, hbar)
    rho, now, out = _start(rho, gen.n), 0.0, []
    for t in times_of(times):
        rho, now = _flow(gen, rho, t - now), t
        out.append(rho)
    return np.array(out, dtype=complex).reshape(-1, gen.n, gen.n)


class Stepper:
    def __init__(self, H, jumps, dt, hbar=1.0):
        positive(dt=dt)
        self._gen, self.dt = _Generator(H, jumps, hbar), dt

    def step(self, rho, steps=1):
        if int(steps) != steps or steps < 0:
            raise ValueError(f"steps must be a whole number from 0, got {steps}")
        return _flow(self._gen, _start(rho, self._gen.n), self.dt * steps)


def stepper(H, jumps, dt, hbar=1.0):
    return Stepper(H, jumps, dt, hbar)


def _starts(n):
    """Two states: a mixture with shares √1, √2, …, and a pure one with even shares and uneven phases. No set of the n states but all of them has
    the same chance in both: the largest prime p up to n is over n/2, so √p comes in once and nothing cancels it."""
    a, b = np.sqrt(np.arange(1, n + 1)), np.exp(1j * np.arange(n) ** 2)
    return np.diag(a / a.sum()).astype(complex), np.outer(b, b.conj()) / n


def steady(H, jumps, hbar=1.0):
    """ε(ε − 𝓛)⁻¹ρ is the mean of ρ(t) over a very long time. It is taken of two starts, which must come to the same.
    Two starts can be alike in just what a system keeps, so the steady states are counted too: each makes det(ε − 𝓛) smaller in step with ε. What
    fades, at a rate λ, adds ln(λ + ε) to ln det, which is nearly straight in ε. Three ε a tenth of each other take that out, however many slow
    rates there are."""
    gen = _Generator(H, jumps, hbar)
    n, one = gen.n, np.eye(gen.n)
    if gen.size > 0:
        L = np.kron(gen.G, one) + np.kron(one, gen.G.conj())
        for J in gen.jumps:
            L += np.kron(J, J.conj())
        # A Hermitian ρ is the real matrix Re ρ + Im ρ, which halves the work: `up` takes that to ρ, and the real and imaginary parts add up again.
        flip = np.arange(n * n).reshape(n, n).T.ravel()
        up = (L + L[:, flip] + 1j * (L - L[:, flip])) / 2
        eps = SLOW * 2 * gen.size
        less = lambda e: e * np.eye(n * n) - up.real - up.imag
        back = np.linalg.inv(less(eps))
        x = np.array([(r.real + r.imag).ravel() for r in _starts(n)]).T
        for _ in range(20):
            x = back @ x
            x /= x[:: n + 1].sum(axis=0)
            if np.abs(x[:, 0] - x[:, 1]).max() < 1e-13:
                break

        def count():
            p, q, r = (np.linalg.slogdet(less(share * eps))[1] for share in LESS)
            return (10 * (q - r) - (p - q)) / (9 * math.log(10))

        if np.abs(x[:, 0] - x[:, 1]).max() < 1e-9 and count() < 1.9:
            x = x[:, 0].reshape(n, n)
            return (x + x.T) / 2 + 1j * (x - x.T) / 2
    elif n == 1:
        return one.astype(complex)
    raise ValueError("there is more than one steady state")


def _drawn(random):
    v = random()
    if not 0 <= v < 1:
        raise ValueError(f"random must give numbers from 0 up to but not 1, got {v}")
    return v


def trajectory(H, jumps, psi, times, random, hbar=1.0):
    gen = _Generator(H, jumps, hbar)
    psi = state(psi, size=gen.n)
    psi, now = psi / np.linalg.norm(psi), 0.0
    states, clicks = [], []
    least = _drawn(random)  # the next click comes when the chance that there was none falls to this
    for t in times_of(times):
        while now < t:
            step = min(t - now, REACH / gen.size) if gen.size > 0 else t - now
            terms = np.array(_series(lambda v: gen.G @ v, psi, step)[0])
            at = lambda s: s ** np.arange(len(terms)) @ terms
            there = lambda s: np.sum(np.abs(at(s)) ** 2)
            lo, hi = 0.0, 1.0
            if there(1.0) <= least:
                while lo < (mid := (lo + hi) / 2) < hi:
                    lo, hi = (mid, hi) if there(mid) > least else (lo, mid)
                after = [L @ at(hi) for L in gen.jumps]
                sums = np.cumsum([np.sum(np.abs(v) ** 2) for v in after])
                if len(sums) and sums[-1] > 0:  # or it was round-off that made the norm fall
                    which = min(int(np.searchsorted(sums, _drawn(random) * sums[-1], side="right")), len(sums) - 1)
                    psi, now = after[which] / math.sqrt(np.sum(np.abs(after[which]) ** 2)), now + hi * step
                    clicks.append({"t": float(now), "jump": which})
                    least = _drawn(random)
                    continue
            psi, now = at(1.0), t if step == t - now else now + step
            if least == 0:  # then no click ever comes, and the norm would fall until nothing is left of it
                psi = psi / np.linalg.norm(psi)
        states.append(psi / np.linalg.norm(psi) * np.exp(-1j * gen.shift * t))
    return {"states": np.array(states, dtype=complex).reshape(-1, gen.n), "clicks": clicks}


def _listed(value, name, size):
    """`size` real numbers, or none of them, which are zeros."""
    if value is None:
        return np.zeros(size)
    out = np.asarray(value, dtype=float)
    out = out.reshape(1) if out.ndim == 0 else out
    if out.shape != (size,):
        raise ValueError(f"{name} must hold {size} numbers, got shape {out.shape}")
    if not np.all(np.isfinite(out)):
        raise ValueError(f"{name} must hold finite numbers")
    return out


class Monitor:
    """dρ = 𝓛ρ dt + Σ√η (Lρ + ρL† − ⟨L + L†⟩ρ) dW, with the record √η⟨L + L†⟩ + dW/dt averaged over each step.

    Without the last term it is linear in ρ: dρ = 𝓛ρ dt + Σ 𝓑ρ dY with 𝓑ρ = √η(Lρ + ρL†). For one step that gives e^(D dt/2) e^(𝓑Y) e^(D dt/2) with
    D = 𝓛 − ½Σ𝓑², and each of the three keeps a density matrix positive and a pure state pure where nothing is missed.

    The middle c = tr L/n of a jump tells nothing: L − c with iħ(c*L − cL†)/2 more in H moves the same states, and adds 2√η Re c to the record. So it
    is taken out first, or the likelihoods would cancel only after the digits are gone."""

    def __init__(self, H, jumps, dt, efficiency=1.0, drives=(), hbar=1.0):
        positive(dt=dt)
        gen = _Generator(H, jumps, hbar)
        n, self.n, self.dt = gen.n, gen.n, dt
        middles = [np.trace(L) / n for L in gen.jumps]
        bare = [L - c * np.eye(n) for L, c in zip(gen.jumps, middles)]
        turning = (0.5j * hbar * (np.conj(c) * L - c * L.conj().T) for L, c in zip(bare, middles))
        gen = _Generator(sum(turning, np.asarray(H, dtype=complex)), bare, hbar)
        eta = np.asarray(efficiency, dtype=float)
        eta = np.full(len(gen.jumps), float(eta)) if eta.ndim == 0 else _listed(eta, "efficiency", len(gen.jumps))
        if not np.all((eta >= 0) & (eta <= 1)):
            raise ValueError(f"efficiency must lie in [0, 1], got {efficiency}")
        drives = [hermitian(F, "each drive", n) for F in drives]
        width = lambda A: float(np.abs(A).sum(axis=1).max())
        self.watched = eta > 0
        self._apart = np.array([2 * math.sqrt(e) * c.real for e, c in zip(eta, middles)])  # what the middles add to the record
        self._kicks = [math.sqrt(e) * L for e, L in zip(eta, gen.jumps)]  # √η L
        squares = [K @ K for K in self._kicks]
        self._G = gen.G - sum(squares, np.zeros((n, n), complex)) / 2
        self._missed = [math.sqrt(1 - e) * L for e, L in zip(eta, gen.jumps) if e < 1]
        self._drives = [-1j * F / hbar for F in drives]
        self._size = gen.size + sum(map(width, squares)) / 2, [width(F) for F in self._drives], [width(K) for K in self._kicks]
        self._turn = np.exp(-1j * gen.shift * dt)
        # What the record of a step is on average, ⟨mean + Σu·push⟩, and how the records of the channels vary together beside the noise.
        seen = [K + K.conj().T for K in self._kicks]
        back = lambda c: gen.G.conj().T @ c + c @ gen.G + sum((L.conj().T @ c @ L for L in gen.jumps), np.zeros((n, n), complex))
        self._seen, self._mean = seen, [c + dt / 2 * back(c) for c in seen]
        self._push = [[dt / 2 * (c @ F - F @ c) for F in self._drives] for c in seen]
        self._joint = [[(c @ K + K.conj().T @ c + d @ J + J.conj().T @ d) / 2 for d, K in zip(seen, self._kicks)] for c, J in zip(seen, self._kicks)]

    def _begin(self, rho):
        """A state stays one where all is seen."""
        if np.ndim(rho) == 1 and self.n > 1 and not self._missed:
            psi = state(rho, "rho", self.n)
            return psi / np.linalg.norm(psi)
        return self._whole(_start(rho, self.n), "rho must have a positive trace")

    def _whole(self, rho, problem):
        total = np.linalg.norm(rho) if rho.ndim == 1 else np.trace(rho).real
        if not 0 < total < math.inf:
            raise ValueError(problem)
        return rho / total

    def _along(self, act, size, v, t):
        """e^(t·act) on a state, made whole after every short piece: the state may stay near 1 where its likelihood leaves the range of numbers."""
        steps = size * abs(t) / REACH
        if not steps <= 1e6:
            raise ValueError("the step is too long for what is measured or driven")
        steps = math.ceil(steps)
        for _ in range(steps):
            v = self._whole(_series(act, v, t / steps)[1], "this record cannot come from this state")
        return v

    def _after(self, rho, record, drive):
        G, size = self._G, self._size[0]
        for u, F, w in zip(drive, self._drives, self._size[1]):
            G, size = G + u * F, size + abs(u) * w
        if rho.ndim == 1:
            two = lambda A, _=None: lambda v: A @ v
        else:
            two = lambda A, missed=(): lambda v: sum((L @ v @ L.conj().T for L in missed), A @ v + v @ A.conj().T)
        half = lambda v: self._along(two(G, self._missed), 2 * size, v, self.dt / 2)
        rho = half(rho)
        kicks = [(K, 2 * w, y * self.dt) for K, w, y, on in zip(self._kicks, self._size[2], record, self.watched) if on]
        there = [(K, w, y / 2) for K, w, y in kicks[:-1]]  # there and back, so that the order of the channels makes no first-order difference
        for K, w, y in there + kicks[-1:] + there[::-1]:
            rho = self._along(two(K), w, rho, y)
        return half(rho) * (self._turn if rho.ndim == 1 else 1.0)

    def follow(self, rho, record, drive=None):
        """The state after a step in which the detectors gave this record."""
        return self._after(self._begin(rho), _listed(record, "record", len(self._kicks)) - self._apart, _listed(drive, "drive", len(self._drives)))

    def step(self, rho, noise, drive=None):
        """The record that these normal numbers make, and the state after it."""
        noise, drive = _listed(noise, "noise", len(self._kicks)), _listed(drive, "drive", len(self._drives))
        rho, on = self._begin(rho), self.watched
        of = (lambda A: np.vdot(rho, A @ rho).real) if rho.ndim == 1 else (lambda A: np.sum(rho * A.T).real)
        now = np.array([of(c) for c in self._seen])
        mean = np.array([of(m) + sum(u * of(P) for u, P in zip(drive, push)) for m, push in zip(self._mean, self._push)])
        joint = np.array([[of(A) for A in row] for row in self._joint]).reshape(len(now), len(now)) - np.outer(now, now)
        xi = np.where(on, noise, 0.0)
        record = np.where(on, mean + (xi + self.dt / 2 * (joint @ xi)) / math.sqrt(self.dt), 0.0)
        return {"state": self._after(rho, record, drive), "record": record + self._apart}


def monitor(H, jumps, dt, efficiency=1.0, drives=(), hbar=1.0):
    return Monitor(H, jumps, dt, efficiency, drives, hbar)
