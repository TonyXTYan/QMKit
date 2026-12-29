"""The definitions of the Lean files, written out in NumPy as they stand there: plain sums, no fast transform.

Each function has the name of its Lean definition. `compare.py` holds QMKit's code against them.
"""
from fractions import Fraction as F
from math import erf

import numpy as np


def dft(x):
    n = len(x); j = np.arange(n)
    return np.array([np.sum(x * np.exp(-2j * np.pi * j * m / n)) for m in range(n)])


def idft(X):
    n = len(X); m = np.arange(n)
    return np.array([np.sum(X * np.exp(2j * np.pi * j * m / n)) / n for j in range(n)])


def freq(n, j):
    return j if j < n - n // 2 else j - n


def src(n, m):
    return (m - n // 2) % n                      # Python's %, like Lean's Int.emod, is never negative


class Grid:
    def __init__(self, n, L, x0):
        self.n, self.L, self.x0 = n, L, x0
        self.dx, self.dk = L / n, 2 * np.pi / L
        self.x = np.array([x0 + self.dx * j for j in range(n)])
        self.k = np.array([(m - n // 2) * self.dk for m in range(n)])

    def toK(self, psi):
        """The right-hand side of `Grid.toK_eq`."""
        return np.array([self.dx / np.sqrt(2 * np.pi) * np.sum(psi * np.exp(-1j * k * self.x)) for k in self.k])

    def kineticAngle(self, m, hbar, dt):
        return np.array([-(hbar * (freq(self.n, b) * self.dk) ** 2 * dt / (2 * m)) for b in range(self.n)])


def turn(theta, psi):
    return np.exp(1j * theta) * psi


def turnBins(theta, psi):
    return idft(np.exp(1j * theta) * dft(psi))


def step(h, K, psi):
    return turn(h, K(turn(h, psi)))


def fwdX(psi): return np.apply_along_axis(dft, 0, psi)
def invX(psi): return np.apply_along_axis(idft, 0, psi)
def fwdY(psi): return np.apply_along_axis(dft, 1, psi)
def invY(psi): return np.apply_along_axis(idft, 1, psi)


def kinetic2D(theta, eta, psi):
    return invX(invY(turn(np.add.outer(theta, eta), fwdY(fwdX(psi)))))


def linesX(theta, psi): return invX(turn(theta, fwdX(psi)))
def linesY(eta, psi): return invY(turn(eta, fwdY(psi)))


def kineticA(Lx, Ly, theta, eta, psi):
    return linesX(theta, turn(-(Lx - Ly), linesY(eta, turn(Lx - Ly, linesX(theta, psi)))))


def bookStep(w, h, K, state):
    psi, absorbed = state
    new = step(h, K, psi)
    return w * new, absorbed + (1 - w**2) * np.abs(new) ** 2


def kernel(m, hbar, t, a, b):
    return np.sqrt(m / (2 * np.pi * hbar * t)) * np.exp(1j * (m * (b - a) ** 2 / (2 * t) / hbar - np.pi / 4))


def arrow(m, hbar, t1, t2, a, y, b):
    return np.sqrt(m / (2 * np.pi * hbar * t1) * (m / (2 * np.pi * hbar * t2))) * np.exp(
        1j * ((m * (y - a) ** 2 / (2 * t1) + m * (b - y) ** 2 / (2 * t2)) / hbar - np.pi / 2))


def straight(t1, t2, a, b): return (a * t2 + b * t1) / (t1 + t2)
def zone(m, hbar, t1, t2): return np.sqrt(2 * np.pi * hbar / (m * (t1 + t2) / (t1 * t2)))


# Feedback.lean ----------------------------------------------------------------------------------------------------------------

class Atom:
    def __init__(self, strength, efficiency, heating, omega, m, hbar):
        self.omega, self.m = omega, m
        self.kick, self.seen, self.spring = hbar**2 * (strength + heating), 4 * efficiency * strength, m * omega**2
        self.xp = self.kick / (self.spring + np.sqrt(self.spring**2 + self.seen * self.kick))
        self.xx = np.sqrt(2 * self.xp / (self.seen * m))
        self.pp = m * self.xx * (self.spring + self.seen * self.xp)
        self.purity = np.sqrt(efficiency * strength / (strength + heating))
        self.floor = self.spring * self.xx + self.seen * self.xx * self.xp / 2 + omega * self.xp

    def usual(self, g):
        return self.omega * g**2 / (np.sqrt(4 * self.omega**2 + g**2) + 2 * self.omega)

    def wander(self, g, s):
        w, m, bx = self.omega, self.m, self.seen * self.xx**2
        pp = (self.seen * self.xp**2 + m**2 * (w**2 + s) * bx) / (2 * g)
        return (pp / m + g * m * bx / 2 + self.seen * self.xx * self.xp) / (m * (w**2 + s)), pp, -m * bx / 2

    def energy(self, g, s):
        xx, pp, _ = self.wander(g, s)
        return (pp + self.pp) / (2 * self.m) + self.m * self.omega**2 * (xx + self.xx) / 2

    def push(self, t):
        w, m = self.omega, self.m
        return (1 - np.cos(w * t)) / (m * w * w), np.sin(w * t) / w, less(w * t) / (m * w**3)

    def after(self, t, X, P, C):
        """`ahead`, and then `afterXX`, `afterPP`, `afterXP`; with them how much of what the record says goes to the place and the momentum."""
        w, m, K = self.omega, self.m, self.kick / self.omega
        c, sn, one, two = np.cos(w * t), np.sin(w * t), less(w * t), less(2 * (w * t)) / 4
        b, d, e, f = sn / (m * w), -m * w * sn, sn / w, (1 - c) / (m * w * w)
        ux, up = X * e + C * f, C * e + P * f
        xx = c * c * X + 2 * c * b * C + b * b * P + K * two / (m * w) ** 2
        pp = d * d * X + 2 * d * c * C + c * c * P + K * (w * t - two)
        xp = c * d * X + (c * c + b * d) * C + b * c * P + K * sn * sn / (2 * m * w)
        var = e * ux + f * up + K * (2 * one - two) / (m * w * w) ** 2 + t / self.seen
        gx = c * ux + b * up + K * (1 - c) * (1 - c) / (2 * m * m * w**3)
        gp = d * ux + c * up + K * (two - one) / (m * w * w)
        return xx - gx * gx / var, pp - gp * gp / var, xp - gx * gp / var, gx / var, gp / var


def less(a): return a - np.sin(a)


# FluidLink.lean and the oriented faces of a space-time cell -----------------------------------------------------------------

def gaps(m, n, flags):
    """FluidSchedule.gaps, querying the current time before each choice."""
    result, end = [], m + 2*n
    while m + n:
        t = end - (m + 2*n)
        if n and (flags[t] or not m):
            result.append(2)
            n -= 1
        else:
            result.append(1)
            m -= 1
    return result


def links(before, after, reach, period, nearest=False):
    """FluidLink.links and FluidNearest.mem_links_iff, using integer squared distances."""
    def candidate(a, b):
        dx, dy = b["x"] - a["x"], b["y"] - a["y"]
        if period:
            dx, dy = ((d + L // 2) % L - L // 2 for d, L in zip((dx, dy), period))
        if a["sign"] == b["sign"] and dx**2 + dy**2 <= reach**2:
            return dx, dy

    c = [[candidate(a, b) for b in after] for a in before]
    rows = [[j for j, d in enumerate(row) if d is not None] for row in c]
    counts = [sum(j in row for row in rows) for j in range(len(after))]
    if nearest:
        edges = {(i, j): dx**2 + dy**2 for i, row in enumerate(rows) for j in row for dx, dy in [c[i][j]]}
        pairs = [(i, j, *c[i][j]) for (i, j), d in edges.items()
                 if all(d < e for (k, l), e in edges.items() if (i == k) != (j == l))]
    else:
        pairs = [(i, j, *c[i][j]) for i, row in enumerate(rows) if len(row) == 1 for j in row if counts[j] == 1]
    return [len(before), len(after), *map(len, rows), *counts, *np.ravel(pairs)]


def fifths(q):
    """One or two cells stacked in time. Sum the shortest signed steps in fifths of a turn, so there are no half-turn ties."""
    paths, ambiguous = [], []
    for t in range(len(q) // 4 - 1):
        hits = []
        for axis, (u, v) in enumerate(((2, 4), (4, 1), (1, 2))):        # cyclic tangent axes, facing the positive normal
            for side in (0, 1):
                a = 4 * t + (side << axis)
                face = [q[k] for k in (a, a + u, a + u + v, a + v, a)]
                turn = sum((y - x + 2) % 5 - 2 for x, y in zip(face, face[1:])) // 5
                if turn:
                    centre = [.5, .5, .5]
                    centre[axis] = side
                    centre[2] += t
                    hits.append(((2 * side - 1) * turn, centre))
        if len(hits) == 2:
            paths.append([p for _, p in sorted(hits)])
        elif hits:
            ambiguous.append([0, 0, t])
    if len(paths) == 2:                                              # only one face can be shared
        a, b = paths
        if a[-1] == b[0]:
            paths = [a + b[1:]]
        elif b[-1] == a[0]:
            paths = [b + a[1:]]
    return dict(paths=paths, ambiguous=ambiguous, masked=[])


# Fluid.lean, FluidLoop.lean and Camera.lean -----------------------------------------------------------------------------------

def kick(V, s, psi): return turn(-(s * (V + np.abs(psi) ** 2 - 1)), psi)


def fluidStep(V, W, dt, K, psi): return kick(W, dt / 2, K(kick(V, dt / 2, psi)))


def longestStep(dx):
    """Where `longest` and `2 arctan` make up π, by halving."""
    low, high = 0.0, dx * dx / np.pi
    for _ in range(80):
        dt = (low + high) / 2
        low, high = (dt, high) if np.pi**2 * dt / dx**2 + 2 * np.arctan(dt) < np.pi else (low, dt)
    return low


def lookLimit(w, t): return np.cos(w * t) * w**2 * t / (2 * (1 - np.cos(w * t))) if w * t < np.pi / 2 else 0.0     # look_limit, look_never
def followedLimit(w, t): return w / 2 * (np.cos(w * t / 2) / np.sin(w * t / 2)) if w * t < np.pi else 0.0          # followed_fades


def steadyGains(w, t, known):
    """`gainPlace` and `gainRate` of Camera.lean, with `strength` for m."""
    c, s = np.cos(w * t), np.sin(w * t)
    m = known**2 * t**2 * s**2 / (4 * w**2)                                                                         # J/N = known² τ²
    over = (m + (2 * m * (1 + c * c) + m * m) / (np.sqrt(s**4 + 2 * m * (1 + c * c) + m * m) + s * s)) / 2
    shrink = 1 / (np.sqrt(1 + over) + np.sqrt(over))
    return 1 - shrink * shrink, 2 * shrink * c * w * over / (s * np.sqrt(1 + over))


def answer(gamma, x): return invX(invY(gamma * fwdY(fwdX(x))))


def damped_mode(omega, rate, q, p, dt, steps):
    """`prepare`, `step` and `run` from DampedMode.lean."""
    turn, half, twice = omega * dt, omega * dt / 2, 2 * (rate * dt)
    denom = 1 + rate * dt + half * half
    loss = 0
    for _ in range(steps):
        m = (p - half * q) / denom
        q, p, loss = q + turn * m, 2 * m - p, loss + twice * m * m
    return q, p, loss


class Fluid:
    """n × n points, dx apart, with ħ = m = 1."""

    def __init__(self, n, dx, dt):
        self.n, self.dt, self.dk = n, dt, 2 * np.pi / (n * dx)
        self.dA, self.axis = dx * dx, np.array([freq(n, b) * self.dk for b in range(n)])
        self.kx, self.ky = np.meshgrid(self.axis, self.axis, indexing="ij")
        self.k = np.sqrt(self.kx**2 + self.ky**2)

    def run(self, psi, V, steps, rate=None, every=1):
        """The loop looks after every so many steps and answers from its second look on."""
        K = lambda f: kinetic2D(-self.axis**2 * self.dt / 2, -self.axis**2 * self.dt / 2, f)
        U, before = np.zeros_like(V), None
        gamma = None if rate is None else np.array([[2 * rate(k) / k**2 if k > 0 else 0.0 for k in row] for row in self.k])
        for i in range(1, steps + 1):
            psi = K(kick(V + U, self.dt / 2, psi))
            if rate and i % every == 0:                   # a look, between the free flight and the second half kick, which leaves the density alone
                now = np.abs(psi) ** 2
                if before is not None:
                    U = answer(gamma, (now - before) / (every * self.dt)).real
                before = now
            psi = kick(V + U, self.dt / 2, psi)
        return psi, U

    def spectra(self, psi):
        """The parts of `along_across` and `flow_and_pressure`, added up in rings of k up to the edge of the grid."""
        flat = np.where(2 * np.abs(self.axis) > (self.n - 1) * self.dk, 0, self.axis)       # the wave that is its own opposite has no slope
        there = fwdY(fwdX(psi))
        slope = [invX(invY(1j * k * there)) for k in np.meshgrid(flat, flat, indexing="ij")]
        (a, b), (c, d) = ([fwdY(fwdX(part(np.conj(psi) * s) / np.abs(psi))) for s in slope] for part in (np.imag, np.real))
        k2 = np.where(self.k > 0, self.k**2, 1)
        parts = (np.abs(self.kx * a + self.ky * b) ** 2 / k2, np.abs(self.kx * b - self.ky * a) ** 2 / k2, np.abs(c) ** 2 + np.abs(d) ** 2)
        still = np.where(self.k > 0, 0, np.abs(a) ** 2 + np.abs(b) ** 2)                    # a steady flow of everything counts as going round
        ring = np.rint(self.k / self.dk).astype(int)
        size = self.dA / self.n**2 / 2 / self.dk
        rings = [np.array([p[ring == r].sum() * size for r in range(self.n // 2 + 1)]) for p in (parts[0], parts[1] + still, parts[2])]
        whole = [p.sum() * size * self.dk for p in (parts[0], parts[1] + still, parts[2])]     # the corners of the grid too
        return rings, whole


# Levels.lean -----------------------------------------------------------------------------------------------------------------

def sturmCount(d, t2, lam, tiny):
    """`sturmCount` and `pivot` on doubles; `exactPivot` with its count if everything is a Fraction."""
    q = d[0] - lam
    count = int(q < 0)
    for v in d[1:]:
        r = 0 if abs(q) == np.inf else t2 / (tiny if q == 0 else q)          # Python's own division overflows to ±∞ as in the code
        q = v - lam - r
        count += int(q < 0)
    return count


def lowest(d, t, count, halvings=2000):
    """`energies`, with `halve` and `bracket`, and the bound of `lowest_rounded` for each: slack + r + (i + 1) w."""
    d, u, energies, w = [float(v) for v in d], 2.0**-53, [], 0.0
    lo0, hi0 = min(v - 2 * t for v in d), max(v + 2 * t for v in d)
    for i in range(count):
        lo, hi = energies[-1] if i else lo0, hi0
        for _ in range(halvings):
            mid = 0.5 * (lo + hi)
            if mid <= lo or hi <= mid:
                break
            lo, hi = (lo, mid) if sturmCount(d, t * t, mid, 1e-300) > i else (mid, hi)
        energies.append(0.5 * (lo + hi))
        w = max(w, hi - lo)
    slack = u * (hi0 - lo0) + 4 * u * t                                       # what underflows, `tiny` and t²/M are far below the last digit of this
    return energies, [slack + u * max(abs(lo0), abs(hi0)) + (i + 1) * w for i in range(count)]


def surrounds(d, t, energy, bound, i):
    """Whether the i-th level is within `bound` of `energy`, by `guarded_count` in fractions: no rounding, whoever found the energy."""
    d, t2, tiny = [F(float(v)) for v in d], F(float(t)) ** 2, F(1, 10**300)
    return sturmCount(d, t2, F(float(energy)) - F(bound), tiny) <= i < sturmCount(d, t2, F(float(energy)) + F(bound), tiny)


# GridError.lean --------------------------------------------------------------------------------------------------------------

def gridError(E, v, M_, c, h):
    """`level_ge` and `level_le`: the lowest and the highest that the grid can put a level whose true energy is E."""
    share, K = (E - v) * h * h / (6 * c), E - v
    return v + (K - M_ * h * h / 12) / (1 + share), np.where(share < 1, v + (K + M_ * h * h / 8) / np.where(share < 1, 1 - share, 1), np.inf)


def boxLevel(c, h, n, i):
    """`box_level`, and what `box_error` allows of the true level: the least and the most that the grid's is below it."""
    angle = (i + 1) * np.pi / (2 * (n + 1))
    E = c * ((i + 1) * np.pi / ((n + 1) * h)) ** 2
    return 4 * c / h**2 * np.sin(angle) ** 2, E, E * angle**2 / 3 * (1 - 2 * angle**2 / 15), E * angle**2 / 3


def trueLevels(waves, c, L, count, basis=120):
    """The levels between walls at 0 and L in the potential sum A cos(p pi x / L), without a grid: every element between two sine waves is exact."""
    k = np.arange(1, basis + 1)
    H = np.diag(c * (k * np.pi / L) ** 2)
    for p, A in waves:
        H += A / 2 * ((abs(k[:, None] - k) == p).astype(float) - (k[:, None] + k == p))
    return np.linalg.eigvalsh(H)[:count]


# Sturm.lean, GridJump.lean, GridState.lean and Numerov.lean -------------------------------------------------------------------

def off(h, s, theta):
    share = s / h - np.floor(s / h)
    return theta - .5 if share == 0 else share - .5


def miss(kappa, delta): return min(kappa / 2, abs(delta) * kappa + kappa * kappa**.5)
def seen(s, theta, x): return np.where(s < x, 1., np.where(x == s, theta, 0.))
def sampled(W, jumps, x): return W + sum(J * seen(s, theta, x) for J, s, theta in jumps)


def gridLevels(E, v, M_, c, h, jumps):
    """`grid_levels`: the lowest and the highest that the grid can put a level whose true energy is E. `jumps` holds the height, the place and the share of each."""
    K, share = E - v, (E - v) * h * h / (6 * c)
    a = M_ * h * h / 8 + sum(abs(J) * miss((K / c)**.5 * h, off(h, s, theta)) for J, s, theta in jumps)
    return E - (a + K * share), E + (a + K * share) / (1 - share) if share < 1 else np.inf


def trueStates(waves, jumps, c, L, count, basis=120):
    """Levels and states between walls at 0 and L in sum A cos(p pi x / L) with jumps, and no grid: every element between two sine waves is exact. The states are
    rows of weights of sqrt(2/L) sin(k pi x / L)."""
    k = np.arange(1, basis + 1)
    H = np.diag(c * (k * np.pi / L) ** 2)
    for p, A in waves:
        H += A / 2 * ((abs(k[:, None] - k) == p).astype(float) - (k[:, None] + k == p))
    up = lambda q, s: np.where(q == 0, L - s, -np.sin(q * np.pi * s / L) * L / (np.pi * np.where(q == 0, 1, q)))        # the integral of cos(q pi x / L) from s to L
    for J, s, _ in jumps:
        H += J / L * (up(k[:, None] - k, s) - up(k[:, None] + k, s))
    E, a = np.linalg.eigh(H)
    return E[:count], a.T[:count]


def curved(a, L, x, times):
    """The derivative number 2 `times` of such a state at the places x."""
    k = np.arange(1, len(a) + 1) * np.pi / L
    a = np.where(abs(a) > 1e-13, a, 0)                                       # the rest is rounding, which k to a high power would blow up
    return (2 / L)**.5 * np.sin(np.multiply.outer(x, k)) @ (a * (-k * k)**times)


def gridState(D, g, c, h, L): return L**.5 * c * D * h * h / (12 * g)
def numerovNear(K, c, h, L): return 7 / 480 * c * K * h**4 * L**.5


def shoot(h, g):
    psi = [0., h]
    for j in range(len(g) - 2):
        psi.append((2 * (1 + 5 * g[j + 1]) * psi[j + 1] - (1 - g[j]) * psi[j]) / (1 - g[j + 2]))
    return np.array(psi)


def numerov(v, c, h):
    n = len(v)
    bend = 2 * np.eye(n) - np.eye(n, k=1) - np.eye(n, k=-1)
    return c / h**2 * bend @ np.linalg.inv(np.eye(n) - bend / 12) + np.diag(v)


# Transfer.lean and Shor.lean --------------------------------------------------------------------------------------------------

def region(q, d): return np.array([[np.cos(q * d), sincD(q, d)], [-q * q * sincD(q, d), np.cos(q * d)]])
def sincD(q, d): return d if q == 0 else np.sin(q * d) / q


def across(regions, k, kout):
    """`refl` and `trans`: what comes back and what gets through. `regions` holds the wave number and the width of each, from the left."""
    T = np.eye(2, dtype=complex)
    for q, d in regions:
        T = region(q, d) @ T                                                  # `total`
    num = T[1, 0] + 1j * k * T[1, 1] - 1j * kout * T[0, 0] + kout * k * T[0, 1]
    den = 1j * kout * T[0, 0] + kout * k * T[0, 1] - T[1, 0] + 1j * k * T[1, 1]
    return num / den, 2j * k / den


def convergents(N, c, Q):
    """`loop`, from the start that `convergents` gives it."""
    def loop(p0, q0, p1, q1, a, b):
        if b == 0 or N <= a // b * q1 + q0:
            return []
        p, q = a // b * p1 + p0, a // b * q1 + q0
        return [(p, q)] + loop(p1, q1, p, q, b, a % b)
    return loop(0, 1, 1, 0, c, Q)


def comb(Q, r, c, s, n):
    """The right-hand side of `amplitude_eq`."""
    return sum(np.exp(2j * np.pi * ((s + j * r) * c % Q) / Q) for j in range(n)) / np.sqrt(Q * n)


def teeth(Q, r, s): return len(range(s, Q, r))


# Monitor.lean -----------------------------------------------------------------------------------------------------------------

# Collapse.lean, SlitPaths.lean, Gravity.lean and Clock.lean: the labs' own formulas
def lossShifted(r, m, x, D):
    """`loss_shifted` for a rate of 1: masses `m` at the places `x`, in rows, and the same body moved by `D`."""
    far = lambda v: np.exp(-(v**2).sum(-1) / (4 * r * r))
    s = x[:, None] - x[None]
    return m @ (far(s) - far(s - D)) @ m


def packets(sigma, c, y, t):
    """`wave` and `slope` of SlitPaths.lean, at one place."""
    s = 4 * sigma**2 + 2j * t
    bumps = np.exp(-(y - c)**2 / s)
    return s**-.5 * bumps.sum(), s**-.5 * (-2 * (y - c) / s * bumps).sum()


def velocity(sigma, c, y, t):
    psi, slope = packets(sigma, c, y, t)
    return (slope / psi).imag


def shareBelow(sigma, c, y):
    """`below` at the time 0, as a share of the whole: each pair of slits gives one Gaussian."""
    a, b = np.meshgrid(c, c)
    w = np.exp(-(a - b)**2 / (8 * sigma**2))
    return sum(v * (1 + erf((y - m) / (sigma * 2**.5))) / 2 for v, m in zip(w.ravel(), ((a + b) / 2).ravel())) / w.sum()


def pair(phi, keep):
    """The density matrix of two masses, the ways in the order 00, 01, 10, 11."""
    u = np.exp(1j * np.asarray(phi))[:, None]
    k = np.array([[1, keep], [keep, 1]])
    return np.kron(k, k) / 4 * (u @ u.conj().T)


def known(Phi, keep): return keep * abs(np.sin(Phi / 2)) - (1 - keep**2) / 2


def rates(i): return 1.0 if i == 0 else .5 + (i * (5**.5 - 1) / 2 + .5) % 1
def clockPart(u, theta): return 1 - u + u * np.exp(1j * theta)
def clouds(r, x): return abs(np.cosh(r)**2 - np.exp(2j * x) * np.sinh(r)**2)**-.5                 # squeezed
def ofThree(a, b): return .5 + abs(1 + np.exp(1j * a) + np.exp(1j * b))**2 / 18                   # three_places
def faster(g, R, r): return g * R**2 * (1 / R - 1 / r)                                            # with fractions, as bend is a small difference


def exponential(A):
    """e^A as a plain sum, after as many halvings as make A small."""
    halvings = max(0, int(np.ceil(np.log2(np.abs(A).sum(axis=1).max() + 1e-300))) + 3)
    out = term = np.eye(len(A), dtype=complex)
    for n in range(1, 25):
        term = term @ A * 0.5**halvings / n
        out = out + term
    for _ in range(halvings):
        out = out @ out
    return out


def sandwich(A, B): return np.kron(A, B.T)               # ρ ↦ AρB, on the entries of ρ row by row


def flow(G, J):
    one = np.eye(len(G))
    return sandwich(G, one) + sandwich(one, G.conj().T) + sum((sandwich(L, L.conj().T) for L in J), np.zeros((len(G) ** 2,) * 2))


def watchedStep(H, looks, dt, hbar, rho):
    out = raw(H, looks, dt, hbar, rho)
    return out / np.trace(out)


def raw(H, looks, dt, hbar, rho):
    """`looks` holds the jump, the efficiency and the record of each. The middles go first, as in `middle_out`."""
    n, bare = len(H), []
    for L, eta, y in looks:
        c = np.trace(L) / n
        L0 = L - c * np.eye(n)
        H = H + 0.5j * hbar * (np.conj(c) * L0 - c * L0.conj().T)
        bare.append((L0, eta, y - 2 * np.sqrt(eta) * c.real))
    looks = bare
    G = -1j * H / hbar - sum((L.conj().T @ L + eta * L @ L for L, eta, _ in looks), np.zeros((n, n))) / 2
    half = exponential(dt / 2 * flow(G, [np.sqrt(1 - eta) * L for L, eta, _ in looks]))
    kicks = [flow(np.sqrt(eta) * y * dt * L, []) for L, eta, y in looks]
    out = half @ rho.ravel()
    for K in [K / 2 for K in kicks[:-1]] + kicks[-1:] + [K / 2 for K in kicks[:-1]][::-1]:
        out = exponential(K) @ out
    return (half @ out).reshape(n, n)


# Strang.lean, StepError.lean, StepBounds.lean, Continuum.lean and MeanStep.lean: how far off a step is
def norm(M): return np.linalg.norm(M, 2)
def commutator(A, B): return A @ B - B @ A
def size(A, B, norm=norm): return norm(commutator(A, commutator(A, B))) / 24 + norm(commutator(B, commutator(A, B))) / 12


def matrixOf(K, shape):
    """The matrix of a linear map on waves of this shape."""
    one = np.eye(int(np.prod(shape)))
    return np.array([np.ravel(K(e.reshape(shape).astype(complex))) for e in one]).T


def genA(L, v, forth, back): return lambda f: turn(L, back(-1j * v * forth(turn(-L, f))))        # genAx and genAy
