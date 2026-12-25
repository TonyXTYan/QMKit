"""The definitions of Bets, Branches, DecayLab, Game, GamePlay, GameSearch, GameWorth, Fades, Clicks, Pins, TableLab and Normal, written out as they stand in Lean. See `../model.py`."""
import itertools
import math

import numpy as np

PI = np.pi
NONE = -1.0                                                                       # stands for Lean's `none`


# --- Bets
def prior(sure, phase, angle):
    return np.exp(sure * (np.cos(angle - phase) - 1))


def parts(one, two):
    return np.array([abs(one) ** 2 + abs(two) ** 2, 2 * (one.real * two.real + one.imag * two.imag), 2 * (one.imag * two.real - one.real * two.imag)])


def density(p, phi):
    return p[0] + p[1] * np.cos(phi) + p[2] * np.sin(phi)


def over(reach, steps, v):
    return 2 * reach / steps * (np.sum(v) - (v[0] + v[steps]) / 2)


def see(angles, on, p, told):
    times = told * np.maximum(density(p, angles), 0) / on; largest = max(0, times.max())
    return np.where(times < 1e-280 * largest, 0, times / largest)


def chancesOf(angles, on, w, p):
    """`chances (bets …) p` by `chances_eq`: the mean over the phases."""
    return np.sum(w * density(p, angles) / on) / np.sum(w)


# --- Branches
def stretch(y, reach, n):
    return min(n - 1, max(0, math.floor((y + reach) / (2 * reach) * n)))


def read(sums, last, v):
    k = min(math.floor(v), last - 1)
    return sums[k] + (sums[k + 1] - sums[k]) * (v - k)


def weigh(sums, last, n, i):
    return read(sums, last, last * (i + 1) / n) - read(sums, last, last * i / n)


def chance(N, p, k):
    return math.comb(N, k) * p**k * (1 - p) ** (N - k)


def pile(N, p):
    """`first` and `pile`, with the run found by its own rule: on from the likeliest `k` as long as the last value was above 1e-16 of the largest."""
    top = min(N, math.floor((N + 1) * p)); first = last = top
    while first > 0 and chance(N, p, first) / chance(N, p, top) > 1e-16:
        first -= 1
    while last < N and chance(N, p, last) / chance(N, p, top) > 1e-16:
        last += 1
    run = [chance(N, p, k) for k in range(first, last + 1)]
    return first, np.array(run) / sum(run)


def within(first, chances, N, at, by):
    return sum(v for i, v in enumerate(chances) if abs((first + i) / N - at) <= by + 1e-12)


def histories(w, bright, N, k):
    """The weight of all branches with `k` of `N` dots in bright stretches, one branch after the other."""
    return sum(np.prod([w[j] for j in f]) for f in itertools.product(range(len(w)), repeat=N) if sum(bright[j] for j in f) == k)


# --- DecayLab
def cut(n, jump, i):
    step, size = jump
    return size(i) if 0 <= i + step < n else 0.0


def band(n, jumps, k, i, c):
    out = 0.0
    for J in jumps:
        step, a, b = J[0], cut(n, J, i + k), cut(n, J, i)
        if i == c:
            out -= (a * a + b * b) / 2 if step else (a - b) ** 2 / 2
        if step and i == c + step:
            out += cut(n, J, c + k) * cut(n, J, c)
    return out


def op(n, jump):
    step, size = jump
    return np.array([[size(i) if x == i + step else 0.0 for i in range(n)] for x in range(n)])


def generator(n, jumps, rho):
    out = np.zeros((n, n), dtype=complex)
    for J in jumps:
        L = op(n, J); M = L.T @ L
        out += L @ rho @ L.T - (M @ rho + rho @ M) / 2
    return out


def falling(n, k):
    return np.sqrt(np.prod([max(n - i, 0) for i in range(k)]))


def oscillatorJumps(one, warmth, two, three, phase):
    return [(-1, lambda n: np.sqrt(one * (1 + warmth)) * falling(n, 1)), (1, lambda n: np.sqrt(one * warmth * (n + 1))), (-2, lambda n: np.sqrt(two) * falling(n, 2)),
            (-3, lambda n: np.sqrt(three) * falling(n, 3)), (0, lambda n: np.sqrt(phase) * n)]


def qubitJumps(m, phase, relax, warmth, turns):
    return [(0, lambda k: np.sqrt(phase + turns) * (m / 2 - k)), (-1, lambda k: np.sqrt(relax * (1 + warmth) + turns / 2) * np.sqrt(k * (m - k + 1))),
            (1, lambda k: np.sqrt(relax * warmth + turns / 2) * np.sqrt((k + 1) * (m - k)))]


# --- Game, GamePlay, GameSearch and GameWorth. Marks are a list of pairs.
def across(p, x):
    return p[1] if x == p[0] else p[0]


def path(m, left, a, b, used):
    if left == 0:
        return None
    if a == b:
        return []
    for i, p in enumerate(m):
        if p[0] == p[1] or i in used or a not in p:
            continue
        rest = path(m, left - 1, across(p, a), b, used + [i])
        if rest is not None:
            return [i] + rest
    return None


def run(out, queue):
    out = list(out)
    while queue:
        (k, s), queue = queue[0], queue[1:]
        if out[k][0] == out[k][1]:
            continue
        out[k] = (s, s)
        queue = queue + [(j, across(p, s)) for j, p in enumerate(out) if p[0] != p[1] and s in p]
    return out


def settle(m, i, s):
    return run(m, [(i, s)])


def boards(marks):
    out = [[]]
    for a, b in marks:
        out = [board + [s] for board in out for s in ([a] if a == b else [a, b]) if s not in board]
    return out


def odds(m, i):
    """`first` and the bits from the eigenvalues of the matrix that `own` gives."""
    all_ = boards(m); here = [f for f in all_ if f[i] == m[i][0]]
    if m[i][0] == m[i][1]:
        return 1.0, 0.0
    p, c = len(here) / len(all_), sum([*f[:i], m[i][1], *f[i + 1:]] in all_ for f in here) / len(all_)
    values = np.linalg.eigvalsh([[p, c], [c, 1 - p]])
    return p, -sum(v * np.log2(v) for v in values if v > 1e-12)


LINES = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]]


def pointsOf(m):
    """What `pointsStep` leaves, made into points of crosses less those of noughts, or None while the game goes on."""
    at = {p[0]: i for i, p in enumerate(m) if p[0] == p[1]}; best = [math.inf, math.inf]
    for line in LINES:
        for who in (0, 1):
            if all(s in at and at[s] % 2 == who for s in line):
                best[who] = min(best[who], max(at[s] for s in line))
    x, o = best
    if x < math.inf and o < math.inf:
        return 0.5 if x < o else -0.5
    return 1.0 if x < math.inf else -1.0 if o < math.inf else 0.0 if len(at) == 9 else None


def worth(m, chance):
    """`worth` of the game from here on, with nothing waiting to settle, every way looked at."""
    done = pointsOf(m)
    if done is not None:
        return done
    free, values, n = [s for s in range(9) if all(p != (s, s) for p in m)], [], len(m)
    if len(free) == 1:
        return pointsOf(m + [(free[0], free[0])]) or 0.0
    for a, b in itertools.combinations(free, 2):
        if path(m, n + 1, a, b, []) is None:
            values.append(worth(m + [(a, b)], chance))
        else:
            two = [worth(settle(m + [(a, b)], n, s), chance) for s in (a, b)]
            values.append(sum(two) / 2 if chance else max(two) if (n + 1) % 2 == 0 else min(two))
    return max(values) if n % 2 == 0 else min(values)


# --- Fades
def fade(r, q, dt, v):
    blur = np.exp(-dt * r / 2 - dt * q)
    return np.array([v[0] * blur, v[1] * blur, 1 - (1 - v[2]) * np.exp(-dt * r)])


def rotate(v, omega, delta, phase, t):
    w = np.hypot(omega, delta)
    if w == 0:
        return np.array(v)
    a = np.array([omega * np.cos(phase), omega * np.sin(phase), delta]) / w; c, s = np.cos(w * t), np.sin(w * t)
    return np.array(v) * c + np.cross(a, v) * s + a * (a @ v) * (1 - c)


def along(r, q, delta, pieces):
    """The pieces `(length, omega)` one after the other, in the steps of the code."""
    v = np.array([0., 0., 1.])
    for length, omega in pieces:
        steps = math.ceil(length / 0.02); dt = length / steps
        for _ in range(steps):
            v = fade(r, q, dt / 2, rotate(fade(r, q, dt / 2, v), omega, delta, 0, dt))
    return (1 - v[2]) / 2


def halves(a, loss):
    kappa = -np.log(1 - loss) / (2 * PI)
    return -np.log(1 - np.log(2) / (2 * a * a)) / kappa / (2 * PI), np.log(2) / kappa / (2 * PI)


def returned(p, E, t):
    return abs(np.sum(p * np.exp(-1j * E * t))) ** 2


def fringePhase(curve, reference, y, spacing):
    share = lambda f: np.sum(f * np.exp(2j * PI / spacing * y))
    return ((np.angle(share(curve)) - np.angle(share(reference))) * 180 / PI + 720) % 360


def turn(flux, z):
    return -flux * ((np.angle(z) + 2 * PI) % (2 * PI) - PI)


# --- Clicks
def pick(w, u):
    """`pick_iff`: the place between whose sums `u` lies."""
    return next((j for j in range(len(w) - 1) if u < sum(w[:j + 1])), len(w) - 1)


def heard(E, wrong, missed):
    """What the two sides write down, in the order ++, +−, −+, −−."""
    pair = lambda a, b: (1 + E) / 4 if a == b else (1 - E) / 4
    written = lambda blank, a, said: missed * (said == blank) + (1 - missed) * (1 - wrong if said == a else wrong)
    two = (True, False)
    return [sum(pair(a, b) * written(True, a, s) * written(False, b, t) for a in two for b in two) for s in two for t in two]


def left(x, dx, e):
    return (min(max(e, x - dx / 2), x + dx / 2) - (x - dx / 2)) / dx


# --- Pins
def ruled(turns, last):
    """The rules, frame by frame: the running total after each. `turns` are nine lists of balls and `last` is the tenth."""
    out, total = [], 0
    for i, t in enumerate(turns):
        after = [b for f in (*turns[i + 1:], last) for b in f]
        total += 10 + sum(after[:2]) if t == [10] else 10 + after[0] if sum(t) == 10 else sum(t)
        out.append(total)
    return [*out, total + sum(last)]


def rack(balls):
    first = None
    for n in balls:
        first = None if (first or 0) + n == 10 or first is not None else n
    return first


def knock(m, M, bounce, normal, v, w):
    p = max((v - w) @ normal, 0) * (1 + bounce) / (1 / m + 1 / M)
    return v - p / m * normal, w + p / M * normal


# --- TableLab and Normal
def toSegment(p, a, b):
    u = b - a; l = u @ u
    return np.linalg.norm(p - a - min(max((p - a) @ u / (l if l else 1), 0), 1) * u)


def soft(d, wide):
    return 1 / (1 + np.exp(min(max(d / wide, -40), 40)))


def draw(u, v):
    return np.sqrt(-2 * np.log(1 - u)) * np.array([np.cos(2 * PI * v), np.sin(2 * PI * v)])


def weighed(dA, f, lost, psi):
    """`TableLab.weigh`."""
    rest = np.sum(abs(f * psi) ** 2) * dA + lost
    return f * psi / np.sqrt(rest), lost / rest


def second(dx, f, axis):
    return (16 * (np.roll(f, -1, axis) + np.roll(f, 1, axis)) - np.roll(f, -2, axis) - np.roll(f, 2, axis) - 30 * f) / (12 * dx * dx)
