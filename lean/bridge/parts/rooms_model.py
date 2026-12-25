"""The definitions of Elimination, Ladder, Atoms, Nucleus, Billiard, Witness, BellTest and BestMoment, written out as they stand in Lean. See `../model.py`."""
from math import ceil, cos, exp, pi, sin, sqrt

import numpy as np

# --- Elimination.lean


def ringLoop(d, t, N):
    """`loop`, for the turns 0 to N."""
    now, corner, last = [d[0]], [-t], [d[N]]
    for i in range(N):
        c = corner[i] - (t if i + 1 == N else 0)
        now.append(d[i + 1] + t * (-t / now[i] if i + 1 < N else 0)); corner.append(t * (c / now[i])); last.append(last[i] - c * c / now[i])
    return now, corner, last


def ring(d, t, b):
    """`Ok`, the pivots and `solve`, on a ring of N + 1 places."""
    N = len(d) - 1; now, corner, last = ringLoop(d, t, N)
    pivot = [*now[:N], last[N]]
    side = [-t / now[i] if i + 1 < N else 0 for i in range(N)]
    tail = [(corner[i] - (t if i + 1 == N else 0)) / now[i] for i in range(N)]
    x = list(b)
    for i in range(N):
        x = [x[j] - (side[i] * x[i] if j == i + 1 else 0) - (tail[i] * x[i] if j == N else 0) for j in range(N + 1)]
    x = [v / p for v, p in zip(x, pivot)]
    for i in reversed(range(N)):
        x[i] = x[i] - (side[i] * x[i + 1] + tail[i] * x[N])
    return min(pivot) > 0, pivot, x


def start(down, left): return [d if d >= 0 else l if l >= 0 else p for p, (d, l) in enumerate(zip(down, left))]


def filled(diagonal, down, left, far, near, shift):
    def at(p, k):
        a, b = max(p, k), min(p, k)
        return diagonal[p] - shift if p == k else -near if left[a] == b else -far if down[a] == b else 0.0
    return np.array([[at(p, k) for k in range(len(diagonal))] for p in range(len(diagonal))])


def cholesky(A, first):
    """`L`, with one over the root on the diagonal."""
    L = np.zeros_like(A)
    for p in range(len(A)):
        for k in range(first[p], p):
            L[p, k] = (A[p, k] - sum(L[p, c] * L[k, c] for c in range(max(first[p], first[k]), k))) * L[k, k]
        L[p, p] = 1 / sqrt(A[p, p] - sum(L[p, c]**2 for c in range(first[p], p)))
    return L


def solved(A, first, b):
    L, n = cholesky(A, first), len(A); y = np.zeros(n)
    for p in range(n):
        y[p] = (b[p] - sum(L[p, k] * y[k] for k in range(first[p], p))) * L[p, p]
    for p in reversed(range(n)):
        r = y[p] * L[p, p]
        y = np.array([r if j == p else y[j] - L[p, j] * r if first[p] <= j < p else y[j] for j in range(n)])
    return y


# --- Ladder.lean


def node(reach, n, i): return reach * cos(pi * (i + .5) / n)
def bary(n, i): return (-1 if i % 2 else 1) * sin(pi * (i + .5) / n)


def mix(reach, n, q):
    at = [node(reach, n, i) for i in range(n)]
    if q in at:
        return [float(x == q) for x in at]
    whole = sum(bary(n, k) / (q - at[k]) for k in range(n))
    return [bary(n, i) / (q - at[i]) / whole for i in range(n)]


def turnedBy(rate, q, phi, t, pair, s, u): return ((u - pair) + (s - pair) - 1) * (4 * (u - s)) * t * rate + phi * (u - s) + 4 * (u - s) * q * t * rate


def hit(low, pair, rate, q, phi, t, U, a):
    """`U[f, i]` and `a[i]` are over the velocities `q` as well."""
    R = len(a)
    return np.array([sum(U[f, i] * np.exp(1j * turnedBy(rate, q, phi, t, pair, i + low, f + low)) * a[i] for i in range(R)) for f in range(R)])


def share(w, c): return np.sum(w * np.abs(c)**2)
def overlap(w, a, b): return np.sum(w * a * b.conj())


def fringe(low, pair, rate, q, w, t, U, c, phi):
    R = len(c); part = [hit(low, pair, rate, q, 0, t, U, np.array([c[i] if i == a else 0 * c[i] for i in range(R)])) for a in range(R)]
    def one(f, a, b):
        z = overlap(w, part[a][f], part[b][f])
        return (1 if a == b else 2) * (z.real * cos((a - b) * phi) + z.imag * sin((a - b) * phi))
    return [sum(one(f, a, b) for a in range(R) for b in range(a + 1)) for f in range(R)]


def drawn(M, h, c):
    """The right side of `drawn_eq`, at all 2M places."""
    m = np.arange(2 * h + 1) - h
    return np.array([np.sum(c * np.exp(2j * pi * m * (l - M) / (2 * M))) for l in range(2 * M)])


def place(v, pulses, at, t):
    if t < at:
        return v[0] * (t - at)
    x, since, i = 0.0, min(at, t), 0
    for p in pulses:
        if not p < t:
            break
        x, since, i = x + v[i] * (max(p, since) - since), max(p, since), i + 1
    return x + v[i] * (t - since)


def fall(k, g, T, a, b): return sum(((a[i + 1] - a[i]) - (b[i + 1] - b[i])) * k * g * T[i]**2 for i in range(len(T)))


def halves(a, d, c):
    off = sqrt(((a - d) / 2)**2 + abs(c)**2); out = []
    for up in (True, False):
        y = (a + d) / 2 + (off if up else -off)
        u, v = (c, y - a) if abs(y - d) < abs(y - a) else (y - d, np.conj(c))
        size = sqrt(abs(u)**2 + abs(v)**2); out += [y, u / size, v / size]
    return out


# --- Atoms.lean

N, FROM = 420, -8.5
H = (np.log(60) - FROM) / (N - 1)
R = [exp(FROM + i * H) for i in range(N)]


def q(l, r, V, E): return (l + .5)**2 + 2 * r * r * (V - E)
def factor(l, V, E): return [1 - H * H / 12 * q(l, r, v, E) for r, v in zip(R, V)]


def nodes(l, V, E):
    """`nodes` with `out` as its wave, made smaller where it is large."""
    f = factor(l, V, E); a, b, count = 1e-30, 1e-30 * exp((l + .5) * H), 0
    for i in range(1, N - 1):
        if f[i + 1] < .8 and i > 9:
            break
        c = ((12 - 10 * f[i]) * b - f[i - 1] * a) / f[i + 1]
        count += c * b < 0
        a, b = (b, c) if abs(c) < 1e100 else (b / 1e100, c / 1e100)
    return count


def level(V, n, l, z, near=0.0):
    inner, count = n - l - 1, lambda E: nodes(l, V, E); low, high = -z * z / (2 * n * n) - 1, -1e-4
    if near < 0:                                                                  # `begin_`
        a, b = 1.02 * near, .98 * near
        low, high = a if a > low and count(a) <= inner else low, b if b < high and count(b) > inner else high
    while high - low > 1e-6 * abs(low) + 1e-7:                                    # `turn`
        low, high = (low, (low + high) / 2) if count((low + high) / 2) > inner else ((low + high) / 2, high)
    return (low + high) / 2


def wave(V, l, E):
    f, k = factor(l, V, E), [q(l, r, v, E) for r, v in zip(R, V)]
    join = N - 3
    while join > 2 and k[join] > 0:
        join -= 1
    out = [1e-30, 1e-30 * exp((l + .5) * H)]
    for i in range(join - 1):
        out.append(((12 - 10 * f[i + 1]) * out[i + 1] - f[i] * out[i]) / f[i + 2])
    end, fade = join, 0.0
    while end < N - 1 and fade < 40:
        fade += H * sqrt(max(k[end], 0)); end += 1
    last = end - 1; back = [1e-30, (12 - 10 * f[last]) * 1e-30 / f[last - 1]]     # `back`, from `last` inward
    for j in range(last - join - 1):
        back.append(((12 - 10 * f[last - (j + 1)]) * back[j + 1] - f[last - j] * back[j]) / f[last - (j + 2)])
    y = np.array([out[i] if i < join else back[last - i] * (out[join] / back[last - join]) if i <= last else 0 for i in range(N)])
    return y / sqrt(sum(y * y * np.array(R)**2 * H))


def field(z, cloud, exchange):
    r = np.array(R); shell = cloud * r * H
    V = -z / r + np.array([np.sum(shell / np.maximum(r[i], r)) for i in range(N)])                      # the right side of `field_right`
    return V - (3 * cloud / (4 * pi * r * r) / pi)**(1 / 3) if exchange else V


def settle(z, held, exchange, cloud):
    """The turns, for subshells (n, l, count)."""
    r, every = np.array(R), sum(c for *_, c in held); own = 1 if exchange else (every - 1) / every; near = [0.0] * len(held)
    for _ in range(90):
        V = field(z, own * cloud, exchange); near = [level(V, n, l, z, e) for (n, l, _), e in zip(held, near)]
        now = sum(c * wave(V, l, e)**2 * r for (_, l, c), e in zip(held, near))
        off = np.sum(np.abs(now - cloud) * r * H); cloud = cloud + .45 * (now - cloud)
        if off < 2e-4 * every:
            break
    return cloud, near


# --- Nucleus.lean


def turns(corner, p):
    """`2π·turns` is the sum of the angles, by `turns_right`."""
    return round(sum(np.angle((corner[i] - p) / (corner[i - 1] - p)) for i in range(len(corner))) / (2 * pi))


def farAt(a, b, p, s): return abs(p - a - s * (b - a))**2


def depth(corner, p):
    def far(a, b):
        e = abs(b - a)**2; s = ((p - a) * np.conj(b - a)).real / (e or 1)
        return farAt(a, b, p, 0 if s < 0 else 1 if s > 1 else s)
    nearest = min(far(corner[i - 1], corner[i]) for i in range(len(corner)))
    return sqrt(nearest) if turns(corner, p) else -sqrt(nearest)


def within(layers, p):
    d = -np.inf
    for cut, corner in layers:
        d = min(d, -depth(corner, p)) if cut else max(d, depth(corner, p))
    return d


def thin(points, apart):
    out = []
    for p in points:
        if not out or abs(p - out[-1]) >= apart:
            out.append(p)
    return out


def count(w, step): return ceil(w / step) + 3
def placeOf(x0, x1, step, shift, i): return (x0 + x1) / 2 + shift * step - count(x1 - x0, step) * step / 2 + step * i
def weyl(E, area, edge): return max((area * 2 * E - edge * sqrt(2 * E)) / (4 * pi), 0) if E > 0 else 0


def links(inside, t, right, left, a, b):
    """`links`, along the first axis, for every line at once."""
    nxt, prv = np.roll(inside, -1, 0), np.roll(inside, 1, 0)
    still = np.where(nxt, 0, right) + np.where(prv, 0, left)
    return np.sum(np.where(inside, still * a * b + np.where(nxt, t * (a - np.roll(a, -1, 0)) * (b - np.roll(b, -1, 0)), 0), 0))


def whole(region, t, dA, states, energies, r):
    """The small matrix of `squeeze`. `region` is over the grid, and its first row is a wall."""
    inside = region > 0; inside[0] = False
    def wall(there): return np.where(there > 0, t, t / np.maximum(region / np.where(region == there, 1, region - there), 1e-4))
    right, left = wall(np.roll(region, -1, 0)), wall(np.roll(region, 1, 0))
    return np.array([[(1 / (r * r) - 1) * links(inside, t, right, left, a, b) * dA + (e if j == k else 0) for k, b in enumerate(states)] for j, (a, e) in enumerate(zip(states, energies))])


def jacobi(A):
    """`turned`: sweeps of `turnBoth` and `turnRows`."""
    n, A = len(A), np.array(A, float); U, scale, off = np.eye(n), np.sum(A * A), np.inf
    while off > 1e-24 * scale:
        off = 0
        for p in range(n):
            for k in range(p + 1, n):
                v = A[p, k]; off += v * v
                if v * v < 1e-28 * scale:
                    continue
                half = (A[k, k] - A[p, p]) / (2 * v); tan = (-1 if half < 0 else 1) / (abs(half) + sqrt(half * half + 1))
                c = 1 / sqrt(tan * tan + 1); s = tan * c
                T = np.eye(n); T[p, p] = T[k, k] = c; T[p, k], T[k, p] = -s, s
                A, U = T @ A @ T.T, T @ U
    order = np.argsort(np.diag(A)); return np.diag(A)[order], U[order]


# --- Billiard.lean


def P(n, x):
    p, before = 1.0, 0.0
    for j in range(1, n + 1):
        p, before = ((2 * j - 1) * x * p - (j - 1) * before) / j, p
    return p, before


def slope(n, x): p, before = P(n, x); return n * (x * p - before) / (x * x - 1)


def gauss(n):
    """The zeros by NumPy, and the weights of `gauss_exact` at them."""
    x = np.sort(np.polynomial.legendre.leggauss(n)[0])[::-1]
    return [v for y in x for v in ((1 - y) / 2, 1 / ((1 - y * y) * slope(n, y)**2))]


def trig(even, u): return np.cos(u) if even else np.sin(u)
def rise(even, u): return -np.sin(u) if even else np.cos(u)
def plane(px, py, k, a, b, x, y): return trig(px, k * x * a) * trig(py, k * y * b)
def grows(px, py, k, a, b, x, y): return 1 / k * (k * x * a * rise(px, k * x * a) * trig(py, k * y * b) + k * y * b * trig(px, k * x * a) * rise(py, k * y * b))


def near(px, py, k, half, reach, wall):
    """The own wavenumbers that `near` finds, from `F` and `D` over the wall."""
    n = ceil(k * reach / 2) + 6; x, y, nx, ny, w = np.array(wall).T; w = w / (x * nx + y * ny); th = (np.arange(n) + .5) * pi / (2 * n)
    still = np.array([plane(px, py, k, cos(a), sin(a), x, y) for a in th]); more = np.array([grows(px, py, k, cos(a), sin(a), x, y) for a in th])
    values, vectors = np.linalg.eigh(still * w @ still.T); keep = values > 1e-13 * values[-1]; mixed = vectors[:, keep] / np.sqrt(values[keep])
    A, B = mixed.T @ still, mixed.T @ more; D = A * w @ B.T
    off = -2 / np.linalg.eigvalsh(D + D.T)
    return np.sort(k + off[(off >= -half) & (off < half)])


# --- Witness.lean, BellTest.lean and BestMoment.lean

PAULI = dict(I=np.eye(2), X=np.array([[0, 1], [1, 0]]), Y=np.array([[0, -1j], [1j, 0]]), Z=np.diag([1, -1]))
WAYS = [(0, 0), (0, 1), (1, 0), (1, 1)]


def pair(phases, keep): return np.array([[.25 * (1 if a == c else keep) * (1 if b == d else keep) * np.exp(1j * (phases[i] - phases[j])) for j, (c, d) in enumerate(WAYS)] for i, (a, b) in enumerate(WAYS)])
def measured(rho, A, B): return sum(rho[i, j] * PAULI[A][c, a] * PAULI[B][d, b] for i, (a, b) in enumerate(WAYS) for j, (c, d) in enumerate(WAYS)).real
def alone(Phi): return [Phi / 4, -Phi / 4, -Phi / 4, Phi / 4]
def known(Phi, keep): return keep * abs(sin(Phi / 2)) - (1 - keep**2) / 2
def fringeAt(rho, a, b, both): return sum(x * y * measured(rho, A, B) for x, A in ((cos(a), "X"), (sin(a), "Y")) for y, B in ((cos(b), "X"), (sin(b), "Y"))) if both else 0


def bothUp(Phi, keep, a, b):
    """The left side of `both_right`."""
    rho = pair(alone(Phi), keep)
    return (1 + cos(a) * measured(rho, "X", "I") + sin(a) * measured(rho, "Y", "I") + cos(b) * measured(rho, "I", "X") + sin(b) * measured(rho, "I", "Y") + fringeAt(rho, a, b, True)) / 4


def bell(rho):
    T = np.array([[measured(rho, a, b) for b in "XYZ"] for a in "XYZ"]); u = np.linalg.eigvalsh(T.T @ T)
    return 2 * sqrt(max(u[2] + u[1], 0))


def curve(rate, lost, t): return known(rate * t, exp(-lost * t))
def slopeOf(rate, lost, t): return exp(-lost * t) * (rate / 2 * cos(rate * t / 2) - lost * sin(rate * t / 2)) - lost * exp(-2 * lost * t)


def most(rate, lost):
    low, high = 0.0, pi / rate
    for _ in range(60):
        mid = (low + high) / 2; low, high = (mid, high) if slopeOf(rate, lost, mid) > 0 else (low, mid)
    return low
