"""The definitions of Errors, Chain, Lanczos, Shapes and Minimise, written out as they stand in Lean. See `../model.py`."""
import numpy as np

from model import *                                                              # noqa: F401,F403


# --- Errors.lean ---
NEAR, FAR = np.sqrt(5 - np.sqrt(10)), np.sqrt(5 + np.sqrt(10))
W_NEAR, W_FAR = (7 + 2 * np.sqrt(10)) / 60, (7 - 2 * np.sqrt(10)) / 60


def four(f): return W_NEAR * f(NEAR) + W_NEAR * f(-NEAR) + W_FAR * f(FAR) + W_FAR * f(-FAR)


def slope4(f, x, s):
    """`Errors.slope`."""
    at = lambda k: f(x + k * 0.1 * s)
    return s * (4 * (at(1) - at(-1)) / (2 * (0.1 * s)) - (at(2) - at(-2)) / (2 * (2 * 0.1 * s))) / 3


def root(cov):
    """`Errors.root`: the columns one after the other, with `Counts` for the branch."""
    n = len(cov); L = np.zeros((n, n)); size = [np.sqrt(max(cov[i][i], 0)) for i in range(n)]
    for j in range(n):
        rest = lambda i, k: cov[i][k] - sum(L[i, m] * L[k, m] for m in range(j))
        left = rest(j, j)
        counts = 1e-10 * size[j] ** 2 < left or ((j + 1) * 1e-15 * size[j] ** 2 < left
                                                 and all(rest(i, j) ** 2 / left <= rest(i, i) + 1e-10 * size[i] ** 2 for i in range(j + 1, n)))
        if counts:
            col = [np.sqrt(left) if i == j else rest(i, j) / np.sqrt(left) if j < i else 0 for i in range(n)]
            L[:, j] = col
    return L


def derived(f, x, L, sigma):
    """`along`, `sigma`, `stray` and the slopes for one output."""
    n = len(x); unit = np.eye(n)
    slopes = [0.0 if sigma[i] == 0 else slope4(lambda s: f(np.where(unit[i] > 0, s, x)), x[i], sigma[i]) for i in range(n)]
    along = np.array([sum(L[i, j] * (slopes[i] / sigma[i] if sigma[i] > 0 else 0) for i in range(n)) for j in range(n)])
    off = lambda j, z: f(x + z * L[:, j]) - f(x) - z * along[j]
    used = [j for j in range(n) if any(L[:, j] != 0)]
    shift = sum(four(lambda z: off(j, z)) for j in used)
    square = sum(four(lambda z: off(j, z) ** 2) - four(lambda z: off(j, z)) ** 2 for j in used) + sum(
        ((f(x + NEAR * (L[:, j] + L[:, k])) - f(x + NEAR * L[:, j]) - f(x + NEAR * L[:, k]) + f(x)) / NEAR**2) ** 2 for j in used for k in used if j < k)
    return np.array(slopes), along, np.sqrt(sum(along**2)), np.sqrt(max(square + shift**2, 0))


def normals(u, v):
    r = np.sqrt(-2 * np.log(1 - u))
    return r * np.cos(2 * np.pi * v), r * np.sin(2 * np.pi * v)


# --- Chain.lean ---
def occupations(sites, atoms):
    return [(atoms,)] if sites == 1 else [(n, *rest) for n in reversed(range(atoms + 1)) for rest in occupations(sites - 1, atoms - n)]


def bonds(sites, ring): return [(i, i + 1) for i in range(sites - 1)] + ([(sites - 1, 0)] if ring and 2 < sites else [])


def hopEntry(i, j, n, m):
    """`<n|a_i† a_j|m>` with `after` and `strength`."""
    if not m[j]:
        return 0.0
    less = list(m); less[j] -= 1; after = list(less); after[i] += 1
    return np.sqrt(m[j] * (less[i] + 1)) if tuple(after) == tuple(n) else 0.0


def chainMatrix(sites, atoms, J, U, ring):
    S = occupations(sites, atoms)
    return np.array([[(U / 2 * sum(x * (x - 1) for x in n) if n == m else 0) - J * sum(hopEntry(a, b, n, m) + hopEntry(b, a, n, m) for a, b in bonds(sites, ring))
                      for m in S] for n in S])


def coherence(sites, atoms, psi):
    S = occupations(sites, atoms); u = psi / np.sqrt(np.sum(np.abs(psi) ** 2)); w = np.abs(psi) ** 2 / np.sum(np.abs(psi) ** 2)
    under = lambda i, j: sum(np.conj(u[k]) * hopEntry(i, j, n, m) * u[l] for k, n in enumerate(S) for l, m in enumerate(S))
    return np.array([[sum(w * [n[i] for n in S]) if i == j else under(i, j) if j < i else np.conj(under(j, i)) for j in range(sites)] for i in range(sites)])


def variance(sites, atoms, psi):
    n = np.array(occupations(sites, atoms)); w = np.abs(psi) ** 2 / np.sum(np.abs(psi) ** 2); mean = w @ n
    return np.array([sum(w * (n[:, i] - mean[i]) ** 2) for i in range(sites)])


def momentum(c, k): return sum(np.exp(1j * k * (i - j)) * c[i, j] for i in range(len(c)) for j in range(len(c))).real / len(c)
def lobe(mu, n): return (n - mu) * (mu - n + 1) / (1 + mu) if n - 1 <= mu <= n else 0.0


# --- Lanczos.lean ---
def lanczos(A, v, turns):
    """`along`, `beside` and `found`, each direction taken out twice."""
    basis, along, beside = [v], [], []
    for m in range(turns):
        w = A @ basis[m]; along.append(w @ basis[m])
        for _ in range(2):
            w = w - sum((q @ w) * q for q in basis)
        beside.append(np.sqrt(w @ w))
        if beside[-1] < 1e-12 or m == turns - 1:
            break
        basis.append(w / beside[-1])
    T = np.array([[along[i] if i == j else beside[i] if i + 1 == j else beside[j] if j + 1 == i else 0 for j in range(len(along))] for i in range(len(along))])
    w, s = np.linalg.eigh(T)
    y = sum(s[i, 0] * q for i, q in enumerate(basis))
    return w[0], y * np.sign(y.sum()), beside[-1] * abs(s[-1, 0])


# --- Shapes.lean ---
def pieces(inside):
    """`pieces`, with `walk` over the points as they are found."""
    left = set(zip(*map(lambda v: v.tolist(), np.nonzero(inside)))); out = []
    for p in sorted(left):
        if p in left:
            left.remove(p); points = [p]; at = 0
            while at < len(points):
                i, j = points[at]; at += 1
                for q in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                    if q in left:
                        left.remove(q); points.append(q)
            out.append(points)
    return out


def insideOf(shape, region):
    return np.array([[(region is None or region[i, j] > 0) and i != 0 and j != 0 for j in range(shape[1])] for i in range(shape[0])])


def diagonal(V, region, tx, ty):
    nx, ny = V.shape; inside = insideOf(V.shape, region)

    def share(p, q):
        if region is None or not inside[p] or region[q] > 0:
            return 1.0
        return max(region[p] / (region[p] - region[q]), 1e-4)
    return np.array([[V[i, j] + tx / share((i, j), ((i + 1) % nx, j)) + tx / share((i, j), ((i + nx - 1) % nx, j)) + ty / share((i, j), (i, (j + 1) % ny))
                      + ty / share((i, j), (i, (j + ny - 1) % ny)) for j in range(ny)] for i in range(nx)])


def entry(d, far, near, p, q):
    return (d[p] if p == q else 0) - (far if abs(p[0] - q[0]) == 1 and p[1] == q[1] else 0) - (near if p[0] == q[0] and abs(p[1] - q[1]) == 1 else 0)


def inverse(points, d, far, near, B):
    """`inverse`: `pivot`, `down` and `up` over the rows of the grid. `B` is given on the points."""
    rows = [[j for i, j in sorted(points) if i == k] for k in range(max(i for i, _ in points) + 1)]; at = {p: B[k] for k, p in enumerate(points)}
    D = [np.array([[(d[k, a] if a == b else 0) - (near if abs(a - b) == 1 else 0) for b in r] for a in r]).reshape(len(r), len(r)) for k, r in enumerate(rows)]
    C = [np.array([[-far if h == b else 0.0 for b in r] for h in s]).reshape(len(s), len(r)) for r, s in zip(rows, rows[1:])]
    inv, y = [np.linalg.inv(D[0])], [np.array([at[0, j] for j in rows[0]])]
    for k in range(len(rows) - 1):
        inv.append(np.linalg.inv(D[k + 1] - C[k] @ inv[k] @ C[k].T))
        y.append(np.array([at[k + 1, j] for j in rows[k + 1]]) - C[k] @ (inv[k] @ y[k]))
    x = [None] * len(rows); x[-1] = inv[-1] @ y[-1]
    for k in range(len(rows) - 2, -1, -1):
        x[k] = inv[k] @ (y[k] - C[k].T @ x[k + 1])
    out = {(k, j): v for k, r in enumerate(rows) for j, v in zip(r, x[k])}
    return np.array([out[p] for p in points])


# --- Minimise.lean ---
def kineticMatrix(n, dx, m, hbar):
    cost = [hbar * hbar * (2 * np.pi * j / (n * dx)) ** 2 / (2 * m) for j in range(n)]; often = [1 if k == 0 or 2 * k == n else 2 for k in range(n)]
    return np.array([[sum(often[k] * cost[k] * np.cos(2 * np.pi * k * ((i - j) % n) / n) for k in range(n // 2 + 1)) / n for j in range(n)] for i in range(n)])


def condensate(V, dx, g, m, hbar, psi, turns=60):
    """Down along `lead` with the first zero of `slope`, turn after turn."""
    n = len(V); K = kineticMatrix(n, dx, m, hbar); H = K + np.diag(V - V.min()); dot = lambda a, b: a @ b * dx
    psi = psi / np.sqrt(dot(psi, psi))
    for _ in range(turns):
        a, qq = dot(psi, H @ psi), dot(psi**2, psi**2); mu = a + g * qq
        r = H @ psi + g * psi**2 * psi - mu * psi; size = np.sqrt(dot(r, r))
        if size < 1e-13 * (a + abs(g) * qq):
            break
        shift = size
        while np.linalg.eigvalsh(M := H + np.diag((3 * g if g > 0 else g) * psi**2 - mu + shift))[0] <= 0:
            shift *= 4
        zr, y = np.linalg.solve(M, r), np.linalg.solve(M, psi)
        z = zr - dot(psi, zr) / dot(psi, y) * y; u = -z / np.sqrt(dot(z, z)); u -= dot(psi, u) * psi
        e, s0 = dot(u, H @ u), dot(u, r); q0, q1, q2, q3, q4 = (dot(psi ** (4 - j), u**j) for j in range(5))

        def slope(t):
            c, s = np.cos(t), np.sin(t)
            return ((e - a) * c * s + s0 * (c * c - s * s) + g * (q1 * s * s * (1 - 4 * c * c) + c * s * (3 * q2 * (c * c - s * s) - q0 * c * c + q4 * s * s)
                                                                 + q3 * s * s * (3 * c * c - s * s)))
        hi = 1e-9
        while slope(hi) < 0 and hi < 3:
            hi *= 1.5
        lo = 0.0
        for _ in range(60):
            mid = (lo + hi) / 2; lo, hi = (mid, hi) if slope(mid) < 0 else (lo, mid)
        psi = np.cos(hi) * psi + np.sin(hi) * u
    kinetic, potential, interaction = dot(psi, K @ psi), dot(V, psi**2), g / 2 * dot(psi**2, psi**2)
    return psi * np.sign(psi.sum()), kinetic + potential + 2 * interaction, kinetic + potential + interaction
