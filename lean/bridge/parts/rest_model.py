"""The definitions of Plain, Sums, FluidParts, Zener, LabPaths and LabWaves, written out as they stand in Lean. See `../model.py`."""
import math

import numpy as np

from model import *                                                              # noqa: F401,F403
from model import Grid, dft, freq, fwdX, fwdY, invX, invY


PI = np.pi


# --- Plain ----------------------------------------------------------------------------------------------------------------------------------
def classical(phi, chi, R):
    """The mean of the product of the two `energy` over the phase between the pulses: the left-hand side of `classical_eq`."""
    s, t = np.sqrt(R), 1j * np.sqrt(1 - R)
    th = np.exp(2j * PI * np.arange(8) / 8)                                       # more than enough for a square of a cosine
    e = lambda u, v: np.array([np.sum(np.abs(u * phi + v * z * chi) ** 2) for z in th])
    return np.mean(e(s, t) * e(t, s))


def filling(density, size, t, m, hbar, axes):
    """The left-hand side of `filling_top` at the mean momentum."""
    return density * (2 * PI * hbar / (np.sqrt(2 * PI) * m * size / t)) ** axes


def expect(rho, A):
    return sum(rho[i, j] * A[j, i] for i in range(len(A)) for j in range(len(A)))


def bloch(a, b):
    T, w = abs(a) ** 2 + abs(b) ** 2, np.conj(a) * b
    return [2 * w.real / T, 2 * w.imag / T, (abs(a) ** 2 - abs(b) ** 2) / T]


def drive(om, de, ph, a, b, t):
    w = np.sqrt(om**2 + de**2); x, y, z = om * np.cos(ph) / w, om * np.sin(ph) / w, de / w; c, s = np.cos(w * t / 2), np.sin(w * t / 2)
    return c * a - 1j * s * (z * a + (x - 1j * y) * b), c * b - 1j * s * ((x + 1j * y) * a - z * b)


def kron(A, B):
    p, n = len(B), len(A) * len(B)
    return np.array([[A[i // p, j // p] * B[i % p, j % p] for j in range(n)] for i in range(n)])


def singletChance(a, b, V, s, t):
    """The left-hand side of `singlet_chance`."""
    along = lambda a, s: np.array([[1 + s * np.cos(a), s * np.sin(a)], [s * np.sin(a), 1 - s * np.cos(a)]]) / 2
    psi = np.array([0, 1, -1, 0]) / np.sqrt(2)
    return np.trace((V * np.outer(psi, psi) + (1 - V) * np.eye(4) / 4) @ np.kron(along(a, s), along(b, t)))


# --- Sums -----------------------------------------------------------------------------------------------------------------------------------
def moments(axis, density, step):
    """√`total`, `mean` and √`var`."""
    total = np.sum(density) * step; mean = np.sum(axis * density) * step / total
    return [np.sqrt(total), mean, np.sqrt(np.sum((axis - mean) ** 2 * density) * step / total)]


def edge(left, right, width, x):
    s = max(0, min(1 - min(x - left, right - x) / width, 1))
    return np.cos(PI / 2 * s) ** (1 / 8)


# --- FluidParts -----------------------------------------------------------------------------------------------------------------------------
def flat(a, om, m, hbar):
    """`thickness`, `strength` and `push`, the last by the right-hand side of `flat_strength`."""
    l = np.sqrt(hbar / (m * om)); z = np.linspace(-9 * l, 9 * l, 2001)
    chi = (PI * l * l) ** -.25 * np.exp(-z * z / (2 * l * l))
    return [l, np.sqrt(8 * PI) * a / l, 4 * PI * hbar**2 * a / m * np.sum(chi**4) * (z[1] - z[0])]


def scales(n, f, m, a, hbar):
    """`push`, `length`, `time`, `speed`, `energy`, `atoms` and `flat` in the units of the page, from `scales_mu` and `scales_units`."""
    om = 2 * PI * 1e3 * f; g = np.sqrt(8 * PI) * a / np.sqrt(hbar / (m * om)) * hbar**2 / m; mu = g * n * 1e12
    xi = hbar / np.sqrt(m * mu)
    return [g * m / hbar**2, 1e6 * xi, 1e3 * hbar / mu, 1e3 * np.sqrt(mu / m), 1e-3 * mu / (2 * PI * hbar), n * 1e12 * xi**2, mu / (hbar * om)]


def box(side, height, edge, x, y):
    """The right-hand side of `box_eq`."""
    return height / (1 + np.exp(-2 * (max(abs(x), abs(y)) - side / 2) / edge))


def bins(g): return np.array([freq(g.n, b) * g.dk for b in range(g.n)])
def slopes(g): return np.where(np.arange(g.n) == g.n // 2, 0, bins(g))
def fft2(f): return fwdY(fwdX(f))
def ifft2(f): return invX(invY(f))


def gasEnergy(gx, gy, g, n0, m, hbar, V, psi):
    k2 = bins(gx)[:, None] ** 2 + bins(gy) ** 2; n = np.abs(psi) ** 2
    return (hbar**2 / (2 * m) / psi.size * np.sum(k2 * np.abs(fft2(psi)) ** 2) + np.sum(g / 2 * (n - n0) ** 2 + V * n)) * gx.dx * gy.dx


def flux(gx, gy, g, n0, m, hbar, V, loop, psi, K):
    """`held`, `up`, `pressure`, `beams` and `loop` as `scales_balance` has them: every field smoothed, and its slopes, by plain sums."""
    kx, ky = bins(gx)[:, None], bins(gy)[None, :]; sx, sy = slopes(gx)[:, None], slopes(gy)[None, :]
    slope = lambda f, s: ifft2(1j * s * fft2(f)); soft = lambda f: ifft2(np.exp(-(kx**2 + ky**2) / (2 * K * K)) * fft2(f)).real
    dx, dy, n = slope(psi, sx), slope(psi, sy), np.abs(psi) ** 2
    curl = lambda a, b: ifft2(-a * b * fft2(n)).real                              # the second slopes of the density
    M, J, L = m * soft(n), hbar * soft((np.conj(psi) * dx).imag), hbar * soft((np.conj(psi) * dy).imag)
    T = lambda a, b, ka, kb, on: soft(hbar**2 / m * ((np.conj(a) * b).real - curl(ka, kb) / 4) + on * g / 2 * n * n)
    u, v = J / M, L / M; ux, uy, vx, vy = (slope(f, s).real for f, s in ((u, sx), (u, sy), (v, sx), (v, sy)))
    Rxx, Rxy, Ryy = T(dx, dx, kx, kx, 1) - M * u * u, T(dx, dy, kx, ky, 0) - M * u * v, T(dy, dy, ky, ky, 1) - M * v * v
    push = lambda U: u * soft(-n * slope(U, sx).real) + v * soft(-n * slope(U, sy).real)
    all_ = [M * (u * u + v * v) / 2, (Rxx - Ryy) / 2 * (ux - vy) + Rxy * (uy + vx), (Rxx + Ryy) / 2 * (ux + vy), push(V), push(loop)]
    return [np.sum(f) * gx.dx * gy.dx for f in all_]


def theta(N, wide, x, y):
    out = 0
    for j in range(N):
        a = (2 * j + 1) * PI / wide
        out = out + (-1) ** j * np.exp(-PI * j * (j + 1)) * (np.sin(a * x) * np.cosh(a * y) + 1j * np.cos(a * x) * np.sinh(a * y))
    return out


def unit(z): return z / abs(z)


def vortexTurn(N, side, X, Y, x, y):
    """`turn` of FluidParts: the phase of a vortex and its three images."""
    f = lambda u, v: unit(theta(N, 2 * side, x - u, y - v))
    return f(X, Y) * np.conj(f(-side - X, Y)) * np.conj(f(X, -side - Y)) * f(-side - X, -side - Y)


def imprint(psi, xs, ys, vortices, side, xi):
    out = np.array(psi); inside = lambda v: min(max(v, -side / 2), side / 2)
    for i, x in enumerate(xs):
        for j, y in enumerate(ys):
            for X, Y, s in vortices:
                z = vortexTurn(8, side, X, Y, inside(x), inside(y)); r2 = (inside(x) - X) ** 2 + (inside(y) - Y) ** 2
                out[i, j] *= (z if s > 0 else np.conj(z)) * np.sqrt(r2) / np.sqrt(r2 + xi**2 / .8249**2)
    return out


def settle(gx, gy, g, mu, m, hbar, V, time, psi):
    steps = max(int(np.floor(time * mu / (.2 * hbar) + .5)), 1); s = time / steps / hbar
    half = lambda z: np.exp(-s / 2 * (V + g * np.abs(z) ** 2 - mu)) * z
    fade = np.exp(-s * hbar**2 * (bins(gx)[:, None] ** 2 + bins(gy) ** 2) / (2 * m))
    for _ in range(steps):
        psi = half(ifft2(fade * fft2(half(psi))))
    return psi


def likeness(at, sign):
    """`Nearest`: the first of the nearest others."""
    n = len(at)
    if n < 2:
        return .5
    near = [min((k for k in range(n) if k != i), key=lambda k: (np.sum((at[i] - at[k]) ** 2), k)) for i in range(n)]
    return sum(sign[j] == sign[i] for i, j in enumerate(near)) / n


def aroundAll(E, w, dx, k, n):
    """The right-hand side of `around_all` with the weight J₀ of the distance, as `spectrum` has it, and a half for the energy. J₀ is the mean of a cosine over all directions."""
    i = np.arange(-n + 1, n); r = np.hypot(*np.meshgrid(i, i, indexing="ij")) * dx; th = PI * (np.arange(400) + .5) / 400
    J = np.array([[np.mean(np.cos(k * v * np.sin(th))) for v in row] for row in r])
    return k * dx**4 / (2 * n) ** 2 / (4 * PI) * np.sum(E[i[:, None] % (2 * n), i % (2 * n)] * J)


def labGrid(side):
    """`cells`, `labDx` and `labDt` for the `n` that `gridFor` picks."""
    n = next((n for n in (64, 128, 256) if side / (n - 20) <= 1.12), 512)
    cells = min(2 * int(np.floor(side / 1.9 + .5)), 2 * int(np.floor((n - 20) / 2))); dx = side / cells
    return [n, dx, min(.25 * dx * dx, .3)]


# --- Zener ----------------------------------------------------------------------------------------------------------------------------------
def gapOf(depth, d, m, hbar):
    q = PI / d + 2 * PI / d * np.arange(-13, 12); w = np.linalg.eigvalsh(np.diag((hbar * q) ** 2 / (2 * m) + depth / 2) - depth / 4 * (np.eye(25, k=1) + np.eye(25, k=-1)))
    return w[1] - w[0]


def landauZener(a, v, hbar): return np.exp(-2 * PI * a**2 / (hbar * v))
def zener(gap, m, d, hbar, F): return landauZener(gap / 2, 2 * PI * hbar * abs(F) / (m * d), hbar)          # zener_eq


def spinJ(n):
    b = np.sqrt((np.arange(n) + 1) * (n - np.arange(n))) / 2
    return np.diag(b, 1) + np.diag(b, -1), 1j * (np.diag(b, -1) - np.diag(b, 1)), np.diag(n / 2 - np.arange(n + 1.))


def fisher(psi):
    """The largest of `4 Var(J_d)/n`, from its values along six directions, which fix it for all."""
    n = len(psi) - 1; v = psi / np.linalg.norm(psi); J = spinJ(n)
    var = lambda d: (lambda A: np.vdot(v, A @ A @ v).real - np.vdot(v, A @ v).real ** 2)(sum(x * j for x, j in zip(d, J)))
    e = np.eye(3); S = np.array([[(var(e[i] + e[j]) - var(e[i] - e[j])) / 4 for j in range(3)] for i in range(3)])
    return 4 * np.linalg.eigvalsh(S)[-1] / n


# --- LabPaths -------------------------------------------------------------------------------------------------------------------------------
def kernelList(dt, trap, n):
    c = 1 - (dt * trap) ** 2 / 2; A, B = [1, c], [0, dt]
    for _ in range(n - 1):
        A.append(2 * c * A[-1] - A[-2]); B.append(2 * c * B[-1] - B[-2])
    return A[: n + 1], B[: n + 1]


def legAction(F, t, p, q): return (q - p) ** 2 / (2 * t) + F * t * (p + q) / 2 - F**2 * t**3 / 24
def kinkArrow(F, h, hbar, y, aim, size):
    """One arrow of the lab: the action of the two bent legs, against the length of the free propagator over `2h`."""
    return size * np.sqrt(1 / (2 * PI * hbar * h)) ** 2 / np.sqrt(1 / (4 * PI * hbar * h)) * np.exp(1j * ((legAction(F, h, 0, y) + legAction(F, h, y, aim)) / hbar - PI / 2))


def action(dt, x): return np.sum(np.diff(x) ** 2) / (2 * dt)
def meanArrow(kinks, spread): return (1 - 1j * spread) ** (-kinks / 2)


# --- LabWaves -------------------------------------------------------------------------------------------------------------------------------
def levels(x, n):
    """`Oscillator.psi 1`."""
    out, prev, cur = [], 0, 1
    for i in range(n):
        out.append(PI**-.25 * cur * np.exp(-x * x / 2)); prev, cur = cur, np.sqrt(2 / (i + 1)) * x * cur - np.sqrt(i / (i + 1)) * prev
    return np.array(out)


def fact(i): return float(np.prod(np.arange(1., i + 1)))
def coherent(size, angle, n): return np.array([np.exp(-size**2 / 2) * (size * np.exp(1j * angle)) ** i / np.sqrt(fact(i)) for i in range(n)])


def squeezed(r, n):
    out = np.zeros(n); now = 1 / np.sqrt(np.cosh(r))
    for m in range((n + 1) // 2):
        out[2 * m] = now; now *= -np.tanh(r) * np.sqrt((2 * m + 1) / (2 * m + 2))
    return out


def bright(size, r, n):
    """From `bright_steady`, level by level."""
    out = [np.exp(-size * size * (1 + np.tanh(r)) / 2)]
    for i in range(n - 1):
        out.append((size * np.exp(r) * out[i] - np.sinh(r) * np.sqrt(i) * (out[i - 1] if i else 0)) / (np.cosh(r) * np.sqrt(i + 1)))
    return np.array(out)


def spins(n, th, ph): return np.array([np.sqrt(math.comb(n, k)) * np.cos(th / 2) ** (n - k) * np.sin(th / 2) ** k * np.exp(1j * k * ph) for k in range(n + 1)])


def expi(H, t):
    """`e^{−itH}`."""
    w, U = np.linalg.eigh(H)
    return U @ np.diag(np.exp(-1j * t * w)) @ U.conj().T


def picture(rho, K, ph):
    """The right-hand side of `picture_is`."""
    n = len(rho)
    return sum(rho[a, b] * K[b, a] * np.exp(1j * (b - a) * ph) for a in range(n) for b in range(n)).real


def rule(N, i):
    a = PI * i / N
    return 4 * sum(np.sin(k * a) / k for k in range(1, N, 2)) * np.sin(a) / N


def eye(nm):
    bell = lambda at, l, r: np.exp(-.5 * ((nm - at) / (l if nm < at else r)) ** 2)
    x = 1.056 * bell(599.8, 37.9, 31) + .362 * bell(442, 16, 26.7) - .065 * bell(501.1, 20.4, 26.2)
    y = .821 * bell(568.8, 46.9, 40.5) + .286 * bell(530.9, 16.3, 31.1); z = 1.217 * bell(437, 11.8, 36) + .681 * bell(459, 26, 13.8)
    return np.array([[3.2406, -1.5372, -.4986], [-.9689, 1.8758, .0415], [.0557, -.204, 1.057]]) @ [x, y, z]


def shown(c, level):
    lum = lambda c: .2126 * c[0] + .7152 * c[1] + .0722 * c[2]
    c = c - min(*c, 0); c = c * level / lum(c); over = max(c)
    return level + (c - level) * (1 - level) / (over - level) if over > 1 else c


def light(nm):
    return shown(eye(min(max(nm, 430), 660)), .2 + .28 * np.exp(-.5 * ((nm - 576) / (32 if nm < 576 else 24)) ** 2))


def darkness(t): return 0 if t < 2 else .4 + .6 * min((t - 2) / 3, 1)
def apart(P, S): return max(min(abs(y - x) for y in S) for x in P)
