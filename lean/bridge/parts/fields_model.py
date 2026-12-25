"""The definitions of SmallWaves, Rings, BestGains, Lattice, LatticeBands, PhaseSpace, Edges, Coupled, Polylog, Trap and Ghost, written out as they stand in Lean. See `../model.py`."""
import numpy as np

from model import *                                                              # noqa: F401,F403


# SmallWaves.lean -------------------------------------------------------------------------------------------------------------

def bogoliubov(k): return k * np.sqrt(1 + k**2 / 4)


def ripple(phase, dt, z):
    """One step of a small wave with the amplitude z, by `bend`, the flight and `bend`: what `step_slope` finds for `Fluid.fluidStep`."""
    bend = lambda z: z - 1j * dt * np.real(z)
    return bend(np.exp(-1j * phase) * bend(z))


def gridWave(nx, ny, p, r): return np.cos(2 * np.pi * (np.arange(nx)[:, None] * p / nx + np.arange(ny) * r / ny))


# Rings.lean ------------------------------------------------------------------------------------------------------------------

def besselJ(n, z):
    """`besselJ` for n even: the mean over the directions, by a sum that is exact to rounding."""
    q = 2 * np.pi * np.arange(400) / 400
    return (-1) ** (n // 2) * np.mean(np.cos(n * q) * np.cos(z * np.cos(q)))


def inDirections(k, fields, x, y, dA, directions=240):
    """The left side of `directions` for a flow (u, v) at the points (x, y): the mean over the directions of k of |û|² and of |k̂·û|²."""
    whole, along = 0.0, 0.0
    for q in 2 * np.pi * np.arange(directions) / directions:
        turn = np.exp(-1j * k * (np.cos(q) * x + np.sin(q) * y))
        u, v = (np.sum(f * turn) * dA for f in fields)
        whole, along = whole + (abs(u) ** 2 + abs(v) ** 2) / directions, along + abs(np.cos(q) * u + np.sin(q) * v) ** 2 / directions
    return whole, along


def slopeNumber(n, dk): return np.array([0.0 if b == n // 2 else freq(n, b) * dk for b in range(n)])


def flowAndPress(psi, dkx, dky):
    """`flow` and `press`, along x and y."""
    kx, ky = np.meshgrid(slopeNumber(psi.shape[0], dkx), slopeNumber(psi.shape[1], dky), indexing="ij")
    there = fwdY(fwdX(psi))
    each = [np.conj(psi) * invX(invY(1j * k * there)) / np.abs(psi) for k in (kx, ky)]
    return [e.imag for e in each], [e.real for e in each]


def through(p, q):
    if (p.imag < 0) == (q.imag < 0):
        return 0
    area = p.real * q.imag - q.real * p.imag
    return (-1 if area < 0 else 0) if p.imag < 0 else (1 if 0 < area else 0)


def whirls(psi, x0, y0, dx, dy):
    """Every square of four points that the phase goes around: its sign by `through_turns`, and where the plane of `plane_zero` vanishes, held inside."""
    nx, ny = psi.shape
    out = []
    for i in range(nx):
        for j in range(ny):
            z = [psi[i, j], psi[(i + 1) % nx, j], psi[(i + 1) % nx, (j + 1) % ny], psi[i, (j + 1) % ny]]
            turns = sum(through(z[a], z[(a + 1) % 4]) for a in range(4))
            if turns:
                level, east, north = sum(z) / 4, (z[1] + z[2] - z[0] - z[3]) / 2, (z[2] + z[3] - z[0] - z[1]) / 2
                u, v = np.linalg.solve([[east.real, north.real], [east.imag, north.imag]], [-level.real, -level.imag])
                out.append((x0 + dx * (i + 0.5 + min(max(u, -.5), .5)), y0 + dy * (j + 0.5 + min(max(v, -.5), .5)), turns))
    return out


# BestGains.lean --------------------------------------------------------------------------------------------------------------

def gains(N, P): return P[0, 0] / (P[0, 0] + N), P[1, 0] / (P[0, 0] + N)


def best(w, t, N, J, P):
    """`after` with the best gains."""
    c, s, (K, L) = np.cos(w * t), np.sin(w * t), gains(N, P)
    swing, left = np.array([[c, s / w], [-w * s, c]]), np.array([[1 - K, 0], [-L, 1]])
    return swing @ (left @ P @ left.T + N * np.array([[K * K, K * L], [L * K, L * L]]) + np.diag([0, J])) @ swing.T


# Lattice.lean and LatticeBands.lean ------------------------------------------------------------------------------------------

def fold(G, k): return k - G * np.floor(k / G + 0.5)
def diagonal(c, G, beta, k, W): return np.array([c * (k + G * (i - W)) ** 2 + 2 * beta for i in range(2 * W + 1)])
def bandEnergy(c, G, beta, W, n, k): return lowest(diagonal(c, G, beta, fold(G, k), W), beta, n + 1)[0][n]


def bandSlope(c, G, beta, W, n, k, h=0.002):
    """`band_velocity` less its ħ: how the energy changes with k, by differences good to eighth order."""
    e = lambda j: bandEnergy(c, G, beta, W, n, k + j * h * G)
    return sum(w * (e(j) - e(-j)) for j, w in ((1, 4 / 5), (2, -1 / 5), (3, 4 / 105), (4, -1 / 280))) / (h * G)


def population(phi, dk, c, G, beta, W, M, count):
    """`population`: `place` says where the waves of each crystal momentum are on the grid."""
    N, out = len(phi), np.zeros(count)
    for r in range(M):
        ladder = np.diag(diagonal(c, G, beta, (r - M // 2) * dk, W)) - beta * (np.eye(2 * W + 1, k=1) + np.eye(2 * W + 1, k=-1))
        U = np.linalg.eigh(ladder)[1]
        at = [r - M // 2 + N // 2 + M * (j - W) for j in range(2 * W + 1)]
        on = np.array([phi[m] if 0 <= m < N else 0 for m in at])
        out += np.abs(U[:, :count].T @ on) ** 2
    return out * dk


# PhaseSpace.lean -------------------------------------------------------------------------------------------------------------

def wigner(psi, dx, hbar, i, p):
    reach = min(i, len(psi) - 1 - i)
    return sum((np.exp(1j * 2 * p * dx / hbar * j) * np.conj(psi[i + j]) * psi[i - j]).real for j in range(-reach, reach + 1)) * dx / (np.pi * hbar)


class CatOf:
    def __init__(self, alpha, phase, kappa, omega, x0, hbar):
        self.alpha, self.phase, self.kappa, self.omega, self.x0, self.hbar = alpha, phase, kappa, omega, x0, hbar
        self.c = np.exp(-2 * abs(alpha) ** 2) * np.cos(phase)
        self.weight = 1 / (2 * (1 + self.c))

    def amplitude(self, t): return self.alpha * np.exp(-self.kappa * t / 2 - 1j * self.omega * t)
    def coherence(self, t): return np.exp(2 * abs(self.alpha) ** 2 * (np.exp(-self.kappa * t) - 1))

    def mix(self, t, one):
        """The four terms of `element` and `kernel`, with one(β, γ) for |β⟩⟨γ|."""
        b, turn = self.amplitude(t), np.exp(1j * self.phase)
        return self.weight * (one(b, b) + one(-b, -b) + self.coherence(t) * (turn * one(-b, b) + np.conj(turn) * one(b, -b)))

    def element(self, t, size):
        fact = np.cumprod(np.concatenate([[1.0], np.arange(1, size)]))
        amplitudes = lambda b: np.exp(-abs(b) ** 2 / 2) * b ** np.arange(size) / np.sqrt(fact)
        return self.mix(t, lambda b, g: np.outer(amplitudes(b), np.conj(amplitudes(g))))

    def kernel(self, t, x, y):
        lump = lambda b, q: np.pi**-0.25 * np.exp(-q * q / 2 + np.sqrt(2) * b * q - b * b / 2 - abs(b) ** 2 / 2)
        return self.mix(t, lambda b, g: lump(b, x / self.x0) * np.conj(lump(g, y / self.x0))) / self.x0

    def wigner(self, t, x, p):
        """The integral of `cat_wigner`, by a sum that is exact to rounding."""
        y = np.linspace(-9, 9, 1201) * self.x0
        return (np.sum(np.exp(2j * p * y / self.hbar) * self.kernel(t, x - y, x + y)) * (y[1] - y[0])).real / (np.pi * self.hbar)


# Edges.lean ------------------------------------------------------------------------------------------------------------------

def ramp(u):
    v = max(-1, min(u, 1))
    return (1 + v) ** 2 / 2 if v < 0 else 1 - (1 - v) ** 2 / 2


def cover(x0, dx, a, b, j):
    hat = lambda s: ramp((b - (x0 + dx * j)) / dx - s) - ramp((a - (x0 + dx * j)) / dx - s)
    return (14 * hat(0) - hat(-1) - hat(1)) / 12


def edgeMask(left, right, width, x): return np.cos(np.pi / 2 * max(0, min(1 - min(x - left, right - x) / width, 1))) ** (1 / 8)


def tube(hbar, flux, R, x, y):
    weight = hbar * flux / max(x * x + y * y, R * R)
    return -weight * y, weight * x


def unit(size, p): return np.prod([s**q for s, q in zip(size, p)])
def convert(v, p, S, T): return v * (unit(S, p) / unit(T, p))
def bookTurn(v, f, t): return v * (t[0] / f[0]) if f[1] == 1 and t[1] == 1 else t[0] * (v / f[0]) ** (t[1] / f[1])


# Coupled.lean ----------------------------------------------------------------------------------------------------------------

def halfV(V, s):
    """`half_exp`: e^{−isV}, by its series."""
    out = term = np.eye(len(V), dtype=complex)
    for j in range(1, 40):
        term = term @ (-1j * s * V) / j
        out = out + term
    return out


def coupledStep(V, g, s, theta, psi):
    """V at each place, s = dt/2ħ."""
    def half(psi):
        out = np.array([halfV(V[q], s) @ psi[:, q] for q in range(psi.shape[1])]).T
        return out * np.exp(-1j * s * g * np.sum(np.abs(psi) ** 2, 0))
    return half(np.array([turnBins(theta, f) for f in half(psi)]))


# Polylog.lean and Trap.lean --------------------------------------------------------------------------------------------------

def li(s, z):
    """`li`, term by term until they are below 1e-18, and at 1 with what the rest comes to."""
    if z == 1:
        k = np.arange(20000, 0, -1.0)
        n = 20000.0
        return np.sum(k**-s) + n ** (1 - s) / (s - 1) - n**-s / 2 + s * n ** (-s - 1) / 12
    k = np.arange(int(-42 / np.log(z)) + 2 if z > 1e-18 else 2, 0, -1.0)
    return np.sum(z**k / k**s)


def omega(wa, wr): return (wa * wr * wr) ** (1 / 3)
def kTc(N, wa, wr, hbar): return hbar * omega(wa, wr) * (N / li(3, 1)) ** (1 / 3)


def chemical(N, wa, wr, a, m, hbar, share):
    """`chemical_holds`: the top of the parabola over g, times 8π/15 and the three radii, is N·share. Here that is solved for μ."""
    lo, hi = 0.0, 1e6
    for _ in range(200):
        mu = (lo + hi) / 2
        speed = np.sqrt(2 * mu / m)
        lo, hi = (mu, hi) if 8 * np.pi / 15 * mu / (4 * np.pi * hbar**2 * a / m) * speed / wa * (speed / wr) ** 2 < share * N else (lo, mu)
    return mu


def rootOf(f, lo, hi):
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return (lo + hi) / 2


def lacking(k, t, f): return f + k * f**0.4 - (1 - t**3)
def spare(t, z): return li(3, z) - li(3, 1) / t**3


def kutta(G, h, y):
    """The classical method of Runge and Kutta, which `step_kutta` finds the loop to be."""
    k1 = G(y); k2 = G(y + h / 2 * k1); k3 = G(y + h / 2 * k2); k4 = G(y + h * k3)
    return y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)


def growth(wa, wr, h, steps):
    y = np.array([1.0, 1.0, 0.0, 0.0])
    G = lambda y: np.array([y[2], y[3], wa**2 / (y[0] * (y[0] * y[1] ** 2)), wr**2 / (y[1] * (y[0] * y[1] ** 2))])
    for _ in range(steps):
        y = kutta(G, h, y)
    return y[:2]


def thermalPicture(N, share, z, sa, sr, x, y): return (1 - share) * N / (2 * np.pi * sa * sr * li(3, z)) * li(2, z * np.exp(-((x / sa) ** 2 + (y / sr) ** 2) / 2))
def corePicture(N, share, ra, rr, x, y): return 5 * share * N / (2 * np.pi * ra * rr) * max(1 - ((x / ra) ** 2 + (y / rr) ** 2), 0) ** 1.5


# Ghost.lean ------------------------------------------------------------------------------------------------------------------

def pairDensity(v, c, a, b):
    """The right side of `pair_normal`."""
    d = v**2 - c**2
    return np.exp(-(v * a**2 - 2 * c * a * b + v * b**2) / (2 * d)) / (2 * np.pi * np.sqrt(d))


def overRect(rects, f):
    """The integrals of `click_eq` and `image_eq`, by Gauss's rule."""
    at, w = np.polynomial.legendre.leggauss(60)
    total = 0.0
    for x0, x1, y0, y1 in rects:
        x, y = (x0 + x1) / 2 + (x1 - x0) / 2 * at, (y0 + y1) / 2 + (y1 - y0) / 2 * at
        total += np.einsum("i,j,ij", w, w, f(x[:, None], y[None, :])) * (x1 - x0) * (y1 - y0) / 4
    return total


class Pairs:
    """Parts in one plane: weight, variance and covariance."""
    def __init__(self, parts): self.parts = parts
    def joint(self, a, b): return sum(w * pairDensity(v, c, a[0], b[0]) * pairDensity(v, c, a[1], b[1]) for w, v, c in self.parts)
    def beam(self, x, y): return sum(w * np.exp(-(x * x + y * y) / (2 * v)) / (2 * np.pi * v) for w, v, c in self.parts)
    def click(self, rects): return overRect(rects, self.beam)
    def image(self, rects, x, y): return overRect(rects, lambda a, b: self.joint((a, b), (x, y)))


def lit(v, g):
    r = g / (2 * v + g)
    return Pairs([(1 / (1 + r), v, 0.0), (r / (1 + r), v / 2 + v * r / 2, v / 2 - v * r / 2)])


def ghostSource(kind, d, s):
    d, s = d * d, s * s
    place = Pairs([(1.0, s + d / 4, s - d / 4)])
    if kind == "entangled":
        return place, Pairs([(1.0, 1 / (16 * s) + 1 / (4 * d), 1 / (16 * s) - 1 / (4 * d))])
    if kind == "classical":
        return place, Pairs([(1.0, 1 / (2 * d), 0.0)])
    k = 1 / (4 * s) + 1 / (2 * d)
    return lit(s, d), lit(k, d * k / s)


def ghostProduct(kind, d, s):
    """`entangled_product`, `classical_product`, and what `thermal_product` finds to be above 1."""
    r = d * d / (2 * s * s + d * d)
    return {"entangled": d / (2 * s), "classical": 1.0, "thermal": np.sqrt((1 + r * r) / (r * (1 + r)))}[kind]
