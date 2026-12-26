"""What docs/spdc.md states, derived with SymPy, and numbers for js/crystals.js worked out another way: `python3 tests/symbolic/spdc.py`.

Nothing is taken from the module. Wave vectors here are the zeros of the determinant of the wave equation itself, purities come from NumPy's singular values, and
the refractive index formulas are typed in once more, as their sources print them. The numbers are in tests/reference/crystals.json, which
tests/js/crystals.test.mjs holds the module against, and this script checks that they are still what it gets. `--write` writes them anew.
"""
import json
import os
import sys

import numpy as np
import sympy as sp
from sympy import I, Rational as R, cos, diag, exp, integrate, oo, pi, sin, sqrt, symbols

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(z)
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


def close(what, a, b, by):
    global passed
    if not np.all(np.abs(np.asarray(a, float) - np.asarray(b, float)) <= by):
        raise AssertionError(f"{what}: {a} is not {b} to {by}")
    passed += 1
    print("ok ", what)


# --- waves in a crystal: k × (k × E) + k0² ε E = 0 has a solution where the determinant of k² − k kᵀ − k0² ε is 0
kx, ky, kz, th, z, x, v, u = symbols("kx ky kz theta z x v u", real=True)
no, ne, a, b, c, k0, L = symbols("n_o n_e a b c k_0 L", positive=True)


def waves(eps):
    k = sp.Matrix([kx, ky, kz])
    return (k.dot(k) * sp.eye(3) - k * k.T - k0**2 * eps).det()


axis = sp.Matrix([sin(th), 0, cos(th)])
one = no**2 * sp.eye(3) + (ne**2 - no**2) * axis * axis.T
k2, along = kx**2 + ky**2 + kz**2, kx * sin(th) + kz * cos(th)
ordinary = k2 - no**2 * k0**2
other = along**2 / no**2 + (k2 - along**2) / ne**2 - k0**2
check("one optic axis: the determinant is the product of the two surfaces", sp.expand(sp.expand(waves(one) + k0**2 * no**2 * ne**2 * ordinary * other).subs(cos(th)**2, 1 - sin(th)**2).subs(cos(th)**4, (1 - sin(th)**2)**2)))
by = 1 / no**2 - 1 / ne**2
A = cos(th)**2 * by + 1 / ne**2
B = sin(th) * cos(th) * by * kx
root = (sqrt(B**2 - A * (sin(th)**2 * by * kx**2 + (kx**2 + ky**2) / ne**2 - k0**2)) - B) / A
check("and kz of the extraordinary wave is the root that the module takes", sp.expand(sp.simplify(other.subs(kz, root))))
straight = root.subs({kx: 0, ky: 0}) / k0
S, r0, r1 = symbols("S r0 r1", positive=True)  # S is the root there, r0 = √A k0 the one straight ahead
t = kx**2 / (no * ne)**2 + A * ky**2 / ne**2
check("how far kz falls, without large numbers that cancel: r0 − √(r0² − t) = t/(r0 + √(r0² − t)), and t is what stands under the root less",
      sp.simplify(((r0 - S) - t / (r0 + S)).subs(r0, sqrt(S**2 + t))), sp.expand(sp.expand(A * k0**2 - t - (B**2 - A * (sin(th)**2 * by * kx**2 + (kx**2 + ky**2) / ne**2 - k0**2))).subs(cos(th)**2, 1 - sin(th)**2).subs(cos(th)**4, (1 - sin(th)**2)**2)))
check("straight ahead: 1/n² = cos²θ/n_o² + sin²θ/n_e²", 1 / straight**2 - cos(th)**2 / no**2 - sin(th)**2 / ne**2)
check("the walk-off: tan ρ = −∂kz/∂kx = n²(1/n_o² − 1/n_e²) sin θ cos θ", -sp.diff(root, kx).subs({kx: 0, ky: 0}) - straight**2 * by * sin(th) * cos(th))

three = diag(c**2, b**2, a**2)  # the lab's x is the crystal's z, y is y, and z is x
Q, P = b**2 * ky**2 + c**2 * kx**2, ky**2 + kx**2
X = kz**2
fresnel = a**2 * X**2 + (Q + a**2 * P - k0**2 * a**2 * (b**2 + c**2)) * X + P * Q - k0**2 * (b**2 * (a**2 + c**2) * ky**2 + c**2 * (a**2 + b**2) * kx**2) + k0**4 * a**2 * b**2 * c**2
check("three indices: the determinant is Fresnel's equation, quadratic in kz²", sp.expand(waves(three) + k0**2 * fresnel))
check("straight ahead its two waves have the indices n_y and n_z", fresnel.subs({kx: 0, ky: 0, kz: b * k0}), fresnel.subs({kx: 0, ky: 0, kz: c * k0}))

middle, last = Q + a**2 * P - k0**2 * a**2 * (b**2 + c**2), fresnel.subs(kz, 0)
g, F, G = k0**2 * a**2 * (c**2 - b**2), (a**2 - b**2) * ky**2, (a**2 - c**2) * kx**2
check("and there what stands under the inner root is a square less a small rest", sp.expand(middle**2 - 4 * a**2 * last - (g**2 - 2 * g * (F - G) + (F + G)**2)))

# --- slices of the crystal
d, s, h, w = symbols("Delta s h w", positive=True)
total = integrate(exp(I * d * z), (z, -L / 2, L / 2)) / L
check("the slices of an even crystal add up to sin x/x, x = Δk L/2", sp.simplify(total.rewrite(sin) - sin(d * L / 2) / (d * L / 2)))
check("a Gaussian strength of the same mean square gives e^(−x²/6)", integrate(z**2, (z, -L / 2, L / 2)) / L - L**2 / 12,
      integrate(exp(-z**2 / (2 * s**2)) * cos(d * z), (z, -oo, oo)) / (sqrt(2 * pi) * s) - exp(-d**2 * s**2 / 2), (d**2 * (L**2 / 12) / 2) - (d * L / 2)**2 / 6)
y = symbols("y", positive=True)
check("∫ sin²u/u² du = Si(2x) − sin²x/x, and π from end to end", sp.diff(sp.Si(2 * y) - sin(y)**2 / y, y) - sin(y)**2 / y**2, 2 * sp.Si(oo) - pi)
check("flipping the sign every half period leaves 2/π of the strength", sp.Abs(integrate(exp(-2 * pi * I * x), (x, 0, R(1, 2))) - integrate(exp(-2 * pi * I * x), (x, R(1, 2), 1))) - 2 / pi)

# --- the pair
D, delta = symbols("D delta", positive=True)
# Uniform from 0 to D, less δ. The other order is its mirror image, so for δ < D/2 the two share the stretch from −δ to δ, and beyond that from δ − D to D − δ
check("one photon's head start is anything from 0 to D. Held back by δ, the two orders overlap by 1 − |D − 2δ|/D", integrate(1, (u, -delta, delta)) / D - (1 - (D - 2 * delta) / D),
      integrate(1, (u, delta - D, D - delta)) / D - (1 - (2 * delta - D) / D))
p, q = symbols("p q", positive=True)
m1, m2, m3, m4 = symbols("m1:5", real=True)


def gauss(form, names):
    H = -sp.hessian(sp.expand(form), names) / 2
    return sqrt(pi**len(names) / H.det())


lg = lambda one, two: -(one + two)**2 / (4 * p**2) - (one - two)**2 / (4 * q**2)
check("two Gaussians, p wide along and q wide across, have the purity 2pq/(p² + q²)",
      sp.simplify((gauss(lg(m1, m2) + lg(m3, m2) + lg(m3, m4) + lg(m1, m4), [m1, m2, m3, m4]) / gauss(2 * lg(m1, m2), [m1, m2])**2)**2 - (2 * p * q / (p**2 + q**2))**2))

V, al, be = symbols("V alpha beta", real=True)
rho = sp.Matrix([[0, 0, 0, 0], [0, R(1, 2), V / 2, 0], [0, V / 2, R(1, 2), 0], [0, 0, 0, 0]])  # HH, HV, VH, VV
pol = lambda t: sp.Matrix([cos(t), sin(t)])
both = sp.kronecker_product(pol(al), pol(be))
check("the chance that both pass their polarisers", (both.T * rho * both)[0] - ((cos(al) * sin(be))**2 + (sin(al) * cos(be))**2 + 2 * V * cos(al) * sin(be) * sin(al) * cos(be)) / 2)
S = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]]), sp.Matrix([[1, 0], [0, -1]])]
T = sp.Matrix(3, 3, lambda i, j: (rho * sp.kronecker_product(S[i], S[j])).trace())
check("its correlations are V, V and −1, so S is at most 2√(1 + V²)", *(T - diag(V, V, -1)))
flip = sp.kronecker_product(S[1], S[1])
spun = rho * flip * rho.conjugate() * flip
check("and its concurrence is |V|: the square roots of these are (1 ± V)/2", (x * sp.eye(4) - spun).det() - x**2 * (x - (1 + V)**2 / 4) * (x - (1 - V)**2 / 4))

# --- doubling
g = symbols("g", positive=True)
check("matched, a₂ = i tanh gz and a₁ = 1/cosh gz solve the coupled equations", sp.diff(1 / sp.cosh(g * z), z) - I * g * (1 / sp.cosh(g * z)) * (I * sp.tanh(g * z)), sp.diff(I * sp.tanh(g * z), z) - I * g / sp.cosh(g * z)**2)
check("and without loss of the first beam the share is (gL)² sin²x/x²", sp.simplify(sp.expand((g * integrate(exp(I * d * z), (z, 0, L)) * g * integrate(exp(-I * d * z), (z, 0, L))).rewrite(cos)) - (g * L)**2 * (sin(d * L / 2) / (d * L / 2))**2))

# --- numbers ----------------------------------------------------------------------------------------------------------------------------
LIGHT = 0.299792458
turn = lambda l: 2 * np.pi * LIGHT / l


def shift(first, second):
    return lambda l, t: 1e-6 * (t - 25) * sum(c / l**i for i, c in enumerate(first)) + 1e-8 * (t - 25)**2 * sum(c / l**i for i, c in enumerate(second))


def gayer(a1, a2, a3, a4, a5, a6, b1, b2, b3, b4):
    def n(l, t):
        f = (t - 24.5) * (t + 24.5 + 2 * 273.16)
        return np.sqrt(a1 + b1 * f + (a2 + b2 * f) / (l**2 - (a3 + b3 * f)**2) + (a4 + b4 * f) / (l**2 - a5**2) - a6 * l**2)
    return n


yy, zz = shift([6.2897, 6.3061, -6.0629, 2.6486], [-.14445, 2.2244, -3.5770, 1.3470]), shift([9.9587, 9.9228, -8.9603, 4.1010], [-1.1882, 10.459, -9.8136, 3.1481])
INDEX = {
    "bbo": dict(o=lambda l, t: np.sqrt(1 + .90291 * l**2 / (l**2 - .003926) + .83155 * l**2 / (l**2 - .018786) + .76536 * l**2 / (l**2 - 60.01)),
                e=lambda l, t: np.sqrt(1 + 1.151075 * l**2 / (l**2 - .007142) + .21803 * l**2 / (l**2 - .02259) + .656 * l**2 / (l**2 - 263))),
    "kdp": dict(o=lambda l, t: np.sqrt(2.259276 + 13.00522 * l**2 / (l**2 - 400) + .01008956 / (l**2 - .0129426)),
                e=lambda l, t: np.sqrt(2.132668 + 3.2279924 * l**2 / (l**2 - 400) + .008637494 / (l**2 - .0122810))),
    "ktp": dict(x=lambda l, t: np.sqrt(3.29100 + .04140 / (l**2 - .03978) + 9.35522 / (l**2 - 31.45571)),
                y=lambda l, t: np.sqrt(3.45018 + .04341 / (l**2 - .04597) + 16.98825 / (l**2 - 39.43799)) + yy(l, t),
                z=lambda l, t: np.sqrt(4.59423 + .06206 / (l**2 - .04763) + 110.80672 / (l**2 - 86.12171)) + zz(l, t)),
    "mgln": dict(o=gayer(5.653, .1185, .2091, 89.61, 10.85, 1.97e-2, 7.941e-7, 3.134e-8, -4.641e-9, -2.188e-6), e=gayer(5.756, .0983, .2020, 189.32, 12.52, 1.32e-2, 2.860e-6, 4.700e-8, 6.113e-8, 1.516e-4)),
}
GROWS = dict(ktp=(6.7e-6, 11e-9), mgln=(1.54e-5, 5.3e-9))
WAVES = {("bbo", "I"): "eoo", ("bbo", "II"): "eeo", ("kdp", "II"): "eeo", ("ktp", "0"): "zzz", ("ktp", "II"): "yyz", ("mgln", "0"): "eee"}


def tensor(crystal, l, t, angle):
    n = {k: f(l, t) for k, f in INDEX[crystal].items()}
    if "x" in n:
        return np.diag([n["z"]**2, n["y"]**2, n["x"]**2])
    ax = np.array([np.sin(angle), 0, np.cos(angle)])
    return n["o"]**2 * np.eye(3) + (n["e"]**2 - n["o"]**2) * np.outer(ax, ax)


def zeros(crystal, l, t, angle, qx, qy):
    """All four kz for which a plane wave with these sideways parts exists, from the determinant at five places, and which polarisation each has."""
    k = 2 * np.pi / l
    eps = tensor(crystal, l, t, angle)
    m = lambda kz: (lambda q: q @ q * np.eye(3) - np.outer(q, q) - k**2 * eps)(np.array([qx, qy, kz]))
    at = np.linspace(-2.4, 2.4, 9) * k
    fit = np.polynomial.Polynomial.fit(at, [np.linalg.det(m(v)) / k**6 for v in at], 4)
    out = sorted(v.real for v in fit.roots() if v.real > 0)
    return out


def kz_of(crystal, pol, l, t=25.0, angle=np.pi / 2, qx=0.0, qy=0.0):
    low, high = zeros(crystal, l, t, angle, qx, qy)
    n = {k: f(l, t) for k, f in INDEX[crystal].items()}
    if pol in "yz":
        return high if pol == "z" else low
    return high if (n["o"] > n["e"]) == (pol == "o") else low


def bracket(f, lo, hi, n=80):
    for _ in range(n):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if f(m) * f(lo) > 0 else (lo, m)
    return (lo + hi) / 2


def grating(crystal, period, t):
    if period is None:
        return 0.0
    al, be = GROWS[crystal]
    return 2 * np.pi / (period * (1 + al * (t - 25) + be * (t - 25)**2))


class Cut:
    def __init__(self, crystal, kind, angle=np.pi / 2, period=None, t=25.0):
        self.c, self.w, self.a, self.t = crystal, WAVES[crystal, kind], angle, t
        self.g = grating(crystal, period, t)

    def n(self, pol, l):
        i = {k: f(l, self.t) for k, f in INDEX[self.c].items()}
        return i[pol] if pol != "e" else 1 / np.sqrt(np.cos(self.a)**2 / i["o"]**2 + np.sin(self.a)**2 / i["e"]**2)

    def k(self, pol, w):
        return self.n(pol, turn(w)) * w / LIGHT

    def miss(self, s, i, pump):
        raw = lambda s, i: self.k(self.w[0], s + i) - self.k(self.w[1], s) - self.k(self.w[2], i)
        sign = -1 if raw(turn(pump) / 2, turn(pump) / 2) < 0 else 1
        return raw(s, i) - sign * self.g

    def group(self, pol, l):
        w, h = turn(l), 1e-4 * turn(l)
        return LIGHT * (self.k(pol, w + h) - self.k(pol, w - h)) / (2 * h)


def amplitude(it, pump, width, length, n, reach, filt=None):
    p = turn(pump)
    e = np.linspace(-reach, reach, n)
    s, i = np.meshgrid(p / 2 + e, p / 2 + e, indexing="ij")
    wide = p * width / pump / (2 * np.sqrt(2 * np.log(2)))
    f = np.exp(-(s + i - p)**2 / (4 * wide**2)) * np.sinc(it.miss(s, i, pump) * length / 2 / np.pi)
    return s, i, f


got = {"index": [], "waves": [], "angles": [], "periods": [], "groups": [], "purities": [], "overlaps": [], "rates": [], "doubles": []}
for crystal, pol, l, t in [("bbo", "o", .405, 25), ("bbo", "e", .81, 25), ("kdp", "o", .83, 25), ("kdp", "e", .415, 25), ("ktp", "x", 1.064, 25), ("ktp", "y", .81, 60), ("ktp", "z", 1.55, 120), ("mgln", "e", 1.55, 25), ("mgln", "e", .775, 150),
                           ("mgln", "o", .9, 100)]:
    got["index"].append([crystal, pol, l, t, float(INDEX[crystal][pol](l, t))])
for crystal, pol, l, t, angle, qx, qy in [("bbo", "e", .405, 25, .51, .4, -.3), ("bbo", "o", .81, 25, .51, .5, .2), ("bbo", "e", .7, 25, .87, -.9, .6), ("kdp", "e", .83, 25, 1.18, .3, .3), ("mgln", "e", 1.55, 80, np.pi / 2, .5, .5),
                                          ("ktp", "y", .81, 60, np.pi / 2, .6, .4), ("ktp", "z", .81, 60, np.pi / 2, -.5, .7), ("ktp", "y", 1.55, 25, np.pi / 2, 0, .4)]:
    got["waves"].append([crystal, pol, l, t, angle, qx, qy, kz_of(crystal, pol, l, t, angle, qx, qy)])
for crystal, kind, pump, lo, hi in [("bbo", "I", .405, .3, .8), ("bbo", "I", .351, .4, .8), ("bbo", "II", .405, .5, 1), ("bbo", "II", .351, .6, 1.1), ("kdp", "II", .415, 1, 1.4)]:
    got["angles"].append([crystal, kind, pump, bracket(lambda v: Cut(crystal, kind, v).miss(turn(pump) / 2, turn(pump) / 2, pump), lo, hi)])
for crystal, kind, pump, t in [("ktp", "II", .405, 25), ("ktp", "0", .405, 40), ("ktp", "II", .7915, 25), ("mgln", "0", .78209, 107.2)]:
    it = Cut(crystal, kind, t=t)
    al, be = GROWS[crystal]
    got["periods"].append([crystal, kind, pump, t, 2 * np.pi / abs(it.miss(turn(pump) / 2, turn(pump) / 2, pump)) / (1 + al * (t - 25) + be * (t - 25)**2)])
kdp = next(v for c0, k, l, v in got["angles"] if c0 == "kdp")
for crystal, kind, pol, l, angle, t in [("ktp", "II", "y", .81, None, 25), ("ktp", "II", "z", 1.583, None, 25), ("mgln", "0", "e", 1.55, None, 80), ("kdp", "II", "e", .415, kdp, 25), ("kdp", "II", "o", .83, kdp, 25), ("bbo", "I", "e", .405, .51, 25)]:
    got["groups"].append([crystal, kind, pol, l, angle, t, Cut(crystal, kind, angle or np.pi / 2, t=t).group(pol, l)])
tele = next(v for c0, k, l, t, v in got["periods"] if l == .7915)
for name, it, pump, width, length, reach in [("kdp", Cut("kdp", "II", kdp), .415, .004, 5000, .16), ("kdp", Cut("kdp", "II", kdp), .415, .002, 5000, .12), ("tele", Cut("ktp", "II", period=tele), .7915, .0006, 20000, .02)]:
    f = amplitude(it, pump, width, length, 1500, reach)[2]
    v = np.linalg.svd(f, compute_uv=False)**2
    got["purities"].append([name, pump, width, length, reach, float((v**2).sum() / v.sum()**2)])
tw = next(v for c0, k, l, t, v in got["periods"] if l == .405 and k == "II")
for width, delays in [(1e-6, [0, 600, 1200]), (5e-5, [0, 1753.8, 2500])]:  # photons from KTP that went on for half the crystal's length each at its own speed
    it, pump, length = Cut("ktp", "II", period=tw), .405, 10000
    p, wide = turn(pump), turn(pump) * width / pump / (2 * np.sqrt(2 * np.log(2)))
    e, o = np.linspace(-.05, .05, 8001), np.linspace(-5 * wide, 5 * wide, 41)
    f = lambda s, i: np.exp(-(s + i - p)**2 / (4 * wide**2)) * np.sinc(it.miss(s, i, pump) * length / 2 / np.pi)
    s, i = (p + o[:, None]) / 2 + e, (p + o[:, None]) / 2 - e
    went = (it.k("y", s) + it.k("z", i) - it.k("y", i) - it.k("z", s)) * length / 2
    for delay in delays:
        v = (f(s, i) * f(i, s) * np.exp(1j * (went + 2 * e * delay))).sum() / (f(s, i)**2).sum()
        got["overlaps"].append([width, delay, float(v.real)])
C, VAC = 299792458.0, 8.8541878128e-12
for crystal, kind, pump, t, length, waist, mode, dd in [("mgln", "0", .78209, 107.2, 40000, 105.2, 110.2, 25.0), ("ktp", "II", .773, 25, 21200, 1.75, 3.75, 3.7)]:
    # Schneeloch and others, equation 39, where |E|² = P/(π ε₀ c n σ²) for the pump, times (2/π)² of equation 55
    it = Cut(crystal, kind, t=t)
    period = 2 * np.pi / abs(it.miss(turn(pump) / 2, turn(pump) / 2, pump)) / (1 + GROWS[crystal][0] * (t - 25) + GROWS[crystal][1] * (t - 25)**2)
    it = Cut(crystal, kind, period=period, t=t)
    p, e = turn(pump), np.linspace(-.35, .35, 1400001) if kind == "0" else np.linspace(-.06, .06, 400001)
    s = p / 2 + e
    si = 1e15
    integral = (s * (p - s) * np.sinc(it.miss(s, p - s, pump) * length / 2 / np.pi)**2).sum() * (e[1] - e[0]) * si**3
    ns, ni, n = it.n(it.w[1], 2 * pump), it.n(it.w[2], 2 * pump), it.n(it.w[0], pump)
    gs, gi = it.group(it.w[1], 2 * pump), it.group(it.w[2], 2 * pump)
    sp_, s1, ll, chi = waist / 2 * 1e-6, mode / 2 * 1e-6, length * 1e-6, 2 * dd * 1e-12
    field = 1e-3 / (np.pi * VAC * C * n * sp_**2)
    rate = field * chi**2 * ll**2 / (2 * np.pi * C**2) * gs * gi / (ns * ni)**2 * (sp_**2 / (s1**2 + 2 * sp_**2))**2 * integral * 4 / np.pi**2
    got["rates"].append([crystal, kind, pump, t, period, length, waist, mode, float(rate)])
for off, strength in [(0, 1.3), (2.0, .4), (3.0, 2.5), (9.0, 1.0)]:  # by a plain midpoint rule with very many steps
    a1, a2, n = 1 + 0j, 0j, 200000
    for j in range(n):
        ph = np.exp(-1j * off * (j + .5) / n)
        f1, f2 = 1j * strength * np.conj(a1) * a2 * ph, 1j * strength * a1**2 / ph
        m1_, m2_ = a1 + f1 / (2 * n), a2 + f2 / (2 * n)
        a1, a2 = a1 + 1j * strength * np.conj(m1_) * m2_ * ph / n, a2 + 1j * strength * m1_**2 / ph / n
    got["doubles"].append([off, strength, float(abs(a2)**2)])

# --- against what was published ---------------------------------------------------------------------------------------------------------
W = lambda l: 2 * np.pi * C / l
paper = lambda l, dd, ll, sp_, s1, n1, n2, n, g1, g2, last: g1 * g2 / (n1 * n2)**2 / n * (dd * W(l))**2 * (sp_**2 / (s1**2 + 2 * sp_**2))**2 * 1e-3 / sp_**2 * last * 4 / np.pi**2 / VAC / 1e6
ppln = paper(782.09e-9, 23.95e-12, 0, 52.6e-6, 55.1e-6, 2.155, 2.155, 2.195, 2.2, 2.2, np.sqrt(2 / np.pi**3) * 2 / (3 * C**3) * .04**1.5 / np.sqrt(96.75e-27))
ppktp = paper(773e-9, 3.18e-12, 0, .875e-6, 1.875e-6, 1.736, 1.783, 1.759, 1.765, 1.815, .0212 / (np.pi * C**2 * .05))
close("the paper's own numbers in its equations 43, 49 and 55 give its 94.86 and 23.58 million pairs a second and milliwatt", [ppln, ppktp], [94.86, 23.58], .06)
close("and the whole integral gives its first one to 1%, for the same d", got["rates"][0][-1] / 1e6 * (23.95 / 25)**2, 94.86, 1)
close("the poled niobate of that paper, 19.5 µm at 107.2 °C, is matched at 19.47 µm, as at 25 °C", got["periods"][3][-1], 19.465, .002)
close("the change of KTP's indices is what arXiv:1607.03964 lists for it at 632.8 nm", [(INDEX["ktp"][k](.6328, 32.5) - INDEX["ktp"][k](.6328, 31.5)) / INDEX["ktp"][k](.6328, 32) * 1e6 for k in "yz"], [6.51, 10.68], .06)

path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "reference", "crystals.json")
if "--write" in sys.argv:
    with open(path, "w") as file:
        file.write("{\n" + ",\n".join(f'  "{k}": [\n' + ",\n".join("    " + json.dumps(row) for row in rows) + "\n  ]" for k, rows in got.items()) + "\n}\n")
with open(path) as file:
    kept = json.load(file)
flat = lambda rows: [v for row in rows for v in row if isinstance(v, (int, float))]
for name, rows in got.items():
    close(f"tests/reference/crystals.json: {name}", np.array(flat(rows)) / np.maximum(np.abs(flat(rows)), 1e-6), np.array(flat(kept[name])) / np.maximum(np.abs(flat(rows)), 1e-6), 1e-6)

print(f"{passed} statements")
