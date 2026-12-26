"""The formulas behind demos/parts/pool.js and docs/quantum-pool.md, derived with SymPy: `python3 tests/symbolic/pool.py`.

Everything starts from the Schrödinger equation, from Newton's laws for hard discs, or from Bayes' rule, and nothing is taken from the module. Where a
formula of the module is long enough to be got wrong it is written out here once more, as it stands there, and held against what was derived. That the
module computes these formulas is the business of lean/bridge/compare.py and tests/js/demos/pool.test.mjs. It needs SymPy and NumPy and takes about half a
minute. pool.wls beside it does most of the same in the Wolfram Language, by other routes where there are any, and lean/README.md says what is proved.

Checks whose line ends in "(numbers)" compare numbers. All others hold for every value of the symbols, or for exact fractions where they say so.
"""
from fractions import Fraction

import mpmath as mp
import numpy as np
import sympy as sp
from sympy import I, Rational as R, exp, oo, pi, sqrt

passed = 0


def check(what, *zero):
    """All of these vanish. With none, the assertion above has made sure of it."""
    global passed
    for z in zero:
        z = sp.simplify(z)
        if z != 0 and z != sp.zeros(*getattr(z, "shape", (1, 1))):
            raise AssertionError(f"{what}: {z} is not 0")
    passed += 1
    print("ok ", what)


x, y, p, u, x0, v0, m0 = sp.symbols("x y p u x_0 v_0 m_0", real=True)
t, a, b, hb, T, V, lam, D = sp.symbols("t a b hbar T V lambda D", positive=True)
mean = lambda e, x: sp.integrate(sp.expand(e), (x, -oo, oo))          # noqa: E731

# 1. A BALL THAT MEETS NOTHING -------------------------------------------------------------------------------------------------------------------
s2 = a**2 + I * hb * t / 2                                             # the packet of a ball of mass 1, `a` wide at the start
psi = (2 * pi)**R(-1, 4) * sqrt(a) / sqrt(s2) * exp(I * v0 * (x - x0) / hb - I * v0**2 * t / (2 * hb) - (x - x0 - v0 * t)**2 / (4 * s2))
check("the packet solves Schrödinger's equation", (I * hb * sp.diff(psi, t) + hb**2 / 2 * sp.diff(psi, x, 2)) / psi)

wide = a**2 + (hb * t / (2 * a))**2                                    # |ψ|² by hand: the factor and the real part of the exponent
bell = exp(-u**2 / (2 * wide)) / sqrt(2 * pi * wide)
back = sp.simplify(sp.re(sp.expand_complex(1 / (4 * s2))) * 2 - 1 / (2 * wide))
check("its density is a Gaussian of variance a² + (ħt/2a)²", back, a / sqrt(sp.expand(s2 * sp.conjugate(s2))) - 1 / sqrt(wide))
slope = -u / (2 * s2)                                                  # ψ'/ψ less iv₀/ħ, with u from the middle
any_ = sp.Symbol("w", positive=True)
second = mean(u**2 * exp(-u**2 / (2 * any_)) / sqrt(2 * pi * any_), u).subs(any_, wide)     # ∫ u²|ψ|² du
line = sp.expand_complex(slope / u)
moments = [second, hb * sp.im(line) * second, hb**2 * sp.expand(line * sp.conjugate(line)) * second]
check("and ⟨δx²⟩, ⟨δx δv⟩, ⟨δv²⟩ are a² + (ħt/2a)², t(ħ/2a)², (ħ/2a)²", moments[0] - wide, moments[1] - t * hb**2 / (4 * a**2), moments[2] - hb**2 / (4 * a**2))

# The Wigner function at the time 0, at a place u and a velocity w from the middle; later is x → x + vt, as for every free wave.
w = sp.Symbol("w", real=True)
start = lambda q: (2 * pi)**R(-1, 4) / sqrt(a) * exp(-q**2 / (4 * a**2))     # noqa: E731
wigner = sp.integrate(sp.expand(start(u + y) * start(u - y)) * exp(2 * I * w * y / hb), (y, -oo, oo), conds="none") / (pi * hb)
check("its Wigner function is the Gaussian with the spreads a and ħ/2a, so a proper chance",
      sp.powsimp(sp.expand(wigner - exp(-u**2 / (2 * a**2)) / sqrt(2 * pi * a**2) * exp(-w**2 / (2 * (hb / (2 * a))**2)) / sqrt(2 * pi * (hb / (2 * a))**2))))


# `spreads` and `wave`, as they stand in the module.
def spreads(c, t):
    o = list(c)
    for i in range(2):
        for j in range(4):
            o[4 * i + j] += t * c[4 * (i + 2) + j]
    for i in range(4):
        for j in range(2):
            o[4 * i + j] += t * o[4 * i + j + 2]
    return o


def wave(a, b, e, f):
    c = [sp.Integer(0)] * 16

    def put(at, along, across):
        c[at], c[at + 5] = along * e * e + across * f * f, along * f * f + across * e * e
        c[at + 1] = c[at + 4] = (along - across) * e * f
    put(0, a * a, b * b)
    put(10, (hb / (2 * a))**2, (hb / (2 * b))**2)
    return c


table = lambda c: sp.Matrix(4, 4, c)                                   # noqa: E731
C = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"c{min(i, j)}{max(i, j)}", real=True))
fly = sp.Matrix(4, 4, lambda i, j: 1 if i == j else t if j == i + 2 else 0)
check("`spreads` is c → FcFᵀ for the free flight F", table(spreads(list(C), t)) - fly * C * fly.T)
th = sp.Symbol("theta", real=True)
e, f = sp.cos(th), sp.sin(th)
turn = sp.Matrix([[e, -f, 0, 0], [f, e, 0, 0], [0, 0, e, -f], [0, 0, f, e]])
own = sp.diag(a**2, b**2, (hb / (2 * a))**2, (hb / (2 * b))**2)
check("`wave` is that Gaussian, turned so that its first width lies along the way it goes", table(wave(a, b, e, f)) - turn * own * turn.T)
along = sp.Matrix([[e, f, 0, 0]])
check("so its width along the way is √(a² + (ħt/2a)²) at any time", (along * table(spreads(wave(a, b, e, f), t)) * along.T)[0] - wide)
check("a resting ball: a² + (ħT/2a)² = ħT + (a − ħT/2a)², so least, ħT, at a² = ħT/2, where it has grown by √2", a**2 + (hb * T / (2 * a))**2 - hb * T - (a - hb * T / (2 * a))**2,
      (a**2 + (hb * T / (2 * a))**2).subs(a, sqrt(hb * T / 2)) - 2 * (hb * T / 2))

# The film is only another clock.
s, L, pace = sp.symbols("s L pace", positive=True)
clock = pace * (s - s**2 / (2 * L))
check("on the film a free ball slows down by its speed over the time left, the same for every ball", sp.diff(x0 + v0 * clock, s, 2) + sp.diff(x0 + v0 * clock, s) / (L - s))
check("and it stops at half the pace times the length", sp.diff(clock, s).subs(s, L), clock.subs(s, L) - pace * L / 2)

# 2. HITS AND CUSHIONS ---------------------------------------------------------------------------------------------------------------------------
X, Y, vx, vy, r = sp.symbols("X Y v_x v_y r", real=True)
bb, cc = X * vx + Y * vy, X**2 + Y**2 - r**2
dd = bb**2 - (vx**2 + vy**2) * cc
when = cc / (-bb + sqrt(dd))
check("`meets`: at that time the distance is r", sp.expand(sp.numer(sp.together((X + vx * when)**2 + (Y + vy * when)**2 - r**2))))
check("and it is the first of the two", sp.simplify(sp.radsimp(when) * (vx**2 + vy**2) - (-bb - sqrt(dd))))

ax, ay, bx, by, avx, avy, bvx, bvy = sp.symbols("a_x a_y b_x b_y av_x av_y bv_x bv_y", real=True)


def knock(A, B):
    (ax, ay, avx, avy), (bx, by, bvx, bvy) = A, B
    dx, dy = bx - ax, by - ay
    d = sqrt(dx**2 + dy**2)
    w = ((avx - bvx) * dx + (avy - bvy) * dy) / d
    return (ax, ay, avx - w * dx / d, avy - w * dy / d), (bx, by, bvx + w * dx / d, bvy + w * dy / d)


A, B = (ax, ay, avx, avy), (bx, by, bvx, bvy)
A1, B1 = knock(A, B)
energy = lambda *all_: sum(q[2]**2 + q[3]**2 for q in all_) / 2         # noqa: E731
twist = lambda *all_: sum(q[0] * q[3] - q[1] * q[2] for q in all_)      # noqa: E731
check("`knock` keeps momentum, energy and angular momentum", A1[2] + B1[2] - avx - bvx, A1[3] + B1[3] - avy - bvy, energy(A1, B1) - energy(A, B), twist(A1, B1) - twist(A, B))
check("done twice it does nothing", *(q - o for q, o in zip(sum(knock(A1, B1), ()), sum((A, B), ()))))
rel = lambda A, B: ((bx - ax) * (B[2] - A[2]) + (by - ay) * (B[3] - A[3]))   # noqa: E731
check("and it turns round how fast they come together", rel(A1, B1) + rel(A, B))
J = sp.Matrix([A1[2], A1[3], B1[2], B1[3]]).jacobian([avx, avy, bvx, bvy])
check("it neither spreads nor squeezes a cloud of beams: its determinant is ±1, exactly −1", J.det() + 1)

x1, x2, P0, q0 = sp.symbols("x_1 x_2 P q", real=True)                  # both momenta by the total one and the relative one
check("two balls are one of mass 2 that moves freely and one of mass ½ that meets a disc: energies and phases of all waves",
      (P0 / 2 + q0)**2 / 2 + (P0 / 2 - q0)**2 / 2 - P0**2 / 4 - q0**2, (P0 / 2 + q0) * x1 + (P0 / 2 - q0) * x2 - P0 * (x1 + x2) / 2 - q0 * (x1 - x2))
check("and if they are equally wide, their wave is a product of these two too", sp.expand((x1 - x0)**2 + (x2 + x0)**2 - 2 * ((x1 + x2) / 2)**2 - (x1 - x2 - 2 * x0)**2 / 2))

h = sp.Symbol("h", positive=True)
image = psi.subs(x, 2 * h - x)
check("a cushion at h: ψ(x) − ψ(2h − x) solves the equation and is 0 there", (I * hb * sp.diff(image, t) + hb**2 / 2 * sp.diff(image, x, 2)) / image, (psi - image).subs(x, h))
flip = sp.diag(-1, 1, -1, 1)
turned = [-C[q] if ((q >> 2) % 2 == 0) != (q % 2 == 0) else C[q] for q in range(16)]
check("the signs that the module turns round are those of this image", table(turned) - flip * C * flip)
check("and it goes on as an image does", table(spreads(turned, t)) - flip * table(spreads(list(C), t)) * flip)
far = sp.Symbol("d", positive=True)                                    # how far the middle is from the cushion
root = lambda q: (2 * pi * a**2)**R(-1, 4) * exp(-q**2 / (4 * a**2))    # noqa: E731
check("the fringe in front of a cushion holds e^(−d²/2a²) at most", sp.integrate(sp.expand(root(u + far) * root(u - far)), (u, -oo, oo)) - exp(-far**2 / (2 * a**2)))
check("two places of a recoiling ball that lie d apart leave e^(−d²/8a²) of the fringe", sp.integrate(sp.expand(root(u) * root(u - far)), (u, -oo, oo)) - exp(-far**2 / (8 * a**2)))

# 3. CHANCES -------------------------------------------------------------------------------------------------------------------------------------


def thin(weights, least, u):
    """The loop of `#thin` over the unlikely branches."""
    out = []
    for q in weights:
        u -= q
        if u >= 0:
            out.append(Fraction(0))
            continue
        u += least
        out.append(least)
    return out


rng = np.random.default_rng(5)
for _ in range(40):
    slots = int(rng.integers(1, 9))
    parts = [Fraction(int(n)) for n in rng.integers(1, 60, size=int(rng.integers(slots + 1, 30)))]
    least = sum(parts) / slots
    if max(parts) >= least:
        continue
    ends = sorted({Fraction(0), least} | {sum(parts[:k + 1]) % least for k in range(len(parts))})
    kept = [Fraction(0)] * len(parts)
    for lo, hi in zip(ends, ends[1:]):                                 # between these numbers nothing changes, so this is the integral over the lot
        got = thin(parts, least, (lo + hi) / 2)
        assert sum(got) == sum(parts) and sum(q > 0 for q in got) == slots
        kept = [k + q * (hi - lo) / least for k, q in zip(kept, got)]
    assert kept == parts
check("`#thin` keeps exactly as many as it has room for, their weights add up as before, and each has its weight on average (exact fractions)")

for dim in (4, 8):
    gold = mp.findroot(lambda q: q**(dim + 1) - q - 1, 1.2)
    q = 1.5
    for _ in range(40):
        q = (1 + q)**(1 / (dim + 1))
    assert abs(q - gold) < 1e-15
check("`evenly` finds the root of g^(n + 1) = g + 1 (numbers)")

# A reading r of the place, of variance V: the wave is multiplied by the root of the chance of that reading.
al, be, rr = sp.symbols("alpha beta r", real=True)                     # ψ ∝ exp(−(α + iβ)x²), α > 0
al = sp.Symbol("alpha", positive=True)
cov = lambda al, be: (1 / (4 * al), -hb * be / (2 * al), hb**2 * (al**2 + be**2) / al)    # noqa: E731
check("⟨x²⟩, ⟨xv⟩ and ⟨v²⟩ of any Gaussian wave, as for the packet", *(sp.simplify(q - w) for q, w in zip(cov(*sp.expand_complex(1 / (4 * s2)).as_real_imag()), moments)))
P, K, W = cov(al, be)
P1, K1, W1 = cov(al + 1 / (4 * V), be)
check("a reading narrows a wave as `read` says, kick included: in one dimension, for every Gaussian wave",
      P1 - (P - P**2 / (P + V)), K1 - (K - P * K / (P + V)), W1 - (W - K**2 / (P + V) + hb**2 / (4 * V)))
check("which leaves it as sharp as Heisenberg allows", P1 * W1 - K1**2 - hb**2 / 4)
middle = sp.solve(sp.diff(-2 * al * (x - m0)**2 - (x - rr)**2 / (2 * V), x), x)[0]
check("and moves its middle by that share of the surprise", middle - (m0 + P / (P + V) * (rr - m0)))

# In two dimensions, with the axes linked. ψ ∝ exp(−xᵀ(M + iN)x): places spread by (4M)⁻¹, and v = −2ħNx besides what is unsure at a given place.
m1, m2, m3, n1, n2, n3 = sp.symbols("m1 m2 m3 n1 n2 n3", real=True)
M, N = sp.Matrix([[m1, m2], [m2, m3]]), sp.Matrix([[n1, n2], [n2, n3]])


def pure(M, N):
    place = (4 * M).inv()
    cross = -2 * hb * place * N
    return sp.Matrix(sp.BlockMatrix([[place, cross], [cross.T, 4 * hb**2 * N * place * N + hb**2 * M]]))


def read(c, V, hb):
    """The spreads after a reading, as `read` works them out."""
    p, q, s = c[0] + V, c[5] + V, c[1]
    det = p * q - s * s
    gain = [((c[4 * i] * q - c[4 * i + 1] * s) / det, (c[4 * i + 1] * p - c[4 * i] * s) / det) for i in range(4)]
    after = [c[4 * i + j] - gain[i][0] * c[j] - gain[i][1] * c[4 + j] for i in range(4) for j in range(4)]
    after[10] += hb * hb / (4 * V)
    after[15] += hb * hb / (4 * V)
    return after, gain, det


known = dict(zip((m1, m2, m3, n1, n2, n3), (R(3, 2), R(1, 3), R(4, 5), R(2, 7), -R(1, 2), R(5, 3))))
c = pure(M, N)
check("the 4 × 4 table of a free wave is one of these",
      *(pure(sp.diag(*[sp.re(sp.expand_complex(1 / (4 * (q**2 + I * hb * t / 2)))) for q in (a, b)]), sp.diag(*[sp.im(sp.expand_complex(1 / (4 * (q**2 + I * hb * t / 2)))) for q in (a, b)]))
        - table(spreads(wave(a, b, sp.Integer(1), sp.Integer(0)), t))))
one, two = pure(M + sp.eye(2) / (4 * V), N), table(read(list(c), V, hb)[0])
for k in range(6):                                                     # rational functions of low degree: six exact points in all symbols, and all V and ħ
    at = {q: v + R(k, 7 + j) for j, (q, v) in enumerate(known.items())}
    check(f"`read` in two dimensions, with linked axes: every V and ħ, exact point {k + 1} of 6", one.subs(at) - two.subs(at))
check("and the wave stays pure: the determinant is (ħ/2)⁴", sp.simplify(c.det()) - (hb / 2)**4)

S2 = sp.Matrix([[C[0, 0], C[0, 1]], [C[0, 1], C[1, 1]]])
dx, dy = sp.symbols("delta_x delta_y", real=True)
_, _, det = read(list(C), V, hb)
gap = sp.Matrix([dx, dy])
pp, qq, ss = C[0, 0] + V, C[1, 1] + V, C[0, 1]
check("the chance of a reading is a Gaussian of the variance c + V round the middle", (gap.T * (S2 + V * sp.eye(2)).inv() * gap)[0] - (qq * dx * dx - 2 * ss * dx * dy + pp * dy * dy) / det,
      (S2 + V * sp.eye(2)).det() - det)

ratio = sp.integrate(sp.expand(sqrt(1 / (2 * pi * V)) * exp(-(rr - u)**2 / (4 * V)) * exp(-(rr + u)**2 / (4 * V))), (rr, -oo, oo))
check("two places 2u apart keep e^(−(2u)²/8V) of their coherence in a reading", sp.powsimp(sp.expand(ratio)) - exp(-(2 * u)**2 / (8 * V)))
dt = sp.Symbol("dt", positive=True)
Vt = D**2 / (8 * lam * dt)
check("so with V = D²/8λdt those a ball apart lose it at the rate λ", sp.log(exp(-D**2 / (8 * Vt))) + lam * dt)
check("and the kicks heat at 2ħ²λ/D² each way, as the collapse dρ/dt = −λ(x − x')²/D² ρ demands", hb**2 / (4 * Vt) / dt - 2 * hb**2 * lam / D**2,
      -hb**2 * sp.diff(exp(-lam * dt * (x - y)**2 / D**2), x, y).subs(y, x) * -1 - 2 * hb**2 * lam * dt / D**2)

# `given`: any beam of the wave, moved to the place, with the change of velocity that goes with it.
place, cross, speed = C[:2, :2], C[2:, :2], C[2:, 2:]
det = C[0, 0] * C[1, 1] - C[0, 1]**2
G = sp.Matrix(2, 2, lambda k, q: ((C[8 + 4 * k] * C[5] - C[9 + 4 * k] * C[1]) if q == 0 else (C[9 + 4 * k] * C[0] - C[8 + 4 * k] * C[1])) / det)
check("`given`: its factors are those of the mean velocity at a place", G - cross * place.inv())
link = sp.Matrix(sp.BlockMatrix([[-G, sp.eye(2)]]))
check("the velocity drawn has the spread that is left at that place, and does not depend on the beam's own place",
      link * C * link.T - (speed - cross * place.inv() * cross.T), link * C[:, :2])

# How far a resting ball is moved by the collapse: the spread of its middle is all of its spread less what is left in its wave.
hbar, ball, run = 0.015, 2.4, 8.0
moved = []
for rate in (0.5, 1, 2, 5):
    noise = ball**2 / (8 * rate)                                       # V dt
    P, K, W = hbar * run / 2, 0.0, hbar / (2 * run)
    P1, W1, n = P, W, 16000
    for _ in range(n):
        q = run / n
        P, K, W = P + q * (2 * K - P * P / noise), K + q * (W - P * K / noise), W + q * (hbar**2 / (4 * noise) - K * K / noise)
    whole = P1 + W1 * run**2 + 2 * hbar**2 * rate / ball**2 * run**3 / 3
    moved.append(float(np.sqrt(np.pi / 2 * (whole - P)) / ball))        # the mean distance in two dimensions
print("    a resting ball moves, on average, in balls, at the rates 0.5, 1, 2, 5:", " ".join(f"{q:.3f}" for q in moved))
assert np.allclose(moved, (0.100, 0.128, 0.157, 0.202), atol=0.007), moved          # from 1500 runs of the module each, with ħ = 0.015
check("as far as runs of the module move it (numbers)")

# 4. WAVES THAT BEND ROUND A BALL, AND WHAT THE BEAMS MISS -----------------------------------------------------------------------------------------


def phases(z, most):
    """S_m = −H²_m(z)/H¹_m(z) for m = 0 … most, for a wave that is 0 on a disc: J by the recurrence downwards, Y by the one upwards."""
    top = int(max(most, z) + 60 + 6 * z**(1 / 3))
    J = np.zeros(top + 2)
    J[top] = 1e-300
    for m in range(top, 0, -1):
        J[m - 1] = 2 * m / z * J[m] - J[m + 1]
        if abs(J[m - 1]) > 1e200:
            J *= 1e-250
    J /= J[0] + 2 * J[2::2].sum()
    Y = np.empty(most + 1)
    Y[0], Y[1] = float(mp.bessely(0, z)), float(mp.bessely(1, z))
    for m in range(1, most):
        Y[m + 1] = 2 * m / z * Y[m] - Y[m - 1] if abs(Y[m]) < 1e90 else -np.inf    # by then S is 1
    seen = np.isfinite(Y)
    H = np.where(seen, J[:most + 1] + 1j * np.where(seen, Y, 0), 1j)
    return -np.conj(H) / H


S = phases(60.0, 200)
assert np.allclose(abs(S), 1) and abs(S[5] + complex(mp.hankel2(5, 60) / mp.hankel1(5, 60))) < 1e-10 and abs(S[150] - 1) < 1e-10
part = lambda f0, frest: f0 + 2 * frest                                 # noqa: E731
whole = part(abs(1 - S[0])**2, np.sum(abs(1 - S[1:])**2)) / 60          # σ/a, and twice the shadow 2a in the limit
handed = 2 * np.sum(1 - np.real(S[1:] * np.conj(S[:-1]))) / 60          # ∫(1 − cos θ) dσ / a, classically 8/3
print(f"    a hard disc at ka = 60: all scattering {whole:.4f} a, ball's shadow 2 a; momentum handed over {handed:.4f} a, by hard balls {8 / 3:.4f} a")
assert abs(handed / (8 / 3) - 1) < 0.005 and 1.9 < whole / 2 < 2.2
check("the share of momentum that a hit hands over agrees with hard discs to half a per cent, and half of all scattering is shadow (numbers)")


def exact(hbar, first, other, v, off, turns, n=8192, ks=60, both=8):
    """The way two balls separate, in `turns` equal bins of the angle: the exact wave function of their relative motion, long after the hit.

    A wave of the wave number k is a sum over angular momenta m, and the disc multiplies each by S_m. The balls' joint wave is a mixture over their total
    momentum, by a list of points, and pure in the relative motion for each.
    """
    size = first**2 + other**2
    where = np.array([-(2.4 + 4.5 * np.sqrt(size)), off])
    angle, m = 2 * np.pi * np.arange(n) / n, np.abs(np.fft.fftfreq(n, 1 / n)).astype(int)
    own, all_ = hbar / (2 * np.sqrt(size)), hbar * np.sqrt(size) / (2 * first * other)
    shift = (other**2 - first**2) / (2 * size)
    z, weights = np.polynomial.hermite_e.hermegauss(both if shift else 1)
    out, reach = np.zeros(n), 5 * np.hypot(own, shift * all_)
    for k in np.linspace(max(v / 2 - reach, 1e-3), v / 2 + reach, ks):
        S = phases(k * 2.4 / hbar, n // 2)[m]
        px, py = k * np.cos(angle), k * np.sin(angle)
        for p, wp in zip(z, weights):
            for q, wq in zip(z, weights):
                cx, cy = v * first**2 / size + shift * (v + all_ * p), shift * all_ * q
                a = np.exp(-((px - cx)**2 + (py - cy)**2) / (4 * own**2) - 1j * (px * where[0] + py * where[1]) / hbar)
                out += wp * wq * k * abs(np.fft.ifft(np.fft.fft(a) * S))**2
    return np.bincount((((angle / (2 * np.pi)) + 0.5 / turns) % 1 * turns).astype(int), out, turns) / out.sum()


def beams(hbar, first, other, v, off, turns, n=1_000_000):
    """The same for beams drawn from the Wigner functions, which hit as hard discs do."""
    g = np.random.default_rng(1)
    size = np.hypot(first, other)
    r = np.array([-(2.4 + 4.5 * size), off]) + size * g.normal(size=(n, 2))
    u = np.array([v, 0]) + np.hypot(hbar / (2 * first), hbar / (2 * other)) * g.normal(size=(n, 2))
    b, c = (r * u).sum(1), (r * r).sum(1) - 2.4**2
    d = b * b - (u * u).sum(1) * c
    hit = (d >= 0) & (b < 0)
    q = r + u * np.where(hit, c / np.where(hit, -b + np.sqrt(np.maximum(d, 0)), 1), 0)[:, None]
    q /= np.linalg.norm(q, axis=1)[:, None]
    u = np.where(hit[:, None], u - 2 * (u * q).sum(1)[:, None] * q, u)
    return np.bincount(((np.arctan2(u[:, 1], u[:, 0]) / (2 * np.pi) + 0.5 / turns) % 1 * turns).astype(int), minlength=turns) / n


print("    how much of the chance the beams put in the wrong 30°, and in the wrong 5°, for a square hit, half a ball off, and a graze:")
found = {}
for name, hbar, first, other, n in (("both 0.4 wide, ħ = 0.3 ", 0.3, 0.4, 0.4, 2048), ("the lab's waves, ħ = 0.1 ", 0.1, 0.1**0.5, 2 * 0.1**0.5, 4096), ("the lab's waves, ħ = 0.015", 0.015, 0.015**0.5, 2 * 0.015**0.5, 8192)):
    found[name] = [[abs(exact(hbar, first, other, 5.0, off, turns, n, 40 if n < 8000 else 48, 5) - beams(hbar, first, other, 5.0, off, turns)).sum() / 2 for turns in (12, 72)] for off in (0, 1.2, 2.1)]
    print(f"      {name}", "  ".join(f"{100 * q:.1f}% {100 * w:.1f}%" for q, w in found[name]))
old, _, usual = found.values()
assert old[1][0] < 0.06 and 0.1 < old[2][0] < 0.18 and usual[0][1] < 0.01 and usual[1][1] < 0.01 and usual[2][0] < 0.015 and usual[2][1] < 0.08
check("against the exact waves the beams are off as docs/quantum-pool.md says (numbers)")

print(f"{passed} statements hold")
