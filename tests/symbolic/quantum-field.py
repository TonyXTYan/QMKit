"""What docs/quantum-field.md states, derived with SymPy from the field equation: `python3 tests/symbolic/quantum-field.py`.

Nothing is taken from the lab or the library.
"""
import sympy as sp
from sympy import I, cos, exp, oo, pi, sin, sqrt

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(z)
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


x, y, t, k, q = sp.symbols("x y t k q", real=True)
c, h, m, L, a, r, d = sp.symbols("c hbar m L a r d", positive=True)
gap = m * c**2 / h
w = sqrt(c**2 * k**2 + gap**2)
field = lambda f, gap: sp.diff(f, t, 2) - c**2 * sp.diff(f, x, 2) + gap**2 * f

# --- the race ---------------------------------------------------------------------------------------------------------------------------------
check("a wave solves the equation exactly for this ω", field(exp(I * (k * x - w * t)), gap) / exp(I * (k * x - w * t)))
check("times ħ² it is E² = p²c² + m²c⁴", sp.expand((h * w) ** 2 - ((h * k * c) ** 2 + (m * c**2) ** 2)))
v = sp.diff(w, k)
check("the slope is c²k/ω, and pc²/E", v - c**2 * k / w, v - (h * k) * c**2 / (h * w))
check("the crests run at c²/v", w / k * v - c**2)
p = sp.symbols("p", positive=True)
light = lambda mass: (c * p) / sqrt(p**2 + mass**2 * c**2)  # v for the momentum p
check("without a mass it is c, for every wave", light(0) - c, sp.diff(c * p, p) - c)
check("c² − v² is positive while there is a mass", c**2 - light(m) ** 2 - c**4 * m**2 / (p**2 + m**2 * c**2))
u = sp.symbols("u", positive=True)  # mc/p
check("the lag starts as (mc/p)²/2", sp.limit((1 - 1 / sqrt(1 + u**2)) / u**2, u, 0) - sp.Rational(1, 2))
# 1 − 1/√(1+u²) ≤ u²/2: with s = √(1+u²) ≥ 1 the difference is (s − 1)²(s + 2)/2s, never negative
s = sp.symbols("s", positive=True)
check("and is never more", (s**2 - 1) / 2 - (1 - 1 / s) - (s - 1) ** 2 * (s + 2) / (2 * s))
check("with a mass long waves are slower: the slope of v is c²ω₀²/ω³", sp.diff(v, k) - c**2 * gap**2 / w**3)

# --- the grid -----------------------------------------------------------------------------------------------------------------------------------
ball = exp(I * k * x)
pull = (c / d) ** 2 * (ball.subs(x, x + d) - 2 * ball + ball.subs(x, x - d)) - gap**2 * ball
chain2 = (2 * c / d * sin(k * d / 2)) ** 2 + gap**2
check("the waves of a chain of balls", sp.expand((pull / ball + chain2).rewrite(exp)))
check("without a mass its packets go at c cos(kd/2)", sp.diff(2 * c / d * sin(k * d / 2), k) - c * cos(k * d / 2))
check("which is the true ω for balls close together", sp.limit(chain2, d, 0) - w**2)

# --- a ripple and a particle ------------------------------------------------------------------------------------------------------------------------
W = sp.symbols("omega", positive=True)
A, B = sp.symbols("A B")  # the amplitudes of k and −k
root = sqrt(h / (2 * W))
turn = exp(-I * W * t)
phi = root * (A * turn + sp.conjugate(B) / turn)  # the wave k of 2 Re u
rate = sp.diff(phi, t)
check("the quanta are found again in φ and π", (W * phi + I * rate) / sqrt(2 * h * W) - A * turn)
other = root * (B * turn + sp.conjugate(A) / turn)
size = lambda z: sp.expand(z * sp.conjugate(z))
total = (size(rate) + W**2 * size(phi)) / 2 + (size(sp.diff(other, t)) + W**2 * size(other)) / 2
check("a ripple's energy is ħω for each", sp.expand(total - h * W * (A * sp.conjugate(A) + B * sp.conjugate(B))))
one = root * A
check("and so is one particle's", ((W**2 + c**2 * k**2 + gap**2) * one * sp.conjugate(one) - h * W * A * sp.conjugate(A)).subs(W, w))

# --- one wave as an oscillator, and empty space -------------------------------------------------------------------------------------------------------
Q = sp.symbols("Q", real=True)
for n in range(5):  # H = −ħ²/2 d²/dQ² + ω²Q²/2, for a wave whose amplitude is Q
    z = Q * sqrt(W / h)
    state = sp.hermite(n, z) * exp(-(z**2) / 2)
    check(f"rung {n} is at ħω(n + 1/2)", sp.expand((-(h**2) / 2 * sp.diff(state, Q, 2) + W**2 * Q**2 * state / 2 - h * W * (n + sp.Rational(1, 2)) * state) / exp(-(z**2) / 2)))
lowest = exp(-(Q**2) * W / h)
check("the lowest has the variance ħ/2ω", sp.integrate(Q**2 * lowest, (Q, -oo, oo)) / sp.integrate(lowest, (Q, -oo, oo)) - h / (2 * W))
# ⟨φφ⟩ on an endless line is (1/2π)∫ ħ/2ω e^{ikR} dk = (ħ/2πc) K₀(mcR/ħ)
R = sp.symbols("R", positive=True)
bent = lambda f: sp.diff(f, R, 2) + sp.diff(f, R) / R - f
check("places know of each other as K₀(mcR/ħ), which solves the field equation for events apart in space", bent(sp.besselk(0, R)).rewrite(sp.besselk).expand(func=True))
far = sp.N(sp.besselk(0, 400) * exp(400) * sqrt(400), 30) - sp.N(sqrt(pi / 2) * (1 - sp.Rational(1, 3200)), 30)
assert abs(far) < 1e-6, far  # K₀(R) = √(π/2R) e^{−R} (1 − 1/8R + …)
grows = sp.integrate(h * c * q / 2, (q, 0, pi / d)) / pi
check("the energy at rest of a line without a mass: half the step, four times the energy", grows.subs(d, d / 2) / grows - 4)
flat = sp.integrate(h * c * q / 2 * q / (2 * pi), (q, 0, pi / d))
check("and of a sheet, eight times", flat.subs(d, d / 2) / flat - 8)

# --- a poke ---------------------------------------------------------------------------------------------------------------------------------------------
J = sp.besselj
wave = J(0, k * r) * cos(W * t)
sheet = sp.diff(wave, t, 2) - c**2 * (sp.diff(wave, r, 2) + sp.diff(wave, r) / r) + gap**2 * wave
check("a circular wave solves the equation on the sheet", sp.simplify(sp.expand_func(sheet.subs(W, w))))
S = sp.symbols("S", positive=True)
for j in range(8):  # the powers of K in ∫₀¹ (1 − s²)³ J₀(Ks) s ds and in 48 J₄(K)/K⁴
    left = sp.integrate((1 - S**2) ** 3 * S ** (2 * j + 1), (S, 0, 1)) * sp.Rational((-1) ** j, 4**j * sp.factorial(j) ** 2)
    right = 48 * sp.Rational((-1) ** j, sp.factorial(j) * sp.factorial(j + 4) * 2 ** (2 * j + 4))
    if sp.simplify(left - right) != 0:
        raise AssertionError(f"the waves in a poke, power {2 * j}: {left} is not {right}")
print("ok  the waves in a poke are 48 J₄(ka)/(ka)⁴, power by power")
# On the line the field after a push π₀ = δ(x) is J₀(ω₀√(t² − x²/c²))/2c inside the light cone and 0 outside: it solves the equation there
tau = sqrt(t**2 - x**2 / c**2)
G = J(0, gap * tau) / (2 * c)
check("inside the light cone the answer to a push solves the equation", sp.simplify(sp.expand_func(field(G, gap))))
check("and has the same height 1/2c all along the cone, whatever the mass", sp.limit(J(0, gap * s), s, 0) / (2 * c) - 1 / (2 * c))
print(f"{passed + 1} checks passed")
