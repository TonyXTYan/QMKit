"""The formulas behind js/fluid.js and docs/quantum-fluid.md, derived with SymPy: `python3 tests/symbolic/fluid.py`.

Everything starts from the Gross–Pitaevskii equation, and nothing is taken from the module. Where a formula of the module is long enough to be got
wrong it is written out here once more, as it stands there, and held against what was derived. That the module computes these formulas is the business
of tests/js/quantum-fluid.test.mjs and lean/bridge/compare.py. It needs SymPy and NumPy and takes about half a minute. fluid.wls beside it does most
of the same in the Wolfram Language, by other routes where there are any, and lean/README.md says what is proved besides.

Checks whose line ends in "(numbers)" compare numbers. All others hold for every value of the symbols.
"""
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp
from sympy import I, Rational as R, cos, exp, oo, pi, sin, sqrt

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "python"))
from qmkit import feedback                                    # noqa: E402

passed = 0


def check(what, *zero):
    """All of these vanish. With none, the assertion above has made sure of it."""
    global passed
    for z in zero:
        if sp.simplify(z) != 0:
            raise AssertionError(f"{what}: {sp.simplify(z)} is not 0")
    passed += 1
    print("ok ", what)


def close(a, b, tolerance, what):
    assert abs(a - b) <= tolerance * abs(b), f"{what}: {a} against {b}"


t = sp.Symbol("t", real=True)
k, om, G, tau, T, kap, eta, n0, b, m, hb, g = sp.symbols("k omega Gamma tau T kappa eta n_0 b m hbar g", positive=True)

# 1. THE UNITS ------------------------------------------------------------------------------------------------------------------------------------
X, Y, Z, l, a_s = sp.symbols("X Y Z ell a_s", positive=True)
flat = exp(-Z**2 / (2 * l**2)) / (pi * l**2) ** R(1, 4)       # how the atoms lie in the squeeze
push = sqrt(8 * pi) * a_s / l
check("atoms that lie in the lowest state of the squeeze push with g = √(8π)·(a/ℓ)·ħ²/m, for 4πħ²a/m in three dimensions",
      sp.integrate(flat**2, (Z, -oo, oo)) - 1, 4 * pi * hb**2 * a_s / m * sp.integrate(flat**4, (Z, -oo, oo)) - push * hb**2 / m)
mu = g * n0
xi, c = hb / sqrt(m * mu), sqrt(mu / m)
check("ξ = ħ/√(m·g·n₀) is 1/√(g̃n₀), ħ/(mc) and c times ħ/μ, so that ξ/c is ħ/μ",
      sp.simplify(xi.subs(g, push * hb**2 / m)) - 1 / sqrt(push * n0), xi - hb / (m * c), xi / c - hb / mu)
u, w, s = sp.symbols("u w s", real=True)
F, Fb = (sp.Function(q)(u, w, s) for q in ("F", "Fbar"))      # the wave in units, and its conjugate
V = sp.Function("V")(u, w)
lab = {u: X / xi, w: Y / xi, s: t * c / xi}
wave = sqrt(n0) * F.subs(lab, simultaneous=True) * exp(-I * mu * t / hb)
size2 = n0 * (F * Fb).subs(lab, simultaneous=True)
left = I * hb * wave.diff(t) - (-hb**2 / (2 * m) * (wave.diff(X, 2) + wave.diff(Y, 2)) + (mu * V.subs(lab, simultaneous=True) + g * size2) * wave)
inside = I * F.diff(s) - (-(F.diff(u, 2) + F.diff(w, 2)) / 2 + (V + F * Fb - 1) * F)
back = {X: xi * u, Y: xi * w, t: s * xi / c}
check("in units of ξ, ξ/c and μ the equation is i∂ψ/∂t = (−∇²/2 + V + |ψ|² − 1)ψ, with nothing left in it",
      sp.simplify((left.subs(back, simultaneous=True).doit() * exp(I * s) / (mu * sqrt(n0)) - inside).doit()))

HBAR, MASS, BOHR = 1.054571817e-34, 1.443160648e-25, 5.29177210544e-11
for density, want in ((10, (0.80, 0.91, 0.88, 92)), (60, (0.33, 2.24, 0.15, 227)), (100, (0.25, 2.89, 0.09, 292))):
    strength = float(sqrt(8 * pi)) * 100.4 * BOHR / np.sqrt(HBAR / (MASS * 2 * np.pi * 4e3))
    long = 1 / np.sqrt(strength * density * 1e12)
    fast = HBAR / (MASS * long)
    got = (1e6 * long, 1e3 * fast, 1e3 * long / fast, 74e-6 / long)
    assert all(abs(p - q) <= r for p, q, r in zip(got, want, (0.0051, 0.0051, 0.0051, 0.51))), (density, got)
check("the guide's table for rubidium (numbers)")

# 2. ATOMS, MOMENTUM AND ENERGY -------------------------------------------------------------------------------------------------------------------
# ψ = α + iβ, with α and β any functions of the place, whose rates of change the equation gives. V stands still, U is the loop's.
x, y = sp.symbols("x y", real=True)
al, be, V, U = (sp.Function(q, real=True)(x, y) for q in ("alpha", "beta", "V", "U"))
grad = lambda f: (f.diff(x), f.diff(y))
div = lambda f: f[0].diff(x) + f[1].diff(y)
lap = lambda f: div(grad(f))
n = al**2 + be**2
H = lambda f: -lap(f) / 2 + (V + U + n - 1) * f
al_t, be_t = H(be), -H(al)                                    # iψ̇ = Hψ
eps = sp.Symbol("epsilon", real=True)
later = lambda e: e.subs({al: al + eps * al_t, be: be + eps * be_t}, simultaneous=True).doit().diff(eps).subs(eps, 0).doit()      # how fast it changes
dn = later(n)
j = [al * q - be * p for p, q in zip(grad(al), grad(be))]
check("atoms are kept: ∂n/∂t = −∇·j, with j = Im(ψ*∇ψ)", sp.expand(dn + div(j)))

E = sum(q**2 for f in (al, be) for q in grad(f)) / 2 + V * n + (n - 1) ** 2 / 2          # without the loop
E_t = later(E)
flow = [al_t * p + be_t * q for p, q in zip(grad(al), grad(be))]
check("the energy without the loop changes by −∫U ∂n/∂t: what is left over is a divergence", sp.expand(E_t - div(flow) + U * dn))
check("(|ψ|² − 1)²/2 is what `energy` adds up, but for a constant", sp.expand((n - 1) ** 2 / 2 - (n**2 / 2 - n) - R(1, 2)))

axis = (x, y)
stress = [[al.diff(p) * al.diff(q) + be.diff(p) * be.diff(q) - n.diff(p, q) / 4 + int(p == q) * n**2 / 2 for q in axis] for p in axis]
for i in range(2):
    assert sp.expand(later(j[i]) + div(stress[i]) + n * (V + U).diff(axis[i])) == 0
check("the current changes by −∇·T − n∇(V + U), with T = Re(∂ψ*∂ψ) − ∂∂n/4 + n²/2 on the diagonal")
check("and half the trace of T is what `flux` calls trace: (|∇ψ|² − ∇²n/4 + n²)/2",
      sp.expand((stress[0][0] + stress[1][1]) / 2 - (sum(q**2 for f in (al, be) for q in grad(f)) - lap(n) / 4 + n**2) / 2))

# 3. THE FLOW OF ENERGY BETWEEN SCALES --------------------------------------------------------------------------------------------------------------
# Smoothing is a mean over places, so it goes through every derivative. From here on every field is a smooth one, and any function at all.
rho, vx, vy, fx, fy = (sp.Function(q)(x, y) for q in ("rho", "v_x", "v_y", "f_x", "f_y"))
Txx, Txy, Tyy = (sp.Function(q)(x, y) for q in ("T_xx", "T_xy", "T_yy"))
v, f, S = (vx, vy), (fx, fy), ((Txx, Txy), (Txy, Tyy))        # v = j̄/n̄, f the smoothed force −n∇(V + U), S the smoothed T
rho_t = -div([rho * q for q in v])
j_t = [-div(S[i]) + f[i] for i in range(2)]
held_t = sum(v[i] * j_t[i] for i in range(2)) - (vx**2 + vy**2) / 2 * rho_t                # of j̄²/2n̄
hidden = [[S[p][q] - rho * v[p] * v[q] for q in range(2)] for p in range(2)]
trace = (hidden[0][0] + hidden[1][1]) / 2
up = sum((hidden[p][q] - int(p == q) * trace) * v[p].diff(axis[q]) for p in range(2) for q in range(2))
gone = [sum(v[p] * S[p][q] for p in range(2)) - (vx**2 + vy**2) / 2 * rho * v[q] for q in range(2)]
check("`up`, `pressure` and the work of the beams and the loop add up to the change of ∫j̄²/2n̄, whatever the flow",
      sp.expand(held_t - (up + trace * div(v) + sum(p * q for p, q in zip(v, f)) - div(gone))))
check("the trace of a round stress has no part in `up`", sp.expand(up.subs({Txx: rho * vx**2 + V, Tyy: rho * vy**2 + V, Txy: rho * vx * vy})))

# 4. SOUND -----------------------------------------------------------------------------------------------------------------------------------------
# A ripple on a fluid at rest, ψ = 1 + ε(p + iq)cos kx, in the potential εP cos kx. To first order in ε:
p, q, P, gam = sp.symbols("p q P gamma", real=True)
ripple = lambda e: sp.simplify(sp.diff(e, eps).subs(eps, 0) / cos(k * x))
still = {al: 1 + eps * p * cos(k * x), be: eps * q * cos(k * x), V: 0, U: eps * P * cos(k * x)}
p_t, q_t = (ripple(e.subs(still).doit()) for e in (al_t, be_t))
high, high_t = 2 * p, 2 * p_t                                 # the density and how fast it changes
high_tt = 2 * sp.diff(p_t, q) * q_t
bogo = k * sqrt(1 + k**2 / 4)
check("a ripple of the density swings by itself: n̈ = −ω²n − k²V, with Bogoliubov's ω = k√(1 + k²/4)", sp.expand(high_tt + bogo**2 * high + k**2 * P))
check("and with the units put back ω = ck√(1 + (kξ)²/4), for ħω = √(e(e + 2μ)) and e = ħ²k²/2m",
      (hb * c * k * sqrt(1 + (k * xi) ** 2 / 4)) ** 2 - hb**2 * k**2 / (2 * m) * (hb**2 * k**2 / (2 * m) + 2 * mu))
r, r_t = sp.symbols("r r_t", real=True)                       # any such wave and its rate
loop = 2 * G / k**2 * r_t
check("the loop's V = (2Γ/k²)ṅ is friction: n̈ = −ω²n − 2Γṅ", sp.expand(high_tt.subs(P, loop) - (-(bogo**2) * high - 2 * G * r_t)))
mean, lab_k, gk = sp.symbols("nbar K gamma_k", positive=True)
check("with n₀ and m put back, V = γṅ gives Γ = n₀K²γ/2m", sp.solve(sp.Eq(mean * lab_k**2 / m * gk, 2 * G), G)[0] - mean * lab_k**2 * gk / (2 * m))
form = r_t**2 + 2 * G * r * r_t + om**2 * r**2
check("then e^{2Γt}(ṅ² + 2Γnṅ + ω²n²) stands still, so the wave fades as e^{−Γt} exactly, from any start",
      sp.expand(2 * G * form + sp.diff(form, r) * r_t + sp.diff(form, r_t) * (-(om**2) * r - 2 * G * r_t)))
sw = sqrt(om**2 - G**2)
fade = exp(-G * t) * (cos(sw * t) + G / sw * sin(sw * t))
check("a ripple let go goes as e^{−Γt}(cos wt + (Γ/w) sin wt), w² = ω² − Γ²", fade.diff(t, 2) + 2 * G * fade.diff(t) + om**2 * fade,
      fade.subs(t, 0) - 1, fade.diff(t).subs(t, 0))
# (−i − γ)(H − μ)ψ, as `warm` has it; (i − γ)ψ̇ = (H − μ)ψ is the same with the time stretched by 1 + γ².
warm = sp.Matrix([[-gam * (k**2 / 2 + 2), k**2 / 2], [-(k**2 / 2 + 2), -gam * k**2 / 2]])
check("a warm cloud damps every wave at γ(1 + k²/2), which is γ for long ones", -warm.trace() / 2 - gam * (1 + k**2 / 2),
      warm.subs(gam, 0).det() - bogo**2, 1 / (I - gam) - (-I - gam) / (1 + gam**2))

# 5. A LOOP THAT IS LATE ----------------------------------------------------------------------------------------------------------------------------
z, th = sp.symbols("z"), sp.Symbol("theta", positive=True)
late = z**2 + om**2 + 2 * G * z * exp(-z * T)                 # n = e^{zt} with −2Γṅ(t − T) for the friction
slope = -(late.diff(G) / late.diff(z)).subs(G, 0).subs(z, I * om)
check("an answer that is T late damps at Γ cos ωT, to first order in Γ", sp.re(sp.expand_complex(slope)) + cos(om * T))
rim = sp.symbols("y", positive=True)
real, imag = sp.expand_complex(late.subs(z, I * rim)).as_real_imag()
needs = (rim**2 - om**2) / (2 * rim) * sin(rim * T)            # the Γ at which a wave can swing at y and keep its height
edge = pi / (4 * T) - om**2 * T / pi
check("late waves keep their height only where cos yT = 0. The first such place, yT = π/2, takes Γ = π/4T − ω²T/π, later ones more or a Γ below 0",
      imag - 2 * G * rim * cos(rim * T), real.subs(rim, (pi / 2 + pi) / T).subs(G, needs.subs(rim, (pi / 2 + pi) / T)), needs.subs(rim, pi / (2 * T)) - edge,
      sp.diff((rim**2 - om**2) / (2 * rim), rim) - (1 + om**2 / rim**2) / 2)

# What `cool` does with `every`: it takes the change over the last look for the rate and holds the answer until the next look, τ later.
C, s_ = cos(om * tau), sin(om * tau)
now, rate, old = sp.symbols("now rate old", real=True)
hold = 2 * G * (now - old) / tau
swing = lambda time: now * cos(om * time) + rate * sin(om * time) / om - hold * (1 - cos(om * time)) / om**2
check("between two looks the wave swings freely under a steady push", swing(t).diff(t, 2) + om**2 * swing(t) + hold, swing(0) - now, swing(t).diff(t).subs(t, 0) - rate)
look = sp.Matrix([swing(tau), swing(t).diff(t).subs(t, tau), now]).jacobian([now, rate, old])
co, A = sp.symbols("c a", real=True)
bite = 2 * G * (1 - C) / (om**2 * tau)                        # a, below
cubic = z**3 + (A - 2 * co) * z**2 + z - A
check("from look to look a wave is multiplied by a root of z³ + (a − 2c)z² + z − a, with c = cos ωτ and a = 2Γ(1 − c)/(ω²τ)",
      sp.expand(sp.trigsimp(look.charpoly(z).as_expr() - cubic.subs({A: bite, co: C}))))
check("at a = c it is (z − c)(z² + 1): a wave that turns a quarter from look to look and keeps its height", sp.expand(cubic.subs(A, co) - (z - co) * (z**2 + 1)))
grid = [(A_, c_) for A_ in np.linspace(0.02, 1.9, 48) for c_ in np.linspace(-0.98, 0.98, 50) if abs(A_ - c_) > 1e-9]
assert all((max(abs(np.roots([1, A_ - 2 * c_, 1, -A_]))) < 1) == (A_ < c_) for A_, c_ in grid)
check("it fades if a < c, and else it does not (numbers; proved in lean/)")
# A loop with a camera knows the rate at the look itself, so it holds 2Γ·rate.
sure = sp.Matrix([swing(tau), swing(t).diff(t).subs(t, tau)]).subs(old, now - rate * tau).jacobian([now, rate])
u_, d_ = 2 * co - A, 1 - A                                    # its trace and determinant, with a = 2Γ sin(ωτ)/ω here
check("a loop that knows the rate has the trace 2c − a and the determinant 1 − a, a = 2Γ sin(ωτ)/ω",
      sp.simplify(sure.trace() - u_.subs({A: 2 * G * s_ / om, co: C})), sp.simplify(sure.det() - d_.subs({A: 2 * G * s_ / om, co: C})))
check("so its waves fade while 1 + trace + det > 0, or a < 1 + c, which is Γ < (ω/2)·cot(ωτ/2) (proved in lean/)", 1 - u_ + d_ - 2 * (1 - co),
      1 + u_ + d_ - 2 * (1 + co - A), sp.expand_trig(((1 + cos(2 * th)) * om / (2 * sin(2 * th))).simplify() - om / 2 * sp.cot(th)))
first = -(cubic.diff(A) / cubic.diff(z)).subs(A, 0).subs(co, cos(th)).subs(z, exp(I * th))
check("for a small rate each look takes off a·cos ωτ, which is Γ cos ωτ (sin(ωτ/2)/(ωτ/2))² in a unit of time",
      sp.simplify(sp.re(sp.expand_complex(first * exp(-I * th))) + cos(th)), sp.expand(sp.expand_trig(2 * (1 - cos(2 * th)) / (2 * th) ** 2 - (sin(th) / th) ** 2)))
top = sp.solve(sp.Eq(k**2 * (1 + k**2 / 4) * tau**2, pi**2 / 4), k)
check("so nothing above k² = 2√(1 + (π/2τ)²) − 2 can be cooled: k = 2.14 for a look every 0.5",
      sp.simplify(top[0] ** 2 - (2 * sqrt(1 + (pi / (2 * tau)) ** 2) - 2)))
close(float(top[0].subs(tau, R(1, 2))), 2.143, 1e-3, "the end of the loop's reach")

# 6. THE STEP ----------------------------------------------------------------------------------------------------------------------------------------
# One step for a ripple (p, q): half a kick, which turns ψ by −(|ψ|² − 1)dt/2, then a turn by φ = k²dt/2 from q to p, and half a kick.
dt, phi = sp.symbols("dt phi", positive=True)
wave = (1 + eps * (p + I * q)) * exp(-I * dt / 2 * ((1 + eps * p) ** 2 + (eps * q) ** 2 - 1))
turned = sp.expand(sp.diff(wave, eps).subs(eps, 0))
kick = sp.Matrix([sp.re(turned), sp.im(turned)]).jacobian([p, q])
turn = sp.Matrix([[cos(phi), sin(phi)], [-sin(phi), cos(phi)]])
flown = turn * sp.Matrix([p, q])
check("free flight turns the two parts of a ripple into each other", sp.expand_complex((p + I * q) * exp(-I * phi)) - flown[0] - I * flown[1])
one = kick * turn * kick
half = one.trace() / 2
check("half a kick is [[1, 0], [−dt, 1]], and one step has the determinant 1 and the trace 2(cos φ − dt·sin φ)",
      *(kick - sp.Matrix([[1, 0], [-dt, 1]])), one.det() - 1, half - (cos(phi) - dt * sin(phi)))
check("1 + cos φ − dt·sin φ = 2cos(φ/2)(cos(φ/2) − dt·sin(φ/2)): a ripple stays as it is if φ + 2·arctan dt < π (proved in lean/)",
      sp.expand(sp.expand_trig((1 + half).subs(phi, 2 * th))) - sp.expand(sp.expand_trig(2 * cos(th) * (cos(th) - dt * sin(th)))).subs(sin(th) ** 2, 1 - cos(th) ** 2),
      sp.simplify((1 + half).subs(phi, pi - 2 * sp.atan(dt))))
dx = sp.Symbol("dx", positive=True)
check("in other units φ is ħk²dt/2m and dt is g·n₀·dt/ħ", *(((hb * (k / xi) ** 2 * (dt * xi / c) / (2 * m)) - k**2 * dt / 2), g * n0 * (dt * xi / c) / hb - dt))
check("the shortest wave of the grid, k² = 2(π/dx)², turns by φ = π²dt/dx², so dt = dx²/π is φ = π and just too long",
      (2 * (pi / dx) ** 2 * dt / 2).subs(dt, dx**2 / pi) - pi)
check("in all steps short beside 1/ω the ripple swings at Bogoliubov's frequency, off by dt² only",
      sp.series(2 * (1 - half.subs(phi, k**2 * dt / 2)), dt, 0, 4).removeO() / dt**2 - bogo**2)

# 7. A LOOP THAT HAS TO LOOK -------------------------------------------------------------------------------------------------------------------------
# The light turns the phase at random, with the density κ, blurred by the Gaussian whose transform is e^{−k²b²/2}. Each atom gains half the mean
# square slope of that phase.
blurred = sp.integrate(exp(-(k**2) * b**2 / 2) * sp.besselj(0, 0) * k / (2 * pi), (k, 0, oo))
check("the blur is a mean: its Gaussian e^{−r²/2b²}/2πb² has the height that its transform says", blurred - 1 / (2 * pi * b**2))
heat = hb**2 * kap / (2 * m) * sp.integrate(k**2 * exp(-(k**2) * b**2) * k / (2 * pi), (k, 0, oo))
check("the light heats each atom by κħ²/(8π·b⁴·m) in a unit of time", heat - kap * hb**2 / (8 * pi * b**4 * m))
# For one wave: x̂ = n and p̂ = ṅ = k²·phase, kicked with D and seen with the noise 1/M. `atoms` is how many are in ξ².
atoms, soft, W = sp.symbols("atoms soft W", positive=True)
D, M = kap * k**4 * soft**2, 4 * eta * kap * atoms**2 * soft**2
hq = k**2 / atoms                                             # what [n, ṅ]/i is, since [n, phase] is i/atoms in units of n₀
check("one wave under the camera is `feedback.oscillator` with the strength κ·atoms²·soft², ħ = k²/atoms and the mass 1",
      hq**2 * (kap * atoms**2 * soft**2) - D, 4 * eta * (kap * atoms**2 * soft**2) - M)
known = 2 * sqrt(eta) * kap * atoms * k**2 * soft**2          # as in `cool`
much = known**2 / (sqrt(W**4 + known**2) + W**2)
xx, pp, xp = sqrt(2 * much) / M, None, much / M
pp = xx * (W**2 + much)
check("the gains √(2b) and b, with b = √(ω⁴ + D·M) − ω², are those of the filter that has settled", known**2 - D * M,
      much - (sqrt(W**4 + known**2) - W**2), 2 * xp - M * xx**2, D - 2 * W**2 * xp - M * xp**2, pp - W**2 * xx - M * xx * xp)
quanta = []
for lam in (5, 10, 20, 40):                                   # µm, with the settings that the demo opens with, and its slowest look
    unit = dict(long=0.3268, time=0.1459, atoms=6.408)
    k_, w_ = 2 * np.pi * unit["long"] / lam, 0
    w_ = k_ * np.sqrt(1 + k_**2 / 4)
    fine = 1 / unit["long"]
    nK = HBAR / (unit["time"] * 1e-3) / 1.380649e-23 * 1e9    # μ in nK
    light = 3 * unit["time"] / 1000 / nK * 8 * np.pi * fine**4
    see = np.exp(-(k_**2) * fine**2 / 2)
    atom = feedback.oscillator(light * unit["atoms"] ** 2 * see**2, 0.6, omega=w_, m=1, hbar=k_**2 / unit["atoms"])
    quanta.append(atom.control(2 * 120 * unit["time"] / 1000, 0).energy / (k_**2 / unit["atoms"] * w_))
    b_ = float(much.subs({eta: 0.6, kap: light, atoms: unit["atoms"], k: k_, soft: see, W: w_}))
    close(4 * 0.6 * light * unit["atoms"] ** 2 * see**2 * atom.variances["xx"], np.sqrt(2 * b_), 1e-9, "the gain")
print("    quanta of sound left in waves of 5, 10, 20 and 40 µm:", ", ".join(f"{q:.2f}" for q in quanta))
assert all(0.5 < q < 1.6 for q in quanta)
check("long waves come down to about one quantum each, the half that is always there included (numbers)")

# 8. WHAT IS MEASURED ----------------------------------------------------------------------------------------------------------------------------------
kx, ky, ar, ai, br, bi = sp.symbols("k_x k_y a_r a_i b_r b_i", real=True)
one_, two_ = ar + I * ai, br + I * bi                         # a wave of √n·v
along, across = (kx * one_ + ky * two_) / sqrt(kx**2 + ky**2), (kx * two_ - ky * one_) / sqrt(kx**2 + ky**2)
sq = lambda e: sp.expand(sp.re(sp.expand(e)) ** 2 + sp.im(sp.expand(e)) ** 2)
check("the parts of a wave along and across k have its whole square between them", sp.together(sq(kx * one_ + ky * two_) + sq(kx * two_ - ky * one_)
      - (kx**2 + ky**2) * (sq(one_) + sq(two_))))
size = sqrt(n)
check("|∇ψ|² is (√n·v)² + |∇√n|²: flow and quantum pressure make up the kinetic energy",
      sum(sp.together(p_**2 + q_**2 - (j_ / size) ** 2 - size.diff(a_) ** 2) for p_, q_, j_, a_ in zip(grad(al), grad(be), j, axis)))
flow_, puff = (sp.Function(q)(x, y) for q in ("s", "h"))
check("a flow around, (∂s/∂y, −∂s/∂x), and one in or out, ∇h, have no energy in common",
      sp.expand(flow_.diff(y) * puff.diff(x) - flow_.diff(x) * puff.diff(y) - div((-flow_ * puff.diff(y), flow_ * puff.diff(x)))))

# A vortex: √n·v runs round with the strength √n/r. Its wave k has the size 2π∫√n J₁(kr)dr = 2πG.
rad, core = sp.symbols("r a", positive=True)
ring = R(1, 2) * (2 * pi * k) / (2 * pi) ** 2 * (2 * pi * sp.Symbol("G")) ** 2
check("a vortex by itself has the spectrum πk·G²", ring - pi * k * sp.Symbol("G") ** 2)
check("without a core G = ∫J₁(kr)dr = 1/k, and the spectrum is π/k", sp.integrate(sp.besselj(1, k * rad), (rad, 0, oo)) - 1 / k)
h_ = core * k / 2
closed = core / 2 * (sp.besseli(0, h_) * sp.besselk(1, h_) - sp.besseli(1, h_) * sp.besselk(0, h_))
CORE = 1 / 0.8249**2
for k_ in (0.05, 0.4, 1.3, 6.0):                              # 1 − √n falls as 1/r², so the rest of the integral converges
    lost = mp.quadosc(lambda r_: (1 - r_ / mp.sqrt(r_**2 + CORE)) * mp.besselj(1, k_ * r_), [0, mp.inf], omega=k_)
    close(1 / k_ - lost, float(closed.subs({core: sp.Float(CORE) ** R(1, 2), k: k_})), 1e-8, "G")
check("with n = r²/(r² + a²), G = (a/2)(I₀K₁ − I₁K₀) at ka/2 (numbers)")
check("which is 1/k for long waves", sp.limit(closed * k, k, 0, "+") - 1)
tail = lambda nu, sign: 1 + sign * (4 * nu**2 - 1) / (8 * h_) + (4 * nu**2 - 1) * (4 * nu**2 - 9) / (2 * (8 * h_) ** 2)   # of I (−) and K (+), over e^{±h}
check("and 1/(ak²) for short ones, so that the spectrum falls as (π/a²)k⁻³",
      sp.limit(core / 2 / (2 * h_) * (tail(0, -1) * tail(1, 1) - tail(1, -1) * tail(0, 1)) * core * k**2, k, oo) - 1)

# The true core: f = √n obeys f″ + f′/r − f/r² + 2(1 − f²)f = 0 and climbs from 0 to 1. Its slope at the centre is found by halving.


def climbs(slope):
    """Whether a start with this slope ends above 1 rather than turning back."""
    h, r_ = 0.01, 0.01
    s_ = np.array([slope * (r_ - r_**3 / 4), slope * (1 - 3 * r_**2 / 4)])
    right = lambda r, s: np.array([s[1], -s[1] / r + s[0] / r**2 - 2 * (1 - s[0] ** 2) * s[0]])
    while r_ < 12:
        k1 = right(r_, s_); k2 = right(r_ + h / 2, s_ + h / 2 * k1); k3 = right(r_ + h / 2, s_ + h / 2 * k2); k4 = right(r_ + h, s_ + h * k3)
        s_ = s_ + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        r_ += h
        if s_[0] > 1:
            return True
        if s_[1] < 0:
            return False
    raise AssertionError("neither")


low, high_ = 0.5, 1.2
for _ in range(18):
    middle = (low + high_) / 2
    low, high_ = (low, middle) if climbs(middle) else (middle, high_)
close(low, CORE**-0.5, 2e-4, "the slope of the core")
check("the density in a vortex climbs with the slope 0.8249 that `CORE` has (numbers)")

# 9. VORTICES BETWEEN WALLS ---------------------------------------------------------------------------------------------------------------------------
# `imprint` gives each vortex the flow ∇arg θ₁ of itself and three images in a torus twice as wide. No flow may cross the walls of the box [0, 1]².
nome = mp.exp(-mp.pi)
lines = lambda z: (mp.pi / 2) * mp.jtheta(1, mp.pi * z / 2, nome, 1) / mp.jtheta(1, mp.pi * z / 2, nome)    # θ₁′/θ₁, which is v_y + i·v_x
place = mp.mpc(0.31, 0.62)
images = ((place, 1), (-mp.conj(place), -1), (mp.conj(place), -1), (-place, 1))
flow_at = lambda z: sum(way * lines(z - w) for w, way in images)
worst = max(max(abs(flow_at(mp.mpc(e, s)).imag), abs(flow_at(mp.mpc(s, e)).real)) for e in (0, 1) for s in (0.13, 0.5, 0.77))
assert worst < 1e-12 and abs(flow_at(mp.mpc(0, 0.5)).real) > 0.1, worst
check("the images leave no flow through any of the four walls (numbers)")
close((mp.pi / 2) / mp.tan(mp.pi * 0.3 / 2), mp.mpf(1) / 0.3 + mp.nsum(lambda i: 2 * 0.3 / (0.3**2 - 4 * i**2), [1, mp.inf]), 1e-12, "a row")
check("a row of vortices 2 apart moves one at the distance d by (π/2)cot(πd/2), which is 1/d nearby (numbers)")

print(f"{passed} statements checked")
