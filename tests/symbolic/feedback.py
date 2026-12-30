"""The closed forms of `feedback`, derived with SymPy: `python3 tests/symbolic/feedback.py`.

The derivation starts from the master equation of a watched oscillator and uses no formula of the library. What it is held against is the library's
own code: `python/qmkit/feedback.py` is run with symbols in place of numbers, so a slip in a line there shows here. It needs SymPy and takes about
20 seconds. The other languages are tied to the Python one by the reference values, and lean/README.md says what is proved besides.
"""
import types
from pathlib import Path

import sympy as sp

R = sp.Rational
root = Path(__file__).resolve().parents[2]
k, h, om, m, hb, g, dt = sp.symbols("k h omega m hbar g dt", positive=True)
passed = 0


def check(what, *zero):
    """All of these vanish. With none, the assertion above has made sure of it."""
    global passed
    for z in zero:
        z = sp.simplify(z)
        if z != 0 and sp.simplify(sp.powsimp(sp.expand(z.rewrite(sp.exp)))) != 0:
            raise AssertionError(f"{what}: {z} is not 0")
    passed += 1
    print("ok ", what)


class Share(sp.Symbol):
    """A number in (0, 1], which is all that the code asks of the efficiency."""

    def __le__(self, other):
        return True if other == 1 else super().__le__(other)


eta = Share("eta", positive=True)


def on_symbols(name):
    """A module of the library with SymPy's functions for `math`, and without its checks of the input."""
    code = types.ModuleType(name)
    code.__package__ = "qmkit"
    text = (root / "python/qmkit" / f"{name}.py").read_text(encoding="utf-8")
    text = "".join(line for line in text.splitlines(keepends=True) if not line.startswith("from ._check import "))
    code.math = types.SimpleNamespace(sqrt=lambda v: sp.sqrt(sp.factor(v)), sin=sp.sin, cos=sp.cos, pi=sp.pi, log=sp.log, inf=sp.oo, isfinite=lambda v: True)
    code.positive, code.float = lambda **_: None, lambda v: v
    code.max = sp.Max
    # Exact products need no binary rescaling. Keep the halves and quarters rational.
    code.scaled_product = lambda xs, divisors=(): sp.prod(R(x) if isinstance(x, float) else x for x in xs) / sp.prod(divisors)
    exec(compile(text.replace("import math\n", "", 1), f"{name}.py", "exec"), code.__dict__)
    code._number = lambda name, v, least=None: v
    return code


feedback = on_symbols("feedback")
series = feedback._less                                       # kept for a check of its own
feedback._less = lambda a: a - sp.sin(a)
feedback.Oscillator._read = lambda self, s: [s[q] for q in ("x", "p", "xx", "pp", "xp")]

# 1. FROM THE MASTER EQUATION TO THE FIVE NUMBERS -------------------------------------------------------------------------------------------------
# On a Wigner function, x̂ρ is (x + iħ/2 ∂p)W and p̂ρ is (p − iħ/2 ∂x)W, and from the right the signs are the other way round.
x, p, a, b, f = sp.symbols("x p a b f", real=True)            # the point, the means a and b, and a force
X, P, C = sp.symbols("X P C", positive=True)                  # the variances and the covariance
D = X * P - C**2
log_W = -(P * (x - a) ** 2 - 2 * C * (x - a) * (p - b) + X * (p - b) ** 2) / (2 * D) - sp.log(D) / 2


def d(poly, *by):
    """A derivative of (poly)·W, over W."""
    for v in by:
        poly = sp.diff(poly, v) + poly * sp.diff(log_W, v)
    return poly


xl, xr = (lambda F, s=s: x * F + s * sp.I * hb / 2 * d(F, p) for s in (1, -1))
pl, pr = (lambda F, s=s: p * F - s * sp.I * hb / 2 * d(F, x) for s in (1, -1))
one = sp.Integer(1)
energy = lambda P_, X_, F: P_(P_(F)) / (2 * m) + m * om**2 / 2 * X_(X_(F)) - f * X_(F)
jump = lambda F: xl(xr(F)) - (xl(xl(F)) + xr(xr(F))) / 2      # 𝓓[x̂]
drift = -sp.I / hb * (energy(pl, xl, one) - energy(pr, xr, one)) + (k + h) * jump(one)
seen = sp.sqrt(eta * k) * (xl(one) + xr(one) - 2 * a)         # the coefficient of dW: √η(Lρ + ρL† − ⟨L + L†⟩ρ)

S, K = 4 * eta * k, k + h                                     # how well x is seen, and how hard p is kicked
move = {a: b / m, b: -m * om**2 * a + f}                      # what the means and the variances do in dt …
shake = {a: sp.sqrt(S) * X, b: sp.sqrt(S) * C}                # … and in dW
riccati = lambda X, P, C: (2 * C / m - S * X**2, -2 * m * om**2 * C + hb**2 * K - S * C**2, P / m - m * om**2 * X - S * X * C)
rate = dict(zip((X, P, C), riccati(X, P, C)))
ito = sum(d(one, q) * v for q, v in move.items()) + sum(d(one, q) * v for q, v in rate.items()) \
    + sum(d(one, q, r) * shake[q] * shake[r] for q in shake for r in shake) / 2
check("the watched oscillator stays Gaussian, and its means and variances follow the Kalman–Bucy filter",
      sp.together(drift - ito), sp.together(seen - sum(d(one, q) * v for q, v in shake.items())))
check("⟨p²⟩ grows by ħ²(strength + heating), and the kick has nothing to do with the record's noise",
      sp.expand(rate[P] - hb**2 * K).subs({C: 0}), sp.expand(jump(one) - hb**2 / 2 * d(one, p, p)))

# 2. WHERE THE FILTER SETTLES --------------------------------------------------------------------------------------------------------------------
# With xx > 0 the first equation fixes xp > 0 and the third pp. What is left for xp has roots of opposite sign: their product is −ħ²K/S.
q = sp.Symbol("q")
left = sp.Poly(-riccati(X, P, q)[1], q)
assert left.degree() == 2 and (left.coeff_monomial(1) / left.LC()).is_negative
check("only one state with xx > 0 stands still", sp.solve(rate[X], C)[0] - S * m * X**2 / 2, sp.solve(rate[C], P)[0] - m * X * (m * om**2 + S * C))
# So two positive letters, xx = X and xp = Y, stand for the strength and the heating, and every root comes out.
Y = sp.Symbol("Y", positive=True)
strength = 2 * Y / (m * X**2) / (4 * eta)
S = 4 * eta * strength
kick = S * Y**2 + 2 * m * om**2 * Y                            # ħ²K, from the second equation
atom = feedback.oscillator(strength, eta, kick / hb**2 - strength, om, m, hb)
xx, pp, xp = (atom.variances[q] for q in ("xx", "pp", "xp"))
riccati = lambda X, P, C: (2 * C / m - S * X**2, -2 * m * om**2 * C + kick - S * C**2, P / m - m * om**2 * X - S * X * C)
check("`variances` are that state", xx - X, xp - Y, *riccati(xx, pp, xp))
check("`purity` is ħ/2√det", atom.purity**2 - hb**2 / 4 / (xx * pp - xp**2))
fades = sp.Matrix([[-S * xx, 1 / m], [-m * om**2 - S * xp, 0]])
assert sp.factor(fades.trace() ** 2 - 4 * fades.det()).is_negative
check("what the filter had wrong turns and fades: that matrix has two complex eigenvalues with the real part −½·4ηk·xx", fades.trace() + S * xx)

# 3. THE FORCE -----------------------------------------------------------------------------------------------------------------------------------
u = sp.Symbol("u", real=True)
zeta = sp.Symbol("zeta", positive=True)
z = 1 + zeta
gain = sp.factor(om * (z - 1 / z))                            # any positive number, and √(4ω² + gain²) = ω(z + 1/z)
pull = sp.Symbol("Q", positive=True)                          # ω² + stiffness, any positive number


def goes(F, force):
    """The mean rate of change of F(a, b), the estimates, where the filter has settled (Itô)."""
    return (F.diff(a) * b / m + F.diff(b) * (force - m * om**2 * a)
            + S / 2 * (F.diff(a, 2) * xx**2 + 2 * F.diff(a, b) * xx * xp + F.diff(b, 2) * xp**2))


for name, loop in (("any", atom.control(g, pull - om**2)), ("the usual", atom.control(gain))):
    w, back = loop.wander, loop.force({"x": a, "p": b})
    mean = {(2, 0): w["xx"], (0, 2): w["pp"], (1, 1): w["xp"], (0, 0): 1}
    of = lambda F: sum(v * mean[mono] for mono, v in sp.Poly(F, a, b).terms())
    check(f"`wander` stands still with {name} stiffness", *(of(goes(F, back)) for F in (a * a, a * b, b * b)))
    check(f"`energy` adds up with {name} stiffness", loop.energy - (w["pp"] + pp) / 2 / m - m * om**2 * (w["xx"] + xx) / 2,
          *(loop.spread[q] - w[q] - atom.variances[q] for q in w))
s = loop.stiffness
check("the usual stiffness solves s² + 4ω²s = ω²g²", s**2 + 4 * om**2 * s - om**2 * gain**2)
price = sp.factor(1 / (2 * m * (gain**2 - 2 * s)))            # of force², for which this gain will turn out to be the best
assert price.is_positive
# The cost of any force u at all is what this one costs, plus price·(u − this one)², plus something that averages to nothing.
value = price * m * (m * gain * (om**2 + s) * a * a + 2 * s * a * b + gain * b * b / m)
least = value.diff(a, 2) * S * xx**2 / 2 + value.diff(a, b) * S * xx * xp + value.diff(b, 2) * S * xp**2 / 2
cost = b * b / 2 / m + m * om**2 * a * a / 2
check("no force does better at that price", *sp.Poly(cost + price * u * u + goes(value, u) - price * (u - back) ** 2 - least, a, b, u).coeffs())
rest = pp / 2 / m + m * om**2 * xx / 2                        # the energy of what the filter cannot know
check("and `control` costs just that", least + rest - loop.energy - price * of(back**2))
# The energy of the means is (b + mωa)²/2m less ωab, and whatever the force does, ab averages to −m·S·xx²/2, or a² would not stand still.
check("no force at all, dear or cheap, gets below `floor`",
      *sp.Poly(cost + m * om / 2 * goes(a * a, u) - (b + m * om * a) ** 2 / 2 / m - (atom.floor - rest), a, b, u).coeffs())
over = [sp.factor(control.energy - atom.floor) for control in (atom.control(gain), atom.control(g, pull - om**2))]
assert over[0].is_positive and sp.limit(over[0], zeta, sp.oo) == 0
check("`energy` is above `floor`, and tends to it as the gain grows with the usual stiffness")
assert sp.limit(over[1], g, sp.oo) == sp.oo
check("with a stiffness that stays the same it grows without end instead")

# 4. HOW HARD TO LOOK ----------------------------------------------------------------------------------------------------------------------------
# One angle says it all: ħ√(ηk(k + heating))/mω² = sinθ/cos²θ.
c_, s_, mu = sp.symbols("c s mu", positive=True)              # cosθ, sinθ and the purity
on_circle = lambda F: sp.rem(sp.numer(sp.together(F)), c_**2 + s_**2 - 1, s_)
size = hb / (2 * mu)
at = {X: size * c_ / (m * om), Y: size * s_}
check("the settled state in one angle and its purity", on_circle((pp / (m * om) - size * (1 + s_**2) / c_).subs(at)),
      on_circle((atom.floor - om * size * (1 / c_ + s_)).subs(at)), on_circle((hb * eta * strength / mu / (m * om**2) - s_ / c_**2).subs(at)))
th = sp.Symbol("theta", positive=True)
height = 1 / sp.cos(th) + sp.sin(th)
check("without heating the floor is ħω/2√η where the look is gentlest, and higher for every other", height.subs(th, 0) - 1,
      height.diff(th) - (sp.sin(th) / sp.cos(th) ** 2 + sp.cos(th)))     # both terms are positive below a right angle
plain = feedback.oscillator(k, eta, h, om, m, hb)
assert plain.floor.subs({eta: 1, h: 1, om: 1, m: 1, hb: 1}).limit(k, 0) == sp.oo == plain.floor.subs({eta: 1, h: 1, om: 1, m: 1, hb: 1}).limit(k, sp.oo)
check("with heating it is too high at both ends, so there is a best strength")

# 5. THE STEP ------------------------------------------------------------------------------------------------------------------------------------
# The place, the momentum and the area ∫x dt move by ż = Fz + (force + kicks)·e₂. What the code has for any dt is right if it starts right and
# has the right slope in dt.
steps = plain.stepper(dt)
S, kick = 4 * eta * k, hb**2 * K
F = sp.Matrix([[0, 1 / m, 0], [-m * om**2, 0, 0], [1, 0, 0]])
turn = sp.Matrix([[*steps._move[0], 0], [*steps._move[1], 0], [*steps._area, 1]])
push = sp.Matrix(steps._push)
qxx, qpp, qxp, qxy, qpy, qyy = steps._stir
stir = sp.Matrix([[qxx, qxp, qxy], [qxp, qpp, qpy], [qxy, qpy, qyy]])
check("the free motion over a step", *(turn.diff(dt) - F * turn), *(turn.subs(dt, 0) - sp.eye(3)))
check("what a force adds", *(push.diff(dt) - turn[:, 1]), *push.subs(dt, 0))
check("what the kicks add", *(stir.diff(dt) - kick * turn[:, 1] * turn[:, 1].T), *stir.subs(dt, 0))
state = {"x": a, "p": b, "xx": X, "pp": P, "xp": C}
before = sp.Matrix([[X, C, 0], [C, P, 0], [0, 0, 0]])
means, spreads, area, var, along = steps._ahead(state, f)
check("the state before the record is read", *(turn * sp.Matrix([a, b, 0]) + push * f - sp.Matrix([*means, area])),
      *(turn * before * turn.T + stir + sp.diag(0, 0, dt / S) - sp.Matrix([[spreads[0], spreads[2], along[0]], [spreads[2], spreads[1], along[1]], [*along, var]])))
v = sp.symbols("v:6", positive=True)
off = sp.Symbol("off", real=True)
joint = sp.Matrix([[v[0], v[2], v[4]], [v[2], v[1], v[5]], [v[4], v[5], v[3]]])
sharp = joint.inv()                                           # the exponent of a Gaussian for all three, cut at a given area
after = steps._after(((a, b), v[:3], area, v[3], v[4:]), off)
given = sharp[:2, :2].inv()
check("what the record tells", *(given - sp.Matrix([[after["xx"], after["xp"]], [after["xp"], after["pp"]]])),
      *(-given * sharp[:2, 2] * off - sp.Matrix([after["x"] - a, after["p"] - b])))
xi = sp.Symbol("xi", real=True)
drawn = steps.step(state, xi, f)
followed = steps.follow(state, drawn["record"], f)
check("`follow` with the record of `step` gives the state of `step`", *(followed[n] - drawn["state"][n] for n in state))
told = (along[0] / var, along[1] / var)
check("short steps come to the filter of part 1", *(sp.limit((new - old) / dt, dt, 0) - rate[old] for new, old in
      ((spreads[0] - along[0] ** 2 / var, X), (spreads[1] - along[1] ** 2 / var, P), (spreads[2] - along[0] * along[1] / var, C))),
      sp.limit(told[0], dt, 0) - S * X, sp.limit(told[1], dt, 0) - S * C, sp.limit(var / dt, dt, 0) - 1 / S)
for v_ in (R(1, 2), R(1, 7), R(1, 10**6)):
    assert abs(series(v_) / sp.N(v_ - sp.sin(v_), 60) - 1) < 1e-16
check("a − sin a where a is small")

# 6. A CLASSICAL MODE WITH FEEDBACK FROM THE FILTERED POSITION
# Both variables see the same detector noise, with opposite signs in v and z.
band, noise = sp.symbols("B S", positive=True)
moments = feedback.filtered_moments(om, g, band, noise, m)
drift = sp.Matrix([[0, 1, 0], [-om**2 - g*band, 0, g*band], [band, 0, -band]])
drive = sp.Matrix([0, -g*band, band])
xx, xv, xz, vv, vz, zz = (moments[key] for key in ("xx", "xv", "xz", "vv", "vz", "zz"))
cov = sp.Matrix([[xx, xv, xz], [xv, vv, vz], [xz, vz, zz]])
check("stationary covariance under filtered feedback", *(drift*cov + cov*drift.T + noise*drive*drive.T))
check("energy inferred from position and the extra kinetic energy",
      moments["inferred"] - m*om**2*xx, moments["kinetic"] - m*vv/2,
      moments["potential"] - moments["inferred"]/2, moments["total"] - moments["kinetic"] - moments["potential"],
      moments["total"] - (1 + g*band/(2*om**2))*moments["inferred"])
print(f"{passed} statements hold")
