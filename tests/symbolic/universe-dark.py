"""The formulas behind gravity and clumping matter in the lab of universes, derived with SymPy: docs/universe.md quotes them, demos/parts/universe-dark.js and clumping.js use them.

    python3 tests/symbolic/universe-dark.py

Gravity: that Einstein's action is that of a massless field with two states, how it pulls, what a mass changes, and how many copies of the graviton extra dimensions bring.
Matter: how faint ripples grow while light still weighs as much as matter does. Each step says what was compared.
"""

import math

import sympy as sp

done = 0


def same(what, a, b=0):
    global done
    assert sp.simplify(sp.sympify(a) - sp.sympify(b)) == 0, f"{what}: {a} is not {b}"
    done += 1
    print(f"  {what}")


G, M, m, k = sp.symbols("G M m k", positive=True)
kappa = sp.sqrt(32 * sp.pi * G)  # g = eta + kappa h, so that half of it is sqrt(8 pi G)
eta = sp.diag(1, -1, -1, -1)
four = range(4)

# --- Einstein's action for a faint wave ------------------------------------------------------------------------------------------
print("Einstein's action")
t, x, y, z, e = sp.symbols("t x y z epsilon")
X = (t, x, y, z)
f = sp.Function("f")(t, z)
g = eta + e * sp.diag(0, f, -f, 0)  # a wave along z that stretches x and squeezes y
up = g.inv()
gamma = [[[sum(up[a, d] * (sp.diff(g[d, b], X[c]) + sp.diff(g[d, c], X[b]) - sp.diff(g[b, c], X[d])) for d in four) / 2 for c in four] for b in four] for a in four]
ricci = lambda b, c: sum(sp.diff(gamma[a][b][c], X[a]) - sp.diff(gamma[a][b][a], X[c]) + sum(gamma[a][a][d] * gamma[d][b][c] - gamma[a][c][d] * gamma[d][b][a] for d in four) for a in four)
scalar = sum(up[b, c] * ricci(b, c) for b in four for c in four)  # with the signs of Landau and Lifshitz
second = sp.series(sp.sqrt(-g.det()) * scalar, e, 0, 3).removeO().coeff(e, 2)


def euler(lagrangian, u):
    """What has to be 0 for the action to stand still, with second derivatives."""
    out = sp.diff(lagrangian, u)
    for a in (t, z):
        out -= sp.diff(sp.diff(lagrangian, sp.diff(u, a)), a)
    for a, b in ((t, t), (z, z)):
        out += sp.diff(sp.diff(lagrangian, sp.diff(u, a, b)), a, b)
    return sp.simplify(out)


of_einstein = euler(sp.expand(-second * kappa**2 / (16 * sp.pi * G)), f)
of_wave = euler(sp.diff(f, t) ** 2 - sp.diff(f, z) ** 2, f)  # 1/2 dh dh with h_xx = -h_yy = f
same("-R/16 pi G is 1/2 (dh)^2 for g = eta + sqrt(32 pi G) h, with the right sign", of_einstein, of_wave)

# --- all of its ten parts ---------------------------------------------------------------------------------------------------------
print("The graviton")
names = {(a, b): sp.Symbol(f"h{a}{b}") for a in four for b in four if a <= b}
low = sp.Matrix(4, 4, lambda a, b: names[min(a, b), max(a, b)])
high = eta * low * eta
trace = (eta * low).trace()


def quadratic(q, mass=0):
    """1/2 dh dh - 1/2 dh dh (traces) - ... with every derivative as the wave's own vector q, the index up."""
    ql = eta * sp.Matrix(q)
    q2 = (sp.Matrix(q).T * ql)[0]
    both = sum(low[a, b] * high[a, b] for a in four for b in four)
    into = [sum(ql[a] * high[a, b] for a in four) for b in four]  # q_a h^{ab}
    square = sum(into[b] * eta[b, b] * into[b] for b in four)
    twice = sum(into[b] * ql[b] for b in four)
    return sp.expand(q2 * both / 2 - q2 * trace**2 / 2 - square + twice * trace - mass**2 * (both - trace**2) / 2)


parts = list(names.values())
q = sp.symbols("q0:4")
v = sp.symbols("v0:4")
turned = {names[a, b]: names[a, b] + (eta * sp.Matrix(q))[a] * v[b] + (eta * sp.Matrix(q))[b] * v[a] for (a, b) in names}
free = quadratic(q)
same("it stays the same when coordinates change", sp.expand(free.subs(turned, simultaneous=True) - free))


def states(q, mass):
    """The waves that solve the equations at this q, without those that are only other coordinates."""
    matrix = sp.hessian(quadratic(q, mass), parts)
    count = len(parts) - matrix.rank()
    if mass == 0:
        ql = eta * sp.Matrix(q)
        pure = sp.Matrix([[ql[a] * (1 if b == c else 0) + ql[b] * (1 if a == c else 0) for (a, b) in names] for c in four])
        count -= pure.rank()
    return count


same("without a mass it has 2 states", states((1, 0, 0, 1), 0), 2)
same("with a mass it has 5", states((1, 0, 0, 0), 1), 5)


def pull(mass):
    """kappa/2 times h_00 and h_xx around a mass M at rest, for a wave of the length 2 pi/k."""
    equations = [sp.diff(quadratic((0, 0, 0, k), mass), names[a, b]) - (kappa / 2 * M if (a, b) == (0, 0) else 0) for (a, b) in names]
    found = sp.solve(equations, parts, dict=True)[0]
    return [sp.simplify(kappa / 2 * found[names[a, a]].subs({p: 0 for p in parts})) for a in (0, 1)]


still, bent = pull(0)
same("a mass at rest pulls as Newton says: -4 pi G M/k^2 is -G M/r", still, -4 * sp.pi * G * M / k**2)
same("space is bent as much as time, so light turns by twice Newton's angle", bent, still)
heavy, slanted = pull(m)
same("a graviton with a mass pulls 4/3 as hard, up to 1/m", heavy, -sp.Rational(4, 3) * 4 * sp.pi * G * M / (k**2 + m**2))
ratio = sp.simplify((sp.limit(heavy, m, 0) + sp.limit(slanted, m, 0)) / sp.limit(heavy, m, 0) / 2)
same("and light turns by 3/4 as much for the same pull, however small the mass", ratio, sp.Rational(3, 4))

# --- extra dimensions --------------------------------------------------------------------------------------------------------------
print("Extra dimensions")
for n in range(2, 7):
    ball = sp.pi ** sp.Rational(n, 2) / sp.gamma(sp.Rational(n, 2) + 1)
    radius = {2: 60, 3: 20, 4: 9, 5: 6, 6: 4.5}[n]
    # copies of the graviton with |k|/R < E, one for each point with whole coordinates
    counts = {0: 1}
    for _ in range(n):
        more = {}
        for r2, c in counts.items():
            for i in range(-int(radius), int(radius) + 1):
                if r2 + i * i <= radius**2:
                    more[r2 + i * i] = more.get(r2 + i * i, 0) + c
        counts = more
    assert abs(sum(counts.values()) / (float(ball) * radius**n) - 1) < 0.12, n
    done += 1
    print(f"  {n} of them: {sum(counts.values())} copies up to {radius}/R, and {float(ball) * radius**n:.0f} from the volume of a ball")

# --- how ripples grow ----------------------------------------------------------------------------------------------------------------
print("Ripples")
a = sp.Symbol("a", positive=True)
s = sp.Symbol("s", positive=True)  # a in units of its size when light and matter weighed the same
hubble2 = (1 + s) / s**4  # (H/H_eq)^2 times 2, and half of that for the pull
delta = 1 + sp.Rational(3, 2) * s
ln = lambda u: s * sp.diff(u, s)
drag = 2 + ln(sp.log(hubble2)) / 2
same("1 + 3s/2 is how dark matter grows while there is light", ln(ln(delta)) + drag * ln(delta) - sp.Rational(3, 2) * (s**-3 / hubble2) * delta)
# A flat universe with matter alone: one kind that is free to move and one that isn't.
share, p = sp.symbols("share p", positive=True)
roots = sp.solve(p**2 + p / 2 - sp.Rational(3, 2) * share, p)
same("if only a share of matter can move, it grows as a^p with p below 1", [r for r in roots if r.subs(share, 1) == 1][0], (sp.sqrt(1 + 24 * share) - 1) / 4)

assert math.isclose(float(((1.92e-32**2) * 1.22089e19 / math.sqrt(8 * math.pi)) ** (1 / 3)), 9.65e-16, rel_tol=1e-3)  # where a massive graviton's theory ends, in GeV
done += 1
print(f"{done} checks passed")
