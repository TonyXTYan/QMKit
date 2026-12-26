"""The formulas behind gravity and clumping matter in the lab of universes, derived with SymPy: docs/universe.md quotes them, demos/parts/universe-dark.js and clumping.js use them.

    python3 tests/symbolic/universe-dark.py

Gravity: that Einstein's action is that of a massless field with two states, how it pulls, what a mass or a scalar field changes, how many copies of the graviton extra dimensions bring and where
gravity then gets strong, up to which energy a graviton with a mass can go, and MOND's law. Dark matter: what is neutral, that it tips nothing, and the mass of an axion. Matter: how faint ripples
grow from Newton's law on, how old the universe is, sound, and the sums on the mesh. Each step says what was compared. universe-dark.wls does most of it once more in the Wolfram Language, and
lean/QMKitChecks/ has the proofs: Gravitons, PlanckLine, DarkMatter and Clumping.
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

same("what has no trace, such as light, is pulled alike with a mass and without, but for the reach", (heavy + slanted) * (k**2 + m**2), (still + bent) * k**2)

# --- a scalar field besides --------------------------------------------------------------------------------------------------------
print("Brans and Dicke")
hs = {(a, b): sp.Function(f"H{a}{b}")(t, z) for a in four for b in four if a <= b}
wave = sp.Matrix(4, 4, lambda a, b: hs[min(a, b), max(a, b)])


def curved(h):
    """R to first order in a faint h with its indices down, with the signs of Landau and Lifshitz."""
    christoffel = lambda a, b, c: eta[a, a] * (sp.diff(h[a, b], X[c]) + sp.diff(h[a, c], X[b]) - sp.diff(h[b, c], X[a])) / 2
    return sum(eta[b, b] * sum(sp.diff(christoffel(a, b, b), X[a]) - sp.diff(christoffel(a, b, a), X[b]) for a in four) for b in four)


spread = sum(eta[a, a] * eta[b, b] * sp.diff(wave[a, b], X[a], X[b]) for a in four for b in four)
box = lambda u: sum(eta[a, a] * sp.diff(u, X[a], 2) for a in four)
same("R of a faint wave is d_a d_b h^ab less the box of its trace", curved(wave) - spread + box(sum(eta[a, a] * wave[a, a] for a in four)))
# So with sigma = (1 + s)/G the action has -(2/kappa) s R besides, as q_a q_b h^ab - q^2 h with a plus sign, and (omega/16 pi G)(ds)^2.
omega, sig = sp.symbols("omega s", positive=True)


def scalar_pull(source, q):
    """h_00 and h_xx, times kappa/2, and s, around what has T^00 and T^zz as in `source`."""
    ql = eta * sp.Matrix(q)
    q2 = (sp.Matrix(q).T * ql)[0]
    qhq = sum(ql[a] * high[a, b] * ql[b] for a in four for b in four)
    action = quadratic(q) + 2 / kappa * sig * (qhq - q2 * trace) + 2 * omega / kappa**2 * q2 * sig**2 - kappa / 2 * sum(source.get(ab, 0) * p for ab, p in names.items())
    found = sp.solve([sp.diff(action, u) for u in [*parts, sig]], [*parts, sig], dict=True)[0]
    free_parts = {p: 0 for p in parts}
    return [sp.simplify(kappa / 2 * found[names[a, a]].subs(free_parts)) for a in (0, 1)]


at_rest, across = scalar_pull({(0, 0): M}, (0, 0, 0, k))
same("at rest the pull is 1 + 1/(2w + 3) times as strong", at_rest / still, 1 + 1 / (2 * omega + 3))
same("and what has no trace is pulled as by the gravitons alone", at_rest + across, still + bent)
same("so with the measured G the line of gravity is above Einstein's by that factor", (1 / (G * k**2)) / (1 / (G * (at_rest / still) * k**2)), (2 * omega + 4) / (2 * omega + 3))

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

n, R, D, E = sp.symbols("n R M_D E", positive=True)
reduced2 = R**n * D ** (n + 2)
same("the action in 4 + n dimensions, over circles as long as 2 pi R, is Einstein's in four", (2 * sp.pi * R) ** n * (2 * sp.pi) ** -n * D ** (n + 2) / 2, reduced2 / 2)
where = []
for d in range(2, 7):
    ball = float(sp.pi ** sp.Rational(d, 2) / sp.gamma(sp.Rational(d, 2) + 1))
    where.append((8 * math.pi / ball) ** (1 / (d + 2)))  # where V (E/M_D)^(n+2)/8 pi is 1
assert [round(v, 2) for v in where] == [1.68, 1.43, 1.31, 1.25, 1.22]
done += 1
print("  gravity is as strong as can be at", ", ".join(f"{v:.2f}" for v in where), "M_D for 2 to 6 of them")
wide = (1.22089e19**2 / (8 * math.pi) / 11200.0**4) ** 0.5 * 1.973269804e-16
assert abs(wide - 3.8e-6) < 0.05e-6
done += 1
print(f"  two of them with M_D = 11.2 TeV have the radius {wide * 1e6:.2f} micrometres")

# --- how far a massive graviton's theory goes, and how its pull falls off ----------------------------------------------------------
print("A graviton with a mass")
r = sp.Symbol("r", positive=True)
shape = sp.exp(-m * r) / r
same("e^(-mr)/r is a wave that rests, with that mass", sp.diff(r**2 * sp.diff(shape, r), r) / r**2, m**2 * shape)
same("and it is 4 pi/(k^2 + m^2) as waves", sp.integrate(4 * sp.pi * sp.exp(-m * r) * sp.sin(k * r) / k, (r, 0, sp.oo), conds="none"), 4 * sp.pi / (k**2 + m**2))
P = sp.Symbol("P", positive=True)  # Planck's reduced mass
for c in range(5):
    for a_, b_ in ((1, 0), (0, 2)):
        size = P**2 * m**2 * (E / P) ** a_ * (E**2 / (P * m)) ** b_ * (E**3 / (P * m**2)) ** c / E**4
        assert sp.simplify(size.subs(E, (m**2 * P) ** sp.Rational(1, 3)) - 1) == 0
done += 1
print("  terms with one h or two A beside scalars get as large as the free waves at (m^2 M)^(1/3)")
assert math.isclose(float(((1.92e-32**2) * 1.22089e19 / math.sqrt(8 * math.pi)) ** (1 / 3)), 9.65e-16, rel_tol=1e-3)  # in GeV
done += 1

# --- MOND ---------------------------------------------------------------------------------------------------------------------------
print("MOND")
a0, y = sp.symbols("a_0 y", positive=True)
phi = sp.Function("phi")(r)
for name, F, law in (("Newton's law", lambda y: y, lambda g: g), ("g^2/a0 = g_N where gravity is weak", lambda y: sp.Rational(2, 3) * y ** sp.Rational(3, 2), lambda g: g**2 / a0)):
    slope = sp.Symbol("g", positive=True)
    density = -(a0**2) / (8 * sp.pi * G) * F(slope**2 / a0**2)
    # the equation for a mass M in the middle: 4 pi r^2 d(density)/dg + M = 0, by Gauss
    pulled = sp.simplify(-4 * sp.pi * r**2 * sp.diff(density, slope))
    same(f"around a round mass its Lagrangian gives {name}", pulled, r**2 * law(slope) / G)
speed = sp.solve(sp.Eq(r**2 * (y / r) ** 2 / a0 / G, M), y)[0]  # y = v^2 = r g
same("and v^4 = G M a0", speed**2, G * M * a0)

# --- dark matter --------------------------------------------------------------------------------------------------------------------
print("Dark matter")
half = sp.Rational(1, 2)
hyper = sp.Symbol("Y")
# [colour states, weak states, sign of the cube, T of colour, T of the weak force, Y] for each left-handed field
KINDS = {
    "triplet": [(1, 3, 0, 0, 2, 0)], "doublet": [(1, 2, 0, 0, half, half), (1, 2, 0, 0, half, -half)], "sterile": [(1, 1, 0, 0, 0, 0)],
    "axion": [(3, 1, 1, half, 0, -hyper), (3, 1, -1, half, 0, hyper)],
}
for name, fields in KINDS.items():
    sums = [sum(f) for f in zip(*[(c * w, cube * w, t3 * Y * w, t2 * Y * c, Y**3 * c * w, Y * c * w) for c, w, cube, t3, t2, Y in fields])]
    assert all(sp.simplify(v) == 0 for v in sums[1:]), name
done += 1
print("  none of them tips a scale: three gluons, two and Y, two W and Y, three Y, gravity")
for states_ in range(1, 7):
    for six in range(-18, 19):
        Y = sp.Rational(six, 6)
        top = sp.Rational(states_ - 1, 2)
        zero = [top - j for j in range(states_) if top - j + Y == 0]
        assert bool(zero) == (abs(Y) <= top and (top + Y).is_integer)
        assert all((T3 == 0) == (Y == 0) for T3 in zero)
done += 1
print("  one state has no electric charge if |Y| <= T and T + Y is whole, and it feels the Z if Y is not 0")
up_, down_, theta, tilt_, fa, mpi, fpi = sp.symbols("m_u m_d theta phi f_a m_pi f_pi", positive=True)
energy = -(up_ * sp.cos(tilt_ - theta / 2) + down_ * sp.cos(tilt_ + theta / 2))
least = -sp.sqrt(up_**2 + down_**2 + 2 * up_ * down_ * sp.cos(theta))
place = sp.atan((up_ - down_) / (up_ + down_) * sp.tan(theta / 2))
same("the pion rests where the energy stands still (with numbers)", sp.simplify(sp.diff(energy, tilt_).subs(tilt_, place).subs({up_: 2, down_: 5, theta: sp.Rational(7, 5)}).evalf(30).round(20)))
assert abs(float((energy.subs(tilt_, place) - least).subs({up_: 2, down_: 5, theta: 1.4}))) < 1e-12
settled = -sp.sqrt(1 - 4 * up_ * down_ / (up_ + down_) ** 2 * sp.sin(theta / 2) ** 2)
same("which leaves -(m_u + m_d) sqrt(1 - 4 m_u m_d/(m_u + m_d)^2 sin^2(theta/2))", sp.expand_trig(sp.expand((least**2 - ((up_ + down_) * settled) ** 2).rewrite(sp.cos))).subs(theta, 2 * theta).simplify())
a_ = sp.Symbol("a")
mass2 = sp.diff(mpi**2 * fpi**2 * settled.subs(theta, a_ / fa), a_, 2).subs(a_, 0)
same("the axion's mass is sqrt(m_u m_d)/(m_u + m_d) m_pi f_pi/f_a", mass2, up_ * down_ / (up_ + down_) ** 2 * (mpi * fpi / fa) ** 2)
lead = math.sqrt(0.47) / 1.47 * 0.13498 * 0.0921 / 1e12  # GeV, with m_u/m_d = 0.47 and f_pi = 92.1 MeV
assert abs(lead / 5.7e-15 - 1) < 0.03
done += 1
print(f"  that is {lead * 1e15:.2f} micro-eV for 10^12 GeV, and 5.70 with the next order, which is from the literature")
strong = 91.1879 * math.exp(-2 * math.pi * 7 / (11 - 2 / 3))
assert 0.5 < strong < 3
done += 1
print(f"  the dark force of its own gets strong near {strong:.1f} GeV, so its protons weigh about what ours do")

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

# From Newton's law: matter that keeps its mass, falls, and pulls. x moves along with the universe, u is the speed besides that.
T, x_, w_ = sp.symbols("t x q", positive=True)
size, small = sp.Function("a")(T), sp.Symbol("e")
rho0 = sp.Symbol("rho", positive=True)
H = sp.diff(size, T) / size
d, u, p_ = (sp.Function(name)(T) for name in ("d", "u", "p"))
wave_ = sp.exp(sp.I * w_ * x_)
rho = rho0 / size**3 * (1 + small * d * wave_)
vel = small * u * wave_
keep = sp.expand(sp.diff(rho, T) + 3 * H * rho + sp.diff(rho * vel, x_) / size).coeff(small, 1) / wave_ / (rho0 / size**3)
fall = sp.expand(sp.diff(vel, T) + H * vel + small * sp.diff(p_ * wave_, x_) / size).coeff(small, 1) / wave_
found_u = sp.solve(keep, u)[0]
found_p = -4 * sp.pi * G * rho0 / size**3 * d * size**2 / w_**2
of_newton = fall.subs(p_, found_p).subs(u, found_u).doit() * w_ / size / sp.I
same("faint ripples of matter obey d'' + 2H d' = 4 pi G rho d", of_newton, sp.diff(d, T, 2) + 2 * H * sp.diff(d, T) - 4 * sp.pi * G * rho0 / size**3 * d)
light, matter, empty = sp.symbols("l m_ e_", positive=True)
A = sp.Symbol("A", positive=True)
square = light / A**4 + matter / A**3 + empty
same("the brake in ln a is that of the code", 2 + A * sp.diff(sp.log(square), A) / 2, 2 + (-4 * light / A**4 - 3 * matter / A**3) / (2 * square))
years = lambda A: 2 / (3 * sp.sqrt(empty)) * sp.asinh(sp.sqrt(empty / matter * A**3))
same("the age with matter and empty space is 2/(3 sqrt e) arsinh sqrt(e a^3/m)", sp.diff(years(A), A) ** 2, 1 / (A**2 * square.subs(light, 0)))


def sum_up(f, a, b, n=4000):
    """Simpson's rule."""
    h = (b - a) / n
    return h / 3 * sum((1 if i in (0, n) else 4 if i % 2 else 2) * f(a + i * h) for i in range(n + 1))


hub, om, ob, ol = 0.6736, 0.3153, 0.0493, 4.184e-5 / 0.6736**2
gyr = 977.792 / (100 * hub)
rate_ = lambda A, om=om: math.sqrt(ol / A**4 + om / A**3 + 1 - om - ol)
age = lambda A: sum_up(lambda s: 2 * s / (s * s * rate_(s * s)) if s else 0, 0, math.sqrt(A)) * gyr
plain = float(years(1).subs({matter: om, empty: 1 - om})) * gyr
assert abs(age(1) - 13.79) < 0.01 and abs(plain - age(1)) < 0.02 and abs(age(1 / 1090.8) * 1e6 - 372) < 3
done += 1
print(f"  today the universe is {age(1):.2f} billion years old, and {plain:.2f} without its light; atoms formed after {age(1 / 1090.8) * 1e6:.0f} 000 years")
photons = math.pi**2 / 15 * (8.617333e-5 * 2.7255) ** 4 / (1.973270e-7) ** 3  # eV/m^3
critical = 3 * (100e3 / 3.0856776e22) ** 2 / (8 * math.pi * 6.6743e-11) * 299792458**2 / 1.602177e-19  # eV/m^3 for h = 1
assert abs(photons / critical * (1 + 3.046 * 7 / 8 * (4 / 11) ** (4 / 3)) / 4.184e-5 - 1) < 1e-3
done += 1
print("  the share of light with neutrinos is that of 2.7255 K")

print("Sound before there were atoms")
heavy_ = 31.5e3 * ob * hub**2 * (2.7255 / 2.7) ** -4
assert abs(heavy_ / (3 * ob * hub**2 / (4 * photons / critical)) - 1) < 3e-3
done += 1
print("  R = 3 rho_gas/4 rho_light is the fit's 31500 w (T/2.7 K)^-4 a")
q, load, same_ = sp.symbols("q load a_eq", positive=True)
reach = 2 / sp.sqrt(3 * load) * sp.log(sp.sqrt(1 + load * A) + sp.sqrt(load * (A + same_)))
same("how far sound gets: its closed form without empty space", sp.simplify(sp.diff(reach, A) ** 2 * (3 * (1 + load * A)) * (A + same_)), 1)
free_ = 1 / 1090.8
closed = lambda A: 2 / math.sqrt(3 * heavy_) * math.log(math.sqrt(1 + heavy_ * A) + math.sqrt(heavy_ * (A + ol / ob)))
far = (closed(free_) - closed(0)) / math.sqrt(ob) * 2997.92458 / hub  # with gas alone, in Mpc
steps = sum(free_ / 200 / ((v := free_ * (i + 0.5) / 200) ** 2 * rate_(v, ob) * math.sqrt(3 * (1 + heavy_ * v))) for i in range(200)) * 2997.92458 / hub
assert abs(steps / far - 1) < 1e-4
done += 1
print(f"  without dark matter that is {far:.0f} Mpc, and the code's 200 steps give the same to a ten-thousandth")

print("The mesh")
v_ = sp.Symbol("v", positive=True)
same("the mean of a wave over a ball is 3(sin x - x cos x)/x^3", sp.integrate(3 * v_ * sp.sin(q * v_) / q, (v_, 0, 1)), 3 * (sp.sin(q) - q * sp.cos(q)) / q**3)
same("spreading over two points makes a wave smaller by (sin q/q)^2", sp.integrate(2 * (1 - v_) * sp.cos(2 * q * v_), (v_, 0, 1)), (sp.sin(q) / q) ** 2)
psi = sp.Function("psi")(x_)
way, C_ = sp.symbols("D C")
same("sheets are pushed by C D psi, however large that is, as long as they keep their order", (1 + way * sp.diff(psi, x_)) * C_ * (1 / (1 + way * sp.diff(psi, x_)) - 1), -C_ * way * sp.diff(psi, x_))
N, strength = sp.symbols("N Delta2", positive=True)
same("a wave of the size N sqrt(2 pi D2)/q in a flat box has the strength D2 for each unit of ln q", q**2 / (2 * sp.pi) * N**2 * (N * sp.sqrt(2 * sp.pi * strength) / q) ** 2 / N**4, strength)

print(f"{done} checks passed")
