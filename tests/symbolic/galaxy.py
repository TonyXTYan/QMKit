"""The formulas behind demos/parts/galaxy.js and docs/galaxy.md, derived with SymPy: `python3 tests/symbolic/galaxy.py`.

Everything starts from Newton's law, from the equation that each theory puts in its place, or from a density, and nothing is taken from the module. Where a formula of the
module is long enough to be got wrong it is written out here once more, as it stands there, and held against what was derived. That the module computes these formulas is the
business of lean/bridge/compare.py and tests/js/demos/galaxy.test.mjs. It needs SymPy and mpmath and takes about 20 seconds. galaxy.wls beside it does the same in the
Wolfram Language by other routes, and lean/QMKitChecks/Galaxy.lean says what is proved.

Checks whose line ends in "(numbers)" compare numbers. All others hold for every value of the symbols.
"""
import mpmath as mp
import sympy as sp
from sympy import Rational as R, atan, cosh, coth, diff, exp, integrate, limit, log, oo, pi, simplify, sinh, sqrt, symbols

passed = 0


def check(what, *zero):
    """All of these vanish."""
    global passed
    for z in zero:
        z = simplify(z)
        if z != 0:
            z = simplify(z.rewrite(exp))
        if z != 0:
            raise AssertionError(f"{what}: {z} is not 0")
    passed += 1
    print("ok ", what)


def close(what, got, want, within):
    global passed
    if not abs(got - want) <= within:
        raise AssertionError(f"{what}: {got} is not {want}")
    passed += 1
    print("ok ", what, "(numbers)")


r, s, x, u, m, G, M, a, k, t, w = symbols("r s x u m G M a k t w", positive=True)

# 1. CIRCLES AND SHELLS --------------------------------------------------------------------------------------------------------------------------
speed = lambda phi: r * diff(phi, r)                                                     # noqa: E731    v² of an orbit in the potential phi
star = sp.Matrix([r * sp.cos(w * t), r * sp.sin(w * t)])
check("a circle at the speed v = rw is pulled inwards by v²/r", *(diff(star, t, 2) + (r * w)**2 / r * star / r))
check("around a point v² = GM/r", speed(-G * M / r) - G * M / r)
d = symbols("d", positive=True)                                                          # the distance, whose steps are r s du/d
newton = integrate(1 / d * d / (r * s), d) / 2
check("the mean of 1/d over a shell: 1/r outside, 1/s inside", newton.subs(d, r + s) - newton.subs(d, r - s) - 1 / r, newton.subs(d, r + s) - newton.subs(d, s - r) - 1 / s)
massive = integrate(exp(-m * d) / d * d / (r * s), d) / 2
outside = massive.subs(d, r + s) - massive.subs(d, r - s)
inside = massive.subs(d, r + s) - massive.subs(d, s - r)
fading, lean = (1 + m * r) * exp(-m * r), m * r * cosh(m * r) - sinh(m * r)               # as they stand in the module
check("`faded`, a shell within the orbit", speed(-G * M * outside) - G / r * fading * M * sinh(m * s) / (m * s))
check("`faded`, a shell beyond it", speed(-G * M * inside) + G / r * lean * M * exp(-m * s) / (m * s))
field = -G * M * exp(-m * r) / r
check("the potential of a point solves (∇² − 1/λ²)Φ = 0", diff(r**2 * diff(field, r), r) / r**2 - m**2 * field)
check("λ without end gives Newton's back, and off by (r/λ)²/2 before", limit(fading, m, 0) - 1, sp.series(fading, m, 0, 3).removeO() - (1 - (m * r)**2 / 2))
check("the series that stand for sinh x/x and x cosh x − sinh x at small x", sp.series(sinh(x) / x, x, 0, 4).removeO() - (1 + x**2 / 6),
      sp.series(x * cosh(x) - sinh(x), x, 0, 9).removeO() - sp.expand(x**3 / 3 * (1 + x**2 / 10 + x**4 / 280)))

# 2. HALOS ---------------------------------------------------------------------------------------------------------------------------------------
cusp = log(1 + x) - x / (1 + x)
check("`cusp` is the mass of the usual halo", integrate(x**2 / (x * (1 + x)**2), (x, 0, x)) - cusp)
check("and its series at small x", sp.series(cusp, x, 0, 5).removeO() - sp.expand(x**2 * (R(1, 2) - R(2, 3) * x + R(3, 4) * x**2)))
top = mp.findroot(lambda y: mp.diff(lambda z: (mp.log(1 + z) - z / (1 + z)) / z, y), 2)
close("its orbits are fastest at 2.163 r_s", top, 2.163, 1e-3)
lump = integrate(u**2 / (1 + u**2)**8, (u, 0, u))
part = atan(u)
for n in range(2, 9):                                                                     # the loop of `lump`
    before, part = part, u / (1 + u**2)**(n - 1) / (2 * (n - 1)) + R(2 * n - 3, 2 * (n - 1)) * part
check("`lump` is the mass of the wave's core", before - part - lump)
check("and its series", sp.series(before - part, u, 0, 9).removeO() - (u**3 / 3 - R(8, 5) * u**5 + R(36, 7) * u**7))
close("the density of that core is a half at r_c", 1 / (1 + 0.091)**8, 0.5, 0.002)
sig, rho = symbols("sigma rho", positive=True)
flat = sig**2 / (2 * pi * G * r**2)
check("a halo with one warmth and ρ = σ²/2πGr² holds itself up, and every orbit in it has v² = 2σ²",
      diff(flat * sig**2, r) + flat * G * integrate(4 * pi * s**2 * flat.subs(r, s), (s, 0, r)) / r**2, G * integrate(4 * pi * s**2 * flat.subs(r, s), (s, 0, r)) / r - 2 * sig**2)
H = symbols("H", positive=True)
crit = 3 * H**2 / (8 * pi * G)
check("200 times the critical density inside r₂₀₀ is GM = 100 H²r³", G * R(4, 3) * pi * r**3 * 200 * crit - 100 * H**2 * r**3)

# 3. A SCALAR FIELD ------------------------------------------------------------------------------------------------------------------------------
# A light field f with ∇²f = 4πGα(ρ of what is not hidden), and no slope at the edge r_s of the hidden part. It pulls with f'.
al, rs, C = symbols("alpha r_s C", positive=True)
for name, density in (("4πρ r² = C", C / (4 * pi * r**2)), ("an even density", C)):
    mass = lambda q: integrate(4 * pi * s**2 * density.subs(r, s), (s, 0, q))            # noqa: E731, B023
    slope = integrate(4 * pi * G * al * s**2 * density.subs(r, s), (s, rs, r)) / r**2
    check(f"`boost`, for {name}", G * mass(r) / r**2 + slope - G * mass(r) / r**2 * (1 + al * (1 - mass(rs) / mass(r))))

# 4. ONE MORE DIMENSION --------------------------------------------------------------------------------------------------------------------------
Rad, y = symbols("R y", positive=True)
circle = G * M / r * sinh(r / Rad) / (cosh(r / Rad) - sp.cos(y / Rad))                    # the potential, y along the circle
check("a point's potential in space and a circle solves the Laplace equation in all four directions", diff(r**2 * diff(circle, r), r) / r**2 + diff(circle, y, 2))
check("far away it is Newton's, GM/r, and on the spot, y = 0, GM/r coth(r/2R)", limit(circle.subs(r, 1 / x) / (G * M * x), x, 0) - 1,
      circle.subs(y, 0) - G * M / r * coth(r / (2 * Rad)))
near = sp.series(circle.subs({r: x * sp.cos(k), y: x * sp.sin(k)}).subs(Rad, 1), x, 0, 0).removeO()
check("and close to it it falls as in four dimensions, 2GMR/(r² + y²)", sp.expand(near).coeff(x, -2) - 2 * G * M)
check("`rolled`", speed(-circle.subs(y, 0)) / (G * M / r) - (coth(r / (2 * Rad)) + r / (2 * Rad) / sinh(r / (2 * Rad))**2))
close("the same from the waves around the circle, 1 + 2Σe^(−nx)", 1 + 2 * mp.nsum(lambda n: mp.exp(-n * mp.mpf("0.7")), [1, mp.inf]), mp.coth(0.35), 1e-14)
close("and from the images of the point, Σ 2R/((r² + (2πnR)²)) = coth(r/2R)/r", mp.nsum(lambda n: 2 / (mp.mpf("0.49") + (2 * mp.pi * n)**2), [-mp.inf, mp.inf]), mp.coth(0.35) / 0.7, 1e-9)

# 5. MOND ----------------------------------------------------------------------------------------------------------------------------------------
g, a0 = symbols("g a_0", positive=True)
mond = lambda g: g / (1 - exp(-sqrt(g / a0)))                                             # noqa: E731
check("far above a₀ it is Newton's, far below √(g a₀)", limit(mond(1 / x) * x, x, 0) - 1, limit(mond(a0 * x**2) / (a0 * x), x, 0) - 1)
check("so far out v⁴ = GMa₀", limit((r * mond(G * M / r**2)).subs(r, 1 / x), x, 0)**2 - G * M * a0)
close("and a₀ is 3703 (km/s)²/kpc", 1.2e-10 * 3.0856775814913673e19 / 1e6, 3702.8, 0.1)

# 6. A DISC AS IF IT WERE SHELLS -----------------------------------------------------------------------------------------------------------------
# Freeman's disc, Σ = e^(−R): with 2πG = 1 its orbits have v² = 2y²(I₀K₀ − I₁K₁) at y = R/2. A disc whose wave k pulls as 1 pulls as k/√(k² + 1/λ²) if gravity fades.
disc = lambda q: 2 * (q / 2)**2 * (mp.besseli(0, q / 2) * mp.besselk(0, q / 2) - mp.besseli(1, q / 2) * mp.besselk(1, q / 2))     # noqa: E731
waves = lambda q, mu: q * mp.quad(lambda k: k * mp.besselj(1, k * q) * (k / mp.sqrt(k * k + mu * mu)) / (1 + k * k)**1.5, mp.linspace(0, 40, 41))     # noqa: E731
mp.mp.dps = 12
close("v² of the exponential disc from its waves is Freeman's formula", waves(2.2, 0), disc(2.2), 3e-4)


def shells(q, mu, steps=300, far=60.0):
    """`faded` of the module, for the mass r v²/G that would have the disc's curve if it were in shells."""
    mass = lambda q: q * disc(q)                                                          # noqa: E731
    def over(lo, hi, weight):
        ratio, total, was = (hi / lo)**(1 / steps), 0, mass(lo)
        for n in range(1, steps + 1):
            now = mass(lo * ratio**n)
            total += (now - was) * weight(lo * ratio**(n - 0.5) * mu)
            was = now
        return total
    z = q * mu
    return ((1 + z) * mp.exp(-z) * (mass(q / 1000) + over(q / 1000, q, lambda v: mp.sinh(v) / v)) - (z * mp.cosh(z) - mp.sinh(z)) * over(q, far, lambda v: mp.exp(-v) / v)) / q


peak = mp.sqrt(disc(2.15))
for reach, most in ((3, 0.04), (10, 0.006)):
    worst = max(abs(mp.sqrt(shells(q, 1 / reach)) - mp.sqrt(waves(q, 1 / mp.mpf(reach)))) / peak for q in (1.0, 3.0, 8.0))
    close(f"for λ of {reach} disc lengths, shells are off by less than {most:.1%} of the highest speed", worst, 0, most)

print(f"{passed} checks passed")
