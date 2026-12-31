"""What docs/polarisers.md states, derived with SymPy from the electric field alone: `python3 tests/symbolic/polarisers.py`.

Nothing is taken from the lab. The field is Re(J exp(i(kx - wt))) with J = (Ex, Ey), Ex along the horizontal and Ey along the vertical. An angle is anticlockwise
from the horizontal for someone who faces the light.
"""
import sympy as sp
from sympy import I, Matrix, Rational as R, cos, exp, pi, sin, sqrt

passed = 0


def flat(e):
    """Written out in cosines and at most one sine of each angle, where what is zero has no terms left. Simplifying long sums of them can take SymPy hours, by the order that its sets happen to have."""
    square = lambda t: t.is_Pow and t.base.func is sin and t.exp.is_Integer and t.exp > 1
    return sp.expand(sp.expand(e).replace(square, lambda t: (1 - cos(t.base.args[0])**2)**(t.exp // 2) * t.base**(t.exp % 2)))


def check(what, *zero):
    global passed
    for z in zero:
        for e in (z if isinstance(z, sp.MatrixBase) else [z]):
            got = sp.simplify(flat(sp.expand_trig(sp.expand(e.rewrite(cos) if hasattr(e, "rewrite") else e, complex=True))))
            if got != 0:
                raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


a, b, u, v, th, ph, de, wt = sp.symbols("a b u v theta phi delta wt", real=True)
p, q = sp.symbols("p q", positive=True)
J = Matrix([a + I * b, u + I * v])
axis = lambda t: Matrix([cos(t), sin(t)])


def power(j):
    return sp.expand(sum(sp.expand(z * sp.conjugate(z)) for z in j))


def behind(e, j):
    """The power that a perfect filter for the state e lets through."""
    return power(e * (e.H * j)[0])


left, right = Matrix([1, I]) / sqrt(2), Matrix([1, -I]) / sqrt(2)


def stokes(j):
    """As a laboratory measures them, with six filters."""
    return Matrix([power(j), behind(axis(0), j) - behind(axis(pi / 2), j), behind(axis(pi / 4), j) - behind(axis(3 * pi / 4), j), behind(left, j) - behind(right, j)])


S = stokes(J)
check("S1 = |Ex|^2 - |Ey|^2 and S2 + iS3 = 2 Ex* Ey", S[1] - (a**2 + b**2 - u**2 - v**2), S[2] + I * S[3] - 2 * sp.conjugate(J[0]) * J[1])
check("polarised light is on the sphere", S[0]**2 - S[1]**2 - S[2]**2 - S[3]**2)
check("light at phi has S1 + iS2 = exp(2i phi)", stokes(axis(ph)) - Matrix([1, cos(2 * ph), sin(2 * ph), 0]))

# Filters.
n = Matrix([cos(2 * th), sin(2 * th), 0])
real = sqrt(p) * axis(th) * axis(th).T + sqrt(q) * axis(th + pi / 2) * axis(th + pi / 2).T
out, P = stokes(real * J), Matrix(S[1:])
along = n.dot(P)
check("a filter: S0, the part along n, and the part across it",
      out[0] - ((p + q) * S[0] + (p - q) * along) / 2,
      Matrix(out[1:]) - n * ((p - q) * S[0] + (p + q) * along) / 2 - sqrt(p * q) * (P - n * along))
check("Malus: a perfect filter lets cos^2 through", behind(axis(th), axis(ph)) - cos(th - ph)**2)
half = lambda f: sp.integrate(f, (ph, 0, pi)) / pi
check("and half of light of all directions", half(cos(th - ph)**2) - R(1, 2))
rowof = lambda *angles: sp.prod([cos(y - x)**2 for x, y in zip(angles, angles[1:])]) / 2
check("three filters let sin^2(2 theta)/8 through", rowof(0, th, pi / 2) - sin(2 * th)**2 / 8)
check("none without the middle one, and an eighth with it at 45 degrees", rowof(0, pi / 2), rowof(0, pi / 4, pi / 2) - R(1, 8))
N = sp.symbols("N", positive=True)
steps = cos(pi / (2 * N))**(2 * N)
check("N steps tend to all of what the first filter leaves, and lose pi^2/4N to leading order", sp.limit(steps, N, sp.oo) - 1, sp.limit(N * (1 - steps), N, sp.oo) - pi**2 / 4)

# Plates.
plate = axis(th) * axis(th).T + exp(I * de) * axis(th + pi / 2) * axis(th + pi / 2).T
turned = P * cos(de) + n.cross(P) * sin(de) + n * along * (1 - cos(de))  # Rodrigues's formula
got = stokes(plate * J)
check("a plate turns the sphere by delta about n and keeps the power", got[0] - S[0], Matrix(got[1:]) - turned)
check("a half-wave plate mirrors: phi goes to 2 theta - phi", stokes(plate.subs(de, pi) * axis(ph)) - stokes(axis(2 * th - ph)))
check("a quarter-wave plate at 45 degrees makes light go round, clockwise if it is ahead", stokes(plate.subs({de: pi / 2, th: ph + pi / 4}) * axis(ph)) - stokes(right),
      stokes(plate.subs({de: pi / 2, th: ph - pi / 4}) * axis(ph)) - stokes(left))
check("light that goes round gets through any filter by half", behind(axis(th), left) - R(1, 2), behind(axis(th), right) - R(1, 2))
check("a second plate at 90 degrees to the first undoes it, but for a common phase", plate.subs(th, th + pi / 2) * plate - exp(I * de) * sp.eye(2))
check("a half-wave plate at 45 degrees between crossed filters loses nothing", behind(axis(pi / 2), plate.subs({de: pi, th: pi / 4}) * axis(0)) - 1)

# The beam splitter: ahead what is polarised along theta, aside what is polarised across it.
ahead, aside = behind(axis(th), J), behind(axis(th + pi / 2), J)
check("the two ways out of the beam splitter add up to all that came", ahead + aside - S[0])
check("and differ by the part of the point along n", ahead - aside - along)
check("a half-wave plate at half the angle does what turning the splitter does", plate.subs(de, pi).H * axis(ph) - axis(2 * th - ph))

# Which way round, and the hue.
field = lambda j: Matrix([sp.re(sp.expand(z * exp(-I * wt), complex=True)) for z in j])
check("(1, i)/sqrt 2 turns from the horizontal to the vertical as time goes on", field(left) - axis(wt) / sqrt(2))
spin = Matrix([[0, -I], [I, 0]])
check("and carries the spin +hbar along its flight", spin * left - left, spin * right + right)
check("light at phi is the two circular states with the phase 2 phi between them", axis(ph) - (exp(-I * ph) * left + exp(I * ph) * right) / sqrt(2))
print(f"{passed} derivations")
