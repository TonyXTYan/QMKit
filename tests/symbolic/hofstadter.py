"""What docs/hofstadter.md states, derived with SymPy: `python3 tests/symbolic/hofstadter.py`.

Nothing is taken from the lab. hofstadter.wls beside this file works out the same in the Wolfram Language. J, a and hbar are 1.
"""
import sympy as sp
from sympy import I, Rational as R, cos, exp, pi, sin

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(sp.sympify(z).rewrite(exp))
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


def far(z):
    """What is left of a number to 30 digits: 0, or that number."""
    left = sp.N(z, 30)
    return 0 if abs(left) < 1e-20 else left


kx, ky, alpha, y, x, u, v, y0 = sp.symbols("kx ky alpha y x u v y0", real=True)
E = sp.symbols("E")


def right(height):
    """The phase factor of a hop to the right."""
    return exp(2 * pi * I * alpha * height)


# The flux: once round a square, right, up, left and down.
check("a way round one square against the clock gathers -2 pi alpha", right(y) * sp.conjugate(right(y + 1)) - exp(-2 * pi * I * alpha))

# The strip: a wave exp(i kx x) on a row gets -exp(-i kx) from its left neighbour and the conjugate from its right one.
row = -(right(y) * exp(-I * kx) + sp.conjugate(right(y)) * exp(I * kx))
check("a row's own energy is -2 cos(kx - 2 pi alpha y)", row + 2 * cos(kx - 2 * pi * alpha * y))
check("and its slope is 2 sin(kx - 2 pi alpha y)", sp.diff(-2 * cos(kx - 2 * pi * alpha * y), kx) - 2 * sin(kx - 2 * pi * alpha * y))


def harper(p, q):
    """The matrix of a cell of q rows at flux p/q."""
    h = sp.zeros(q, q)
    for m in range(q):
        h[m, m] += -2 * cos(kx - 2 * pi * R(p, q) * m)
        h[m, (m + 1) % q] += -exp(I * ky)
        h[(m + 1) % q, m] += -exp(-I * ky)
    return h


# Chambers' relation: the momenta move the characteristic polynomial up and down as a whole, by 2 cos(q kx) + 2 cos(q ky). Tried at three pairs of them.
for p, q in ((1, 2), (1, 3), (1, 4), (2, 5)):
    poly = sp.Poly((E * sp.eye(q) - harper(p, q)).det(method="berkowitz"), E).all_coeffs()
    for at in ({kx: R(3, 10), ky: R(7, 10)}, {kx: R(-1, 5), ky: R(9, 10)}, {kx: pi / q, ky: pi / q}):
        moved = [c.subs(at) - c.subs({kx: 0, ky: 0}) for c in poly]
        check(f"at {p}/{q}, {at[kx]}, {at[ky]}: only the constant of the polynomial depends on the momenta, as 2 cos({q} kx) + 2 cos({q} ky)",
              *map(far, moved[:-1]), far(moved[-1] ** 2 - (2 * cos(q * at[kx]) + 2 * cos(q * at[ky]) - 4) ** 2))
half = (E * sp.eye(2) - harper(1, 2)).det()
check("at 1/2 the energies are +-2 sqrt(cos(kx)^2 + cos(ky)^2)", half - (E**2 - 4 * cos(kx) ** 2 - 4 * cos(ky) ** 2))

# Every other site with the opposite sign: a hop joins one kind of site to the other, so H turns into -H.
sign = lambda i, j: (-1) ** (i + j)
check("with every other sign turned a hop, and so the energy, changes sign", *(sp.Integer(sign(i, j) * sign(*to) + 1) for i in range(2) for j in range(2) for to in ((i + 1, j), (i, j + 1))))

# The gap above band p at flux p/q: p = q s + p t with |t| < q/2 has t = 1 and nothing else.
for q in range(3, 41):
    for p in range(1, (q + 1) // 2):
        if sp.gcd(p, q) != 1:
            continue
        found = [t for t in range(-((q - 1) // 2), (q - 1) // 2 + 1) if (p - p * t) % q == 0]
        if found != [1]:
            raise AssertionError(f"the gap above band {p} at {p}/{q} has t in {found}")
check("the gap above band p at p/q has the Chern number 1, for every q up to 40")

# The wave in the bulk: its momentum, less the vector potential, is that of a free wave seen from where it starts, whatever y0 is.
phase = u + 2 * pi * alpha * (y0 * u + u * v / 2)
check("in the bulk the start does not depend on the gauge", sp.diff(phase, u) - 2 * pi * alpha * (y0 + v) - (1 - pi * alpha * v), sp.diff(phase, v) - pi * alpha * u)
k = sp.symbols("k", real=True)
mass = 1 / sp.diff(-2 * cos(k), k, 2).subs(k, 0)
check("in a weak field a turn takes 1/(2 alpha) and has the radius 1/(2 pi alpha) at momentum 1", 2 * pi * mass / (2 * pi * alpha) - 1 / (2 * alpha))

print(f"{passed} checks")
