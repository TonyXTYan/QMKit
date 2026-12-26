"""What docs/decoherence.md states, derived with SymPy from the master equation: `python3 tests/symbolic/decoherence.py`.

Nothing is taken from the lab.
"""
import sympy as sp
from sympy import I, Rational as R, cos, exp, oo, pi, sin, sqrt

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(sp.expand_complex(z) if getattr(z, "has", lambda *_: False)(I) else z)
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


x, y, z, theta, phi, s = sp.symbols("x y z theta varphi s", real=True)
G, t, a, c = sp.symbols("Gamma t a c", positive=True)
w = sp.symbols("w", nonnegative=True)
X, Y, Z, one = sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1), sp.eye(2)
down, up = sp.Matrix([[0, 1], [0, 0]]), sp.Matrix([[0, 0], [1, 0]])
state = lambda r: (one + r[0] * X + r[1] * Y + r[2] * Z) / 2
arrow = lambda rho: [sp.expand((A * rho).trace()) for A in (X, Y, Z)]
r = (x, y, z)


def rate(rho, jumps):
    return sum((L * rho * L.H - (L.H * L * rho + rho * L.H * L) / 2 for L in jumps), sp.zeros(2))


check("the purity is (1 + r^2)/2", (state(r) ** 2).trace() - (1 + x**2 + y**2 + z**2) / 2)

keep = exp(-G * t)
kinds = {
    "dephasing": ([sqrt(G / 2) * Z], [keep * x, keep * y, z], keep**2),
    "dephasing about x": ([sqrt(G / 2) * X], [x, keep * y, keep * z], keep**2),
    "depolarising": ([sqrt(G / 4) * A for A in (X, Y, Z)], [keep * x, keep * y, keep * z], keep**3),
    "amplitude damping": ([sqrt(G) * down], [sqrt(keep) * x, sqrt(keep) * y, 1 - keep * (1 - z)], keep**2),
    "damping in warm surroundings": ([sqrt(G * (1 - w)) * down, sqrt(G * w) * up], [sqrt(keep) * x, sqrt(keep) * y, 1 - 2 * w + keep * (z - 1 + 2 * w)], keep**2),
}
for name, (jumps, image, left) in kinds.items():
    moves = arrow(rate(state(image), [L.subs(w, w) for L in jumps]))
    # sqrt(1 - w) stands for a real number
    moves = [sp.simplify(m.subs(sp.conjugate(sqrt(1 - w)), sqrt(1 - w))) for m in moves]
    check(f"{name}: the closed form solves the master equation from r", *(sp.diff(q, t) - m for q, m in zip(image, moves)), *(q.subs(t, 0) - v for q, v in zip(image, r)))
    check(f"{name}: what is left of the volume", sp.Matrix(3, 3, lambda i, j: sp.diff(image[i], r[j])).det() - left)

damped = kinds["amplitude damping"][1]
check("from state 1 the arrow is gone at ln 2/Gamma", damped[2].subs({z: -1, t: sp.log(2) / G}))
# --- T2 <= 2 T1 --------------------------------------------------------------------------------------------------------------------------
out = a**2 * sin(theta) ** 2 + (1 - c * (1 - cos(theta))) ** 2
check("near the top a pure state is (a^2 - c) theta^2 outside", sp.series(out, theta, 0, 4).removeO() - 1 - (a**2 - c) * theta**2)
inside = 1 - out.subs(a, sqrt(c))
check("damping sits at the limit and keeps every state inside", inside - c * (1 - c) * (1 - cos(theta)) ** 2)
# --- averages over single qubits -----------------------------------------------------------------------------------------------------------
v = sp.symbols("v", positive=True)
bell = exp(-(phi**2) / (2 * v)) / sqrt(2 * pi * v)
check("the mean of e^{i phi} over a bell curve with the variance 2 Gamma t", sp.integrate(cos(phi) * bell, (phi, -oo, oo)).subs(v, 2 * G * t) - keep)
# A small turn about each axis by angles with the variance Gamma dt: r + w x r + w x (w x r)/2, whose mean is r (1 - Gamma dt).
n = sp.Matrix(sp.symbols("n1:4", real=True))
turn = sp.Matrix(r) + n.cross(sp.Matrix(r)) + n.cross(n.cross(sp.Matrix(r))) / 2
dt = sp.symbols("dt", positive=True)


def mean(f):
    """Over independent angles with mean 0 and the variance Gamma dt, for a polynomial of second order."""
    f = sp.expand(f)
    return f.subs({k: 0 for k in n}) + sum(f.coeff(k, 2).subs({m: 0 for m in n}) for k in n) * G * dt


check("small turns about three axes shorten the arrow at the rate Gamma", *(mean(turn[k]) - r[k] * (1 - G * dt) for k in range(3)))
# A turn by the length of a vector of three normal numbers, each with the variance v, about that vector: the average of all is r times a third of the trace.
long = sp.symbols("long", positive=True)
speeds = sqrt(2 / pi) * long**2 * exp(-(long**2) / (2 * v)) / v ** sp.Rational(3, 2)
shrink = (1 + 2 * (1 - v) * exp(-v / 2)) / 3
check("a whole turn of that kind shortens the average by (1 + 2(1 - v)e^{-v/2})/3", sp.integrate(speeds, (long, 0, oo)) - 1, (1 + 2 * sp.integrate(speeds * cos(long), (long, 0, oo))) / 3 - shrink)
check("which is e^{-v} to first order only", sp.series(shrink, v, 0, 3).removeO() - (1 - v + 5 * v**2 / 12))
# One step of a leak, lost = 1 - e^{-Gamma dt}: a jump with the chance lost |c1|^2, and otherwise the state after nothing came. The mean is the channel.
lost = sp.symbols("lost", positive=True)
zero_, one_ = (1 + z) / 2, (1 - z) / 2
none = 1 - lost * one_
for name, got, want in [("x", none * (x * sqrt(1 - lost) / none), sqrt(1 - lost) * x), ("z", lost * one_ + none * (zero_ - one_ * (1 - lost)) / none, 1 - (1 - lost) * (1 - z))]:
    check(f"a step of single damped qubits has the right mean of {name}", got - want)
still = zero_ + one_ * keep  # the chance that no quantum has come until t
check("over a long run a share |c1|^2 of the qubits jumps", 1 - sp.limit(still, t, oo) - one_)
check("the chance that a quantum comes in dt is Gamma |c1(t)|^2", -sp.diff(still, t) / still - G * one_ * keep / still)
# --- the soft cloud ----------------------------------------------------------------------------------------------------------------------
# For a qubit in a random pure state with K levels beside it, the density of rho is det(rho)^(K - 2) up to a factor (Zyczkowski and Sommers 2001).
check("det rho is (1 - r^2)/4", state(r).det() - (1 - x**2 - y**2 - z**2) / 4)
u, h = sp.symbols("u h", positive=True)
for K in (2, 3, 4, 6):
    # Along a line of sight the depth is h u with h^2 = 1 - s, s the share of the way out squared.
    column = sp.integrate((h**2 - (h * u) ** 2) ** (K - 2) * h, (u, -1, 1))
    check(f"seen through, the cloud for K = {K} has the thickness (1 - s)^(K - 3/2)", column / column.subs(h, 1) - h ** (2 * K - 3))
    weight = lambda f: sp.integrate(u**2 * (1 - u**2) ** (K - 2) * f, (u, 0, 1))
    check(f"the mean of r^2 for K = {K}", weight(u**2) / weight(1) - R(3, 2 * K + 1))
print(f"{passed} checks passed")
