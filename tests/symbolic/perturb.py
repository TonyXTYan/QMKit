"""What docs/perturbation.md states, derived with SymPy: `python3 tests/symbolic/perturb.py`.

Nothing is taken from the library until the end, where its coefficients are held against exact ones. perturb.wls beside this file works out the same in the Wolfram
Language. hbar is 1.
"""
import pathlib
import sys

import numpy as np
import sympy as sp
from sympy import Rational as R
from sympy import pi, sqrt

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "python"))
import qmkit as qm  # noqa: E402

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(z)
        if got != 0 and got != sp.zeros(*getattr(got, "shape", (0, 0))):
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


s, x, m, L, F, b, v = sp.symbols("s x m L F b v", positive=True)


def series(e, V, own, order):
    """Bloch's recursion with exact numbers: Omega and a for the levels `own` of a diagonal H0."""
    n = len(e)
    rest = [i for i in range(n) if i not in own]
    omega, a = [sp.Matrix(n, len(own), lambda i, j: int(i == own[j]))], [sp.diag(*[e[j] for j in own])]
    for k in range(1, order + 1):
        pushed = V * omega[-1]
        a.append(pushed.extract(own, list(range(len(own)))))
        for j in range(1, k):
            pushed -= omega[j] * a[k - j]
        step = sp.zeros(n, len(own))
        for i in rest:
            for j, q in enumerate(own):
                step[i, j] = pushed[i, j] / (e[q] - e[i])
        omega.append(step)
    return omega, a


# --- The recursion solves (H0 + sV) Omega = Omega a, order by order, with no numbers put in ---
e = sp.symbols("e0:3", real=True)
V = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"v{min(i, j)}{max(i, j)}", real=True))
omega, a = series(e, V, [0], 4)
for k in range(1, 5):
    left = sp.diag(*e) * omega[k] + V * omega[k - 1] - sum((omega[j] * a[k - j] for j in range(k + 1)), sp.zeros(3, 1))
    check(f"order {k} of (H0 + sV) Omega = Omega a, for any three levels", left.applyfunc(sp.together))
check("the first order is the mean of V in the old state", a[1][0] - V[0, 0])
check("the second is the sum over the other states", a[2][0] - V[0, 1] ** 2 / (e[0] - e[1]) - V[0, 2] ** 2 / (e[0] - e[2]))
check("the first order of the state", omega[1][1] - V[0, 1] / (e[0] - e[1]), omega[1][2] - V[0, 2] / (e[0] - e[2]))

# --- Made Hermitian ---
e4, group = [R(0), R(1, 3), R(2), R(3)], [0, 1]
W = sp.Matrix(4, 4, lambda i, j: R(1 + (3 * min(i, j) + 5 * max(i, j)) % 7, 9) * (-1) ** (i * j))
omega, a = series(e4, W, group, 5)
size, order = 2, 5


def product(p, q):
    return [sum((p[j] * q[k - j] for j in range(k + 1)), sp.zeros(p[0].rows, q[0].cols)) for k in range(order + 1)]


over = product([w.T for w in omega], omega)
root, back = [sp.eye(size)], [sp.eye(size)]
for k in range(1, order + 1):
    root.append((over[k] - sum((root[j] * root[k - j] for j in range(1, k)), sp.zeros(size))) / 2)
    back.append(-sum((root[j] * back[k - j] for j in range(1, k + 1)), sp.zeros(size)))
h, states = product(product(root, a), back), product(omega, back)
check("h is Hermitian in every order up to the 5th, for two levels taken together", *[z - z.T for z in h])
unit = product([w.T for w in states], states)
check("and the states stay at right angles and of length 1", unit[0] - sp.eye(size), *unit[1:])
check("the sum of their energies is the trace of h, and of a", *[(p - q).trace() for p, q in zip(h, a)])
exact = sp.Poly((sp.Symbol("E") * sp.eye(4) - sp.diag(*e4) - s * W).det(), sp.Symbol("E"))
small = sum((z * s**k for k, z in enumerate(h)), sp.zeros(size))
# The characteristic polynomial of H, divided by that of the sum, leaves a rest that begins with the 6th power of s.
rest = sp.rem(exact, sp.Poly((sp.Symbol("E") * sp.eye(size) - small).det(), sp.Symbol("E")))
check("their energies are those of H up to the power left out", *[sp.series(sp.expand(c), s, 0, order + 1).removeO() for c in rest.all_coeffs()])

# --- Two levels ---
lower = (1 + s * b - sqrt((1 + s * b) ** 2 + 4 * s**2 * v**2)) / 2
check("two levels: the formula solves the 2 x 2 matrix", lower * (lower - 1 - s * b) - s**2 * v**2)
omega, a = series([0, 1], sp.Matrix([[0, v], [v, b]]), [0], 6)
check("and its series is the recursion's", sp.series(lower, s, 0, 7).removeO().expand() - sum(a[k][0] * s**k for k in range(7)).expand())
meet = -1 / (b + 2 * sp.I * v)
check("the two meet at -1/(b +- 2iv)", (1 + meet * b) ** 2 + 4 * meet**2 * v**2)
check("which is as far as 1/sqrt(b^2 + 4v^2)", sp.expand(meet * sp.conjugate(meet)) - 1 / (b**2 + 4 * v**2))

# --- A tilt moves an oscillator and lowers it ---
check("x^2/2 + s x is the same well, moved by -s and lowered by s^2/2", sp.expand(((x + s) ** 2) / 2 - s**2 / 2 - x**2 / 2 - s * x))

# --- x^4 on an oscillator, by Bender and Wu's way: the state is exp(-x^2/2) times a polynomial in each order ---


def bender_wu(order):
    """Coefficients of the lowest level of p^2/2 + x^2/2 + s x^4. With psi = exp(-x^2/2) sum_k s^k B_k(x): -B_k''/2 + x B_k' + x^4 B_{k-1} = sum_j c_j B_{k-j}."""
    B, c = [{0: R(1)}], [R(1, 2)]
    for k in range(1, order + 1):
        top = 4 * k
        source = {p + 4: q for p, q in B[k - 1].items()}
        now = {}
        for p in range(top, 0, -2):  # the power x^p of the equation, from the highest down
            known = R(1, 2) * (p + 2) * (p + 1) * now.get(p + 2, 0) - source.get(p, 0) + sum(c[j] * B[k - j].get(p, 0) for j in range(1, k))
            now[p] = known / p
        c.append(-now[2])  # the power 0: -B_k''(0)/2 = c_k, as B_k(0) = 0 for k > 0
        B.append(now)
    return c


exact4 = bender_wu(30)
check("x^4 on an oscillator: 1/2 + 3/4 s - 21/8 s^2 + 333/16 s^3 - 30885/128 s^4 + 916731/256 s^5",
      *[p - q for p, q in zip(exact4, [R(1, 2), R(3, 4), R(-21, 8), R(333, 16), R(-30885, 128), R(916731, 256)])])
grows = [abs(exact4[k + 1] / exact4[k]) / (3 * (k + R(1, 2))) for k in range(20, 30)]
assert all(1 < g < R(101, 100) for g in grows) and grows == sorted(grows, reverse=True), "x^4: the terms"
passed += 1
print("ok  x^4: each term is close to 3(k + 1/2) times the one before, so no strength is small enough")

# --- A force on a particle in a box ---
wave = lambda k: sqrt(2 / L) * sp.sin(k * pi * x / L)  # noqa: E731
n = sp.Symbol("n", integer=True, positive=True)
integral = sp.integrate(sp.expand(wave(1) * x * wave(2 * n)), (x, 0, L))
part = sp.simplify(integral**2 / (pi**2 / (2 * m * L**2) * (1 - 4 * n**2)))
total = F**2 * sp.Sum(sp.factor(part), (n, 1, sp.oo))
stated = -(15 - pi**2) / (24 * pi**4) * m * F**2 * L**4
got = sp.N(total.subs({F: 1, m: 1, L: 1}), 30)
assert abs(got - sp.N(stated.subs({F: 1, m: 1, L: 1}), 30)) < 1e-25, got
passed += 1
print("ok  a force F on the lowest level of a box: -(15 - pi^2)/(24 pi^4) m F^2 L^4 / hbar^2, to 25 digits")
check("odd states only: a force does not mix states that are alike under a mirror", sp.integrate(sp.expand(wave(1) * (x - L / 2) * wave(3)), (x, 0, L)))

# --- The library against these ---
size = 72
q = np.diag(np.sqrt(np.arange(1, size + 8) / 2), 1)
q = q + q.T
got = qm.perturb.expand(np.diag(np.arange(size) + 0.5), np.linalg.matrix_power(q, 4)[:size, :size], level=0, order=30).energies
assert max(abs(g / float(c) - 1) for g, c in zip(got, exact4)) < 1e-8
passed += 1
print("ok  the library has the first 30 orders of x^4 to 8 digits, from a table of 72 states")
got = qm.perturb.expand(np.diag([float(z) for z in e4]), np.array(W, dtype=float), level=0, order=5, within=0.5)
assert np.abs(got.h - np.array([np.array(z, dtype=float) for z in h])).max() < 1e-12
passed += 1
print("ok  and both levels of the group above, to 12")

print(f"{passed} checks passed")
