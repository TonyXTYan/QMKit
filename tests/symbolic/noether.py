"""What the Noether lab and the Symmetry lab say about their Lagrangians, worked out again with SymPy.

Each law is checked in the same way: along the equations of motion the quantity on the sheet has to change at exactly the rate that the sheet names, with every term that breaks it switched on.

    python tests/symbolic/noether.py
"""

import sympy as sp

t = sp.symbols("t", real=True)
half = sp.Rational(1, 2)


def moving(lagrangian, coordinates):
    """The accelerations that the Euler-Lagrange equations give."""
    second = [q.diff(t, 2) for q in coordinates]
    equations = [lagrangian.diff(q.diff(t)).diff(t) - lagrangian.diff(q) for q in coordinates]
    return sp.solve(equations, second, dict=True)[0]


def nought(expression, what):
    assert sp.simplify(expression) == 0, what


def energy(lagrangian, coordinates):
    return sum(q.diff(t) * lagrangian.diff(q.diff(t)) for q in coordinates) - lagrangian


def ball():
    """A squashed bowl that spins, and a valley with bumps that travel, both breathing and tilted."""
    m, k, s, w, a, o, F, A, q, u = sp.symbols("m k s Omega a omega F A q u", positive=True)
    r, f = sp.Function("r", positive=True)(t), sp.Function("phi")(t)
    lag = half * m * (r.diff(t) ** 2 + r**2 * f.diff(t) ** 2) - half * k * r**2 - half * s * r**2 * sp.cos(2 * (f - w * t)) - half * k * a * r**2 * sp.cos(o * t) - F * r * sp.cos(f)
    on = moving(lag, [r, f])
    spin = m * r**2 * f.diff(t)
    nought((spin.diff(t) - (s * r**2 * sp.sin(2 * (f - w * t)) + F * r * sp.sin(f))).subs(on), "a turn of the bowl")
    both = energy(lag, [r, f]) - w * spin
    nought((both.diff(t) - (-half * k * a * o * r**2 * sp.sin(o * t) - w * F * r * sp.sin(f))).subs(on), "wait and turn on")
    x, y = sp.Function("x")(t), sp.Function("y")(t)
    lag = half * m * (x.diff(t) ** 2 + y.diff(t) ** 2) - half * k * y**2 - A * sp.cos(q * (x - u * t)) - F * x
    on = moving(lag, [x, y])
    push = m * x.diff(t)
    nought((push.diff(t) - (A * q * sp.sin(q * (x - u * t)) - F)).subs(on), "a shift of the valley")
    nought(((energy(lag, [x, y]) - u * push).diff(t) - u * F).subs(on), "wait and shift on")


def two_bodies():
    m1, m2, long, hook, g = sp.symbols("m1 m2 d0 kappa g", positive=True)
    k = sp.Function("k", positive=True)(t)
    x1, y1, x2, y2 = (sp.Function(name)(t) for name in ("x1", "y1", "x2", "y2"))
    d = sp.sqrt((x1 - x2) ** 2 + (y1 - y2) ** 2)
    lag = half * m1 * (x1.diff(t) ** 2 + y1.diff(t) ** 2) + half * m2 * (x2.diff(t) ** 2 + y2.diff(t) ** 2)
    lag += -half * k * (d - long) ** 2 - half * hook * (x1**2 + y1**2) - g * (m1 * y1 + m2 * y2)
    on = moving(lag, [x1, y1, x2, y2])
    P = [m1 * a.diff(t) + m2 * b.diff(t) for a, b in ((x1, x2), (y1, y2))]
    MR = [m1 * x1 + m2 * x2, m1 * y1 + m2 * y2]
    force = [-hook * x1, -hook * y1 - g * (m1 + m2)]
    for p, mr, f in zip(P, MR, force):
        nought((p.diff(t) - f).subs(on), "a shift of both")
        nought(((p * t - mr).diff(t) - t * f).subs(on), "a push for both")
    spin = m1 * (x1 * y1.diff(t) - y1 * x1.diff(t)) + m2 * (x2 * y2.diff(t) - y2 * x2.diff(t))
    nought((spin.diff(t) + g * MR[0]).subs(on), "a turn of both")
    nought((energy(lag, [x1, y1, x2, y2]).diff(t) - half * k.diff(t) * (d - long) ** 2).subs(on), "waiting")


def planet():
    b, s = sp.symbols("beta s", positive=True)
    x, y = sp.Function("x")(t), sp.Function("y")(t)
    r = sp.sqrt(x**2 + y**2)
    spin = x * y.diff(t) - y * x.diff(t)
    # A steady pull and a bit more close by
    k = sp.symbols("k", positive=True)
    lag = half * (x.diff(t) ** 2 + y.diff(t) ** 2) + k / r + b / r**2
    on = moving(lag, [x, y])
    e = [y.diff(t) * spin / k - x / r, -x.diff(t) * spin / k - y / r]
    nought(spin.diff(t).subs(on), "a turn")
    for part, side in zip(e, (-y / r, x / r)):
        nought(part.diff(t).subs(on) - 2 * b * spin / (k * r**3) * side, "the hidden one")
    # The hidden symmetry itself: without the extra pull the Lagrangian changes by a total time derivative, on any path
    places = [x, y]
    lag = half * (x.diff(t) ** 2 + y.diff(t) ** 2) + k / r
    for n in range(2):
        step = [q.diff(t) * places[n] - half * q * places[n].diff(t) - (half * (x * x.diff(t) + y * y.diff(t)) if q is places[n] else 0) for q in places]
        change = sum(lag.diff(q) * d + lag.diff(q.diff(t)) * d.diff(t) for q, d in zip(places, step))
        for q in places:
            nought(change.diff(q) - change.diff(q.diff(t)).diff(t) + change.diff(q.diff(t, 2)).diff(t, 2), "a mere rate")
    # A star that is not round, and one that swells
    c = sp.Function("k", positive=True)(t)
    lag = half * (x.diff(t) ** 2 + y.diff(t) ** 2) + c / r + s * (x**2 - y**2) / r**5
    on = moving(lag, [x, y])
    nought(spin.diff(t).subs(on) + 4 * s * x * y / r**5, "a turn by a star that is not round")
    nought((energy(lag, [x, y]).diff(t) + c.diff(t) / r).subs(on), "waiting")


def lift():
    m = sp.symbols("m", positive=True)
    y, h, g = (sp.Function(name)(t) for name in ("y", "h", "g"))
    seen = half * m * (y + h).diff(t) ** 2
    made = half * m * y.diff(t) ** 2 - m * y * h.diff(t, 2)
    rate = m * y * h.diff(t)
    nought(seen - made - rate.diff(t) - half * m * h.diff(t) ** 2, "a lift gives a field of h'' and a mere rate")


def phases_and_colours():
    """A derivative with a field in it turns as the wave does, for a phase and for matrices, to first order in the turn."""
    x, eps, g = sp.symbols("x epsilon g", real=True)
    for n in (1, 2, 3):
        psi = sp.Matrix(n, 1, lambda i, _: sp.Function(f"p{i}")(x))
        field = sp.Matrix(n, n, lambda i, j: sp.Function(f"A{i}{j}")(x))
        turn = sp.Matrix(n, n, lambda i, j: sp.Function(f"T{i}{j}")(x))
        one = sp.eye(n)
        U, back = one + sp.I * eps * turn, one - sp.I * eps * turn
        along = U * field * back - sp.I / g * U.diff(x) * back
        change = (U * psi).diff(x) - sp.I * g * along * U * psi - U * (psi.diff(x) - sp.I * g * field * psi)
        assert all(sp.simplify(sp.expand(v).coeff(eps, k)) == 0 for v in change for k in (0, 1)), f"{n} kinds"
    a = sp.symbols("a0:4", real=True)
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.Matrix([[1, 0], [0, -1]])]
    theta = sum((v * s for v, s in zip(a, pauli)), sp.zeros(2))
    psi = sp.Matrix(sp.symbols("u v"))
    row = sp.Matrix([sp.symbols("us vs")])
    first = (row * (sp.eye(2) - sp.I * eps * theta) * pauli[2] * (sp.eye(2) + sp.I * eps * theta) * psi)[0]
    nought(sp.expand(first).coeff(eps, 1) - (row * sp.I * (pauli[2] * theta - theta * pauli[2]) * psi)[0], "masses that differ")


def one_map():
    """Charges, masses and the sums that have to vanish, for one generation. Y is twice the mean charge of a multiplet."""
    R = sp.Rational
    left = {"quarks": (3, 2, R(1, 3)), "leptons": (1, 2, R(-1))}
    right = {"u": (3, 1, R(4, 3)), "d": (3, 1, R(-2, 3)), "e": (1, 1, R(-2))}
    assert sum(c * y for c, w, y in left.values()) == 0, "weak, weak, Y"
    assert sum(c * w * y**3 for c, w, y in left.values()) == sum(c * w * y**3 for c, w, y in right.values()), "Y three times"
    assert sum(c * w * y for c, w, y in left.values()) == sum(c * w * y for c, w, y in right.values()), "Y and gravity"
    assert 2 * left["quarks"][2] == right["u"][2] + right["d"][2], "colour, colour, Y"
    for name, pair, higgs in (("u", "quarks", -1), ("d", "quarks", 1), ("e", "leptons", 1)):
        bare = right[name][2] - left[pair][2]
        assert bare != 0 and bare + higgs == 0, f"the mass of {name}"


if __name__ == "__main__":
    for check in (ball, two_bodies, planet, lift, phases_and_colours, one_map):
        check()
        print(f"{check.__name__}: as the labs say")
