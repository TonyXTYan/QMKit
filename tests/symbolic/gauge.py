"""What js/gauge.js and docs/gauge.md rest on, derived with SymPy: `python3 tests/symbolic/gauge.py`.

Nothing is taken from the module, which goes by Weyl's formula and by Casimir operators. Here a representation is the list of its weights, from Freudenthal's recursion, or a set of
matrices, and every number is a sum over states. gauge.json, which tests/js/gauge.test.mjs reads too, has the theories, the representations and the published numbers.
`--write` works out its representations anew. gauge.wls beside this file goes a third way, in the Wolfram Language.
"""
import json
import os
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

import numpy as np
import sympy as sp
from sympy import Rational as R
from sympy.liealgebras.cartan_matrix import CartanMatrix

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "reference", "gauge.json")
passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(z) if isinstance(z, sp.Basic) else z
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


# --- 1. squares and cubes for SU(n), with n a symbol ------------------------------------------------------------------------------
# A generator X of SU(n) has p1 = tr X = 0, p2 = tr X² and p3 = tr X³ on the n. The character tr exp(tX) says what they are on a product of n's, and on the part of it
# with one symmetry: the mean over the permutations of the factors, where each cycle of length c counts as tr exp(ctX).
n, p2, p3, t = sp.symbols("n p2 p3 t")


def ch(c=1):
    return n + p2 * (c * t) ** 2 / 2 + p3 * (c * t) ** 3 / 6


def on(character):
    """How many states, tr X² over p2 and tr X³ over p3."""
    e = sp.expand(character)
    return [sp.factor(e.coeff(t, 0)), sp.factor(2 * e.coeff(t, 2) / p2), sp.factor(6 * e.coeff(t, 3) / p3)]


shapes = {  # cycles and their weights: the character table of S2, S3 and S4
    "antisymmetric, 2": (ch() ** 2 - ch(2)) / 2,
    "symmetric, 2": (ch() ** 2 + ch(2)) / 2,
    "antisymmetric, 3": (ch() ** 3 - 3 * ch() * ch(2) + 2 * ch(3)) / 6,
    "symmetric, 3": (ch() ** 3 + 3 * ch() * ch(2) + 2 * ch(3)) / 6,
    "mixed, 3": (ch() ** 3 - ch(3)) / 3,
    "two by two": (2 * ch() ** 4 + 6 * ch(2) ** 2 - 8 * ch() * ch(3)) / 24,
    "symmetric, 4": (ch() ** 4 + 6 * ch() ** 2 * ch(2) + 3 * ch(2) ** 2 + 8 * ch() * ch(3) + 6 * ch(4)) / 24,
    "adjoint": ch() * ch(-1) - 1,
}
# dim, 2T and A as printed in table I of arXiv:0907.4552
printed = {
    "antisymmetric, 2": (n * (n - 1) / 2, n - 2, n - 4),
    "symmetric, 2": (n * (n + 1) / 2, n + 2, n + 4),
    "antisymmetric, 3": (n * (n - 1) * (n - 2) / 6, (n - 3) * (n - 2) / 2, (n - 3) * (n - 6) / 2),
    "symmetric, 3": (n * (n + 1) * (n + 2) / 6, (n + 2) * (n + 3) / 2, (n + 3) * (n + 6) / 2),
    "mixed, 3": (n * (n - 1) * (n + 1) / 3, n**2 - 3, n**2 - 9),
    "two by two": (n**2 * (n + 1) * (n - 1) / 12, n * (n - 2) * (n + 2) / 3, n * (n - 4) * (n + 4) / 3),
    "symmetric, 4": (n * (n + 1) * (n + 2) * (n + 3) / 24, (n + 2) * (n + 3) * (n + 4) / 6, (n + 3) * (n + 4) * (n + 8) / 6),
    "adjoint": (n**2 - 1, 2 * n, 0),
}
for name, want in printed.items():
    check(f"SU(n), {name}: states, 2T and A are the published ones for every n", *(a - b for a, b in zip(on(shapes[name]), want)))


# --- 2. any representation, state by state ----------------------------------------------------------------------------------------
KIND = {"SU": lambda k: f"A{k - 1}", "SO": lambda k: f"{'B' if k % 2 else 'D'}{k // 2}", "Sp": lambda k: f"C{k // 2}"}


def diagram(name):
    """A[i, j] = 2 (a_i, a_j)/(a_j, a_j), which turns simple roots into labels, for a name such as SU(5) or E6."""
    kind = KIND[name[:2]](int(name[3:-1])) if "(" in name else name
    return np.array({"A1": [[2]], "C2": [[2, -1], [-2, 2]]}.get(kind) or CartanMatrix(kind).tolist(), dtype=int)   # SymPy leaves out the two smallest


@lru_cache(None)
def algebra(name):
    """Cartan matrix, squares of the simple roots with 2 for the long ones, and the positive roots, by reflecting one into another."""
    A = diagram(name)
    r = len(A)
    square = {0: Fraction(2)}
    while len(square) < r:
        for i in range(r):
            for j in range(r):
                if i in square and j not in square and A[i, j]:
                    square[j] = square[i] * Fraction(int(A[j, i]), int(A[i, j]))
    top = max(square.values())
    square = [square[i] * 2 / top for i in range(r)]
    found, todo = set(), [tuple(row) for row in np.eye(r, dtype=int)]
    while todo:
        a = todo.pop()
        if a in found:
            continue
        found.add(a)
        for j in range(r):
            b = list(a)
            b[j] -= int(np.dot(a, A[:, j]))
            if min(b) >= 0:
                todo.append(tuple(b))
    return A, square, sorted(found, key=sum)


def weights(name, top):
    """The weights of the representation with this highest one, as labels, with how often each comes: Freudenthal's recursion."""
    A, square, roots = algebra(name)
    r, S = len(A), np.array([int(s * 6) for s in square])                      # everything times 12, in whole numbers
    steps = [(np.array(a), np.array(a) @ A) for a in roots]                     # in simple roots, and in labels
    times = lambda label, root: int(np.dot(label * S, root))                    # 6 · 2(label, root)/... = 12 (label, root)/2
    count, layer = {tuple(top): 1}, {tuple(top): np.zeros(r, dtype=int)}
    while layer:
        below = {}
        for w, down in layer.items():
            for i in range(r):
                below[tuple(np.array(w) - A[i])] = down + np.eye(r, dtype=int)[i]
        layer = {}
        for w, down in below.items():
            total, w0 = 0, np.array(w)
            for root, label in steps:
                k = 1
                while (m := count.get(tuple(w0 + k * label), 0)):
                    total += m * times(w0 + k * label, root)
                    k += 1
            # (top + rho)² - (w + rho)² = (top - w, top + w + 2 rho), and top - w is `down` in simple roots
            under = times(np.array(top) + w0 + 2, down)
            if total and under:
                assert 2 * total % under == 0
                count[w] = 2 * total // under
                layer[w] = down
    return count


def numbers(name, top):
    """dim, T, A and the kind of a representation, each as a sum over its weights."""
    A, square, roots = algebra(name)
    w = weights(name, top)
    a = np.array(roots[-1])                                                     # the highest root is a long one, and its SU(2) is that in which a doublet has T = 1/2
    turn = np.array([Fraction(int(c)) * s / 2 for c, s in zip(a, square)])      # its coroot, as a list of what each label counts
    index = sum(m * np.dot(k, turn) ** 2 for k, m in w.items()) / 4             # a doublet has ±1 there
    cubic = Fraction(0)
    if name.startswith("SU") and len(A) > 1:
        for h in ([3, 1, 4, 1, 5, 9, 2, 6], [2, 7, 1, 8, 2, 8, 1, 8]):          # one direction in the Cartan algebra is enough, and two have to agree
            cube = lambda ws: sum(m * int(np.dot(k, h[:len(A)])) ** 3 for k, m in ws.items())
            got = Fraction(cube(w), cube(weights(name, [1] + [0] * (len(A) - 1))))
            assert h[0] == 3 or got == cubic
            cubic = got
    # Frobenius and Schur: the singlets in the symmetric square less those in the antisymmetric one, which are those in the weights times two, by reflection (Racah, Speiser)
    singlets = 0
    for k, m in w.items():
        v, sign = 2 * np.array(k) + 1, 1
        while min(v) < 0:
            i = int(np.argmin(v))
            v, sign = v - v[i] * A[i], -sign
        singlets += sign * m * bool((v == 1).all())
    return sum(w.values()), index, cubic, {1: "real", 0: "complex", -1: "pseudoreal"}[singlets]


CHOSEN = {
    "SU(2)": [[1], [2], [3], [4], [5], [6]],
    "SU(3)": [[1, 0], [0, 1], [2, 0], [1, 1], [3, 0], [2, 1], [4, 0], [0, 5], [2, 2], [4, 1]],
    "SU(4)": [[1, 0, 0], [0, 1, 0], [2, 0, 0], [1, 0, 1], [0, 1, 1], [0, 2, 0], [2, 1, 1]],
    "SU(5)": [[1, 0, 0, 0], [0, 1, 0, 0], [2, 0, 0, 0], [1, 0, 0, 1], [3, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [0, 2, 0, 0], [0, 1, 1, 0]],
    "SU(6)": [[0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 1, 0]],
    "SO(7)": [[1, 0, 0], [0, 0, 1], [0, 1, 0], [0, 0, 2], [1, 0, 1]],
    "SO(8)": [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0]],
    "SO(10)": [[1, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 1, 0, 0, 0], [2, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 2], [1, 0, 0, 0, 1], [0, 0, 0, 1, 1]],
    "SO(11)": [[0, 0, 0, 0, 1]],
    "SO(12)": [[0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]],
    "Sp(4)": [[1, 0], [0, 1], [2, 0], [0, 2], [1, 1]],
    "Sp(6)": [[1, 0, 0], [0, 1, 0], [0, 0, 1], [2, 0, 0]],
    "G2": [[1, 0], [0, 1], [2, 0], [1, 1]],
    "F4": [[0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0]],
    "E6": [[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [2, 0, 0, 0, 0, 0]],
    "E7": [[0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]],
    "E8": [[0, 0, 0, 0, 0, 0, 0, 1]],
}
table = [[g, labels, *(str(v) if isinstance(v, Fraction) else v for v in numbers(g, labels))] for g, all_ in CHOSEN.items() for labels in all_]
with open(DATA, encoding="utf-8") as file:
    data = json.load(file)
if "--write" in sys.argv:
    data["representations"] = table
    with open(DATA, "w", encoding="utf-8") as file:
        lines = lambda rows: ",\n".join("    " + json.dumps(row, ensure_ascii=False) for row in rows)
        file.write('{\n  "about": %s,\n  "theories": [\n%s\n  ],\n  "representations": [\n%s\n  ]\n}\n' % (json.dumps(data["about"]), lines(data["theories"]), lines(table)))
check(f"states, T, A and kind of {len(table)} representations of {len(CHOSEN)} groups, summed over their weights, are those in gauge.json", *(int(a != b) for a, b in zip(table, data["representations"])),
      len(table) - len(data["representations"]))
# dim, A and 2T as printed in table III of arXiv:0907.4552
published = {(1, 0, 0, 0): (5, 1, 1), (0, 1, 0, 0): (10, 1, 3), (2, 0, 0, 0): (15, 9, 7), (1, 0, 0, 1): (24, 0, 10), (3, 0, 0, 0): (35, 44, 28), (1, 1, 0, 0): (40, 16, 22), (1, 0, 1, 0): (45, 6, 24), (0, 2, 0, 0): (50, 15, 35)}
ours = {tuple(row[1]): (row[2], int(row[4]), int(2 * Fraction(row[3]))) for row in table if row[0] == "SU(5)"}
check("SU(5): the eight smallest are as published", *(int(ours[k] != v) for k, v in published.items()))


# --- 3. whole theories ------------------------------------------------------------------------------------------------------------
def names(g):
    """The representations that the theories below call by a number."""
    small = {"SU(2)": {"2": [1], "3": [2], "4": [3]}, "SU(3)": {"3": [1, 0], "3bar": [0, 1], "8": [1, 1]}, "SU(4)": {"4": [1, 0, 0], "4bar": [0, 0, 1], "6": [0, 1, 0], "10": [2, 0, 0], "10bar": [0, 0, 2], "15": [1, 0, 1]},
             "SU(5)": {"5": [1, 0, 0, 0], "5bar": [0, 0, 0, 1], "10": [0, 1, 0, 0], "15": [2, 0, 0, 0], "24": [1, 0, 0, 1]}, "SO(10)": {"16": [0, 0, 0, 0, 1]}, "E6": {"27": [1, 0, 0, 0, 0, 0]}}
    return small[g] | {"1": [0] * len(algebra(g)[0])}


def states(theory, spec, h):
    """One row for each state of a field: what one generator of each factor gives, that along h for a simple group. In whole numbers, charges times 60."""
    rows = [[]]
    for k, g in theory["group"].items():
        values = [int(60 * Fraction(str(spec.get(k, 0))))] if g == "U(1)" else [int(np.dot(w, h[k])) for w, m in weights(g, names(g)[spec.get(k, "1")]).items() for _ in range(m)]
        rows = [row + [v] for row in rows for v in values]
    return np.array(rows, dtype=np.int64) * (-1 if spec.get("hand") == "right" else 1)


for case in data["theories"]:
    theory, want = case["theory"], case["want"]
    factors = list(theory["group"])
    h = {k: [3, 1, 4, 1, 5, 9, 2, 6][:len(algebra(g)[0])] for k, g in theory["group"].items() if g != "U(1)"}
    linear, cube = 0, 0
    squares = {"fermion": 0, "scalar": 0}
    for part, fields in (("fermion", theory["fermions"]), ("scalar", theory["scalars"])):
        for spec in fields.values():
            rows, copies = states(theory, spec, h), spec.get("copies", 1)
            squares[part] = squares[part] + copies * rows.T @ rows * (R(1, 2) if spec.get("real") else 1)
            if part == "fermion":
                linear, cube = linear + copies * rows.sum(axis=0), cube + copies * np.einsum("ai,aj,ak->ijk", rows, rows, rows)
    # Every triangle there is: the cube of any generator, with no list of conditions. Witten's has to be counted apart.
    free = not np.any(linear) and not np.any(cube)
    for i, k in enumerate(factors):
        if theory["group"][k] == "SU(2)":
            doublets = Fraction(int(squares["fermion"][i, i]), 2 * h[k][0] ** 2)                      # Σ (2m)² is 2 for a doublet
            free &= doublets.denominator == 1 and doublets % 2 == 0
    wrong = [int(free != want["free"])]
    for k, b in want.get("b", {}).items():
        i, g = factors.index(k), theory["group"][k]
        gauge = 0
        if g == "U(1)":
            unit = R(3600) / R(want.get("scales", {}).get(k, 1))
        else:
            A, _, roots = algebra(g)
            square = 2 * sum(int(np.dot(np.array(a) @ A, h[k])) ** 2 for a in roots)                  # Σ α(h)² over all roots, which is what T(adjoint) stands for
            top = [int(v) for v in np.array(roots[-1]) @ A]
            adjoint = R(str(numbers(g, top)[1]))
            unit, gauge = R(square) / adjoint, adjoint
        wrong.append(-R(11, 3) * gauge + (R(2, 3) * int(squares["fermion"][i, i]) + R(1, 3) * R(squares["scalar"][i, i]) if np.any(squares["scalar"]) else R(2, 3) * int(squares["fermion"][i, i])) / unit - R(b))
    if "cross" in want:
        wrong.append((R(2, 3) * int(squares["fermion"][2, 3]) + R(1, 3) * int(squares["scalar"][2, 3])) / 3600 - R(want["cross"]))
    check(f"{theory['name']}: {'free of anomalies' if want['free'] else 'anomalous'}, and b", *wrong)


# --- 4. every triangle of one generation, with matrices ---------------------------------------------------------------------------
def unit(size, i, j):
    m = np.zeros((size, size), dtype=np.int64)
    m[i, j] = 1
    return m


def basis(size):
    """gl(size) has all matrices with one entry. Those off the diagonal and the differences on it are su(size), as complex combinations."""
    return [unit(size, i, j) for i in range(size) for j in range(size) if i != j] + [unit(size, i, i) - unit(size, i + 1, i + 1) for i in range(size - 1)]


def direct(blocks):
    size, at = sum(len(b) for b in blocks), 0
    out = np.zeros((size, size), dtype=np.int64)
    for b in blocks:
        out[at:at + len(b), at:at + len(b)] = b
        at += len(b)
    return out


def triangles(generators):
    """tr(a{b, c}) for all three. Whole numbers, so exact."""
    G = np.array(generators)
    pair = np.einsum("bij,cjk->bcik", G, G, optimize=True)
    return np.einsum("aki,bcik->abc", G, pair + pair.transpose(1, 0, 2, 3), optimize=True)


one, two, three = (np.eye(k, dtype=np.int64) for k in (1, 2, 3))
colour = [direct([np.kron(m, two), -m.T, -m.T, 0 * two, 0 * one]) for m in basis(3)]
weak = [direct([np.kron(three, m), 0 * three, 0 * three, m, 0 * one]) for m in basis(2)]
charge = [direct([1 * np.eye(6, dtype=np.int64), -4 * three, 2 * three, -3 * two, 6 * one])]            # 6 Y
sm = colour + weak + charge
check("one generation of the Standard Model, 15 matrices for each of 12 generators: all 1728 triangles are 0, and all 12 traces", int(np.abs(triangles(sm)).max()), sum(abs(int(np.trace(m))) for m in sm))


def antisymmetric(m):
    pairs = list(combinations(range(len(m)), 2))
    out = np.zeros((len(pairs), len(pairs)), dtype=np.int64)
    for b, (i, j) in enumerate(pairs):                                                                 # e_i ∧ e_j goes to m e_i ∧ e_j + e_i ∧ m e_j
        for k in range(len(m)):
            for (x, y), v in (((k, j), m[k, i]), ((i, k), m[k, j])):
                if v and x != y:
                    out[pairs.index((min(x, y), max(x, y))), b] += v if x < y else -v
    return out


georgi = [direct([-m.T, antisymmetric(m)]) for m in basis(5)]
check("SU(5) on 5bar + 10: all 13824 triangles are 0", int(np.abs(triangles(georgi)).max()))
check("SU(5) on 5bar alone, and on the 10 alone: they are not", int(not np.any(triangles([-m.T for m in basis(5)]))), int(np.abs(triangles([-m.T for m in basis(5)]) + triangles([antisymmetric(m) for m in basis(5)])).max()))
y5 = np.diag([-2, -2, -2, 3, 3])                                                                       # 6 Y on the 5
inside = Counter([*np.diag(-y5.T), *np.diag(antisymmetric(y5))])
check("its hypercharges are those of one generation", int(inside != Counter(np.diag(charge[0]))))
check("tr over 5bar + 10 of Y² is 5/3 of that of T3², so 3/5 is the scale, and sin² = 3/8 where the couplings meet",
      R(int(np.trace(charge[0] @ charge[0])), 36) - R(5, 3) * R(int(np.trace(weak[-1] @ weak[-1])), 4), R(3, 5) / (R(3, 5) + 1) - R(3, 8))

# Which hypercharges could the five fields have, if nothing but the anomalies said so?
q, u, d, l, e = sp.symbols("q u d l e", real=True)
conditions = [2 * q + u + d, 3 * q + l, 6 * q + 3 * u + 3 * d + 2 * l + e, 6 * q**3 + 3 * u**3 + 3 * d**3 + 2 * l**3 + e**3]
answers = sp.solve([c.subs(q, R(1, 6)) for c in conditions], [u, d, l, e], dict=True)
check("with 1/6 for the quark doublet they can only be those of the Standard Model, or the same with u and d swapped",
      int(sorted([a[u], a[d], a[l], a[e]] for a in answers) != [[R(-2, 3), R(1, 3), R(-1, 2), 1], [R(1, 3), R(-2, 3), R(-1, 2), 1]]))

# --- 5. one loop ------------------------------------------------------------------------------------------------------------------
# A massless particle of charge 1 and helicity s in a magnetic field B has E² = p² + B(2k + 1 - 2s), k = 0, 1, … Its share of the energy of empty space goes as
# (-1)^(2s) ∫ dτ/τ³ (x/sinh x) e^(2sx) with x = Bτ (hep-ph/9601259, section 4), and the part with B² ln μ, from x², is what changes the charge.
x, s = sp.symbols("x s")
second = sp.expand(sp.series(x / sp.sinh(x) * sp.exp(2 * s * x), x, 0, 3).removeO()).coeff(x, 2)
b = -sp.exp(2 * sp.pi * sp.I * s) * second                                                             # for one state of helicity s and charge 1
pair_of = lambda h: sp.simplify(b.subs(s, h) + b.subs(s, -h))                                          # a particle and its antiparticle, or both helicities of a boson
check("a state of helicity s adds (-1)^(2s) (1/6 - 2s²) to b", second - (2 * s**2 - R(1, 6)))
check("so a gauge boson adds -11/3 of T, a Weyl fermion 2/3 and a complex scalar 1/3", pair_of(1) + R(11, 3), pair_of(R(1, 2)) - R(2, 3), pair_of(0) - R(1, 3))
mu, mu0, g0, B = sp.symbols("mu mu0 g0 B", positive=True)
g = 1 / sp.sqrt(1 / g0**2 - B / (8 * sp.pi**2) * sp.log(mu / mu0))
check("g² = 1/(1/g0² - b/8π² ln(μ/μ0)) solves dg/d ln μ = b g³/16π², and 1/α then falls by b/2π for each unit of ln μ",
      mu * sp.diff(g, mu) - B * g**3 / (16 * sp.pi**2), g.subs(mu, mu0) - g0, mu * sp.diff(4 * sp.pi / g**2, mu) + B / (2 * sp.pi))
h11, h12, h22, b11, b12, b22, ell = sp.symbols("h11 h12 h22 b11 b12 b22 ell")
G = sp.Matrix([[h11 - b11 * ell, h12 - b12 * ell], [h12 - b12 * ell, h22 - b22 * ell]]).inv()           # G = g gᵀ, with ℓ = ln μ/8π²
check("two U(1)s: with the matrix G = g gᵀ, G⁻¹ running straight solves dG/d ln μ = G b G/8π²", *(sp.diff(G, ell) - G * sp.Matrix([[b11, b12], [b12, b22]]) * G).applyfunc(sp.simplify))

# Three couplings meet if (1/α2 - 1/α3)(b1 - b2) = (1/α1 - 1/α2)(b2 - b3).
a1, a2, a3, b1, b2, b3, z, L = sp.symbols("a1 a2 a3 b1 b2 b3 z L")
meet = {a: z + bb * L for a, bb in ((a1, b1), (a2, b2), (a3, b3))}
check("if they meet, whatever the scale, that holds", ((a2 - a3) * (b1 - b2) - (a1 - a2) * (b2 - b3)).subs(meet))
em, s2, strong = R("127.906"), R("0.23120"), R("0.1187")                                               # hep-ph/0504276, inputs
i1, i2, i3 = em * (1 - s2) * R(3, 5), em * s2, 1 / strong
within = lambda value, middle, by: 0 if abs(sp.N(value) - R(middle)) <= R(by) else value
check("measured, that ratio is 0.719 ± 0.005, the Standard Model has 0.53, and supersymmetry 5/7 (hep-ph/0504276, section III)",
      within((i2 - i3) / (i1 - i2), "0.719", "0.005"), within((R(-19, 6) + 7) / (R(41, 10) + R(19, 6)), "0.53", "0.005"), R(1 + 3) / (R(33, 5) - 1) - R(5, 7))
check("and ln(M/mZ) is (184.9 ± 0.2)/(b1 - b2) (the same, eq. 5b)", within(2 * sp.pi * (i1 - i2), "184.9", "0.2"))
print(f"{passed} checks passed")
