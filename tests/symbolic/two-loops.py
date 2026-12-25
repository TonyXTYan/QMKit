"""The seven two-loop diagrams of the electron's magnetism, worked out from the Feynman rules, and the numbers of diagrams with more loops.

    python3 tests/symbolic/two-loops.py        # needs SymPy, which brings mpmath, and Node for the lab's own numbers

The lab (demos/parts/loops.js) has what each of the seven gives as a formula, in every covariant gauge. Here they are derived:

1. the traces of γ matrices in D dimensions, with a projector that picks g − 2 out of the vertex as the magnet's photon goes to no momentum;
2. integration by parts, which brings the hundreds of integrals over two momenta down to three (Laporta's way, with exact fractions at D = 4 − 2ε for tiny ε);
3. counterterms for the mass and the charge as measured, and the few powers of ε that are left, from which the value at ε = 0 is read.

Nothing is taken from the literature but one integral, π² ln 2 − 3/2 ζ(3) (Gray, Broadhurst, Grafe and Schilcher, 1990). The sum is held against Petermann's and Sommerfield's number.
The six diagrams without a closed loop are done. The seventh, which has an electron pair in the photon, is an integral over the pair's mass.
"""

import itertools
import json
import pathlib
import subprocess
from collections import defaultdict

from mpmath import gamma, log, lu_solve, matrix, mp, mpf, pi, quad, sqrt, zeta
from sympy import QQ, ring

root = pathlib.Path(__file__).resolve().parents[2]
mp.dps = 130
passed = 0


def check(name, a, b, tol):
    global passed
    assert abs(a - b) <= tol, f"{name}: {a} against {b}"
    passed += 1


# --- 1. traces ------------------------------------------------------------------------------------------------------------------
# A string of γ matrices is a tuple of names: p, k1 and k2 are vectors, everything else an index that turns up twice. Units have the electron's mass 1, so p·p = 1.
R, D, eta, a, b, c, u, v = ring("D eta a b c u v", QQ)
one, zero = R(1), R(0)
DOT = {("p", "p"): one, ("k1", "p"): u, ("k2", "p"): v, ("k1", "k1"): a, ("k2", "k2"): b, ("k1", "k2"): c}
VECTORS = {"p", "k1", "k2"}
known = {}


def dot(x, y):
    return DOT[tuple(sorted((x, y)))]


def trace(s):
    """A quarter of the trace."""
    if s not in known:
        known[s] = work(s)
    return known[s]


def work(s):
    n = len(s)
    if n == 0:
        return one
    if n % 2:
        return zero
    for i in range(n):
        j = (i + 1) % n
        if s[i] == s[j]:
            rest = tuple(s[k] for k in range(n) if k not in (i, j))
            return (dot(s[i], s[i]) if s[i] in VECTORS else D) * trace(rest)
    where = defaultdict(list)
    for i, x in enumerate(s):
        where[x].append(i)
    pairs = [((q - p) % n, p) for at in where.values() if len(at) > 1 for p, q in zip(at, at[1:] + at[:1])]
    if pairs:  # bring the closest pair one step closer
        i = min(pairs)[1]
        t = s[i:] + s[:i]
        x, y, rest = t[0], t[1], t[2:]
        swapped = -trace((y, x) + rest)
        if x in VECTORS and y in VECTORS:
            return swapped + 2 * dot(x, y) * trace(rest)
        old, new = (x, y) if x not in VECTORS else (y, x)
        k = rest.index(old)
        return swapped + 2 * trace(rest[:k] + (new,) + rest[k + 1:])
    return sum(((-1) ** (i + 1) * dot(s[0], s[i]) * trace(s[1:i] + s[i + 1:]) for i in range(1, n)), zero)


def times(*factors):
    out = {(): one}
    for f in factors:
        new = defaultdict(lambda: zero)
        for s, x in out.items():
            for t, y in f.items():
                new[s + t] += x * y
        out = new
    return out


def plus(*terms):
    out = defaultdict(lambda: zero)
    for f in terms:
        for s, x in f.items():
            out[s] += x
    return out


def scaled(k, f):
    return {s: k * x for s, x in f.items()}


def g(x):
    return {(x,): one}


UNIT = {(): one}
P = plus(g("p"), UNIT)


def carrying(ks):
    return plus(P, *[g(k) for k in ks])


# Lines: k1², k2² for the photons, (p + k)² − 1 for electrons that carry k1, k2 or both besides p
LINE = {("k1",): 2, ("k2",): 3, ("k1", "k2"): 4}


def projected(chain, photons):
    """g − 2 over 2 of a chain, from the electron that leaves to the one that comes in, as {powers of the five lines: polynomial}."""
    out = defaultdict(lambda: zero)

    def feed(front, factors, powers):
        for which in itertools.product((0, 1), repeat=len(photons)):  # g^{μν}, or −η k^μ k^ν / k²
            power, terms, sign = list(powers), [], one
            for (_, k), long in zip(photons, which):
                power[int(k[1]) - 1] += 1 + long
                sign *= -eta if long else one
            for f in factors:
                if isinstance(f, str):
                    i = [name for name, _ in photons].index(f)
                    f = g(photons[i][1] if which[i] else f)
                terms.append(f)
            out[tuple(power)] += sign * sum((x * trace(s) for s, x in times(*front, *terms).items()), zero)

    factors, powers, inner = [], [0] * 5, []
    for it in chain:
        if isinstance(it, tuple):
            inner.append((len(factors), it))
            powers[LINE[it]] += 1
            factors.append(carrying(it))
        else:
            factors.append({"X": g("mu"), "1": UNIT}.get(it, it))
    magnet = chain.index("X")
    feed([scaled((D - 2) / 2, g("mu"))], factors, powers)
    along = factors[:magnet] + [g("p")] + factors[magnet + 1:]
    feed([scaled(-(D - 2) / 2, plus(scaled(D, g("p")), scaled(D - 1, UNIT)))], along, powers)
    # The first order in the magnet's momentum q: electrons before it carry p − q/2, and after it p + q/2
    turn = [scaled(one / 4, P), {("mu", "nu"): one, ("nu", "mu"): -one}, P]
    for at, ks in inner:
        half = (-one if at < magnet else one) / 2
        more = powers.copy()
        more[LINE[ks]] += 1
        feed(turn, factors[:at] + [scaled(half, times(carrying(ks), g("nu"), carrying(ks)))] + factors[at + 1:], more)
    return out


def integrals(table):
    """Products of momenta written as lines: {powers: {power of η: polynomial in D as {power: number}}}."""
    d1, d2, d3, d4, d5 = a, b, c, u, v  # the same letters for the five lines
    forms = [d1, d2, (d5 - d3 - d4) / 2, (d3 - d1) / 2, (d4 - d2) / 2]
    out = defaultdict(lambda: defaultdict(lambda: defaultdict(lambda: QQ(0))))
    raised = {}
    for powers, poly in table.items():
        for (n_d, n_eta, *rest), x in poly.terms():
            key = tuple(rest)
            if key not in raised:
                it = one
                for f, n in zip(forms, rest):
                    it *= f**n
                raised[key] = [(m[2:], y) for m, y in it.terms()]
            for m, y in raised[key]:
                out[tuple(p - q for p, q in zip(powers, m))][n_eta][n_d] += x * y
    # Much of it cancels
    tidy = {n: {e: {k: x for k, x in poly.items() if x} for e, poly in by.items()} for n, by in out.items()}
    return {n: {e: poly for e, poly in by.items() if poly} for n, by in tidy.items() if any(by.values())}


k1, k2, both = ("k1",), ("k2",), ("k1", "k2")
two, first = [("al", "k1"), ("be", "k2")], [("al", "k1")]
CHAINS = {
    "one": (["al", k1, "X", k1, "al"], first),
    "mass": (["al", k1, "1", k1, "X", k1, "al"], first),
    "crossed": (["al", k1, "be", both, "X", both, "al", k2, "be"], two),
    "ladder": (["al", k1, "be", both, "X", both, "be", k1, "al"], two),
    "corner": (["al", k1, "be", both, "al", k2, "X", k2, "be"], two),
    "self": (["al", k1, "be", both, "be", k1, "X", k1, "al"], two),
}
# In a mirror the last two are the other corner and the other one on the line, with the same value.
TABLES = {name: integrals(projected(*it)) for name, it in CHAINS.items()}
shift = {
    (1, 0, 1, 0, 0): sum((x * trace(s) for s, x in times(P, g("al"), carrying(k1), g("al")).items()), zero),
    (2, 0, 1, 0, 0): -eta * sum((x * trace(s) for s, x in times(P, g("k1"), carrying(k1), g("k1")).items()), zero),
}
TABLES["shift"] = integrals(shift)
TWO = ("crossed", "ladder", "corner", "self")

# --- 2. integration by parts ----------------------------------------------------------------------------------------------------
H = QQ(1, 2)
PRODUCTS = {("k1", "k1"): {1: QQ(1)}, ("k2", "k2"): {2: QQ(1)}, ("k1", "p"): {3: H, 1: -H}, ("k2", "p"): {4: H, 2: -H}, ("k1", "k2"): {5: H, 3: -H, 4: -H}, ("p", "p"): {0: QQ(1)}}
SQUARES = {1: ["k1"], 2: ["k2"], 3: ["k1", "p"], 4: ["k2", "p"], 5: ["k1", "k2", "p"]}
RULES = []  # ∫ ∂/∂k · (q …) = 0 for each loop momentum k and each vector q
for k in ("k1", "k2"):
    for q in ("k1", "k2", "p"):
        terms = []
        for line, parts in SQUARES.items():
            if k not in parts:
                continue
            form = defaultdict(lambda: QQ(0))
            for x in parts:
                for i, y in PRODUCTS[tuple(sorted((q, x)))].items():
                    form[i] += 2 * y
            terms.append((line, dict(form)))
        RULES.append((k == q, terms))


def nothing(n):
    """Without a mass or a momentum to go by, an integral is 0."""
    p1, p2, e1, e2, e3 = (x > 0 for x in n)
    if not e3:
        return not (e1 and e2)
    if (p1 or e1) and (p2 or e2):
        return False
    return not (e1 or e2)


def weight(n):
    lines = sum(x > 0 for x in n)
    return (lines, sum(x for x in n if x > 0) - lines, -sum(x for x in n if x < 0), tuple(x > 0 for x in n), tuple(max(-x, 0) for x in n), n)


def alike(n):
    return max(n, (n[1], n[0], n[3], n[2], n[4]))


def reductions(d, dots=2, tops=2):
    """Every integral as a sum of simpler ones, as far as it goes."""
    rules = {}

    def simpler(r):
        while True:
            there = [n for n in r if n in rules]
            if not there:
                return r
            n = max(there, key=weight)
            x = r.pop(n)
            for m, y in rules[n].items():
                z = r.get(m, 0) + x * y
                if z:
                    r[m] = z
                else:
                    r.pop(m, None)

    for size in range(2, 6):
        for lines in itertools.combinations(range(5), size):
            corner = tuple(int(i in lines) for i in range(5))
            if nothing(corner) or alike(corner) != corner:
                continue
            seeds = []
            for up in itertools.product(range(dots + 1), repeat=size):
                for down in itertools.product(range(tops + 1), repeat=5 - size):
                    if sum(up) <= dots and sum(down) <= tops:
                        it = iter(up), iter(down)
                        seeds.append(tuple(1 + next(it[0]) if i in lines else -next(it[1]) for i in range(5)))
            for n in sorted(seeds, key=weight):
                for same, terms in RULES:
                    r = defaultdict(lambda: QQ(0))
                    if same:
                        r[n] += d
                    for line, form in terms:
                        if n[line - 1]:
                            for i, y in form.items():
                                m = list(n)
                                m[line - 1] += 1
                                if i:
                                    m[i - 1] -= 1
                                if not nothing(m):
                                    r[alike(tuple(m))] -= n[line - 1] * y
                    r = simpler({m: x for m, x in r.items() if x})
                    if r:
                        top = max(r, key=weight)
                        x = r.pop(top)
                        rules[top] = {m: -y / x for m, y in r.items()}
    return lambda n: simpler({alike(n): QQ(1)})


# --- 3. values ------------------------------------------------------------------------------------------------------------------
TOP, THREE = (1, 1, 1, 1, 1), (0, 0, 1, 1, 1)
KNOWN = -(pi**2 * log(2) - 3 * zeta(3) / 2)


def real(x):
    return mpf(int(x.numerator)) / int(x.denominator)


def at(eps):
    """The four kinds with two loops at one ε, as {(name, power of η): value} in units (α/4π)² Γ(1 + ε)², renormalised but for soft photons; and a with one loop."""
    d = 4 - 2 * eps
    e, dim = real(eps), real(d)

    def single(n, m):
        return (-1) ** (n + m) * gamma(n + m - dim / 2) * gamma(dim - 2 * n - m) / (gamma(m) * gamma(dim - n - m)) if m > 0 else mpf(0)

    def once(name, front=1):
        out = defaultdict(lambda: mpf(0))
        for n, by in TABLES[name].items():
            for power, poly in by.items():
                out[power] += front * real(sum((x * d**k for k, x in poly.items()), QQ(0))) * single(n[0], n[2]) / gamma(1 + e)
        return out

    front = 2 / ((dim - 1) * (dim - 2))
    lone, slip, mass = once("one", front), once("mass", front), once("shift")
    reduce = reductions(d)
    tadpole = -gamma(1 - dim / 2)
    bubble = gamma(2 - dim / 2) * gamma(dim / 2 - 1) ** 2 / gamma(dim - 2)
    values = {(0, 0, 1, 1, 0): tadpole**2, (0, 0, 1, 0, 1): tadpole**2, (1, 1, 0, 0, 1): -bubble * gamma(2 * e - 1) * gamma(dim - 2 * e - 1) / gamma(dim - 1 - e)}
    # The integral with three electrons follows from the one with all five lines, which has a value at ε = 0.
    top = reduce(TOP)
    values[THREE] = (KNOWN - sum(real(x) * values[n] for n, x in top.items() if n != THREE)) / real(top[THREE])
    z = -(3 - 2 * e) / (e * (1 - 2 * e))  # of the electron's own field, so that its charge is the measured one
    out = {}
    for name, charges in dict(crossed=0, ladder=1, corner=1, self=-1).items():
        for power in range(3):
            total = mpf(0)
            for n, by in TABLES[name].items():
                if power in by and not nothing(n):
                    x = sum((y * d**k for k, y in by[power].items()), QQ(0))
                    total += sum(real(x * y) * values[m] for m, y in reduce(n).items())
            out[name, power] = front * total / gamma(1 + e) ** 2
        out[name, 0] += charges * z * lone[0]
        if name == "self":
            for power in range(3):
                out[name, power] -= mass[0] * slip[power]
    return out, lone


points = [QQ(j, 10**14) for j in range(1, 6)]
runs = [at(p) for p in points]


def powers(values, lowest=-2):
    n = len(points)
    return lu_solve(matrix([[real(p) ** (j + lowest) for j in range(n)] for p in points]), matrix(values))


lone = powers([r[1][0] for r in runs])
check("Schwinger's one loop", lone[2], 2, 1e-30)
check("one loop in any gauge", max(abs(r[1][1]) for r in runs), 0, 1e-40)

# Soft photons leave 1/ε in the corners and in those on the line. With a mass λ for the photon in its place, −g + (1 − ξ)kk/(k² − λ²) over k² − λ², it is ln λ², and the ε of
# the one loop that it multiplies stays behind.
derived = {}
for name in TWO:
    for power in range(3):
        it = powers([r[0][name, power] for r in runs])
        check(f"{name}, no 1/ε²", it[0], 0, 1e-30)
        soft = {"corner": (-4, -2, 0), "self": (4, 2, 0)}.get(name, (0, 0, 0))[power]
        check(f"{name}, soft photons, η^{power}", it[1], soft, 1e-25)
        derived[name, power] = ((it[2] - soft * lone[3] / lone[2]) / 16, soft / mpf(16))
two_loops = 197 / mpf(144) + pi**2 / 12 + 3 * zeta(3) / 4 - pi**2 * log(2) / 2

# The seventh: a photon that is a pair of mass √t for a while weighs in with the pair's spectrum, times what a photon of that mass gives.
mp.dps = 25


def heavy(t):
    return quad(lambda x: x**2 * (1 - x) / (x**2 + t * (1 - x)), [0, 0.01, 0.1, 1])


pair = quad(lambda s: heavy(4 / s**2) * sqrt(1 - s**2) * (1 + s**2 / 2) * 2 / (3 * s), [0, 0.05, 0.3, 1])
check("with a pair", pair, 119 / mpf(36) - pi**2 / 3, 1e-9)

# --- the lab --------------------------------------------------------------------------------------------------------------------
places = [(1, 1e-2), (0, 1e-3), (3, 1e-2), (-0.7, 1e-6), (2.4, 1e-4)]
code = f"""
import {{ SEVEN, TWO, count, diagrams, seven }} from "./demos/parts/loops.js";
console.log(JSON.stringify({{ kinds: SEVEN.map((s) => s.kind), at: {json.dumps(places)}.map(([xi, m]) => seven(xi, m)), sum: TWO, count: Array.from({{ length: 13 }}, (_, i) => count(i + 1)),
  drawn: [1, 2, 3, 4, 5].map((n) => [diagrams(n).length, diagrams(n).filter((d) => !d.rings.length).length]) }}));
"""
lab = json.loads(subprocess.run(["node", "--input-type=module", "-e", code], cwd=root, capture_output=True, text=True, check=True).stdout)
check("the sum", lab["sum"], two_loops, 1e-14)
for (xi, m), row in zip(places, lab["at"]):
    away = 1 - mpf(xi)
    mine = {name: sum((x + y * 2 * log(mpf(m))) * away**power for power in range(3) for x, y in [derived[name, power]]) for name in TWO} | {"pair": pair}
    for name, value in zip(lab["kinds"], row):
        check(f"{name} at ξ = {xi}, λ = {m}", value, mine[name], 2e-9)
    check("the seven", sum(mine[name] for name in lab["kinds"]), two_loops, 1e-9)
# Volkov, arXiv:1507.06435, table 2: Monte Carlo in Feynman's gauge. He takes the infinities off the corners and those on the line in another way, so only their sum is alike.
row = dict(zip(lab["kinds"], lab["at"][0]))
for name, value, error in [("ladder", 0.777455, 5.2e-5), ("crossed", -0.467626, 4.4e-5), ("pair", 0.0156895, 2.5e-6)]:
    check(f"{name} against Volkov", row[name], value, 2 * error)
check("the other four against Volkov", 2 * (row["corner"] + row["self"]), -0.032023 - 0.032033 - 0.294978 - 0.294998, 1.1e-4)

# --- how many diagrams ----------------------------------------------------------------------------------------------------------
# A world without space or time: ⟨A^2k⟩ = (2k − 1)!!, a closed loop with 2k photons counts 1/2k, and the electron line is a geometric series.
N = 14


def mean(half, more):
    out = [QQ(1)]
    for k in range(1, N):
        out.append(out[-1] * (QQ(half, 2) + k - 1) / k * (2 * k - 1 + more))
    return out


def product(x, y):
    return [sum((x[i] * y[k - i] for i in range(k + 1)), QQ(0)) for k in range(N)]


def quotient(x, y):
    out = []
    for k in range(N):
        out.append(x[k] - sum((out[i] * y[k - i] for i in range(k)), QQ(0)))
    return out


none = mean(1, 0)
S, light = quotient(mean(3, 0), none), quotient(mean(1, 2), none)
vertex = quotient(quotient(quotient(mean(3, 2), none), product(S, S)), light)
assert [int(x) for x in S[:5]] == [1, 1, 4, 25, 208]  # electron lines, as the literature has them
assert [int(x) for x in vertex[1:14]] == lab["count"], (vertex, lab["count"])
assert [int(x) for x in vertex[1:11]] == [1, 7, 72, 891, 12672, 202770, 3602880, 70425747, 1503484416, 34845294582]  # Cvitanović, Lautrup and Pearson, 1978
assert lab["drawn"] == [[1, 1], [7, 6], [72, 50], [891, 518], [12672, 6354]]
passed += 4

print(f"{passed} checks: the seven two-loop diagrams in five gauges, their sum, and the numbers of diagrams")
