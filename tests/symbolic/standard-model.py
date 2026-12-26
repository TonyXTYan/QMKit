"""The Standard Model lab once more by another way: `python3 tests/symbolic/standard-model.py`. It needs SymPy, NumPy and Node.

The lab multiplies spinors and polarisation vectors for each choice of helicities. Here the same diagrams are summed over all of them with traces of γ matrices and with
Σ ε ε* = −g + p p/m² for W and Z, and the rules for W, Z and γ come from the Lagrangian of SU(2) × U(1). Only masses and coupling strengths are read from the lab, never a rule or an amplitude.
The lab's tables are compared entry by entry, so every interference between two diagrams has to have the right size and sign.
"""
import json
import subprocess
from itertools import product
from pathlib import Path

import numpy as np
import sympy as sp

root = Path(__file__).resolve().parents[2]
passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        if sp.simplify(z) != 0:
            raise AssertionError(f"{what}: {sp.simplify(z)} is not 0")
    passed += 1
    print("ok ", what)


# 1. RULES FROM THE LAGRANGIAN -----------------------------------------------------------------------------------------------------
# D = ∂ + i g W^a T^a + i g′ B Y/2, so W^a_μν = ∂_μ W^a_ν − ∂_ν W^a_μ − g ε^abc W^b_μ W^c_ν. Every field is a plane wave e^(−ipx) that comes in, so ∂_μ → −i p_μ, and a vertex
# is i times the part of L that has each wave once.
g, e, th = sp.symbols("g e theta", positive=True)
metric = sp.diag(1, -1, -1, -1)
rng = np.random.default_rng(7)
vec = lambda: sp.Matrix(rng.integers(-9, 10, 4).tolist())
dot = lambda a, b: (a.T * metric * b)[0]


def isospin(kind, wave):
    """W¹, W², W³ of one incoming wave: W± = (W¹ ∓ i W²)/√2, W³ = Z cos θ + A sin θ."""
    r = 1 / sp.sqrt(2)
    return {"W+": (r * wave, sp.I * r * wave, 0 * wave), "W-": (r * wave, -sp.I * r * wave, 0 * wave), "Z": (0 * wave, 0 * wave, sp.cos(th) * wave), "A": (0 * wave, 0 * wave, sp.sin(th) * wave)}[kind]


def gauge_vertex(kinds, ps, es):
    """i × (−¼ W^a_μν W^aμν), the part with each of these waves once."""
    fields = [isospin(k, eps) for k, eps in zip(kinds, es)]
    n = len(kinds)
    marks = sp.symbols(f"m0:{n}")
    total = 0
    strength = lambda i, a, m, v: -sp.I * (metric[m, m] * ps[i][m] * metric[v, v] * fields[i][a][v] - metric[v, v] * ps[i][v] * metric[m, m] * fields[i][a][m])
    full = {}
    for a, m, v in product(range(3), range(4), range(4)):
        s = sum(marks[i] * strength(i, a, m, v) for i in range(n))
        b, c = (a + 1) % 3, (a + 2) % 3
        low = lambda i, x, k: metric[k, k] * fields[i][x][k]
        s -= g * sum(marks[i] * marks[j] * (low(i, b, m) * low(j, c, v) - low(i, c, m) * low(j, b, v)) for i in range(n) for j in range(n))
        full[a, m, v] = s
    for (a, m, v), s in full.items():
        total += metric[m, m] * metric[v, v] * s * s
    poly = sp.Poly(sp.expand(total), *marks)
    return sp.I * sp.Rational(-1, 4) * poly.coeff_monomial(sp.Mul(*marks))


def gamma3(ps, es):
    (p1, p2, p3), (e1, e2, e3) = ps, es
    return dot(e1, e2) * dot(p1 - p2, e3) + dot(e2, e3) * dot(p2 - p3, e1) + dot(e3, e1) * dot(p3 - p1, e2)


es = [vec() for _ in range(4)]
p1, p2 = vec(), vec()
ps3 = [p1, p2, -p1 - p2]
check("W⁺W⁻γ is +i g sin θ Γ", gauge_vertex(["W+", "W-", "A"], ps3, es[:3]) - sp.I * g * sp.sin(th) * gamma3(ps3, es[:3]))
check("W⁺W⁻Z is +i g cos θ Γ", gauge_vertex(["W+", "W-", "Z"], ps3, es[:3]) - sp.I * g * sp.cos(th) * gamma3(ps3, es[:3]))
four = lambda a, b, c, d: 2 * dot(a, b) * dot(c, d) - dot(a, c) * dot(b, d) - dot(a, d) * dot(b, c)
ps4 = [vec() for _ in range(4)]
check("W⁺W⁺W⁻W⁻ is i g² (2 g g − g g − g g)", gauge_vertex(["W+", "W+", "W-", "W-"], ps4, es) - sp.I * g**2 * four(*es))
check("W⁺W⁻ZZ is −i g² cos² θ (…)", gauge_vertex(["W+", "W-", "Z", "Z"], ps4, es) + sp.I * g**2 * sp.cos(th) ** 2 * four(*es))
check("W⁺W⁻γγ is −i g² sin² θ (…)", gauge_vertex(["W+", "W-", "A", "A"], ps4, es) + sp.I * g**2 * sp.sin(th) ** 2 * four(*es))
check("W⁺W⁻γZ is −i g² sin θ cos θ (…)", gauge_vertex(["W+", "W-", "A", "Z"], ps4, es) + sp.I * g**2 * sp.sin(th) * sp.cos(th) * four(*es))
T3, Y, Q = sp.symbols("T3 Y Q")
gp = g * sp.tan(th)
photon = g * sp.sin(th) * T3 + gp * sp.cos(th) * Y / 2
zed = g * sp.cos(th) * T3 - gp * sp.sin(th) * Y / 2
check("the same D gives matter −i e Q γ with e = g sin θ, and −i (g/cos θ)(T₃ − Q sin² θ) γ for the Z",
      (photon - g * sp.sin(th) * (T3 + Y / 2)), (zed - g / sp.cos(th) * (T3 - (T3 + Y / 2) * sp.sin(th) ** 2)))
h, v = sp.symbols("h v", positive=True)
mass = lambda m: sp.expand((m * (1 + h / v)) ** 2)
mw, mz, lam = sp.symbols("m_W m_Z lambda", positive=True)
check("Higgs with two bosons: 2i m²/v and 2i m²/v², and with itself 3 m²/v and 3 m²/v²",
      mass(mw).coeff(h, 1) - 2 * mw**2 / v, 2 * mass(mw).coeff(h, 2) - 2 * mw**2 / v**2,
      sp.expand(lam / 4 * ((v + h) ** 2 - v**2) ** 2).coeff(h, 3) * 6 - 3 * (2 * lam * v**2) / v,
      sp.expand(lam / 4 * ((v + h) ** 2 - v**2) ** 2).coeff(h, 4) * 24 - 3 * (2 * lam * v**2) / v**2)

# 2. INTEGRALS BEHIND THE LOOPS ----------------------------------------------------------------------------------------------------
x, y, a, b, c, L = sp.symbols("x y a b c L", positive=True)
check("a loop of heavy pairs: Δα = α Q²/(15π m²) (1 − 3 Q²/(28 m²) + …)",
      2 * sp.integrate(x**2 * (1 - x) ** 2, (x, 0, 1)) - sp.Rational(1, 15), sp.integrate(x**3 * (1 - x) ** 3, (x, 0, 1)) / 2 / sp.integrate(x**2 * (1 - x) ** 2, (x, 0, 1)) - sp.Rational(3, 28))
check("Schwinger's integral over Feynman parameters is 1, so a = α/2π", sp.integrate(sp.integrate(2 * x * (1 - x) / (1 - x) ** 2, (y, 0, 1 - x)), (x, 0, 1)) - 1)
check("the Higgs' triangle of heavy matter tends to 4/3", 4 * sp.integrate(sp.integrate(1 - 4 * x * y, (y, 0, 1 - x)), (x, 0, 1)) - sp.Rational(4, 3))
check("the strong coupling: d/da of 1/a + c ln(ca/(1 + ca)) is −1/(a²(1 + ca))", sp.diff(1 / a + c * sp.log(c * a / (1 + c * a)), a) + 1 / (a**2 * (1 + c * a)))

# 3. THE LAB'S TABLES --------------------------------------------------------------------------------------------------------------
js = r"""
import { strengths, particle } from "./demos/parts/standard-model.js";
import { collide, reactionOf, squared } from "./demos/parts/feynman.js";
import { half, one, loop } from "./demos/parts/rates.js";
const k = strengths("weak");
const run = (ins, outs, E, angle) => {
  const r = reactionOf(ins, outs);
  return { order: r.diagrams.map((d) => `${d.channel} ${d.carrier}`), p: collide(r, E, angle), table: [...squared(r, collide(r, E, angle), k)] };
};
const mass = Object.fromEntries(["e", "m", "u", "d", "b", "W", "Z", "H"].map((id) => [id, particle(id).mass]));
console.log(JSON.stringify({
  k, mass, half: half(1e-6), one: one(1e-6), loop: loop(-1e-9, mass.e) * 137.035999177,
  muons: run(["e", "e~"], ["m", "m~"], 0.4, 0.8), high: run(["e", "e~"], ["b", "b~"], 300, 2.1), bhabha: run(["e", "e~"], ["e", "e~"], 0.0025, 0.7), moller: run(["e", "e"], ["e", "e"], 70, 1.9),
  neutrino: run(["ve", "e"], ["ve", "e"], 60, 1.2), compton: run(["e", "A"], ["e", "A"], 0.0021, 1.3), photons: run(["e", "e~"], ["A", "A"], 0.004, 0.6),
  pairs: run(["e", "e~"], ["W-", "W+"], 240, 0.9), higgs: run(["e", "e~"], ["Z", "H"], 300, 1.7), bosons: run(["W+", "W-"], ["Z", "Z"], 330, 0.8),
}));
"""
lab = json.loads(subprocess.check_output(["node", "--input-type=module", "-e", js], cwd=root, text=True))
K, M = lab["k"], lab["mass"]
assert abs(np.hypot(*np.atleast_1d(lab["half"])[:2]) - 4 / 3) < 1e-5 and abs(np.hypot(*np.atleast_1d(lab["one"])[:2]) - 7) < 1e-5, (lab["half"], lab["one"])
q2 = 1e-9 / M["e"] ** 2
assert abs(lab["loop"] / (q2 / (15 * np.pi) * (1 - 3 * q2 / 28)) - 1) < 1e-5
print("ok  the lab's loops have these limits, 4/3, 7 and 1/15π")

# γ matrices of Dirac and Pauli; the lab has the chiral ones.
s0 = np.eye(2, dtype=complex)
sig = [np.array(m, dtype=complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]
G = [np.kron(sig[2], s0)] + [np.kron(1j * sig[1], s) for s in sig]
G5 = 1j * G[0] @ G[1] @ G[2] @ G[3]
one4 = np.eye(4)
PL, PR = (one4 - G5) / 2, (one4 + G5) / 2
eta = np.diag([1.0, -1, -1, -1])
slash = lambda p: sum(eta[m, m] * p[m] * G[m] for m in range(4))
bar = lambda A: G[0] @ A.conj().T @ G[0]
charge = {"e": -1, "m": -1, "b": -1 / 3, "ve": 0}
third = {"e": -0.5, "m": -0.5, "b": -0.5, "ve": 0.5}
m_ = lambda f: 0.0 if f == "ve" else M[f]


def boson(f, V):
    """The rule for matter f and a photon, Z or Higgs, for each index μ."""
    if V == "A":
        return [-1j * K["e"] * charge[f] * g_ for g_ in G]
    if V == "Z":
        return [-1j * K["gz"] * g_ @ ((third[f] - charge[f] * K["s2"]) * PL - charge[f] * K["s2"] * PR) for g_ in G]
    return [-1j * m_(f) / K["v"] * one4]


def carry(q, V):
    """The propagator of a boson, both indices up."""
    s = q @ eta @ q
    if V == "A":
        return -1j * eta / s
    if V == "H":
        return np.array([[1j / (s - M["H"] ** 2)]])
    m = M["Z" if V == "Z" else "W"]
    return -1j * (eta - np.outer(q, q) / m**2) / (s - m**2)


low = lambda V, i: 1 if V == "H" else eta[i, i]
close = lambda name, mine, theirs: _close(name, np.asarray(mine), np.asarray(theirs))


def _close(name, mine, theirs):
    global passed
    size = np.sqrt(np.outer(np.diag(mine), np.diag(mine))) + 1e-300  # each entry against the two diagrams that it is of
    off = np.max(np.abs(mine - theirs.reshape(mine.shape)) / size)
    assert off < 1e-6, f"{name}: off by {off}\n{mine}\n{theirs.reshape(mine.shape)}"
    passed += 1
    print(f"ok  {name}: all {mine.size} entries, to {off:.0e}")


# Four fermions. A diagram is a list of two chains, each a pair (from, to) of outer lines and the vertex between them. Outer line: spin sum p̸ ± m, with the − for an antiparticle.
def fermions(order, p, legs, build, average):
    """legs: (mass, is it an antiparticle) for the four lines. build(V-channel) gives sign, [(to, from)] × 2 and the boson with its momentum."""
    sums = [slash(q) + (-m if anti else m) * one4 for q, (m, anti) in zip(p, legs)]
    parts = [build(name) for name in order]
    table = np.zeros((len(order),) * 2)
    for i, j in product(range(len(order)), repeat=2):
        table[i, j] = np.real(pair(parts[i], parts[j], sums)) * average
    return table


def pair(A, B, sums):
    """Σ over spins of ℳ_A ℳ_B*, as one trace or two, whichever way the lines close."""
    (sa, ca, va, pa), (sb, cb, vb, pb) = A, B
    out = 0
    for (i, Pi), (j, Pj) in product(enumerate(pa), enumerate(pb)):
        if not Pi or not Pj:
            continue
        (m, n), (r, t) = divmod(i, 100), divmod(j, 100)
        first, second = [va[0][m], va[1][n]], [vb[0][r], vb[1][t]]
        w = sa * sb * Pi * np.conj(Pj)
        same = all(ca[k][0] in (cb[0][0], cb[1][0]) for k in (0, 1))
        assert same
        # follow the lines: ū_to V u_from · (ū_to′ W u_from′)* = V (from) W̄ (to)
        k = 0 if cb[0][1] == ca[0][1] else 1
        if cb[k][0] == ca[0][0]:
            o = 1 - k
            out += w * np.trace(first[0] @ sums[ca[0][1]] @ bar(second[k]) @ sums[ca[0][0]]) * np.trace(first[1] @ sums[ca[1][1]] @ bar(second[o]) @ sums[ca[1][0]])
        else:
            o = 1 - k
            out += w * np.trace(first[0] @ sums[ca[0][1]] @ bar(second[k]) @ sums[ca[1][0]] @ first[1] @ sums[ca[1][1]] @ bar(second[o]) @ sums[ca[0][0]])
    return out


def exchange(sign, one_, two_, q, V, f1, f2, rules=None):
    a_, b_ = rules or (boson(f1, V), boson(f2, V))
    D = carry(q, V)
    n = D.shape[0]
    flat = {}
    for i, j in product(range(n), repeat=2):
        flat[100 * i + j] = D[i, j] * low(V, i) * low(V, j)
    prop = [flat.get(i, 0) for i in range(100 * (n - 1) + n)]
    return sign, [one_, two_], [a_, b_], prop


def run(name, legs, build, average):
    it = lab[name]
    p = [np.array(q) for q in it["p"]]
    close(name, fermions(it["order"], p, legs, lambda ch: build(ch.split(), p), average), it["table"])


ann = lambda f, V, p: exchange(1, (1, 0), (2, 3), p[0] + p[1], V, "e", f)
run("muons", [(M["e"], 0), (M["e"], 1), (M["m"], 0), (M["m"], 1)], lambda ch, p: ann("m", ch[1], p), 1 / 4)
run("high", [(M["e"], 0), (M["e"], 1), (M["b"], 0), (M["b"], 1)], lambda ch, p: ann("b", ch[1], p), 3 / 4)
run("bhabha", [(M["e"], 0), (M["e"], 1), (M["e"], 0), (M["e"], 1)],
    lambda ch, p: ann("e", ch[1], p) if ch[0] == "s" else exchange(-1, (2, 0), (1, 3), p[0] - p[2], ch[1], "e", "e"), 1 / 4)
run("moller", [(M["e"], 0)] * 4, lambda ch, p: exchange(1, (2, 0), (3, 1), p[0] - p[2], ch[1], "e", "e") if ch[0] == "t" else exchange(-1, (3, 0), (2, 1), p[0] - p[3], ch[1], "e", "e"), 1 / 4)
wrule = [-1j * K["g"] / np.sqrt(2) * g_ @ PL for g_ in G]
run("neutrino", [(0.0, 0), (M["e"], 0), (0.0, 0), (M["e"], 0)],
    lambda ch, p: exchange(1, (2, 0), (3, 1), p[0] - p[2], "Z", "ve", "e") if "Z" in ch[1] else exchange(-1, (3, 0), (2, 1), p[0] - p[3], "W", None, None, (wrule, wrule)), 1 / 2)


# Two fermions and two bosons: ℳ = ū or v̄ · A^{μν} · u, one matrix for each pair of indices.
def pol(p, m):
    """Σ ε^μ ε*^ν. Light has the two polarisations across its flight, as in the lab, so that each diagram by itself can be compared."""
    if m:
        return -eta + np.outer(p, p) / m**2
    n = np.array([0, *p[1:]]) / p[0]
    return np.diag([0.0, 1, 1, 1]) - np.outer(n, n)


def mixed(name, chains, to, from_, P3, P4, average):
    """chains: for each diagram an array [μ][ν] of 4 × 4 matrices, indices up; to, from_: the spin sums at both ends."""
    it = lab[name]
    n = len(it["order"])
    ch = [np.array(chains(o.split())) for o in it["order"]]
    ds = [np.einsum("ab,bcij,cd->adij", eta, A, eta) if A.shape[1] == 4 else np.einsum("ab,bcij->acij", eta, A) for A in ch]
    P4 = P4 if P4 is not None else np.ones((1, 1))
    table = np.zeros((n, n))
    for i, j in product(range(n), repeat=2):
        back = np.array([[bar(ds[j][m, v]) for v in range(ds[j].shape[1])] for m in range(4)])
        table[i, j] = average * np.real(np.einsum("mvab,bc,rscd,da,mr,vs->", ds[i], from_, back, to, P3, P4, optimize=True))
    close(name, table, it["table"])


def vee(p1, p2, p3):
    """Γ^μνρ for lines that enter with these momenta, as above."""
    out = np.zeros((4, 4, 4))
    for m, v, r in product(range(4), repeat=3):
        out[m, v, r] = eta[m, v] * (p1 - p2)[r] + eta[v, r] * (p2 - p3)[m] + eta[r, m] * (p3 - p1)[v]
    return out


prop_f = lambda q, m: 1j * (slash(q) + m * one4) / (q @ eta @ q - m**2)
P = {k: [np.array(q) for q in it["p"]] for k, it in lab.items() if isinstance(it, dict) and "p" in it}

p = P["compton"]
ph = boson("e", "A")
mixed("compton", lambda ch: [[ph[v] @ prop_f(p[0] + p[1], M["e"]) @ ph[m] if ch[0] == "s" else ph[m] @ prop_f(p[0] - p[3], M["e"]) @ ph[v] for v in range(4)] for m in range(4)],
      slash(p[2]) + M["e"] * one4, slash(p[0]) + M["e"] * one4, pol(p[1], 0), pol(p[3], 0), 1 / 4)
p = P["photons"]
mixed("photons", lambda ch: [[ph[v] @ prop_f(p[0] - p[2], M["e"]) @ ph[m] if ch[0] == "t" else ph[m] @ prop_f(p[0] - p[3], M["e"]) @ ph[v] for v in range(4)] for m in range(4)],
      slash(p[1]) - M["e"] * one4, slash(p[0]) + M["e"] * one4, pol(p[2], 0), pol(p[3], 0), 1 / 4)
p = P["pairs"]


def pairs(ch):
    if ch[1].startswith("ve"):
        return [[wrule[v] @ prop_f(p[0] - p[2], 0) @ wrule[m] for v in range(4)] for m in range(4)]
    q = p[0] + p[1]
    if ch[1] == "H":
        return [[1j * 2 * M["W"] ** 2 / K["v"] * eta[m, v] * carry(q, "H")[0, 0] * boson("e", "H")[0] for v in range(4)] for m in range(4)]
    # W⁻ that leaves enters as W⁺ with −p₃, so the order W⁺ W⁻ V is (3, 4, V)
    t = 1j * (K["e"] if ch[1] == "A" else K["g"] * K["cos"]) * vee(-p[2], -p[3], q)
    D = eta @ carry(q, ch[1]) @ eta
    return [[sum(t[m, v, r] * D[r, s] * boson("e", ch[1])[s] for r in range(4) for s in range(4)) for v in range(4)] for m in range(4)]


mixed("pairs", pairs, slash(p[1]) - M["e"] * one4, slash(p[0]) + M["e"] * one4, pol(p[2], M["W"]), pol(p[3], M["W"]), 1 / 4)
p = P["higgs"]
ze = boson("e", "Z")


def with_higgs(ch):
    he = boson("e", "H")[0]
    if ch[0] == "s":
        D = carry(p[0] + p[1], "Z") @ eta
        return [[2j * M["Z"] ** 2 / K["v"] * sum(D[m, r] * ze[r] for r in range(4))] for m in range(4)]
    return [[he @ prop_f(p[0] - p[2], M["e"]) @ ze[m] if ch[0] == "t" else ze[m] @ prop_f(p[0] - p[3], M["e"]) @ he] for m in range(4)]


mixed("higgs", with_higgs, slash(p[1]) - M["e"] * one4, slash(p[0]) + M["e"] * one4, pol(p[2], M["Z"]), None, 1 / 4)

# Only bosons: ℳ^{μναβ}
p = P["bosons"]
gc = K["g"] * K["cos"]
gg = lambda s: np.einsum(s, eta, eta)


def bosons(ch):
    if ch[0] == "contact":
        return -1j * gc**2 * (2 * gg("mv,ab->mvab") - gg("ma,vb->mvab") - gg("mb,va->mvab"))
    if ch[1] == "H":
        return (2j * M["W"] ** 2 / K["v"]) * (2j * M["Z"] ** 2 / K["v"]) * carry(p[0] + p[1], "H")[0, 0] * gg("mv,ab->mvab")
    first, last = (p[2], p[3]) if ch[0] == "t" else (p[3], p[2])
    q = p[0] - first  # the W⁺ goes on with q
    D = eta @ carry(q, "W") @ eta
    up = 1j * gc * vee(p[0], -q, -first)  # W⁺ in, W⁺ out = W⁻ in with −q, Z
    down = 1j * gc * vee(q, p[1], -last)
    out = np.einsum("mra,rs,svb->mvab", up, D, down)
    return out if ch[0] == "t" else out.swapaxes(2, 3)


it = lab["bosons"]
full = [np.einsum("mvab,mw,vx,ay,bz->wxyz", bosons(o.split()), eta, eta, eta, eta) for o in it["order"]]
Ps = [pol(q, M[k]) for q, k in zip(p, ("W", "W", "Z", "Z"))]
table = [[np.real(np.einsum("mvab,wxyz,mw,vx,ay,bz->", a_, b_.conj(), *Ps, optimize=True)) / 9 for b_ in full] for a_ in full]
close("bosons", np.array(table), it["table"])

# 4. LEFT AND RIGHT ------------------------------------------------------------------------------------------------------------------
# The mirror view: how much of a particle the W meets, and the two decays that showed it. Electrons that leave at θ to a spin along z.
E_, P_, th_, ph_, x_, c_ = sp.symbols("E p theta phi x c", positive=True)
S = [sp.Matrix(m) for m in ([[0, 1], [1, 0]], [[0, -sp.I], [sp.I, 0]], [[1, 0], [0, -1]])]
way = sp.Matrix([sp.sin(th_) * sp.cos(ph_), sp.sin(th_) * sp.sin(ph_), sp.cos(th_)])
turned = sum((way[i] * S[i] for i in range(3)), sp.zeros(2))
# u = (√(p·σ) χ, √(p·σ̄) χ): the left half squared is χ†(E − p σ·n)χ, and the whole χ†(2E)χ
against = sp.Matrix([-(sp.cos(ph_) - sp.I * sp.sin(ph_)) * sp.sin(th_ / 2), sp.cos(th_ / 2)])
along_ = sp.Matrix([sp.cos(th_ / 2), (sp.cos(ph_) + sp.I * sp.sin(ph_)) * sp.sin(th_ / 2)])
half_ = lambda chi: sp.simplify((chi.H.applyfunc(sp.expand_complex) * (E_ * sp.eye(2) - P_ * turned) * chi)[0] / (2 * E_))
check("a spin against the flight has (1 + v/c)/2 of itself in the left half, one along it (1 − v/c)/2", half_(against) - (1 + P_ / E_) / 2, half_(along_) - (1 - P_ / E_) / 2)
# Cobalt gives one unit of spin along z to the electron and the antineutrino, so both spin up. Electrons of either spin count, and only their left half.
up = sp.Matrix([1, 0])
cobalt = sp.simplify((up.H * (E_ * sp.eye(2) - P_ * turned) * up)[0] / E_)
check("cobalt's electrons leave as 1 − (v/c) cos θ", cobalt - (1 - P_ / E_ * sp.cos(th_)))
# The integrated neutrino tensor used below follows from the isotropic two-body angular average in the rest frame of a timelike q.
# This is the angular average alone, with the common two-body phase-space factor omitted; it is not a proof of the weak matrix element.
Q = sp.symbols("Q", positive=True)
z_, az_ = sp.symbols("z az", real=True)
n = sp.Matrix([sp.sqrt(1 - z_**2) * sp.cos(az_), sp.sqrt(1 - z_**2) * sp.sin(az_), z_])
average = lambda f: sp.integrate(sp.integrate(f, (az_, 0, 2 * sp.pi)), (z_, -1, 1)) / (4 * sp.pi)
k = Q / 2 * sp.Matrix([1, *n])
kbar = Q / 2 * sp.Matrix([1, *(-n)])
qrest = k + kbar
averaged_tensor = (kbar * k.T).applyfunc(average)
check("massless neutrino angular average has the covariant tensor form",
      *(12 * averaged_tensor - (Q**2 * metric + 2 * qrest * qrest.T)))
# Verify covariance explicitly under a boost, complementing the rest-frame integral.
rapidity = sp.symbols("rapidity", real=True)
B = sp.Matrix([[sp.cosh(rapidity), 0, 0, sp.sinh(rapidity)], [0, 1, 0, 0], [0, 0, 1, 0],
               [sp.sinh(rapidity), 0, 0, sp.cosh(rapidity)]])
qboost = B * qrest
check("the averaged tensor transforms with both contravariant indices",
      *(12 * B * averaged_tensor * B.T - (Q**2 * metric + 2 * qboost * qboost.T)))
# For a partially polarised allowed cobalt transition the spin ensemble gives the same coefficient linearly in the polarisation.
pol = sp.symbols("P", real=True)
rho_spin = sp.diag((1 + pol) / 2, (1 - pol) / 2)
check("cobalt angular distribution for a partially polarised ensemble",
      sp.trace(rho_spin * (E_ * sp.eye(2) - P_ * turned)) / E_
      - (1 - pol * P_ / E_ * sp.cos(th_)))
# A muon at rest with its spin s along z: |ℳ|² ∝ ((p − m s)·k̄)(p_e·k). Over all ways of the neutrinos, ∫ k̄^α k^β ∝ q² g^αβ + 2 q^α q^β.
m4 = sp.symbols("m", positive=True)
flat = sp.diag(1, -1, -1, -1)
pm, sm = sp.Matrix([m4, 0, 0, 0]), sp.Matrix([0, 0, 0, 1])
pe = m4 * x_ / 2 * sp.Matrix([1, sp.sqrt(1 - c_**2), 0, c_])
qq = pm - pe
low4 = lambda a, b: (a.T * flat * b)[0]
lead = pm - m4 * sm
muon = sp.expand((low4(qq, qq) * low4(lead, pe) + 2 * low4(lead, qq) * low4(pe, qq)) * x_)
check("a muon's electrons leave as x² (3 − 2x − (2x − 1) cos θ)", sp.simplify(muon / muon.subs({x_: sp.Rational(1, 2), c_: 0}) - 2 * x_**2 * (3 - 2 * x_ - (2 * x_ - 1) * c_)))
# Keep the overall normalisation explicit instead of dividing by a sample point.
lead_pol = pm - pol * m4 * sm
contracted = sp.expand((low4(qq, qq) * low4(lead_pol, pe) + 2 * low4(lead_pol, qq) * low4(pe, qq)) * x_)
michel = x_**2 * (3 - 2 * x_ - pol * (2 * x_ - 1) * c_)
check("Michel polynomial including arbitrary longitudinal polarisation and mass scale",
      contracted - m4**4 / 2 * michel)
# The x=0 differential rate vanishes; the conditional angular shape is its limiting shape, not a finite event rate there.
check("energy-integrated Michel shape and total probability",
      sp.integrate(michel, (x_, 0, 1)) - (1 - pol * c_ / 3) / 2,
      sp.integrate(sp.integrate(michel, (x_, 0, 1)), (c_, -1, 1)) - 1)
# Compare the actual JS angular coefficient and hemisphere probability for both charge conventions,
# with zero, partial and full polarisation and energy/speed endpoints.
samples = json.loads(subprocess.check_output(["node", "--input-type=module", "-e", """
import { lean, withSpin } from "./demos/parts/handedness.js";
const rows = [];
for (const scene of ["cobalt", "muon"]) for (const side of ["matter", "anti"])
  for (const lined of [0, .25, 1]) for (const value of [0, .125, .5, .9, 1]) {
    const a = lean(scene, side, { speed: value, share: value, lined });
    rows.push({ scene, side, lined, value, a, fraction: withSpin(a) });
  }
console.log(JSON.stringify(rows));
"""], cwd=root, text=True))
for row in samples:
    v, P = sp.Rational(str(row["value"])), sp.Rational(str(row["lined"]))
    sign = 1 if row["side"] == "matter" else -1
    a = -sign * P * (v if row["scene"] == "cobalt" else (2 * v - 1) / (3 - 2 * v))
    assert -1 <= a <= 1, row
    assert np.isclose(row["a"], float(a), rtol=1e-13, atol=1e-15), row
    fraction = sp.integrate((1 + a * c_) / 2, (c_, 0, 1))
    assert np.isclose(row["fraction"], float(fraction), rtol=1e-13, atol=1e-15), row
assert len(samples) == 60
print("ok  60 mirror angular-coefficient and hemisphere-fraction cases, including charge and endpoints")

u_, a_ = sp.symbols("u a", real=True)
at_ = (4 * u_ - 2 + a_) / (1 + sp.sqrt(1 - a_ * (2 - a_ - 4 * u_)))
check("and the angles that the lab draws have these shares", *[sp.nsimplify(sp.simplify(((1 + at_) / 2 + a_ * (at_**2 - 1) / 4 - u_).subs({a_: A, u_: U}))) for A in (sp.Rational(-9, 25), 1, -1, sp.Rational(2, 3)) for U in (0, sp.Rational(1, 5), sp.Rational(7, 10), 1)])
# Jarlskog's number from the three angles and the phase, and the lab's
t12, t23, t13, dl = sp.symbols("t12 t23 t13 delta", real=True)
s1, c1, s2_, c2, s3, c3 = sp.sin(t12), sp.cos(t12), sp.sin(t23), sp.cos(t23), sp.sin(t13), sp.cos(t13)
phase = sp.exp(sp.I * dl)
Vus, Vcb, Vub, Vcs = s1 * c3, s2_ * c3, s3 / phase, c1 * c2 - s1 * s2_ * s3 * phase
J = sp.im(sp.expand(Vus * Vcb * sp.conjugate(Vub) * sp.conjugate(Vcs)))
check("Im(V_us V_cb V_ub* V_cs*) = c₁₂ c₂₃ c₁₃² s₁₂ s₂₃ s₁₃ sin δ, so it is gone without the phase", sp.simplify(J - c1 * c2 * c3**2 * s1 * s2_ * s3 * sp.sin(dl)))
mirror = json.loads(subprocess.check_output(["node", "--input-type=module", "-e", """
import { jarlskog, leftHalf, lean } from "./demos/parts/handedness.js";
console.log(JSON.stringify({ j: jarlskog(), left: leftHalf("left", "matter", 0.6), anti: leftHalf("left", "anti", 0.6), cobalt: lean("cobalt", "matter", { speed: 0.6, lined: 1 }), muon: lean("muon", "matter", { share: 0.9, lined: 1 }) }));
"""], cwd=root, text=True))
known = [float(J.subs({t12: sp.asin(0.22501), t23: sp.asin(0.04183), t13: sp.asin(0.003732), dl: 1.147}).evalf()), 0.8, 0.2, -0.6, -0.8 / 1.2]
assert np.allclose(list(mirror.values()), known, rtol=1e-9), (mirror, known)
print("ok  the lab's mirror has these numbers")

print(f"{passed} checks: rules from the Lagrangian, integrals, the lab's tables, and its mirror")
