"""What docs/laser-amplifier.md states, derived with SymPy, and the lab's numbers against it: `python3 tests/symbolic/laser-amplifier.py`.

The first part takes nothing from the lab. The second asks demos/parts/amplify.js, for which it needs node. laser-amplifier.wls beside this file has the first part in the Wolfram Language.
"""
import json
import pathlib
import subprocess

import sympy as sp
from sympy import exp, log, oo

passed = 0

def check(what, *zero):
    global passed
    for z in zero:
        if sp.simplify(sp.sympify(z)) != 0:
            raise AssertionError(f"{what}: {sp.simplify(z)} is not 0")
    passed += 1
    print("ok ", what)

def near(what, *pairs, to=1e-9):
    global passed
    for got, want in pairs:
        if abs(float(got) - float(want)) > to * max(abs(float(want)), 1e-12):
            raise AssertionError(f"{what}: {got} is not {want}")
    passed += 1
    print("ok ", what)

a, b, z, n0, x, G, Q = sp.symbols("a b z n_0 x G Q", positive=True)

# --- the master equation, by its generating function g(x, z) = sum p_n x^n: dg/dz = (x - 1)(a x - b) dg/dx + a (x - 1) g ---
E = exp((a - b) * z)
s_ = a / (a - b) * (E - 1)
bottom = 1 + s_ * (1 - x)
gen = (1 / bottom) * (1 - E * (1 - x) / bottom) ** n0
check("the generating function of pulses that start with n_0 photons solves the master equation",
      sp.diff(gen, z) - (x - 1) * (a * x - b) * sp.diff(gen, x) - a * (x - 1) * gen, gen.subs(z, 0) - x**n0)
first = sp.simplify(sp.diff(gen, x).subs(x, 1))
second = sp.simplify(sp.diff(gen, x, 2).subs(x, 1))
var = second + first - first**2
check("the mean is G n_0 + S", first - (E * n0 + s_))
check("the spread is n_0 G(G - 1)(a + b)/(a - b) + S(S + 1)", var - (n0 * E * (E - 1) * (a + b) / (a - b) + s_ * (s_ + 1)))
square = var + first**2
check("the rates of the mean and of the mean square", sp.diff(first, z) - ((a - b) * first + a), sp.diff(square, z) - (2 * (a - b) * square + (3 * a + b) * first + a))
check("nothing in: the spread of thermal light", var.subs(n0, 0) - (first * (first + 1)).subs(n0, 0))
check("where as many atoms give as take, a z photons come by themselves", sp.limit(s_, b, a) - a * z)

# --- noise ---
m = sp.symbols("m", positive=True)
poissonian = m * E * (E - 1) * (a + b) / (a - b) + s_ * (s_ + 1) + E**2 * m  # the scatter of what goes in, on top
check("a beam from a laser comes out with G m (1 + 2 S) + S(S + 1)", poissonian - (E * m * (1 + 2 * s_) + s_ * (s_ + 1)))
check("so the noise figure of strong light is (1 + 2 S)/G", sp.limit(m / ((E * m + s_) ** 2 / poissonian), m, oo) - (1 + 2 * s_) / E)
check("which without greedy atoms is 2 - 1/G", ((1 + 2 * s_) / E).subs(b, 0) - (2 - 1 / E.subs(b, 0)))
check("and with them more by 2 b/(a - b) (1 - 1/G)", (1 + 2 * s_) / E - (2 - 1 / E) - 2 * b / (a - b) * (1 - 1 / E))

check("sqrt(G) a + sqrt(G - 1) b+ keeps the commutator", sp.sqrt(G) ** 2 - sp.sqrt(G - 1) ** 2 - 1)

# --- Frantz and Nodvik: u photons have gone in up to now, L(z) is Q times the atoms up to z ---
u, L = sp.symbols("u L", positive=True)
out = log(1 + exp(L) * (exp(Q * u) - 1)) / Q  # photons that have come past z, for ln G = L up to there
held = sp.diff(out, L)  # dn/dz = Q n N, so what has gone from the atoms before is seen in the light
check("Frantz and Nodvik: the light that passes grows by Q N, and the atoms go with it",
      # flux = d out/du; d ln(flux)/dL must be N/N_0 = 1 - Q * (what has passed taken) with dN/du = -Q flux N
      sp.diff(sp.diff(log(sp.diff(out, u)), L), u) + Q * sp.diff(out, u) * sp.diff(log(sp.diff(out, u)), L))
check("it starts from all atoms and from the light that goes in", sp.diff(log(sp.diff(out, u)), L).subs(u, 0) - 1, out.subs(L, 0) - u)
check("weak light grows by G", sp.limit(out / u, u, 0) - exp(L))
check("strong light gains L/Q, all that there was", sp.limit(out - u, u, oo) - L / Q)

# --- atoms that light takes up and down ---

k = sp.symbols("k", integer=True, nonnegative=True)
back = (1 - (1 - 2 * Q) ** k) / 2
check("k tries of an atom that goes both ways: (1 - (1 - 2Q)^k)/2", sp.expand(back * (1 - Q) + (1 - back) * Q - (1 - (1 - 2 * Q) ** (k + 1)) / 2).simplify())

# --- the lab ---
home = pathlib.Path(__file__).resolve().parents[2]
ask = """
import * as A from "./demos/parts/amplify.js";
const shares = [0.1, 0.3, 0.5, 0.7, 0.95];
console.log(JSON.stringify({ ...A.FIELD, gain: shares.map((u) => [u, A.gain(u), A.gain(u, true), A.spill(u), A.spill(u, 1, true), A.spill(u, 3, true)]), figure: A.figure(20, 19), emptied: A.emptied(12, 9, 28), odds: A.odds([0, 0, 1], { share: 0.02 }).slice(0, 9) }));
"""
lab = json.loads(subprocess.run(["node", "--input-type=module", "-e", ask], cwd=home, check=True, capture_output=True, text=True).stdout)
N, q = lab["atoms"], lab["chance"]
for share, plain, greedy, byitself, both, three in lab["gain"]:
    up, dn = sp.Rational(str(share)) * N * sp.Rational(str(q)), (1 - sp.Rational(str(share))) * N * sp.Rational(str(q))
    of = lambda k: float((up / (up - dn) * (exp((up - dn) * k) - 1)) if up != dn else up * k)
    near(f"gain and light by chance with {share} lifted", (plain, (1 + q) ** (N * share)), (byitself, plain - 1), (greedy, float(exp(up - dn))), (both, of(1)), (three, of(3)))
near("figure() and emptied()", (lab["figure"], (1 + 2 * 19) / 20), (lab["emptied"], float(28 * log(1 + 9 * (exp(sp.Rational(12, 28)) - 1)))))
# Two photons past so few lifted atoms: by hand, over how many there are.
chances = [0.0] * 9
for many in range(0, 20):
    weight = float(sp.binomial(N, many)) * 0.02**many * 0.98 ** (N - many)
    p = [0.0] * 40
    p[2] = 1.0
    for _ in range(many):
        for i in range(38, 1, -1):
            go = p[i] * (1 - (1 - q) ** (i + 1))
            p[i + 1] += go
            p[i] -= go
    chances = [c + weight * v for c, v in zip(chances, p)]
near("odds() against a sum over the number of lifted atoms", *((g, w) for g, w in zip(lab["odds"][2:7], chances[2:7])), to=2e-3)

print(f"{passed} checks")
