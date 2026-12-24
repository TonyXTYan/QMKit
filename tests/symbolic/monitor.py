"""The step of `lindblad.monitor` and the `measurement` conventions, derived with SymPy: `python3 tests/symbolic/monitor.py`.

The first half is algebra with operators that do not commute, for any system. The second takes a few small systems with entries that are fractions, does
a step of them as a power series in √dt without rounding, and reads the order of the error off it. It needs SymPy and NumPy and takes a few seconds.
"""
import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp
from sympy import I, Rational as R

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "python"))
from qmkit import conventions                                 # noqa: E402

passed = 0


def check(what, *zero):
    """All of these vanish."""
    global passed
    for z in zero:
        if sp.expand(z) != 0:
            raise AssertionError(f"{what}: {sp.expand(z)} is not 0")
    passed += 1
    print("ok ", what)


# 1. FOR ANY SYSTEM ------------------------------------------------------------------------------------------------------------------------------
H, r, x = sp.symbols("H r x", commutative=False)              # H and the observable x are their own adjoints; r is the state
hb, eta, eta2, u = sp.symbols("hbar eta eta_2 u", positive=True)
cr, ci = sp.symbols("cr ci", real=True)
c, cs = cr + I * ci, cr - I * ci                              # a number and its conjugate
(L, Ld), (M, Md) = (sp.symbols(f"{n} {n}d", commutative=False) for n in "LM")
F = sp.Symbol("F", commutative=False)

loss = lambda L, Ld, r: L * r * Ld - (Ld * L * r + r * Ld * L) / 2
turn = lambda H, r: -I / hb * (H * r - r * H)
tell = lambda L, Ld, e, r: sp.sqrt(e) * (L * r + r * Ld)      # 𝓑

G = -I * H / hb - (Ld * L + Md * M) / 2 - (eta * L * L + eta2 * M * M) / 2     # the code's `_G`: −iH/ħ − ½ΣL†L − ½ΣηL²
Gd = I * H / hb - (Ld * L + Md * M) / 2 - (eta * Ld * Ld + eta2 * Md * Md) / 2
left = turn(H, r) + loss(L, Ld, r) + loss(M, Md, r) - (tell(L, Ld, eta, tell(L, Ld, eta, r)) + tell(M, Md, eta2, tell(M, Md, eta2, r))) / 2
check("𝓛 − ½Σ𝓑² is ρ → Gρ + ρG† + Σ(1 − η)LρL†, which has no part that could make a chance negative",
      left - (G * r + r * Gd + (1 - eta) * L * r * Ld + (1 - eta2) * M * r * Md))
check("two 𝓑 commute if their jumps do", sp.expand(tell(L, Ld, eta, tell(M, Md, eta2, r)) - tell(M, Md, eta2, tell(L, Ld, eta, r))
      - sp.sqrt(eta * eta2) * ((L * M - M * L) * r + r * (Md * Ld - Ld * Md))))
check("without its middle c a jump moves the state as before, if iħ(c*L − cL†)/2 goes to H",
      loss(L + c, Ld + cs, r) - loss(L, Ld, r) - turn(I * hb / 2 * (cs * L - c * Ld), r))
check("and what it tells changes by 2√η Re c times the state", tell(L + c, Ld + cs, eta, r) - tell(L, Ld, eta, r) - 2 * sp.sqrt(eta) * cr * r)

# What a step's record is on average: the trace of c𝓛ρ, moved from ρ to c, letter by letter under the trace.


def trace(e):
    """The trace of a sum of products, each turned round until r stands first."""
    out = 0
    for term in sp.Add.make_args(sp.expand(e)):
        number, letters = term.args_cnc()
        letters = [w for v in letters for w in ([v.base] * v.exp if v.is_Pow else [v])]
        at = letters.index(r)
        out += sp.Mul(*number) * sp.Mul(*letters[at:], *letters[:at])
    return sp.expand(out)


G0, G0d = -I * H / hb - Ld * L / 2, I * H / hb - Ld * L / 2
seen = sp.sqrt(eta) * (L + Ld)
drive = -I * F / hb
check("the mean of a step's record", trace(seen * (turn(H + u * F, r) + loss(L, Ld, r)))
      - trace((G0d * seen + seen * G0 + Ld * seen * L + u * (seen * drive - drive * seen)) * r))
check("and how the noise at one moment shows in the record at a later one", trace(seen * tell(M, Md, eta2, r))
      - trace(sp.sqrt(eta2) * (seen * M + Md * seen) * r))

# 2. FOUR WAYS TO WRITE A STRENGTH ---------------------------------------------------------------------------------------------------------------
k = sp.Symbol("k", positive=True)
ways = {name: sp.nsimplify(factor) * k**power for name, (factor, power) in conventions._TABLES["measurement"].items()}
double = x * x * r - 2 * x * r * x + r * x * x                # [x, [x, ρ]]
check("jump, double_commutator", ways["jump"] * loss(x, x, r) + ways["double_commutator"] * double)
# The record √k⟨x + x⟩ + dW/dt over 2√k is ⟨x⟩ + dW/(2√k dt), and a noise dW/√λ has the density 1/λ.
check("record, noise", (tell(sp.sqrt(k) * x, sp.sqrt(k) * x, 1, r) / (2 * sp.sqrt(k))) - (x * r + r * x) / 2, ways["record"] - (2 * sp.sqrt(k)) ** 2, ways["noise"] - 1 / ways["record"])

# 3. THE ORDER OF A STEP -------------------------------------------------------------------------------------------------------------------------
TOP = 6                                                       # powers of s = √dt that are kept: up to dt³


class Series:
    """A matrix whose entries are polynomials in s and in one normal number for each jump, with coefficients a + bi of fractions."""

    def __init__(self, terms):
        self.terms = {key: v for key, v in terms.items() if key[0] <= TOP and any(z != (0, 0) for row in v for z in row)}

    def __add__(self, other):
        out = dict(self.terms)
        for key, v in other.terms.items():
            out[key] = [[plus(a, b) for a, b in zip(p, q)] for p, q in zip(out[key], v)] if key in out else v
        return Series(out)

    def __matmul__(self, other):
        out = Series({})
        for p, a in self.terms.items():
            more = {}
            for q, b in other.terms.items():
                if p[0] + q[0] <= TOP:
                    more[tuple(i + j for i, j in zip(p, q))] = product(a, b)
            out = out + Series(more)
        return out

    def times(self, number, power=None):
        power = power or (0,) * JUMPS1
        return Series({tuple(i + j for i, j in zip(key, power)): [[times(z, (Fraction(number), Fraction(0))) for z in row] for row in v] for key, v in self.terms.items()})


plus = lambda a, b: (a[0] + b[0], a[1] + b[1])
times = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
JUMPS1 = 3                                                    # s, and room for two jumps


def product(a, b):
    out = []
    for row in a:
        line = []
        for j in range(len(b[0])):
            total = (Fraction(0), Fraction(0))
            for z, other in zip(row, b):
                total = plus(total, times(z, other[j]))
            line.append(total)
        out.append(line)
    return out


def matrix(rows):
    return [[(Fraction(sp.re(z).p, sp.re(z).q), Fraction(sp.im(z).p, sp.im(z).q)) for z in map(sp.sympify, row)] for row in rows]


def exponential(A, v):
    """e^A v, where every term of A has a power of s."""
    out, term = v, v
    for n in range(1, TOP + 1):
        term = (A @ term).times(Fraction(1, n))
        out = out + term
    return out


def error(H, jumps, eta, rho):
    """The powers of s in the mean over the noise of a step, as the code takes it, less e^(𝓛dt)ρ."""
    n = H.rows
    one = sp.eye(n)
    kron = sp.kronecker_product
    G = -I * H - sum((L.H * L for L in jumps), sp.zeros(n)) / 2
    whole = kron(G, one) + kron(one, G.conjugate()) + sum((kron(L, L.conjugate()) for L in jumps), sp.zeros(n * n))
    kicks = [root * (kron(L, one) + kron(one, L.conjugate())) for root, L in zip(eta, jumps)]     # `eta` holds the roots, so that they are fractions
    halves = (whole - sum((B * B for B in kicks), sp.zeros(n * n)) / 2) / 2
    trace = sp.Matrix([[1 if i % (n + 1) == 0 else 0 for i in range(n * n)]])
    vec = rho.reshape(n * n, 1)
    mean = lambda A: (trace * A * vec)[0]
    now = [mean(B) for B in kicks]
    zero, s2 = (0,) * JUMPS1, (2,) + (0,) * (JUMPS1 - 1)
    state = Series({zero: matrix(vec.tolist())})
    const = lambda A, power=zero: Series({power: matrix(A.tolist())})
    half = const(halves, s2)
    out = exponential(half, state)
    exponents = []
    for j, B in enumerate(kicks):                             # B·(record·dt), with the record that `step` draws
        dy = {s2: now[j], (4, 0, 0): mean(B * whole) / 2}
        for i, A in enumerate(kicks):
            noise = tuple(int(i == q) for q in range(JUMPS1 - 1))
            dy[(3, *noise)] = dy.get((3, *noise), 0) + (mean(B * A + A * B) / 2 - now[i] * now[j]) / 2
            if i == j:
                dy[(1, *noise)] = 1
        exponents.append(sum((const(B * v, p) for p, v in dy.items()), Series({})))
    there = [E.times(Fraction(1, 2)) for E in exponents[:-1]]
    for E in there + exponents[-1:] + there[::-1]:
        out = exponential(E, out)
    out = exponential(half, out)
    # Brought to trace 1: 1/(1 + w) = 1 − w + w² − …
    total = const(trace) @ out
    w = Series({p: v for p, v in total.terms.items() if p != zero})
    inverse = term = Series({zero: matrix([[1]])})
    for _ in range(TOP):
        term = (term @ w).times(-1)
        inverse = inverse + term
    out = out @ inverse
    averaged = {}
    for (power, *noises), v in out.terms.items():             # E ξ^(2n) = 1·3·…·(2n − 1), and odd powers vanish
        if all(e % 2 == 0 for e in noises):
            weight = Fraction(int(sp.prod([sp.factorial2(e - 1) for e in noises])))
            averaged = (Series(averaged) + Series({(power, 0, 0): v}).times(weight)).terms
    true = exponential(const(whole, s2), state)
    return sorted({key[0] for key in (Series(averaged) + true.times(-1)).terms})


up, side, turned = sp.Matrix([[1, 0], [0, -1]]), sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]])
fall = sp.Matrix([[0, 1], [0, 0]])
rho = sp.Matrix([[R(2, 3), R(1, 5) - I / 7], [R(1, 5) + I / 7, R(1, 3)]])
H2 = R(3, 10) * up + R(2, 5) * side
three = sp.Matrix(3, 3, [R(1, 2), I / 9, 0, -I / 9, R(3, 10), R(1, 11), 0, R(1, 11), R(1, 5)])
H3 = sp.Matrix(3, 3, [0, R(1, 2), 0, R(1, 2), R(1, 3), I / 4, 0, -I / 4, -1])
alone = [("a fall, all seen", H2, [fall], [1], rho), ("a fall, partly seen", H2, [fall], [R(3, 5)], rho),
         ("two that commute", H3, [sp.diag(1, 0, -1), sp.diag(R(1, 2), -R(1, 4), -R(1, 4))], [R(1, 2), 1], three)]
for name, *system in alone:
    powers = error(*system)
    assert powers == [6], (name, powers)
    check(f"on average a step is off by dt³: {name}")
powers = error(H2, [up / 2, side / 3], [1, R(1, 2)], rho)
assert powers[0] == 4 and all(p % 2 == 0 for p in powers), powers
check("and by dt² if two jumps that do not commute are watched")
print(f"{passed} statements hold")
