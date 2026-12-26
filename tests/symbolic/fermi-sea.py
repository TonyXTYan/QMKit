"""What docs/fermi-sea.md states, derived with SymPy: `python3 tests/symbolic/fermi-sea.py`.

The last part needs NumPy, and Node for the lab's own theory. It solves the equation of a condensate among fermions with the condensate's energy of motion kept,
and compares where the two collapse with what the lab says, which leaves that energy out.
"""
import itertools
import json
import shutil
import subprocess
from pathlib import Path

import numpy as np
import sympy as sp
from sympy import Rational as R, exp, log, oo, pi, sqrt

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(z)
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


def near(what, got, want, by):
    global passed
    if not abs(got - want) <= by:
        raise AssertionError(f"{what}: {got}, not {want}")
    passed += 1
    print("ok ", f"{what}: {float(got):.4g}")


x, y, u, q, E = sp.symbols("x y u q E", positive=True)
n = sp.symbols("n", integer=True, nonnegative=True)

# --- one level ---------------------------------------------------------------------------------------------------------------------
w = exp(-x)
fermi, bose = 1 / (exp(x) + 1), 1 / (exp(x) - 1)
r = sp.symbols("r", positive=True)  # e^{-x}, below 1
geometric = 1 / (1 - r)
check("the bosons' weights add up to a geometric series", sp.series(geometric, r, 0, 9).removeO() - sum(r**k for k in range(9)))
check("a level's mean number is -d log Z/dx, for both", -sp.diff(log(1 + w), x) - fermi, -sp.diff(log(geometric.subs(r, w)), x) - bose)
check("both differ from the classical e^-x by a share that is themselves", w - fermi - w * fermi, bose - w - w * bose)

# --- atoms on a line ---------------------------------------------------------------------------------------------------------------
TOP = 13
for N in range(1, 6):
    counted = {0: 0, 1: 0}
    for apart in counted:
        lists = itertools.combinations_with_replacement(range(TOP), N) if apart == 0 else itertools.combinations(range(TOP + N), N)
        step = N * (N - 1) // 2 if apart else 0
        counted[apart] = sp.Poly(sum(q ** (sum(levels) - step) for levels in lists if sum(levels) - step < TOP) + 0 * q, q)
    product = sp.Mul(*[1 / (1 - q**k) for k in range(1, N + 1)])
    check(f"{N} atoms: fermions less the staircase have the bosons' sum of states, which is the product", counted[0] - counted[1],
          sp.series(product, q, 0, TOP).removeO() - counted[0].as_expr())
b = sp.symbols("b", positive=True)
check("each factor adds k q^k/(1 - q^k) to the energy", *[-sp.diff(-log(1 - exp(-b * k)), b) - k * exp(-b * k) / (1 - exp(-b * k)) for k in (1, 2, 5)])

# --- the integrals of Fermi and Dirac ------------------------------------------------------------------------------------------------
for s in (2, 3, 4):
    odd, even = 2 * n + 1, 2 * n + 2
    check(f"order {s}: -Li(-z) = Li(z) - 2^(1-s) Li(z^2), power by power", -((-1) ** odd) / odd**s - 1 / odd**s,
          -((-1) ** even) / even**s - (1 / even**s - 2 ** sp.Integer(1 - s) / (n + 1) ** s))
F1 = log(1 + exp(u))
sums = {1: u, 2: pi**2 / 6 + u**2 / 2, 3: u * (pi**2 / 6 + u**2 / 6), 4: R(7, 10) * (pi**2 / 6) ** 2 + u**2 / 2 * (pi**2 / 6 + u**2 / 12)}
check("F1(u) - F1(-u) = u", sp.expand_log(sp.simplify(F1 - F1.subs(u, -u) - u), force=True))
check("the sums with F(-u) have each other as slopes, as the orders do", *[sp.diff(sums[s], u) - sums[s - 1] for s in (2, 3, 4)])
eta = lambda s: (1 - 2 ** sp.Integer(1 - s)) * sp.zeta(s)  # F_s(0)
check("and the right value at 0", sums[2].subs(u, 0) - 2 * eta(2), sums[3].subs(u, 0), sums[4].subs(u, 0) - 2 * eta(4))

# --- a trapped gas -----------------------------------------------------------------------------------------------------------------
N, EF, t = sp.symbols("N E_F t", positive=True)
states = E**2 / 2
check("below E there are E^3/6 levels, and filled to E_F they hold 3/4 E_F each", sp.integrate(states, (E, 0, EF)) - EF**3 / 6,
      sp.integrate(E * states, (E, 0, EF)) / sp.integrate(states, (E, 0, EF)) - R(3, 4) * EF)
k = sp.symbols("k", integer=True, nonnegative=True)
check("one by one they are (n + 1)(n + 2)(n + 3)/6", sp.summation((k + 1) * (k + 2) / 2, (k, 0, n)) - (n + 1) * (n + 2) * (n + 3) / 6)
near("kT_c over E_F, for as many atoms of the same mass", float((6 * sp.zeta(3)) ** R(-1, 3)), 0.518, 5e-4)
check("a gas alone holds pi^2/8 in the lab's units", sp.integrate((1 - x**2) ** R(3, 2) * 4 * pi * x**2, (x, 0, 1)) - pi**2 / 8)

# --- two gases that touch ----------------------------------------------------------------------------------------------------------
A, Ubb, Ubf, nf, nb, mf, mb, hbar, abb, abf, kf, a = sp.symbols("A U_bb U_bf n_f n_b m_f m_b hbar a_bb a_bf k_f a", positive=True)
energy = R(3, 5) * A * nf ** R(5, 3) + Ubb * nb**2 / 2 + Ubf * nb * nf
check("the chemical potentials", sp.diff(energy, nf) - (A * nf ** R(2, 3) + Ubf * nb), sp.diff(energy, nb) - (Ubb * nb + Ubf * nf))
mr = mf * mb / (mf + mb)
SI = {A: hbar**2 * (6 * pi**2) ** R(2, 3) / (2 * mf), Ubb: 4 * pi * hbar**2 * abb / mb, Ubf: 2 * pi * hbar**2 * abf / mr}
star = 2 * pi * mr**2 / (mf * mb) * abb / abf**2
bent = sp.det(sp.hessian(energy, (nf, nb)))
check("stable up to k*, where the energy stops curving up", bent.subs(SI).subs(nf, star**3 / (6 * pi**2)))
assert bent.subs(SI).subs(nf, (star / 2) ** 3 / (6 * pi**2)).subs({hbar: 1, mf: 2, mb: 3, abb: 1, abf: 5}) > 0
pressure = lambda e, *names: sum(v * sp.diff(e, v) for v in names) - e
pf, pb = pressure(energy.subs(nb, 0), nf), pressure(energy.subs(nf, 0), nb)
check("the pressures of the two alone", pf - R(2, 5) * A * nf ** R(5, 3), pb - Ubb * nb**2 / 2)
beside = sqrt(R(4, 5) * A * nf ** R(5, 3) / Ubb)
check("beside each other at equal pressure", pb.subs(nb, beside) - pf)
gain = (Ubf * beside / (A * nf ** R(2, 3))).subs(SI).subs(nf, kf**3 / (6 * pi**2))
check("a fermion stays out from 15/8 k* on", gain.subs(kf, R(15, 8) * star) - 1)
assert gain.subs(kf, 2 * star).subs({hbar: 1, mf: 2, mb: 3, abb: 1, abf: 5}).evalf() > 1
near("lithium-6 beside potassium-41: a over sqrt(a_bb/k_f)", float(sqrt(R(15, 8) * 2 * pi * (mr**2 / (mf * mb)).subs({mf: 6.0151, mb: 40.9618}))), 1.15, 0.005)

spins = R(3, 5) * A * (nf ** R(5, 3) + nb ** R(5, 3)) + Ubf * nf * nb
equal = sp.det(sp.hessian(spins, (nf, nb))).subs(nb, nf)
equal = equal.subs({A: SI[A], Ubf: 4 * pi * hbar**2 * a / mf}).subs(nf, kf**3 / (6 * pi**2))
check("two spin states part or collapse at k_f a = pi/2", equal.subs(a, pi / (2 * kf)))
# The energy per atom of two equal spin states over E_F: 3/5 + 2/(3 pi) k a + 4(11 - 2 log 2)/(35 pi^2) (k a)^2. The first two are derived here, the last is Lee and Yang's.
check("the term that is kept is 2/(3 pi) k a", sp.powdenest((spins / (2 * nf)).subs(nb, nf).subs({A: SI[A], Ubf: 4 * pi * hbar**2 * a / mf}).subs(nf, kf**3 / (6 * pi**2)) / (hbar**2 * kf**2 / (2 * mf)), force=True)
      - (R(3, 5) + 2 / (3 * pi) * kf * a))
near("the next term over it, for each k a", float(4 * (11 - 2 * log(2)) / (35 * pi**2) / (2 / (3 * pi))), 0.52, 0.006)
near("the factor of the temperature of pairing", float((2 / sp.E) ** R(7, 3) * exp(sp.EulerGamma) / pi), 0.28, 0.005)

# Every length stretched by s: motion goes as s^-2, contact as s^-3 and the trap as s^2, so at rest 2 T + 3 I = 2 V.
s, T, I, V = sp.symbols("s T I V", positive=True)
check("the virial theorem", sp.diff(T / s**2 + I / s**3 + V * s**2, s).subs(s, 1) + (2 * T + 3 * I - 2 * V))

# The units of demos/parts/mixture.js: E the Fermi energy, n0 the density that belongs to it, k0 its wave number.
k0 = sp.symbols("k_0", positive=True)
unit = k0**3 / (6 * pi**2) / (hbar**2 * k0**2 / (2 * mf))
B, C = SI[Ubb] * unit, SI[Ubf] * unit
check("the lab's b and c", B - R(4, 3) / pi * mf / mb * k0 * abb, C - R(2, 3) / pi * (1 + mf / mb) * k0 * abf)
check("its limit 2b/3c^2 is k* over k0", 2 * B / (3 * C**2) - star / k0)


# --- a solver that keeps the condensate's energy of motion ------------------------------------------------------------------------
def collapse(atoms, own, points=420):
    """The attraction -a_BF at which as many fermions and bosons collapse, in a round trap with m = hbar = omega = 1 for both. u = r psi on a line of points."""
    n, R0 = points, 1.25 * np.sqrt(2 * (6 * atoms) ** (1 / 3))
    r = (np.arange(n) + 1) * R0 / (n + 1)
    h, trap = r[0], r * r / 2
    motion = np.diag(np.full(n, 1 / h**2)) - np.diag(np.full(n - 1, 0.5 / h**2), 1) - np.diag(np.full(n - 1, 0.5 / h**2), -1)

    def equations(z, g):
        f, mu_b, mu_f = z[:n], z[n], z[n + 1]
        bosons = f * f / (4 * np.pi * r * r)
        room = np.maximum(mu_f - trap - g * bosons, 0)
        fermions, slope = (2 * room) ** 1.5 / (6 * np.pi**2), np.sqrt(2 * room) / (2 * np.pi**2)
        shell = 4 * np.pi * r * r * h
        off = np.r_[motion @ f + (trap + 4 * np.pi * own * bosons + g * fermions - mu_b) * f, h * f @ f / atoms - 1, shell @ fermions / atoms - 1]
        J = np.zeros((n + 2, n + 2))
        more = f / (2 * np.pi * r * r)
        J[:n, :n] = motion + np.diag(trap + 12 * np.pi * own * bosons + g * fermions - mu_b - g * g * slope * more * f)
        J[:n, n], J[:n, n + 1], J[n, :n] = -f, g * slope * f, 2 * h * f / atoms
        J[n + 1, :n], J[n + 1, n + 1] = -shell * slope * g * more / atoms, shell @ slope / atoms
        return off, J

    def settle(z, g):
        for _ in range(40):
            off, J = equations(z, g)
            step = np.linalg.solve(J, -off)
            size, move = np.abs(z[:n]).max(), np.abs(step[:n]).max()
            z = z + min(1, 0.3 * size / move) * step
            if move < 1e-7 * size:
                return z
        return None

    mu = (15 * atoms * own) ** 0.4 / 2
    start = np.maximum(mu - trap, 0) / (4 * np.pi * own) + 1e-6 * np.exp(-trap / (2 * mu))
    z, at, step = settle(np.r_[np.sqrt(4 * np.pi * start) * r, mu, (6 * atoms) ** (1 / 3)], 0.0), 0.0, own * 2
    while step > 5e-3 * own:
        to = settle(z, -4 * np.pi * (at + step))
        if to is not None and to[:n].min() > -1e-2 * to[:n].max() and np.max(to[:n] / r) < 6 * np.max(z[:n] / r):
            z, at = to, at + step
        else:
            step /= 2
    return at


if shutil.which("node") is None:
    print("left out: the comparison of the collapse, which needs Node")
else:
    module = (Path(__file__).resolve().parents[2] / "demos/parts/mixture.js").as_uri()
    for atoms, own, off in [(1e4, 0.001, 0.06), (1e5, 0.003, 0.01)]:
        wave = np.sqrt(2 * (6 * atoms) ** (1 / 3))
        strong = 4 / (3 * np.pi) * wave  # both masses equal, so a length times this is b or c
        script = f"import {{ trapped }} from {json.dumps(module)}; console.log(trapped({{ ratio: 1, b: {strong * own}, c: {-strong * 0.03} }}).most)"
        lab = -float(subprocess.run(["node", "--input-type=module", "-e", script], check=True, capture_output=True, text=True).stdout) / strong
        full = collapse(atoms, own)
        near(f"{atoms:.0e} atoms of each: with the energy of motion the collapse takes this much more attraction", full / lab - 1, off, 0.008)

print(passed, "passed")
