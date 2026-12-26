"""What docs/laser-cooling.md says about cooling with light, derived with SymPy: how a beam is shared out among the three lines, the friction, the spring and the
temperature of slow atoms, the spread that photons leave, and how close the formula for the push comes to the optical Bloch equations.

    python tests/symbolic/cooling.py
"""

import pathlib
import sys

import numpy as np
import sympy as sp

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "python"))
from qmkit import cooling  # noqa: E402

checks = 0


def same(what, a, b=0):
    global checks
    assert sp.simplify(a - b) == 0, f"{what}: {sp.simplify(a - b)} is left"
    checks += 1


def true(what, it):
    global checks
    assert it, what
    checks += 1


# --- a beam that turns, seen from a field at the angle θ to it ------------------------------------------------------------------------------------
theta, phi = sp.symbols("theta phi", real=True)
beam = sp.Matrix([1, sp.I, 0]) / sp.sqrt(2)                                                   # along z, with helicity +1
turned = sp.rot_axis2(-theta)                                                                 # takes z to the direction of the field
lines = {q: turned.T * sp.Matrix(e) for q, e in {1: [1 / sp.sqrt(2), sp.I / sp.sqrt(2), 0], 0: [0, 0, 1], -1: [1 / sp.sqrt(2), -sp.I / sp.sqrt(2), 0]}.items()}
c = sp.cos(theta)
share = {q: sp.simplify((e.H * beam)[0] * sp.conjugate((e.H * beam)[0])) for q, e in lines.items()}
same("the line that shifts up", share[1], ((1 + c) / 2) ** 2)
same("the one that does not shift", share[0], (1 - c**2) / 2)
same("the one that shifts down", share[-1], ((1 - c) / 2) ** 2)
same("all the light goes somewhere", sum(share.values()), 1)
# Six beams drive the three lines alike, whatever the field's direction, so an atom at rest in the middle takes as much from each side.
a, b = sp.symbols("a b", real=True)
n = [sp.sin(a) * sp.cos(b), sp.sin(a) * sp.sin(b), sp.cos(a)]
for q in (1, 0, -1):
    total = sum(((1 - x**2) / 2 if q == 0 else ((1 + q * sign * x) / 2) ** 2) for x in n for sign in (1, -1))
    same(f"line {q} gets a third of the light", total, 2)

# --- slow atoms -----------------------------------------------------------------------------------------------------------------------------------
s, g, k, hb, v, z, beta = sp.symbols("s gamma k hbar v z beta", positive=True)
d = sp.symbols("delta", real=True)


def one(seen, other):
    """What an atom takes from one of two beams that it sees at `seen` and `other`, with the four across at δ. All drive the same line of a two-level atom here."""
    wide = 1 + 3 * s
    full = s + s / (1 + 4 * (seen - other) ** 2 / g**2 / wide) + 4 * s / (1 + 4 * (seen - d) ** 2 / g**2 / wide)
    return g / 2 * s / (1 + full + 4 * seen**2 / g**2)


push = hb * k * (one(d - k * v - beta * z, d + k * v + beta * z) - one(d + k * v + beta * z, d - k * v - beta * z))
at_rest = {v: 0, z: 0}
damping = -8 * hb * k**2 * s * (d / g) / (1 + 6 * s + 4 * d**2 / g**2) ** 2
same("no push in the middle", push.subs(at_rest))
same("friction", -sp.diff(push, v).subs(at_rest), damping)
same("spring", -sp.diff(push, z).subs(at_rest), damping * beta / k)
same("nothing of second order, so slow atoms see a straight line", sp.diff(push, v, 2).subs(at_rest))

# --- the kicks ------------------------------------------------------------------------------------------------------------------------------------
u = sp.symbols("u", real=True)
third = sp.integrate(sp.integrate((sp.sqrt(1 - u**2) * sp.cos(phi)) ** 2, (phi, 0, 2 * sp.pi)), (u, -1, 1)) / (4 * sp.pi)
same("a photon that goes out any way leaves a third of ħ²k² on each axis", third, sp.Rational(1, 3))
rate = one(d, d)
spread = (hb * k) ** 2 * (2 * rate + 6 * rate * third)                                         # of p along an axis, a unit of time
warm = hb * g / 8 * (1 + 6 * s + 4 * d**2 / g**2) / (-d / g)
same("where kicks and friction balance: d⟨p²⟩/dt = 2 (friction) kT", spread / 2 / damping, warm)
best = -g * sp.sqrt(1 + 6 * s) / 2
same("the best detuning", sp.diff(warm, d).subs(d, best))
same("the lowest temperature", warm.subs(d, best), hb * g * sp.sqrt(1 + 6 * s) / 2)
true("it is the lowest", sp.simplify(sp.diff(warm, d, 2).subs(d, best)).is_positive)
same("without light, half of ħγ", sp.limit(warm.subs(d, best), s, 0), hb * g / 2)

# --- a line of atoms between two beams of opposite circular light: the optical Bloch equations --------------------------------------------------------
# One state below and two above, each driven by its own beam. In the frame that turns with both, nothing depends on time, so the steady state is a linear system.


def bloch(s, d, kv):
    """The photons a unit of 1/γ from the beam that pushes along the atom's way, and from the one against it."""
    drive = np.sqrt(s / 2) / 2
    H = np.array([[0, drive, drive], [drive, -(d - kv), 0], [drive, 0, -(d + kv)]], dtype=complex)
    one = np.eye(3)
    L = -1j * (np.kron(H, one) - np.kron(one, H.T))
    for e in (1, 2):
        jump = np.zeros((3, 3))
        jump[0, e] = 1
        count = jump.T @ jump
        L += np.kron(jump, jump) - (np.kron(count, one) + np.kron(one, count)) / 2
    A = np.vstack([L, one.reshape(1, 9)])
    rho = np.linalg.lstsq(A, np.eye(10)[9].astype(complex), rcond=None)[0].reshape(3, 3).real
    return np.array([rho[1, 1], rho[2, 2]])


def formula(s, d, kv):
    """The same with the formula of `cooling`, for two beams in place of six."""
    seen = np.array([d - kv, d + kv])
    full = s + s / (1 + 4 * (2 * kv) ** 2 / (1 + s))
    return s / 2 / (1 + full + 4 * seen**2)


# At rest both agree exactly.
for S, D in ((0.1, -0.5), (1.0, -1.0), (5.0, -3.0)):
    true("at rest the two agree", np.allclose(bloch(S, D, 0.0), formula(S, D, 0.0), rtol=1e-9))
worst = {}
for S in (0.1, 0.3, 1.0, 3.0, 8.0):
    points = [(S, D, kv) for D in (-0.3, -0.5, -1, -2, -4) for kv in (0.05, 0.2, 0.4, 0.7, 1, 1.5, 2, 3, 4.5, 6)]
    exact = np.array([bloch(*p) for p in points])
    ours = np.array([formula(*p) for p in points])
    exact, ours = exact[:, 0] - exact[:, 1], ours[:, 0] - ours[:, 1]
    worst[S] = np.abs(ours - exact).max() / np.abs(exact).max(), np.sqrt(np.mean((ours - exact) ** 2)) / np.abs(exact).max()
print("the push against the optical Bloch equations, as a share of the largest push, at its worst and on average:",
      ", ".join(f"s = {S:g}: {100 * a:.1f}% and {100 * b:.1f}%" for S, (a, b) in worst.items()))
slow = {S: [np.subtract(*formula(S, D, 1e-4)) / np.subtract(*bloch(S, D, 1e-4)) for D in (-0.3, -0.5, -1, -2, -4)] for S in worst}
print("the friction of slow atoms against the same:", ", ".join(f"s = {S:g}: {min(r):.2f} to {max(r):.2f}" for S, r in slow.items()))
true("friction within a quarter for up to three times the saturation", all(0.77 < f < 1.01 for S, r in slow.items() if S <= 3 for f in r))
true("within about a tenth of the largest push everywhere", max(a for a, _ in worst.values()) < 0.105)
true("within 4% of it on average", max(b for _, b in worst.values()) < 0.04)

# --- the library ------------------------------------------------------------------------------------------------------------------------------------
it = cooling.trap(-1.2, 0.7, gradient=0.3)
for name, value in (("damping", damping), ("kT", warm)):
    number = float(value.subs({s: sp.Rational(7, 10), g: 1, k: 1, hb: 1, d: sp.Rational(-6, 5)}))
    true(name, abs(getattr(it, name) - number) < 1e-14)
print(f"{checks} checks of laser cooling hold")
