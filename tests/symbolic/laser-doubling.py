"""The doubling crystal of docs/laser.md, derived with SymPy and worked out a second time in SciPy: `python3 tests/symbolic/laser-doubling.py`.

The first part takes nothing from the lab. The second asks js/crystals.js and demos/parts/doubling.js for numbers, for which it needs node.
"""
import json
import pathlib
import subprocess

import numpy as np
import sympy as sp
from sympy import I, Rational as R, cos, cosh, exp, log, pi, sin, tanh

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(sp.sympify(z))
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


def near(what, *pairs, to=1e-9):
    """Numbers against numbers, as (got, expected), to a relative error."""
    global passed
    for got, want in pairs:
        if abs(got - want) > to * max(abs(want), 1e-300):
            raise AssertionError(f"{what}: {got} is not {want}")
    passed += 1
    print("ok ", what)


# --- derived ------------------------------------------------------------------------------------------------------------------------
t, m, s, x, z, W, r = sp.symbols("tau m s x zeta W r", positive=True)

term = exp(I * m * t) / (1 + I * t)
check("the two halves of the crystal give a real sum: 2(cos mτ + τ sin mτ)/(1 + τ²)", (term + term.subs(t, -t)).rewrite(cos) - 2 * (cos(m * t) + t * sin(m * t)) / (1 + t**2))
check("with τ = sinh v the divisor is cosh v", (sp.diff(sp.sinh(x), x) / (1 + sp.sinh(x) ** 2) - 1 / cosh(x)).rewrite(exp))
check("in step and with a wide beam h is the length: (atan x)²/x starts as x", sp.series(sp.atan(x) ** 2 / x, x, 0, 3).removeO() - x)
wide = sp.integrate(cos(m * t / x), (t, 0, x)) ** 2 / x  # m is the mismatch over the Rayleigh length, times half the length
check("and out of step x·(sin m/m)²", wide - x * (sin(m) / m) ** 2)

# A Gaussian beam: the field of the first colour is E/(1 + iτ)·exp(−r²/(w²(1 + iτ))). Its square drives a beam with the same Rayleigh length
u = 1 + I * t
check("the square of a focused beam is a beam of half the width squared, over 1 + iτ once more: that is where the integral comes from",
      sp.expand_log(log((exp(-(r**2) / (W**2 * u)) / u) ** 2 / ((exp(-2 * r**2 / (W**2 * u)) / u) / u)), force=True))
P = sp.symbols("P", positive=True)
bright = 2 * P / (pi * W**2) * exp(-2 * r**2 / W**2)
check("a round beam holds its power, and ∫I²/∫I is half its brightest: P/πw²",
      sp.integrate(bright * 2 * pi * r, (r, 0, sp.oo)) - P, sp.integrate(bright**2 * 2 * pi * r, (r, 0, sp.oo)) / P - P / (pi * W**2))

lam, d, L, n1, n2, eps, c = sp.symbols("lambda d L n1 n2 epsilon c", positive=True)
flat = 8 * pi**2 * d**2 * L**2 / (eps * c * n1**2 * n2 * lam**2) * P / (pi * W**2)  # what double() has for a plane wave
sharp = L * lam / (2 * pi * n1 * W**2)
check("Boyd and Kleinman's formula is that of the plane wave for a wide beam", 16 * pi**2 * d**2 * L * P * sharp / (eps * c * n1 * n2 * lam**3) - flat)

G = 1 - 2 * tanh(s) / s + 2 * log(cosh(s)) / s**2
check("a round beam that is used up: d(s²G)/ds = 2s tanh²s", (sp.diff(s**2 * G, s) - 2 * s * tanh(s) ** 2).rewrite(exp))
check("which starts as weak − 8/9 weak², with s² = 2 weak", sp.series(G, s, 0, 6).removeO() - (s**2 / 2 - R(8, 9) * s**4 / 4))
check("a pulse of sech² gives 2/3 of what its top would: ∫sech⁴ = 4/3 and ∫sech² = 2", (sp.diff(tanh(t) - tanh(t) ** 3 / 3, t) - 1 / cosh(t) ** 4).rewrite(exp), (sp.diff(tanh(t), t) - 1 / cosh(t) ** 2).rewrite(exp), 2 * (1 - R(1, 3)) / 2 - R(2, 3))

# --- the lab against this -------------------------------------------------------------------------------------------------------------
here = pathlib.Path(__file__).resolve().parents[2]
ask = """
import { cut, doubleBeam, focusing, given, matchPeriod } from "./js/crystals.js";
import { doubled, overPulse, together } from "./demos/parts/doubling.js";
const h = [[0.01, 0], [0.5, 0.3], [1.22, 0.818], [2.84, 0.573], [2.84, -1.5], [8, 0.4], [30, 0.2], [0.05, 40]];
const it = cut({ crystal: "ktp", type: "0", period: matchPeriod({ crystal: "ktp", type: "0" }, { pump: 0.532 }) });
console.log(JSON.stringify({
  h: h.map(([a, b]) => [a, b, focusing(a, b)]), given: [1e-5, 9e-4, 1.1e-3, 0.3, 4, 60].map((w) => [w, given(w)]),
  together: [[0.4, 0], [3, 0], [20, 0], [1.5, 1.2], [6, 3]].map(([q, b]) => [q, b, together(q, b)]), pulse: [0.01, 1, 20].map((w) => [w, overPulse(w)]),
  beam: { n1: it.index("z", 1.064), n2: it.index("z", 0.532), ...doubleBeam(it, { fundamental: 1.064, length: 8000, waist: 40, power: 3 }) },
}));
"""
lab = json.loads(subprocess.run(["node", "--input-type=module", "-e", ask], cwd=here, capture_output=True, text=True, check=True).stdout)


def h_(a, b, n=400001):
    y = np.linspace(-a, a, n)
    f = np.exp(1j * b * y) / (1 + 1j * y)
    return abs(np.trapezoid(f, y)) ** 2 / (4 * a)


near("focusing() is Boyd and Kleinman's integral", *((got, h_(a, b)) for a, b, got in lab["h"]), to=3e-5)
near("0.865 at 1.22 and 0.818, as arXiv:1103.5841 has it", (lab["h"][2][2], 0.865), to=1e-3)
best = max((h_(a, b, 4001), a, b) for a in np.linspace(2.6, 3.1, 51) for b in np.linspace(0.5, 0.65, 31))
near("and at most 1.068, at 2.84 and 0.573", (best[0], 1.068), (best[1], 2.84), (lab["h"][3][2], best[0]), to=5e-3)
v = (np.arange(400000) + 0.5) / 400000
near("given() is the mean of tanh² over a round beam", *((got, np.mean(np.tanh(np.sqrt(2 * w * v)) ** 2)) for w, got in lab["given"]), to=2e-5)
y = np.linspace(-40, 40, 8001)


def together_(q, b):
    field = lambda at: (1 / np.cosh(y - at)) ** (2 + 2j * b)
    slices = np.linspace(0, q, 1201)
    weights = np.ones(1201); weights[[0, -1]] = 0.5
    total = sum(w * field(at) for w, at in zip(weights, slices)) / 1200
    return np.trapezoid(abs(total) ** 2, y) / (4 / 3)


near("together(): slices of a crystal added up one by one, also for a sweep of colour", *((got, together_(q, b)) for q, b, got in lab["together"]), to=2e-3)
y = np.linspace(-12, 12, 24001)
p = 1 / np.cosh(y) ** 2
mean = lambda w: np.trapezoid(p * np.array([1 - 2 * np.tanh(k) / k + 2 * (np.logaddexp(k, -k) - np.log(2)) / k**2 for k in np.sqrt(2 * w * p)]), y) / 2
near("overPulse() is the mean over the pulse", *((got, mean(w)) for w, got in lab["pulse"]), to=2e-3)
b = lab["beam"]
weak = 16 * np.pi**2 * (2 / np.pi * 14.6e-12) ** 2 * 8e-3 * 3 * h_(1.064 * 8000 / (2 * np.pi * b["n1"] * 1600), 0) / (8.8541878128e-12 * 299792458 * b["n1"] * b["n2"] * 1.064e-6**3)
near("doubleBeam() has the formula's number", (b["weak"], weak), to=1e-6)

print(f"{passed} checks")
