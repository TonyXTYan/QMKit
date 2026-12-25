"""The formulas behind the Standard Model lab, derived with SymPy: `python3 tests/symbolic/standard-model.py`.

Nothing is taken from the lab. Where a closed form is long enough to be got wrong it is written out here and held against what was derived.
The lab's own numbers are compared afterwards by running `demos/parts/qft.js` in Node. It needs SymPy and Node.
"""
import json
import subprocess
import sys
from pathlib import Path

import sympy as sp
from sympy import Rational as R, cos, log, pi, simplify, sin, sqrt

passed = 0
root = Path(__file__).resolve().parents[2]


def check(what, *zero):
    global passed
    for z in zero:
        if simplify(z) != 0:
            raise AssertionError(f"{what}: {simplify(z)} is not 0")
    passed += 1
    print("ok ", what)


# 1. CHARGES -----------------------------------------------------------------------------------------------------------------------
check("Gell-Mann–Nishijima for u, d, e and ν",
      R(1, 2) + R(1, 3) / 2 - R(2, 3),
      R(-1, 2) + R(1, 3) / 2 + R(1, 3),
      R(-1, 2) + R(-1) / 2 + 1,
      R(1, 2) + R(-1) / 2)
Q, B, L = sp.symbols("Q B L")
check("a QED vertex cancels Q, B and L", Q + (-Q), B + (-B), L + (-L))
check("a charged current with W⁻ cancels", R(2, 3) + R(1, 3) - 1, R(1, 2) + R(1, 2) - 1)

# 2. MANDELSTAM --------------------------------------------------------------------------------------------------------------------
s, m, c = sp.symbols("s m c", positive=True)
p = sqrt(s / 4 - m**2)
t = 2 * m**2 - s / 2 + 2 * p * p * c
u = 2 * m**2 - s / 2 - 2 * p * p * c
check("s + t + u = 4m² for equal-mass two-to-two scattering", s + t + u - 4 * m**2)

# 3. QED e⁺e⁻ → μ⁺μ⁻ ---------------------------------------------------------------------------------------------------------------
alpha = sp.symbols("alpha", positive=True)
dsig = (alpha**2 / (4 * s)) * (1 + c**2)
sigma = 2 * pi * sp.integrate(dsig, (c, -1, 1))
check("massless QED integrates to 4π α² / 3s", sigma - 4 * pi * alpha**2 / (3 * s))

# 4. BHABHA AT 90° -----------------------------------------------------------------------------------------------------------------
th = pi / 2
tm = -s / 2
um = -s / 2
m2 = 2 * (4 * pi * alpha)**2 * ((s**2 + um**2) / tm**2 + (tm**2 + um**2) / s**2 + (2 * um**2) / (s * tm))
dsig_b = m2 / (64 * pi**2 * s)
check("Bhabha at 90° is (9/4) α² / s", dsig_b - R(9, 4) * alpha**2 / s)

# 5. KLEIN–NISHINA → THOMSON -------------------------------------------------------------------------------------------------------
x, theta = sp.symbols("x theta", positive=True)
r = 1 / (1 + x * (1 - cos(theta)))
kn = R(1, 2) * r**2 * (r + 1 / r - sin(theta)**2)
check("as the photon energy goes to 0, Klein–Nishina's factor becomes (1 + cos²θ)/2",
      kn.subs(x, 0) - (1 + cos(theta)**2) / 2)
# dσ/dΩ = (1/2) r_e² (1 + cos²θ), and ∫ dΩ = 2π ∫ d(cos θ)
cc = sp.symbols("c", real=True)
thomson = 2 * pi * sp.integrate(((1 + cc**2) / 2), (cc, -1, 1))
check("Thomson's total is (8π/3) times the classical radius squared",
      thomson - R(8, 3) * pi)

# 6. SCHWINGER AND UEHLING ---------------------------------------------------------------------------------------------------------
xx = sp.symbols("x", positive=True)
check("Schwinger's leftover integral is 1/2, so a_e = α/(2π)",
      sp.integrate(xx, (xx, 0, 1)) - R(1, 2),
      (alpha / pi) * R(1, 2) - alpha / (2 * pi))
q2, mass = sp.symbols("q2 m", positive=True)
# Π̂(q²) = −(2α/π) ∫ x(1−x) ln[m² / (m² − x(1−x) q²)] dx
# as q² → 0, ln → x(1−x) q²/m², and ∫ x²(1−x)² dx = 1/30
moment = sp.integrate(xx**2 * (1 - xx)**2, (xx, 0, 1))
check("∫ x²(1−x)² dx = 1/30, so the leading Uehling term is −(α/15π) q²/m²",
      moment - R(1, 30),
      (2 * alpha / pi) * moment - alpha / (15 * pi))
lead = - (2 * alpha / pi) * sp.integrate(xx * (1 - xx) * (xx * (1 - xx) * q2 / mass**2), (xx, 0, 1))
check("the first term of the on-shell integrand is the Uehling limit",
      lead + (alpha / (15 * pi)) * q2 / mass**2)

# 7. HIGGS TRIANGLE AT τ → 0 -------------------------------------------------------------------------------------------------------
# A_{1/2}(τ) = 2 I(τ) with I = 2 ∫ dx dy (1−4xy)/(1−4τ xy) on x+y<1. At τ=0, I = 2/3 and A = 4/3.
I0 = 2 * sp.integrate(sp.integrate(1 - 4 * xx * sp.symbols("y"), (sp.symbols("y"), 0, 1 - xx)), (xx, 0, 1))
check("the Higgs fermion triangle tends to 4/3", 2 * I0 - R(4, 3))

# 8. LOOP COUNT --------------------------------------------------------------------------------------------------------------------
check("a tree of V vertices has L = 0, and one extra line on a connected diagram makes one loop",
      (2 - 1) - 2 + 1, 2 - 2 + 1 - 1)

# 9. THE LAB'S OWN NUMBERS ---------------------------------------------------------------------------------------------------------
js = r"""
import { ALPHA, dsigBhabha, dsigBhabhaQED, dsigMuMuQED, sigmaKleinNishina, sigmaMuMuQED, schwingerAe, schwingerExact, thomson, piUehling, piHatReal }
  from "./demos/parts/qft.js";
const s = 1000;
const out = {
  qed: sigmaMuMuQED(s, 0),
  qedClosed: (4 * Math.PI * ALPHA * ALPHA) / (3 * s) * 0.3893793721e9,
  bhabha: dsigBhabhaQED(s, Math.PI / 2),
  bhabhaEW: dsigBhabha(s, Math.PI / 2),
  bhabhaClosed: 2.25 * ALPHA * ALPHA / s * 0.3893793721e9,
  thomson: thomson(),
  kn: sigmaKleinNishina(1e-6),
  schwinger: schwingerAe(),
  schwingerExact: schwingerExact(),
  uehling: piUehling(-1e-10, 0.00051099895),
  pi: piHatReal(-1e-10, 0.00051099895),
};
console.log(JSON.stringify(out));
"""
raw = subprocess.check_output(["node", "--input-type=module", "-e", js], cwd=root, text=True)
got = json.loads(raw)
assert abs(got["qed"] / got["qedClosed"] - 1) < 1e-12, got
assert abs(got["bhabha"] / got["bhabhaClosed"] - 1) < 1e-12, got
assert abs(got["bhabhaEW"] / got["bhabhaClosed"] - 1) < 0.08, got
assert abs(got["kn"] / got["thomson"] - 1) < 0.01, got
assert abs(got["schwinger"] / got["schwingerExact"] - 1) < 1e-12, got
assert abs(got["pi"] / got["uehling"] - 1) < 0.02, got
print("ok  the lab's QED, Bhabha, Thomson, Schwinger and Uehling numbers meet the closed forms")
print(f"{passed} symbolic checks, and the lab's numbers")
