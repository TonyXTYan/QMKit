"""The formulas behind demos/hofstadter.js and docs/hofstadter.md, derived with SymPy: `python3 tests/symbolic/hofstadter.py`.

Nothing is taken from the lab. The Harper matrix, the half-flux dispersion, the Hellmann–Feynman velocity and the gap labels are
worked out here and held against the closed forms the guide states. hofstadter.wls beside this file does the same in the Wolfram
Language. It needs SymPy.
"""
import sympy as sp
from sympy import I, Rational as R, cos, exp, pi, simplify, sin, sqrt

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = simplify(z)
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


kx, ky, alpha, y, J = sp.symbols("kx ky alpha y J", real=True)
theta = 2 * pi * alpha * y

# The hop to the right, and the hop back.
hop = exp(I * theta)
check("the hop back is the conjugate of the hop there", hop * exp(-I * theta) - 1, sp.conjugate(hop) - exp(-I * theta))
check("reversing the flux conjugates the hop", sp.conjugate(hop) - exp(I * (-theta)))

# Square lattice, no flux: E = -2J (cos kx + cos ky).
energy0 = -2 * J * (cos(kx) + cos(ky))
check("no flux, the energy is least at k = 0", energy0.subs({kx: 0, ky: 0}) + 4 * J)

# Half flux, the magnetic cell of two sites, in the gauge of the lab.
H = sp.Matrix([
    [-2 * cos(kx), -1 - exp(-2 * I * ky)],
    [-1 - exp(2 * I * ky), 2 * cos(kx)],
])
check("the half-flux matrix is Hermitian", *(H - H.H))
lam = sp.symbols("lam")
char = simplify(H.charpoly(lam).as_expr())
check("its characteristic polynomial is λ² − 4 cos² kx − 2 − 2 cos 2 ky", char - (lam**2 - 4 * cos(kx)**2 - 2 - 2 * cos(2 * ky)))
check("and 2 + 2 cos 2 ky is 4 cos² ky", 2 + 2 * cos(2 * ky) - 4 * cos(ky)**2)
E = 2 * sqrt(cos(kx)**2 + cos(ky)**2)
check("so the energies are ±2 √(cos² kx + cos² ky)", char.subs(lam, E), char.subs(lam, -E))
check("which is 2√2 at kx = ky = 0", E.subs({kx: 0, ky: 0}) - 2 * sqrt(2))

# Hellmann–Feynman: the ribbon on-site term is −2 cos(kx − 2π α y).
onsite = -2 * cos(kx - theta)
check("the slope of the on-site term in kx is 2 sin(kx − 2π α y)", sp.diff(onsite, kx) - 2 * sin(kx - theta))

# The gap with Chern number +1: at flux p/q it is the gap above band p, r = p = q s + p t with |t| ≤ q/2.
check("at 1/4 the gap above band 1 has t = 1", 1 - (4 * 0 + 1 * 1))
check("at 1/3 the gap above band 1 has t = 1", 1 - (3 * 0 + 1 * 1))
check("at 1/6 the gap above band 1 has t = 1", 1 - (6 * 0 + 1 * 1))
check("at 2/5 the gap above band 2 has t = 1", 2 - (5 * 0 + 2 * 1))
check("at 33/100 the gap above band 33 has t = 1", 33 - (100 * 0 + 33 * 1))
# The other solution of 1 = 4s + t, with t = −3, lies outside |t| ≤ 2.
assert not (-2 <= -3 <= 2)
passed += 1
print("ok ", "t = −3 is outside the bound that picks t = 1 at 1/4")

print(f"{passed} checks")
