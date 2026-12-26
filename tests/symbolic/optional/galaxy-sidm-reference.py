"""Independent numerical check of the scattering halo (requires SciPy and Node).
Run: python3 tests/symbolic/optional/galaxy-sidm-reference.py

The reference uses adaptive DOP853 integration of the hydrostatic equations,
a bracketed collision-radius solve and a nonlinear root solve. The production
JS uses fixed RK4 steps and continuation. No JS result seeds the reference.
This validates the spherical, isothermal matching model, not the model itself
against observations, nor the behaviour where two sides cannot be matched.
"""
import json
import math
from pathlib import Path
import subprocess

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, least_squares

G = 1.3271244e20 / 3.0856775814913673e19 / 1e6
KPC = 3.0856775814913673e19
MSUN = 1.3271244e20 / 6.6743e-11
GYR = 1e9 * 365.25 * 86400
HERE = Path(__file__).resolve().parents[3]


def reference(mass, scatter, age, baryon, spread=0, rtol=1e-10):
    edge = (G * mass / (100 * 0.0674**2)) ** (1 / 3)
    concentration = 10**(0.905 - 0.101 * math.log10(mass * 0.671 / 1e12) + spread)
    scale = edge / concentration
    cusp = lambda x: np.log1p(x) - x / (1 + x)
    core = mass / (4 * np.pi * scale**3 * cusp(concentration))
    density = lambda r: core / ((r / scale) * (1 + r / scale)**2)
    outer_mass = lambda r: mass * cusp(r / scale) / cusp(concentration)
    # 1 cm²/g = 0.1 m²/kg, and km/s -> m/s.
    factor = scatter * 0.1 * MSUN / KPC**3 * 1000 * age * GYR * 4 / np.sqrt(np.pi)

    def collision_radius(warm):
        return brentq(lambda r: density(r) * factor * warm - 1, 1e-7 * scale, edge, xtol=1e-13)

    def solve(theta):
        middle, warm = np.exp(theta)
        r1 = collision_radius(warm)
        # Dimensionless radial coordinate x=r/r1 and enclosed mass in units
        # of the outer mass at r1, to avoid a poorly scaled integration.
        unit = outer_mass(r1)
        start = 1e-8
        def derivatives(x, y):
            h, m = y
            r = x * r1
            return [-G * (m * unit + baryon * r**2 / (1 + r)**2) / (warm**2 * r1 * x**2),
                    4 * np.pi * r1**3 * x**2 * middle * np.exp(h) / unit]
        initial = [0, 4 * np.pi * middle * (r1 * start)**3 / (3 * unit)]
        sol = solve_ivp(derivatives, (start, 1), initial, method="DOP853",
                        rtol=rtol, atol=rtol * 0.01, dense_output=True)
        assert sol.success, sol.message
        return r1, unit, sol

    def residual(theta):
        r1, _, sol = solve(theta)
        h, m = sol.y[:, -1]
        return [theta[0] + h - np.log(density(r1)), np.log(m)]

    warm0 = .65 * math.sqrt(G * outer_mass(2.163 * scale) / (2.163 * scale))
    initial = np.log([2 * density(collision_radius(warm0)), warm0])
    answer = least_squares(residual, initial, bounds=(initial + np.log([.05, .2]), initial + np.log([1000, 3])), xtol=1e-12, ftol=1e-12, gtol=1e-12)
    assert answer.success and np.linalg.norm(residual(answer.x)) < 1e-8, answer
    middle, warm = np.exp(answer.x)
    r1, unit, sol = solve(answer.x)
    x = np.array([0.01, 0.1, 0.25, 0.5, 0.9])
    h, m = sol.sol(x)
    return dict(middle=middle, warm=warm, soft=r1, density=middle * np.exp(h), mass=unit * m)


def production(mass, scatter, age, baryon, spread, radius):
    code = """import { hidden } from './demos/parts/galaxy.js';
const [mass,scatter,age,baryon,spread,radius] = JSON.parse(process.argv[1]);
const h=hidden(mass,scatter,age,spread,r=>baryon*r*r/(1+r)**2);
const rs=[.01,.1,.25,.5,.9].map(x=>x*radius);
console.log(JSON.stringify({middle:h.middle,warm:h.warm,soft:h.soft,missed:h.missed,
  density:rs.map(h.density),mass:rs.map(h.mass)}));
"""
    out = subprocess.check_output(["node", "--input-type=module", "-e", code,
                                   json.dumps([mass, scatter, age, baryon, spread, radius])],
                                  cwd=HERE, text=True)
    return json.loads(out)


if __name__ == "__main__":
    for case in [(1e11, 3, 10, 2e9, 0), (1e11, 1, 10, 0, 0), (1e12, 3, 10, 0, 0.1)]:
        exact = reference(*case)
        check = reference(*case, rtol=1e-12)
        js = production(*case, exact["soft"])
        assert js["missed"] < 1e-7, js
        print(case)
        for key in ["middle", "warm", "soft", "density", "mass"]:
            ref_error = np.max(np.abs(exact[key] / check[key] - 1))
            actual_error = np.max(np.abs(np.asarray(js[key]) / check[key] - 1))
            print(f"  {key}: reference convergence={ref_error:.3g}; JS relative error={actual_error:.3g}")
            assert ref_error < 2e-7
            assert actual_error < (0.003 if key in ["density", "mass"] else 0.001)
