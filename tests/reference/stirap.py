"""Independent adaptive reference for STIRAP, not a call to QMKit.
Requires NumPy + SciPy. python tests/reference/stirap.py regenerates the values.
"""
import numpy as np
from scipy.integrate import solve_ivp

cases = [
    (90, 1, .2, .12, 0, 0),
    (90, 1, -.2, .12, 0, 0),
    (45, 2.6, .15, .13, 0, 0),
    (65, 1.8, .2, .12, .8, .035),
    (31, 1.25, .155, .12, 0, 0),
]
for T, A, d, w, D, q in cases:
    def rhs(t, y):
        x = t/T - .5
        P = A * np.exp(-.5 * ((x-d/2)/w)**2)
        S = A * np.exp(-.5 * ((x+d/2)/w)**2)
        return -1j * np.array([[0, P/2, 0], [P/2, D, S/2], [0, S/2, q]]) @ y

    solution = solve_ivp(rhs, (0, T), np.array([1, 0, 0], dtype=complex),
                         method="DOP853", rtol=2e-13, atol=2e-15, dense_output=True)
    assert solution.success
    dense = solution.sol(np.linspace(0, T, 100001))
    print((T, A, d, w, D, q), f"{abs(solution.y[2,-1])**2:.14g}", f"{np.max(abs(dense[1])**2):.14g}")
