"""What docs/epr.md states, derived with SymPy from the paper's own wave function: `python3 tests/symbolic/epr.py`.

Nothing is taken from the lab. hbar is 1. a stands for dx, the spread of x2 - x1 - x0, and b for dp, that of p1 + p2.
"""
import sympy as sp
from sympy import I, Rational as R, exp, oo, pi, sqrt

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(z)
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


x1, x2, p1, p2, p, x0, y1, y2, X = sp.symbols("x1 x2 p1 p2 p x0 y1 y2 X", real=True)
a, b, e, m = sp.symbols("a b e m", positive=True)


def over(f, *names):
    """The integral of exp(f) over all of each name, for a quadratic f: the exponent that is left, by completing the square, and the factor before it."""
    factor = sp.Integer(1)
    for v in names:
        f = sp.expand(f)
        A, B = -f.coeff(v, 2), f.coeff(v, 1)
        f, factor = sp.expand(f.coeff(v, 0) + sp.cancel(B**2 / (4 * A))), factor * sqrt(pi / A)
    return f, sp.simplify(factor)


def covariances(f, *names):
    """Of the odds exp(f), a hill round 0."""
    return (-sp.hessian(sp.expand(f), names)).inv().applyfunc(sp.factor)


check("completing the square is the integral", sp.integrate(exp(-a * p**2 + b * p), (p, -oo, oo)).rewrite(sp.erf) - over(-a * p**2 + b * p, p)[1] * exp(over(-a * p**2 + b * p, p)[0]))

# Equation (9) of the paper is the integral of exp(i (x1 - x2 + x0) p) over all p. A weight exp(-a^2 p^2) makes a hill of its needle.
ninth, _ = over(I * (x1 - x2 + x0) * p - a**2 * p**2, p)
check("equation (9), damped, is a hill round x2 = x1 + x0", ninth + (x1 - x2 + x0) ** 2 / (4 * a**2))
check("and whatever a is, it has p1 + p2 = 0", sp.diff(ninth, x1) + sp.diff(ninth, x2))

# A weight for the place of the pair makes it a state. x0 is taken off x2 from here on. psi is an exponent, like all that follow.
psi = -((x1 - x2) ** 2) / (4 * a**2) - b**2 * (x1 + x2) ** 2 / 4
rho = covariances(2 * psi, x1, x2)
fourier, _ = over(psi - I * (p1 * x1 + p2 * x2), x1, x2)
sigma = covariances(2 * fourier, p1, p2)
spread = lambda C, i, j: C[0, 0] * i * i + C[1, 1] * j * j + 2 * C[0, 1] * i * j
check("x2 - x1 has the spread a, and p1 + p2 the spread b", spread(rho, 1, -1) - a**2, spread(sigma, 1, 1) - b**2)

# What a reading on I leaves open about II: the variance of II's among pairs with the same reading, with detectors that err by e.
left = lambda C, e=0: C[1, 1] + e**2 - C[0, 1] ** 2 / (C[0, 0] + e**2)
q = a * b
check("known from I: x2 to a/sqrt(1 + q^2), and p2 to b/sqrt(1 + q^2)", left(rho) - a**2 / (1 + q**2), left(sigma) - b**2 / (1 + q**2))
check("so the product is q/(1 + q^2)", left(rho) * left(sigma) - (q / (1 + q**2)) ** 2)
check("which is below 1/2 by (1 - q)^2 / 2(1 + q^2)", R(1, 2) - q / (1 + q**2) - (1 - q) ** 2 / (2 * (1 + q**2)))
r = sp.symbols("r", positive=True)
check("with q = exp(-2r) it is 1/(2 cosh 2r), as for light squeezed in two modes", exp(-2 * r) / (1 + exp(-4 * r)) - 1 / (exp(2 * r) + exp(-2 * r)))
check("the best guess is x1/k and -p1/k with k = (1 + q^2)/(1 - q^2)", rho[0, 1] / rho[0, 0] - (1 - q**2) / (1 + q**2), sigma[0, 1] / sigma[0, 0] + (1 - q**2) / (1 + q**2))
check("each reading leaves II in one wave function of least uncertainty", left(rho) * sigma[1, 1] - R(1, 4), left(sigma) * rho[1, 1] - R(1, 4))

# What a projection leaves II with: psi at x1 = X, or its overlap with exp(i p x1).
found = lambda f, middle, width: f - (-((x2 - middle) ** 2) / (4 * width))
at = sp.expand(found(psi.subs(x1, X), X * (1 - q**2) / (1 + q**2), left(rho)))
check("x1 = X leaves a Gaussian round the best guess, as narrow as x2 is known", sp.diff(at, x2))
turn, _ = over(psi - I * p * x1, x1)
check("p1 = p leaves one as wide as the cloud was, with a ripple of the best guess for p2", sp.diff(turn + x2**2 / (4 * rho[1, 1]) + I * p * (1 - q**2) / (1 + q**2) * x2, x2))
# A state of one particle whose Wigner function is a hill round (0, p) with the variances u and v: its density matrix from the middle out.
u, v, y = sp.symbols("u v y", positive=True)
matrix, _ = over(-((y / 2) ** 2) / (2 * u) - (p1 - p) ** 2 / (2 * v) + I * p1 * y, p1)
check("rho(y, 0) is exp(-y^2/8u - v y^2/2 + i p y)", matrix - (-(y**2) / (8 * u) - v * y**2 / 2 + I * p * y))
check("which is the wave function where u v = 1/4", matrix.subs(v, 1 / (4 * u)) - (-(y**2) / (4 * u) + I * p * y))

# The Wigner function of the pair is a hill, nowhere negative, so it can be read as odds for values of x1, x2, p1 and p2.
moved = lambda way: psi.subs({x1: x1 + way * y1, x2: x2 + way * y2}, simultaneous=True)
wigner, height = over(moved(1) + moved(-1) + 2 * I * (p1 * y1 + p2 * y2), y1, y2)
check("the Wigner function is a hill", sp.im(sp.expand(wigner)), height - sp.Abs(height))
check("whose covariances are those of x and those of p, with none between", *(covariances(wigner, x1, x2, p1, p2) - sp.diag(rho, sigma)))
# x1 and p2 can be measured on one pair. Their joint odds in quantum mechanics are those of the values, too.
mixed, _ = over(psi - I * p2 * x2, x2)
check("x on I and p on II have the odds of the values as well", *(covariances(sp.expand(mixed + sp.conjugate(mixed)), x1, p2) - sp.diag(rho[0, 0], sigma[1, 1])))

# Pairs that only start close together: two packets of least uncertainty, each of variance a^2/2, round a centre X that chance spreads with variance m.
near, _ = over(-((x1 - X) ** 2) / a**2 - (x2 - X) ** 2 / a**2 - X**2 / (2 * m), X)
C = covariances(near, x1, x2)
check("pairs that only start together: x2 - x1 has the spread a", spread(C, 1, -1) - a**2)
check("and what is left of both makes a product above 1/2", left(C) / (2 * a**2) - R(1, 4) - m / (4 * (m + a**2 / 2)))

quarter = {a: R(1, 4), b: R(1, 4)}
limit = sp.nsolve(left(rho.subs(quarter), e) - R(1, 2), e, 0.5)
check("with spreads of 1/4 the two stop beating a wave function at an error of 0.476", 0 if abs(limit - 0.476) < 5e-4 else limit)

print(f"{passed} statements")
