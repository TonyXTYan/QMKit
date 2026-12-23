"""SymPy: the first term of the Strang error, to see that the constants 1/24 and 1/12 of `strang_error` cannot be improved
one by one. Expands e^{tA/2} e^{tB} e^{tA/2} - e^{t(A+B)} to t^3 with symbols that do not commute."""
from sympy import Rational, expand, factorial, symbols

t = symbols("t")
A, B = symbols("A B", commutative=False)


def exp(X, order=3):
    return sum(X**k * t**k / factorial(k) for k in range(order + 1))


step = expand(exp(A / 2) * exp(B) * exp(A / 2)) - expand(exp(A + B))
terms = [expand(expand(step).coeff(t, k)) for k in range(4)]
C = A * B - B * A
claimed = -Rational(1, 24) * (A * C - C * A) - Rational(1, 12) * (B * C - C * B)
assert terms[:3] == [0, 0, 0]
assert expand(terms[3] - claimed) == 0
print("t^0, t^1, t^2 vanish; t^3 is -[A,[A,B]]/24 - [B,[A,B]]/12")
