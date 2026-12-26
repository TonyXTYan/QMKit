"""Compare Lean bisection with exhaustive rational search and a sharp stencil example."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import subprocess

from core_response import entry_error, response, stencil

ROOT = Path(__file__).resolve().parents[1]


def cases():
    for m, n, k, depth in product((0, 12, 24, 48, 96),
                                 (None, 0, 1, 2, 4, 6, 8, 10, 12, 16, 20, 24),
                                 (0, 1, 2, 3, 4, 6), range(7)):
        noise = Fraction(0) if n is None else Fraction(1, 2**n)
        yield m, noise, Fraction(1, 2**k), depth, True
    # Both sides of ties at separations too small for binary64 to distinguish.
    m, h = Fraction(7, 3), Fraction(1, 5)
    for j, delta in product(range(8), (-1, 0, 1)):
        tie = m*(2**j*h)**4/12
        yield m, tie*(1 + Fraction(delta, 2**80)), h, 8, False


def readings(m, noise, k):
    # A nonnegative quartic with Hessian (2, 1, 2) at the origin.
    # Noise cancels the centre offset and increases the two outer rows.
    def measure(x, y):
        clean = noise + x*x + x*y + y*y + Fraction(m, 24)*x**4
        return clean + (noise if x else -noise)
    return [[measure(x, y) for y in (-k, 0, k)] for x in (-k, 0, k)]


def encode(r):
    return f"{r.numerator}/{r.denominator}"


def reference(m, noise, h, depth, dyadic):
    levels = [2**i*h for i in range(depth+1)]
    errors = [m*k*k/12 + 4*noise/(k*k) for k in levels]
    e = min(errors)
    j = errors.index(e)
    k = levels[j]
    patch = readings(m, noise, k)
    exact = (2+e, 1, 2)
    # With P = 3, determinant margin at least 1 and b = 1 the gain is 28.
    lower = 3 - 4*e - 3*e*e
    conditioned = e <= 1 and lower >= 1
    if dyadic:
        # These cases and all their intermediate stencil values are exactly representable.
        estimate = stencil(patch, float(k), float(k))
        budget = entry_error(float(k), float(k), (m, 0, 0, 0), float(noise))
        if estimate != exact or budget != e:
            raise AssertionError((estimate, exact, budget, e))
        if conditioned:
            result = response(estimate, budget, 1, 1, 28*budget)
            if result.status != "accepted":
                raise AssertionError((result, e))
    inputs = [m, noise, h, *(v for row in patch for v in row)]
    line = f"{depth} " + " ".join(map(encode, inputs)) + "\n"
    return line, (j, k, e, *exact), conditioned, lower <= 0


def check():
    inputs = list(cases())
    rows = [reference(*args) for args in inputs]
    run = subprocess.run(["lean", "--run", "bridge/CheckResolution.lean"], cwd=ROOT,
                         input="".join(row[0] for row in rows), text=True, check=True,
                         stdout=subprocess.PIPE)
    for args, row, line in zip(inputs, rows, run.stdout.splitlines(), strict=True):
        _, noise, _, depth, _ = args
        _, expected, conditioned, singular = row
        j, calls, *values, accepted = line.split()
        actual = (int(j), *map(Fraction, values))
        if actual != expected:
            raise AssertionError((args, actual, expected))
        count, limit = int(calls), depth.bit_length()
        if not 0 <= count <= limit or (not noise and count != limit):
            raise AssertionError((args, calls))
        if (conditioned and accepted != "true") or (singular and accepted != "false"):
            raise AssertionError((args, accepted))
    print(len(rows), "exact resolution and stencil checks,", sum(row[2] for row in rows),
          "patches meeting the response rate conditions")


if __name__ == "__main__":
    check()
