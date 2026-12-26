"""Replay the rounded guard on the moving cores and at numerical boundaries."""
from collections import Counter
from fractions import Fraction
from math import inf, isfinite, nan, nextafter, ulp
from pathlib import Path
from random import Random
import subprocess

from check_core import run
from core_response import response


def encode(row):
    xx, xy, yy, e, s, b, tol = map(float, row)
    result = response((xx, xy, yy), e, s, b, tol)
    if not all(map(isfinite, row)):
        assert result.status == ("orientation" if not isfinite(s) else "invalid")
        return "missing"
    values = (*row, *(result.velocity or (0, 0)), *(result.bounds or (0, 0)))
    return result.status + " " + " ".join("%d/%d" % float(v).as_integer_ratio() for v in values)


def charge(row, patch):
    """Pass the next enclosing float to the guard and check it again in Lean."""
    fields = patch.split()[1:]
    hx, hy, noise, offset, u, v, w, _, _, p, q, r, i, j, k, x, y, z = map(Fraction, fields)
    base = offset + max(u + 4*noise/hx**2, v + noise/(hx*hy), w + 4*noise/hy**2)
    exact = (y - 2*j + q)/hx**2, (z - r - x + p)/(4*hx*hy), (k - 2*j + i)/hy**2
    residual = max(abs(a - Fraction(float(b))) for a, b in zip(exact, row))
    needed = base + residual
    e = float(needed)
    if e < needed:
        e = nextafter(e, inf)
    return encode((*row[:3], e, *row[4:])) + " " + " ".join(fields[:7] + fields[9:])


def boundaries():
    # Exact equality, singularity, one-ulp cancellation, underflow, overflow.
    yield (2, 1, 1, 0, 1, 1, 0)
    yield (1, 1, 1, 0, 1, 1, 1)
    yield (1, nextafter(1, 0), 1, 0, -1, 1, 0)
    yield (ulp(0.), 0, .5, 0, 1, 1, 1)
    yield (1e300, 0, 1e300, 0, 1, 1, 1)
    yield (nan, 0, 1, 0, 1, 1, 1)
    yield (1, 0, 1, 0, 1, inf, 1)
    rng = Random(421)
    for _ in range(100):
        h = rng.uniform(1, 4), rng.uniform(-.9, .9), rng.uniform(1, 4)
        e, s, b = rng.uniform(0, .01), rng.choice([-1, 1]), rng.uniform(-2, 2)
        limit = max(response(h, e, s, b, 10.).bounds)
        for tol in (0., nextafter(limit, 0.), limit, nextafter(limit, inf), 10.):
            yield (*h, e, s, b, tol)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cores, patches = [], []
    for held in (False, True):
        run(held, patches, audit=cores)
    edges = list(boundaries())
    charged = [charge(row, patch) for row, patch in zip(cores, patches, strict=True)]
    lines = [encode(row) for row in cores] + charged + [encode(row) for row in edges]
    child = subprocess.run(["lean", "--run", "bridge/CheckRounded.lean"],
                           cwd=Path(__file__).resolve().parents[1], check=True,
                           input="\n".join(lines) + "\n", text=True, stdout=subprocess.PIPE)
    replay = child.stdout.splitlines()
    results = [line.split()[0] for line in replay]
    print("Disagreement on the 500 tolerance tests", Counter(
        line.split()[1] for line in replay[-500:] if " " in line))
    assert len(results) == len(lines)
    regular, stress = results[:len(cores)], results[2*len(cores):]
    assert results[len(cores):2*len(cores)] == regular
    print("Including stencil roundoff", len(charged), "unchanged decisions")
    print("Moving cores", Counter(regular), "Boundary tests", Counter(stress))
    assert {"accept", "reject"} <= set(regular)
    assert stress[:7] == ["accept", "reject"] + ["uncertain"]*5
    assert all(stress[i+1:i+4] == ["uncertain"]*3 for i in range(7, len(stress), 5))
    assert all(stress[i:i+5:4] == ["reject", "accept"] for i in range(7, len(stress), 5))
