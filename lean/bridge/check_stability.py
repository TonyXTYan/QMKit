"""Exercise both sufficient tests on exact rationals and replay accepted stacks."""
from fractions import Fraction as F
from itertools import product
from math import pi, sqrt
import subprocess
import sys

import numpy as np

from check_tracks import ROOT, grid_case, number, qm, stacks


PHASE = 1/256
DIFF = GAP = 2**-48
LIMIT = F(1e-12) + 2*F(PHASE) + F(DIFF) + F(GAP)


def clear(shape, periodic, phases):
    """Independent enumeration of the twelve edges, skipping whole masked cells."""
    nx, ny, nt = shape
    a = np.array(phases).reshape(nt, ny, nx)
    for t, y, x in product(range(nt-1), range(ny if periodic else ny-1),
                           range(nx if periodic else nx-1)):
        cell = a[np.ix_([t, t+1], [y, (y+1) % ny], [x, (x+1) % nx])]
        if np.isnan(cell).any():
            continue
        for axis in range(3):
            lo, hi = np.moveaxis(cell, axis, 0)
            for u, v in zip(lo.flat, hi.flat, strict=True):
                if abs(abs(F(float(u)) - F(float(v))) - F(pi)) <= LIMIT:
                    return False
    return True


def check_rounding(shape, periodic, phases):
    """Check actual subtraction errors on this run against the budgets."""
    a = phases.reshape(shape[::-1])
    for axis in range(3):
        if periodic and axis:
            pairs = zip(a.flat, np.roll(a, -1, axis=axis).flat, strict=True)
        else:
            slab = np.moveaxis(a, axis, 0)
            pairs = zip(slab[:-1].flat, slab[1:].flat, strict=True)
        for u, v in pairs:
            if np.isnan(u) or np.isnan(v):
                continue
            d = float(v - u)
            assert abs(F(d) - (F(float(v)) - F(float(u)))) <= F(DIFF)
            assert abs(F(abs(abs(d) - pi)) - abs(abs(F(d)) - F(pi))) <= F(GAP)


def grids():
    yield from stacks()
    # The two arithmetic allowances matter at this scale.
    for offset in (-2**-49, 2**-49):
        edge = pi - float(LIMIT) + offset
        yield f"margin {offset}", (2, 2, 2), False, [0]*7 + [edge]
    # One vertex crosses the cut while the signs and keys of a line survive.
    yield "cut", (2, 2, 2), False, [pi, -pi/2, pi/2, 0]*2
    # A half turn on a seam only, and a half turn hidden by a missing vertex.
    yield "seam tie", (3, 3, 2), True, [0, pi/2, pi]*6
    yield "masked tie", (2, 2, 2), False, [np.nan, 0, pi, 0]*2


def centres():
    # f = (x + a*(x*x - 1/4), ±y). The affine fit misses the displacement.
    # The extra case a = 2/3 attains the residual bound at radius 1/4.
    u = [-F(1, 2), F(1, 2), F(1, 2), -F(1, 2)]
    v = [u[0], u[0], u[1], u[1]]
    for sign, a, r in product((-1, 1), [F(k, 16) for k in range(-16, 17)] + [F(2, 3)],
                              (F(1, 8), F(1, 4), F(1, 2))):
        eta, kappa = abs(a)/4, 2*abs(a)*r
        ok = kappa < 1 and eta <= (1-kappa)*r
        if ok:
            x = float(a)/(2*(1+sqrt(1+float(a)**2)))
            assert abs(x) <= r and (not a or abs(-1/float(a)-x) > r)
        yield (*u, *(sign*y for y in v), eta, kappa, r), ok
    yield (*u, *u, 0, 0, 0), False
    yield (*(x+1 for x in u), *v, 0, 0, 0), False
    yield (*(x+F(1, 4) for x in u), *v, 0, 0, F(1, 4)), True
    yield (*(x+F(1, 4) for x in u), *v, 0, 0, F(1, 3)), False


def check():
    tests, fits = list(grids()), list(centres())
    lines = []
    for _, shape, periodic, phases in tests:
        fields = grid_case(shape, periodic, phases).split()
        lines.append(" ".join(["stable", *fields[1:7], *map(number, (PHASE, DIFF, GAP)),
                               *fields[7:]]))
    for vals, _ in fits:
        lines.append("include " + " ".join(f"{v.numerator}/{v.denominator}" for v in vals))
    out = subprocess.run(["lean", "--run", "bridge/CheckTracks.lean"], cwd=ROOT,
                         input="\n".join(lines)+"\n", check=True, text=True, stdout=subprocess.PIPE)
    replies = out.stdout.splitlines()
    assert len(replies) == len(lines)
    rng = np.random.default_rng(134)
    accepted = replays = 0
    changes = set()
    for (name, shape, periodic, phases), reply in zip(tests, replies[:len(tests)], strict=True):
        ok = clear(shape, periodic, phases)
        assert reply == str(ok).lower(), name
        accepted += ok
        original = qm.fluid.worldlines(phases, shape, periodic)
        a = np.array(phases, dtype=float)
        for i in range(4):
            # Deliberately break exact ties in the second replay.
            direction = (1 if i == 0 else np.where(a == 0, 1, -1) if i == 1
                         else rng.choice([-1, 1], len(a)))
            b = a + PHASE/2 * direction
            turns = (b < -pi).astype(int) - (b > pi).astype(int)
            b += 2*pi*turns
            assert np.array_equal(np.isnan(a), np.isnan(b))
            for u, v, k in zip(a, b, turns, strict=True):
                if np.isfinite(u):
                    assert abs(F(float(v))-F(float(u))-2*F(pi)*int(k)) <= F(PHASE)
            if name == "cut" and i == 0:
                assert turns[0] == -1 and original["paths"]
            check_rounding(shape, periodic, b)
            replay = qm.fluid.worldlines(b, shape, periodic)
            if ok:
                assert replay == original, name
                replays += 1
            elif replay != original:
                changes.add(name)
    assert {"tie", "seam tie"} <= changes
    print(accepted, "of", len(tests), "stacks certified,", replays, "identical replays,",
          len(changes), "refused stacks with an observed change")
    for (vals, ok), reply in zip(fits, replies[len(tests):], strict=True):
        assert reply == str(ok).lower(), vals
    print(sum(ok for _, ok in fits), "of", len(fits), "squares accepted")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run with assertions enabled")
    check()
