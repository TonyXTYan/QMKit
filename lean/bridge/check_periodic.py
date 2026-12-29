"""A translating sine field with two roots of each orientation.

F(x,y,t) = (f(x-7/8-t), f(y-1/8+t)), f(s) = sin(2πs)/(2π).
Each component has pure spatial and temporal second derivatives bounded
by 2π < 7, and zero mixed spatial derivative. The four analytic root
locations are used only for scoring, after the array search.
"""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import subprocess

from discovery import _dist, verify
from periodic import discover, lift
from population import compare, periodic_endpoints

N = 128
STEPS = 160
DT = F(1, N)
NOISE = F(1, 2**26)
GRID = dict(spacing=DT, stride=4, error=NOISE+7*DT**2/8,
            lx=7*(4*DT)**2, ly=7*(4*DT)**2)


def sample(k):
    # |π - p| < 10^-15. Reduce to [-π,π], use Taylor through degree 22
    # (remainder < 3.15^23/23! < 2e-11) and round to 30 fractional bits.
    # Combined error after division by 2p is below NOISE.
    p = F("3.141592653589793")
    z = 2*p*((k+N//2) % N-N//2)/N
    value = sum((-1)**j*z**(2*j+1)/factorial(2*j+1) for j in range(11))/(2*p)
    return F(round(value*2**30), 2**30)


TABLE = [sample(i) for i in range(N)]


def movie(first, last, mask=None):
    for t in range(first, last+1):
        xs = [TABLE[(i-7*N//8-t) % N] for i in range(N)]
        ys = [TABLE[(j-N//8+t) % N] for j in range(N)]
        frame = [[(x, y) for x in xs] for y in ys]
        if t == mask:
            frame[0][0] = None
        yield frame


def score(result, first):
    """Check each track against one analytic branch in a single lifted chart.

    Both true and estimated paths are affine within a slab, so the end
    errors bound the entire segment. Choose the initial chart by exhaustive
    enumeration, independently of the lift procedure.
    """
    roots = [(F(i, 8), F(j, 8), sx*sy)
             for i, sx in [(7, 1), (3, -1)] for j, sy in [(1, 1), (5, -1)]]
    hits = set()
    worst = largest = F(0)
    for track in result.tracks:
        p0, pn = track[0][1], track[-1][1]
        t = (first+p0.step)*DT
        matches = [(x, y, sign, a, b) for x, y, sign in roots
                   for a in range(-2, 3) for b in range(-2, 3)
                   if _dist(p0.start, (x+t+a, y-t+b)) <= p0.radius]
        assert len(matches) == 1
        x, y, sign, a, b = matches[0]
        for step, (shift, p) in enumerate(track, p0.step):
            assert (x, y, step) not in hits
            hits.add((x, y, step))
            assert p.step == step and p.sign == sign
            assert all(0 <= c-k < 1 for c, k in zip(p.centre, shift, strict=True))
            for n, point in enumerate((p.start, p.end), first+step):
                error = _dist(point, (x+n*DT+a, y-n*DT+b))
                assert error <= p.radius
                worst = max(worst, error)
            largest = max(largest, p.radius)
        elapsed = len(track)*DT
        delta = tuple(b-a for a, b in zip(p0.start, pn.end, strict=True))
        assert _dist(delta, (elapsed, -elapsed)) <= p0.radius+pn.radius < elapsed
    return float(worst), float(largest)


def controls():
    # Signed multi-period offsets, inclusion at equality and just outside,
    # a half-period tie, invalid chart width and negative source radius.
    for row, expected in [
        ((6, -6, 0, 0, 0, 0, 2, 3), (3, -2)),
        ((-7, 15, 1, 0, 0, 2, 8, 8), (-1, 2)),
        ((-7, 15, 1, 0, 0, F(199, 100), 8, 8), None),
        ((4, 0, 0, 0, 0, 3, 8, 8), None),
        ((0, 0, 0, 0, 0, 4, 8, 9), None),
        ((0, 0, -1, 0, 0, 2, 8, 8), None),
    ]:
        x, y, r, u, v, h, lx, ly = map(F, row)
        assert lift((x, y), r, (u, v), h, (lx, ly)) == expected
        yield row, expected


def verify_lifts(attempts, separations):
    cases = dict(attempts+separations)
    lines = [("separate " if len(row) == 14 else "")+" ".join(f"{x.numerator}/{x.denominator}" for x in row) for row in cases]
    run = subprocess.run(["lean", "--run", "bridge/CheckLift.lean"],
                         cwd=Path(__file__).resolve().parents[1], text=True, check=True,
                         input="\n".join(lines)+"\n", stdout=subprocess.PIPE)
    answers = dict(zip(cases, run.stdout.splitlines(), strict=True))
    for row, k in attempts:
        expected = "none" if k is None else f"{k[0]} {k[1]}"
        if answers[row] != expected:
            raise AssertionError((row, expected, answers[row]))
    for row, value in separations:
        if answers[row] != str(value).lower():
            raise AssertionError((row, value, answers[row]))
    return len(attempts)


def main():
    clean = discover(movie(0, STEPS), **GRID)
    assert not any(clean.unresolved)
    assert [len(t) for t in clean.tracks] == [STEPS]*4
    assert clean.stats["joined"] == 4*(STEPS-1) and clean.stats["seam_duplicates"] > 0
    assert sorted(t[-1][0] for t in clean.tracks) == [(1, -2), (1, -1), (2, -2), (2, -1)]
    assert clean.stats["seam_joins"] == 9  # three simultaneous x and y crossings
    worst, radius = score(clean, 0)
    print(f"periodic: {dict(clean.stats)}, max error {worst:.8g}, max radius {radius:.8g}")

    gap = discover(movie(13, 19, mask=16), **GRID)
    corner = {(i, j) for i in (0, N-1) for j in (0, N-1)}
    assert gap.masked[2] == gap.masked[3] == corner
    assert gap.unresolved == [0, 0, 9, 9, 0, 0]
    assert sorted(len(t) for t in gap.tracks) == [2, 2, 6, 6, 6]
    score(gap, 13)
    assert periodic_endpoints(gap) == (None, None)
    for axis, delta in enumerate((STEPS*DT, -STEPS*DT)):
        report = compare(*periodic_endpoints(clean, axis), 0)
        assert report.selection == 0 and report.change == report.survivor
        assert report.lower <= delta <= report.upper
        print("Unwrapped axis", axis, "mean", float(report.change), "error bound",
              float(report.change_error))
    print(f"masked corner: {gap.unresolved}, {len(gap.tracks)} track segments")

    fits = verify(clean)+verify(gap)
    # With a half-period tie, touching projections must not pass.
    apart = clean.separations+gap.separations
    for eps in (-F(1, 2**60), F(0), F(1, 2**60)):
        axis = (0, 0, 1, 2, 2, 1+eps, 4)
        apart.append((axis*2, eps < 0))
    lifts = verify_lifts(clean.lifts+gap.lifts+list(controls()), apart)
    print(len(apart), "separation decisions including strict boundary controls")
    print(f"Lean replay: {fits} fits and {lifts} lift decisions including controls")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
