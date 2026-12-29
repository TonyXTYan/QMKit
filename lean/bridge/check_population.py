"""Three translated zeros in a fixed observation region.

The search sees a regular grid only. The finite population is selected
after tracing, then compared with the analytic positions. Each frame
translates every zero to the right by one grid spacing.
"""
from dataclasses import astuple
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess

from discovery import discover, verify
from population import compare, contact, member, observation, totals

STEP = F(1, 128)
EDGE = F(209, 256)
N = 16
LEVELS = (-F(3, 4), F(0), F(3, 4))


def movie(masked):
    # u = x−t stays between −9/8 and 9/8 throughout the strip.
    # d²/du² (u³−9u/16) = 6u, hence both physical curvature bounds
    # are 27/4. The second component y has zero remainder.
    for k in range(N+1):
        xs = [(F(i-k, 128)**3-F(9, 16)*F(i-k, 128)) for i in range(-128, 145)]
        plane = [[(x, j*STEP) for x in xs] for j in range(-2, 3)]
        if masked and k == N//2:
            plane[2][128+k] = None
        yield plane


def search(masked):
    return discover(movie(masked), origin=(-1, -2*STEP), spacing=STEP, stride=4,
                    error=F(27, 4)*STEP**2/8, lx=F(27, 4)*(4*STEP)**2, ly=0)


def line(prefix, values):
    return " ".join([prefix, *(f"{x.numerator}/{x.denominator}" for x in values)])


def labels(seen, k):
    out = {}
    for idx, (x, r) in seen.items():
        key, = [u for u in LEVELS if abs(u+k*STEP-x) <= r]
        out[idx] = key
    assert sorted(out.values()) == [u for u in LEVELS if u+k*STEP <= EDGE]
    return out


def analyse(masked, checks):
    result = search(masked)
    start = observation(result, 0, False, EDGE)
    first = labels(start, 0)
    assert len(result.tracks) == 3+int(masked)
    gaps = {8, 9} if masked else set()
    rows = []
    for lag in range(1, N+1):
        end = observation(result, lag-1, True, EDGE)
        shift = lag*STEP
        report = compare(start, end, shift)
        if lag in gaps:
            assert report is None and end is None
            rows.append(None)
            continue
        last = labels(end, lag)
        links = first.keys() & last.keys()
        assert all(first[k] == last[k] for k in links)
        assert len(links) == len(end)-int(masked and lag > N//2)
        s, t, n, *data = totals(start, end, shift)
        checks.append((line(f"{s} {t} {n}", data), " ".join(map(str, astuple(report)))))
        truth = shift+sum(last.values())/t-sum(first.values())/s
        assert report.change == report.motion+report.selection
        assert abs(report.change-truth) <= report.change_error
        assert abs(report.survivor-shift) <= report.survivor_error
        assert abs(report.motion-shift*n/t) <= report.motion_error
        assert abs(report.selection-(truth-shift*n/t)) <= report.selection_error
        assert report.lower <= shift <= report.upper
        if lag > N//2:
            assert report.change+report.change_error < 0 < report.survivor-report.survivor_error
        rows.append((t, n, report))
    final = rows[-1][2]
    assert (final.lower <= 0) == masked
    return result, rows


def extensions(checks):
    """Enumerate all partial bijections and the full range of endpoint errors.

    Each endpoint occurs in at most one link. Its admissible displacement
    interval is therefore independent of the others, even after clipping
    extra links to the displacement bound. Both extrema are attainable.
    """
    def corners(entries):
        return product(*[(x-r, x+r) for x, r in entries.values()])

    a = {0: (0, F(1, 16)), 1: (1, F(1, 4)), 2: (2, F(1, 4))}
    b = {0: (F(1, 4), F(1, 16)), 3: (1, F(1, 4)), 4: (2, F(1, 4)), 5: (3, F(1, 4))}
    for before, after in ((a, b), (b, a)):
        for bound in (0, F(1, 2)):
            report = compare(before, after, bound)
            s, t, n, *data = totals(before, after, bound)
            checks.append((line(f"{s} {t} {n}", data), " ".join(map(str, astuple(report)))))
            # Index zero is the single confirmed survivor. Check the
            # decomposition at every corner of the joint uncertainty box.
            for xs, ys in product(corners(before), corners(after)):
                change = sum(ys)/t-sum(xs)/s
                shift = ys[0]-xs[0]
                assert abs(change-report.change) <= report.change_error
                assert abs(shift/t-report.motion) <= report.motion_error
                assert abs(change-shift/t-report.selection) <= report.selection_error
                assert abs(shift-report.survivor) <= report.survivor_error
            attainable = []
            for k in range(3):
                for src, dst in product(combinations(before.keys()-{0}, k),
                                        permutations(after.keys()-{0}, k)):
                    low = high = F(0)
                    for i, j in zip((0, *src), (0, *dst), strict=True):
                        x, r = before[i]
                        y, u = after[j]
                        lo, hi = (y-u)-(x+r), (y+u)-(x-r)
                        if i != 0:
                            lo, hi = max(lo, -bound), min(hi, bound)
                        if lo > hi:
                            break
                        low += lo
                        high += hi
                    else:
                        low, high = low/(k+1), high/(k+1)
                        assert report.lower <= low <= high <= report.upper
                        attainable.append((k, low, high))
            assert {k for k, _, _ in attainable} == {0, 1, 2}
            # These examples make both endpoints sharp. With bound zero,
            # one extreme needs no extra links, the other needs two.
            assert min(lo for _, lo, _ in attainable) == report.lower
            assert max(hi for _, _, hi in attainable) == report.upper


def decisions(checks):
    # Exact, noisy and curved crossings, including a sign margin at
    # equality. Reading error alone cannot certify a touching endpoint.
    for x, y, e, t in product(range(-3, 4), range(-3, 4), (0, 1), (0, 2)):
        answer = contact(x, y, e, t)
        expected = "unknown"
        if answer:
            direction, c, r = answer
            assert abs(x) > e and abs(y) > e and x*y < 0
            assert (direction == "rising") == (x < y)
            assert abs((1-c)*x+c*y) == 0
            expected = f"{direction} {c} {r}"
        else:
            assert x*y >= 0 or min(abs(x), abs(y)) <= e
        checks.append((line("contact", (x, y, e, t)), expected))
    # The true rising or falling contact is at 3/8. The positive
    # bias moves the estimated time in opposite directions.
    for sign in (-1, 1):
        args = (sign*(-F(3, 8))+F(1, 64), sign*F(5, 8)+F(1, 64), F(1, 64), 0)
        direction, c, r = contact(*args)
        assert abs(c-F(3, 8)) == r == F(1, 64)
        checks.append((line("contact", args), f"{direction} {c} {r}"))
    for x, r, edge in product(range(-2, 3), range(3), range(-2, 3)):
        result = member(x, r, edge)
        assert result == (True if x+r <= edge else False if x-r > edge else None)
        checks.append((line("member", (x, r, edge)),
                       {True: "inside", False: "outside", None: "unknown"}[result]))
    assert compare({}, {}, 1) is None
    assert compare({1: (0, 0)}, {2: (0, 0)}, 1) is None
    for counts in ("0 0 0", "2 2 0", "1 2 2", "2 1 2"):
        checks.append((line(counts, [0]*7), "unknown"))


def check():
    checks = []
    decisions(checks)
    extensions(checks)
    independent = []
    for masked in (False, True):
        result, rows = analyse(masked, checks)
        assert observation(result, 0, False, 0) is None
        independent.append(observation(result, 0, False, EDGE))
        verified = verify(result)
        n, k, r = rows[-1]
        print("Masked" if masked else "Complete", verified, "window and join decisions,",
              k, "of", n, "final entries linked, change", float(r.change),
              "matched mean", float(r.survivor), "extensions", float(r.lower), float(r.upper))
    assert compare(*independent, 0) is None
    run = subprocess.run(["lean", "--run", "bridge/CheckPopulation.lean"],
                         cwd=Path(__file__).resolve().parents[1], text=True, check=True,
                         input="".join(data+"\n" for data, _ in checks), stdout=subprocess.PIPE)
    for (data, answer), actual in zip(checks, run.stdout.splitlines(), strict=True):
        assert answer == actual, (data, answer, actual)
    print(len(checks), "population, boundary and level comparisons agree with Lean")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
