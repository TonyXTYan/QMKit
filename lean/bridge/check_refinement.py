"""Bisect time where an elementary tile remains unresolved.

Run this longer comparison separately from the basic checks. Each split
requests a fresh measurement. It never estimates the missing frame from
an interpolation. The mask can persist to the depth cap. Identity is
checked at joins afterwards and does not decide whether to split.
"""
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
import subprocess

from check_discovery import H, N, SIDE, budgets, distance, frame, frames
from check_interval import root
from discovery import Result, Split, _connect, discover, probe


def refine(cap, masked, *, screen=False):
    """Depth first, sharing the midpoint between the two child intervals."""
    if type(cap) is not int or cap < 0 or cap >= N.bit_length() or N % 2**cap:
        raise ValueError("depth must use available frame times")
    seen = set()
    spans = []
    result = Result()

    def read(k):
        assert k not in seen
        seen.add(k)
        return frame(k, True, masked)

    def visit(i, left, j, right, depth):
        options = budgets(2**depth)
        local = (probe(left, right, **options) if screen and depth < cap
                 else discover((left, right), **options))
        result.stats["tested"] += 1
        result.stats["stack"] = max(result.stats["stack"], depth+1)
        early = isinstance(local, Split)
        result.stats["candidates"] += local.tested if early else local.stats["candidates"]
        result.stats["early"] += int(early)
        if early or (local.unresolved[0] and depth < cap):
            del local
            k = (i+j)//2
            middle = read(k)
            visit(i, left, k, middle, depth+1)
            visit(k, middle, j, right, depth+1)
        else:
            result.slabs.append([replace(p, step=len(spans)) for p in local.slabs[0]])
            result.masked.extend(local.masked)
            result.undecided.extend(local.undecided)
            spans.append((i, j))

    visit(0, read(0), N, read(N), 0)
    assert len(seen) == len(spans)+1 <= 2**cap+1
    assert sorted(seen) == [0]+[j for _, j in spans]
    assert result.stats["tested"] == 2*len(spans)-1
    active, previous = {}, []
    for slab in result.slabs:
        active = _connect(previous, slab, H/2, result, active)
        previous = slab
    return spans, result


def score(name, spans, result):
    """Only now compare to the known roots. Weight both metrics by duration."""
    assert spans[0][0] == 0 and spans[-1][1] == N
    assert all(a[1] == b[0] for a, b in zip(spans, spans[1:]))
    labels = [set() for _ in spans]
    largest = F(0)
    for track in result.tracks:
        side, last = None, None
        for p in track:
            i, j = spans[p.step]
            assert last is None or last == i
            last = j
            assert p.sign == 1
            for probe in range(9):
                u = F(probe, 8)
                t = (i+(j-i)*u)/N
                x = tuple(a+u*(b-a) for a, b in zip(p.start, p.end, strict=True))
                matches = [(s, distance(x, root(t, True, s))) for s in (-1, 1)]
                (s, error), = [(s, d) for s, d in matches if d <= p.radius]
                assert side is None or s == side
                side = s
                largest = max(largest, error)
            assert side not in labels[p.step]
            labels[p.step].add(side)
    assert list(map(len, labels)) == list(map(len, result.slabs))
    covered = sum((j-i)*len(ids) for (i, j), ids in zip(spans, labels, strict=True))
    unknown = sum((j-i)*n for (i, j), n in zip(spans, result.unresolved, strict=True))
    eligible = sum(len(a & b) for a, b in zip(labels, labels[1:]))
    missed = eligible-result.stats["joined"]
    # Using the finest time step as the unit lets coarse and fine runs
    # share the same denominators. The work includes all discarded parents.
    maximum = f"{float(largest):.6g}" if covered else "unavailable"
    print(name, len(spans)+1, "frames,", result.stats["candidates"], "windows tested,",
          f"{covered}/{2*N}", "branch time covered,",
          f"{unknown}/{N*(SIDE-1)**2}", "tile time unresolved,",
          len(result.tracks), "tracks,", result.stats["joined"], "joins,",
          missed, "eligible joins missed, max probed error", maximum)
    return covered, unknown, missed


def replay(cap, spans, result):
    """Rebuild the sampling schedule in Lean given the spatial verdicts.

    All visited parents had unresolved tiles. A listed success is therefore
    a leaf. Compare chronological frame indices and every leaf, including
    failures at the cap, as well as call count and maximum recursion depth.
    """
    passed, expected = [], []
    for (i, j), unresolved in zip(spans, result.unresolved, strict=True):
        if not unresolved:
            passed.append(f"{i}-{j}")
        expected.append(f"{i}-{j}-{str(not unresolved).lower()}")
    data = [str(cap), str(N), *passed]
    run = subprocess.run(["lean", "--run", "bridge/CheckRefinement.lean"],
                         cwd=Path(__file__).resolve().parents[1], text=True, check=True,
                         input=" ".join(data)+"\n", stdout=subprocess.PIPE)
    work = [str(result.stats[key]) for key in ("tested", "stack")]
    indices = ["0"]+[str(j) for i, j in spans]
    assert run.stdout.split() == work+indices+expected


def check():
    regular = discover(frames(True, False, N), **budgets(N))
    uniform = [(i, i+1) for i in range(N)]
    baseline = score("uniform", uniform, regular)
    assert baseline == (2*N, 0, 0)
    # The penultimate depth still leaves one branch unresolved for two
    # fine time steps. Missing readings limit even the deepest search.
    for depth, masked, expected in (
        (4, False, (0, 11456, 0)),
        (6, False, (254, 18, 0)),
        (7, False, baseline),
        (7, True, (254, 5184, 0)),
    ):
        name = f"depth {depth}" + (" masked" if masked else "")
        spans, result = refine(depth, masked)
        assert score(name, spans, result) == expected
        replay(depth, spans, result)
        times, fast = refine(depth, masked, screen=True)
        assert times == spans and fast.slabs == result.slabs
        assert fast.masked == result.masked and fast.undecided == result.undecided
        assert fast.tracks == result.tracks and fast.links == result.links
        assert fast.stats["tested"] == result.stats["tested"]
        assert fast.stats["candidates"] <= result.stats["candidates"]
        print(name, "with early stops", fast.stats["early"], "splits,",
              fast.stats["candidates"], "windows tested, identical output")
        if depth == 7:
            assert len(spans) < N and result.stats["candidates"] > regular.stats["candidates"]

    print("All four time schedules agree with Lean")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
