"""Adversarial controls for the grid search. All sample values are exact."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product

import numpy as np

from discovery import Result, Split, _frame, _origins, _tiles, discover, probe, verify


def origins():
    """Compare candidate enumeration with an exhaustive scan on small rectangles."""
    count = 0
    for nx, ny in product(range(2, 5), repeat=2):
        tiles = list(product(range(nx-1), range(ny-1)))
        for stride in range(1, min(nx, ny)):
            windows = {(i, j): set(product(range(i, i+stride), range(j, j+stride)))
                       for i, j in product(range(nx-stride), range(ny-stride))}
            for bits in range(1 << len(tiles)):
                possible = {tile for k, tile in enumerate(tiles) if bits & (1 << k)}
                expected = {key for key, covered in windows.items() if covered & possible}
                assert _origins(possible, nx, ny, stride) == expected
                count += 1
    return count


def screening():
    """Check early split witnesses against full searches, including at the cap.

    These finite arrays exercise decision logic only. Arbitrary neighbouring
    profiles need not be samples of a field satisfying the curvature bounds.
    """
    count = Counter()

    def check(a, b, stride):
        grid = dict(origin=(0, 0), spacing=1, stride=stride, error=0, lx=0, ly=0)
        full = discover((a, b), **grid)
        fast = probe(a, b, **grid)
        if isinstance(fast, Split):
            assert fast.tested <= len(full.cases)
            if fast.missing:
                assert fast.tile in full.masked[0] and fast.tested == 0
                count["masked"] += 1
            else:
                assert fast.tile in full.undecided[0] and fast.tested > 0
                # Test every covering window in isolation, independently
                # of the early scan's order or record of previous failures.
                x, y = fast.tile
                for j, i in product(range(len(a)-stride), range(len(a[0])-stride)):
                    if i <= x < i+stride and j <= y < j+stride:
                        crop = [[row[i:i+stride+1] for row in f[j:j+stride+1]] for f in (a, b)]
                        assert not discover(crop, **grid).slabs[0]
                count["partial" if full.tracks else "failed"] += 1
        else:
            assert Counter(fast.cases) == Counter(full.cases)
            assert replace(fast, cases=full.cases) == full  # the scan order may differ
            assert bool(full.unresolved[0]) == bool(full.stats["ambiguous"])
            count["ambiguous" if full.stats["ambiguous"] else "complete"] += 1

    # All pairs of length-three profiles. Opposite slopes meeting at a
    # shared boundary can pass both local tests yet remain ambiguous.
    for left, right in product(product((-1, 0, 1), repeat=3), repeat=2):
        a, b = [[[(x, y) for x in row] for y in (-1, 1)] for row in (left, right)]
        check(a, b, 1)
    # Overlapping windows. Also mask each sample of one complete grid.
    for row in product((-1, 0, 1), repeat=4):
        a = [[(x, y) for x in row] for y in (-1, 0, 1)]
        check(a, a, 2)
    a = [[(x, y) for x in (-1, 0, 1, 2)] for y in (-1, 0, 1)]
    for j, i in product(range(3), range(4)):
        b = [row.copy() for row in a]
        b[j][i] = None
        check(a, b, 2)
    assert set(count) == {"masked", "partial", "failed", "ambiguous", "complete"}

    # A missing first sample cannot hide a ragged row or a shape change.
    grid = dict(origin=(0, 0), spacing=1, stride=2, error=0, lx=0, ly=0)
    for b in ([[None]*4, a[1], a[2][:-1]], [[None]*4, a[1]], []):
        for search, args in ((probe, (a, b)), (discover, ((a, b),))):
            try:
                search(*args, **grid)
            except ValueError:
                continue
            raise AssertionError("accepted a malformed plane")
    return count


def unit(frames, e=0, stride=1):
    return discover(frames, origin=(-F(1, 2),)*2, spacing=F(1, stride), stride=stride,
                    error=e, lx=0, ly=0)


def boundaries():
    # The constant field has no zero for positive c. At c=e the data alone
    # cannot exclude zero. Both component signs and both axes must be strict.
    e, tiny = F(1, 8), F(1, 2**70)
    for sign, swap, offset in product((-1, 1), (False, True), (-tiny, 0, tiny)):
        value = sign*(e+offset)
        z = (0, value) if swap else (value, 0)
        result = unit([[[z, z], [z, z]]]*2, e)
        assert not result.tracks
        assert result.unresolved == [int(offset <= 0)]
        assert result.stats["excluded"] == int(offset > 0)
        yield result

    # Translation by 1/4 leaves exactly 1/4 for the error radius.
    # The independent condition e/(1−4e) ≤ 1/4 gives e ≤ 1/8.
    frames = [[[(F(x, 2)-t, F(y, 2)) for x in (-1, 1)] for y in (-1, 1)]
              for t in (0, F(1, 4))]
    for offset in (-tiny, 0, tiny):
        result = unit(frames, e+offset)
        if offset <= 0:
            (patch,), = result.tracks
            assert patch.start == (0, 0) and patch.end == (F(1, 4), 0)
            assert patch.radius == (e+offset)/(1-4*(e+offset))
        else:
            assert not result.tracks and result.unresolved == [1]
        yield result


def wide():
    # A 64-bit determinant intermediate would wrap and reverse orientation.
    n = 1_600_000_000
    data = np.asarray([[[(-n, -n), (n, -n)], [(-n, n), (n, n)]]]*2, dtype=np.int64)
    result = unit(data)
    (p,), = result.tracks
    assert p.sign == 1 and p.radius == 0 and p.start == p.end == (0, 0)
    assert result.tracks == unit(data.tolist()).tracks
    return result


def flags():
    # Two homogeneous components, with a single outlier in any position.
    count = 0
    points = list(product(range(-2, 3), repeat=2))
    for repeated, outlier, i in product(points, points+[None], range(8)):
        readings = [repeated]*8
        readings[i] = outlier
        a, b = [_frame([r[:2], r[2:]], F(1), None)[1] for r in (readings[:4], readings[4:])]
        possible, masked = _tiles(a, b, Counter())
        missing = outlier is None
        exclude = not missing and any(all(s*x[j] > 1 for x in readings)
                                      for j, s in product((0, 1), (-1, 1)))
        assert bool(masked) == missing and bool(possible) == (not missing and not exclude)
        count += 1
    return count


def reversal():
    # (x, s y) with s varying linearly between frames. Reversing s
    # through zero produces a singular line, despite identical positions.
    frames = [[[(F(x, 2), F(s*y, 2)) for x in (-1, 1)] for y in (-1, 1)]
              for s in (1, 1, -1, -1)]
    result = unit(frames)
    assert result.unresolved == [0, 1, 0]
    assert [[(p.step, p.sign) for p in track] for track in result.tracks] == [[(0, 1)], [(2, -1)]]
    return result


def hole():
    # Missing strictly interior sample. All four fitted corners remain.
    full = [[(F(x, 2), F(y, 2)) for x in range(-1, 2)] for y in range(-1, 2)]
    masked = [row.copy() for row in full]
    masked[1][1] = None
    result = unit([full, full, masked, full, full], stride=2)
    assert result.unresolved == [0, 4, 4, 0] and result.stats["masked"] == 8
    assert [[p.step for p in track] for track in result.tracks] == [[0], [3]]
    return result


def fold():
    # (x²−f(t), y), piecewise affine f. The spatial Taylor error is
    # exactly h² dx² for a window of width h, with zero temporal error.
    outer, inner = F(3, 4), F(5, 8)
    a, b = outer**2, inner**2
    frames = ([[(F(x*x, 256)-f, F(y, 16)) for x in range(-16, 17)] for y in range(-2, 3)]
              for f in (-a, -a, 0, b, a, b, 0, -a, -a))
    result = discover(frames, origin=(-1, -F(1, 8)), spacing=F(1, 16), stride=4,
                      error=0, lx=2*F(1, 4)**2, ly=0)
    # Negative plateaux exclude all zeros. Leave the four intervals that
    # touch contact unresolved. Only the two regular intervals can join.
    assert [bool(n) for n in result.unresolved] == [False, True, True, False, False, True, True, False]
    assert [len(slab) for slab in result.slabs] == [0, 0, 0, 2, 2, 0, 0, 0]
    assert len(result.tracks) == 2 and {track[0].sign for track in result.tracks} == {-1, 1}
    for first, second in result.tracks:
        assert first.sign == second.sign
        for p, u, v in ((first, inner, outer), (second, outer, inner)):
            for estimate, x in ((p.start, u), (p.end, v)):
                assert max(abs(estimate[0]-p.sign*x), abs(estimate[1])) <= p.radius
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print(origins(), "candidate sets agree with exhaustive search")
    print(flags(), "tile decisions agree with direct comparison")
    print(dict(screening()), "early decisions agree with full search")
    controls = [*boundaries(), wide(), reversal(), hole(), fold()]
    batch = Result()
    for result in controls:
        batch.cases.extend(result.cases)
        batch.links.extend(result.links)
    print(len(controls), "search controls passed,", verify(batch), "decisions checked in Lean")
