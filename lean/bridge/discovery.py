"""Find candidate zero paths from two adjacent planes at a time.

The input grid is rectangular, non-periodic and uniformly spaced. Increasing
row number means increasing y. A pixel is a pair of components or None. All
comparisons use exact rational arithmetic on represented data. The input
error is per component and includes temporal interpolation. The two spatial
Taylor bounds include mixed terms and are in units of a full stride window.
The hypotheses must also hold for each elementary tile, with both spatial
bounds divided by stride squared and unchanged temporal and noise bounds.

This is a bridge experiment. Guarantees require the hypotheses of Model,
including valid bounds over the entire region, and continuity between
frames. Counts concern zero locations within the supplied domain.
"""
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction as F
from pathlib import Path
import subprocess


@dataclass(frozen=True)
class Patch:
    step: int
    centre: tuple
    start: tuple
    end: tuple
    radius: F
    sign: int
    tile: tuple


@dataclass
class Result:
    # Independent runs can assign the same local number to different paths.
    scope: object = field(default_factory=object, init=False, repr=False, compare=False)
    tracks: list = field(default_factory=list)
    slabs: list = field(default_factory=list)
    masked: list = field(default_factory=list)
    undecided: list = field(default_factory=list)
    stats: Counter = field(default_factory=Counter)
    cases: list = field(default_factory=list)
    links: list = field(default_factory=list)

    @property
    def unresolved(self):
        """Count all missing or uncovered tiles in each interval."""
        return [len(a)+len(b) for a, b in zip(self.masked, self.undecided, strict=True)]


def _fraction(x):
    # Fraction can retain a fixed-width NumPy integer as its numerator.
    # Convert both parts to arbitrary-precision ints before doing arithmetic.
    if type(x) is F and type(x.numerator) is int and type(x.denominator) is int:
        return x
    if type(x) is int:
        return F(x)
    if hasattr(x, "as_integer_ratio"):
        num, den = x.as_integer_ratio()
    else:
        value = F(x)
        num, den = value.numerator, value.denominator
    return F(int(num), int(den))


def _dist(p, q):
    return max(abs(p[0]-q[0]), abs(p[1]-q[1]))


def _fit(u):
    a, b, c, d = u
    return (a+b+c+d)/4, (b+c-a-d)/2, (c+d-a-b)/2, a-b+c-d


def _window(samples, error, lx, ly):
    """Pool the two slopes. Use the smallest common admissible radius."""
    a, b, c, d = map(_fit, samples)
    x, y = (a[1]+c[1])/2, (a[2]+c[2])/2
    u, v = (b[1]+d[1])/2, (b[2]+d[2])/2
    det = x*v - y*u
    if not det:
        return None
    drift = max(abs(a[1]-c[1])+abs(a[2]-c[2]), abs(b[1]-d[1])+abs(b[2]-d[2]))/4
    e = error + drift
    gain = max(abs(v)+abs(y), abs(u)+abs(x))/abs(det)
    q = gain*(4*e+lx+ly)
    if q >= 1:
        return None
    eta = e+(lx+ly)/8+max(abs(z[3]) for z in (a, b, c, d))/4
    radius = gain*eta/(1-q)

    def point(p, s):
        return ((y*s[0]-v*p[0])/det, (u*p[0]-x*s[0])/det)

    left, right = point(a, b), point(c, d)
    if max(map(abs, left+right)) + radius > F(1, 2):
        return None
    return left, right, radius, 1 if det > 0 else -1


def _frame(rows, margin, shape):
    data, flags = [], []
    for row in rows:
        values, bits = [], []
        for pair in row:
            if pair is None:
                values.append(None)
                bits.append(-1)
            else:
                x, y = pair
                x, y = _fraction(x), _fraction(y)
                values.append((x, y))
                bits.append((x > margin) | ((x < -margin) << 1) |
                            ((y > margin) << 2) | ((y < -margin) << 3))
        if data and len(values) != len(data[0]):
            raise ValueError("ragged plane")
        data.append(values)
        flags.append(bits)
    if not data or not data[0] or (shape and shape != (len(data), len(data[0]))):
        raise ValueError("inconsistent or empty plane")
    return data, flags


def _tiles(a, b, stats):
    """Strict one-component exclusion on the eight space-time corners."""
    possible = set()
    masked = set()
    for j in range(len(a)-1):
        p, q, u, v = a[j], a[j+1], b[j], b[j+1]
        for i in range(len(p)-1):
            if (p[i] | q[i] | u[i] | v[i] | p[i+1] | q[i+1] | u[i+1] | v[i+1]) < 0:
                masked.add((i, j))
            elif not (p[i] & q[i] & u[i] & v[i] & p[i+1] & q[i+1] & u[i+1] & v[i+1]):
                possible.add((i, j))
    n = (len(a)-1)*(len(a[0])-1)
    stats["tiles"] += n
    stats["masked"] += len(masked)
    stats["excluded"] += n-len(possible)-len(masked)
    return possible, masked


def _origins(possible, nx, ny, stride):
    return {(i, j) for x, y in possible
            for j in range(max(0, y-stride+1), min(y, ny-1-stride)+1)
            for i in range(max(0, x-stride+1), min(x, nx-1-stride)+1)}


def _swept(p, centre):
    return max(_dist(p.start, centre), _dist(p.end, centre)) + p.radius


def _apart(p, q):
    """Disjoint projections suffice to separate the two swept boxes."""
    return any(max(x.start[k], x.end[k]) + x.radius < min(y.start[k], y.end[k]) - y.radius
               for k in (0, 1) for x, y in ((p, q), (q, p)))


def _representatives(patches, half, stats):
    # A patch is redundant only when one entire moving square fits in
    # the other's fixed uniqueness cell. Tie-break by grid index.
    kept = []
    groups = {}
    for p in sorted(patches, key=lambda p: (_swept(p, p.centre), p.radius, p.tile)):
        for q in kept:
            if p.sign == q.sign and min(_swept(p, q.centre), _swept(q, p.centre)) <= half:
                groups[q].append(p)
                stats["redundant"] += 1
                break
        else:
            kept.append(p)
            groups[p] = [p]
    # Never assign identities to two unresolved overlapping tubes.
    safe = [p for p in kept if all(p == q or _apart(p, q) for q in kept)]
    stats["ambiguous"] += len(kept) - len(safe)
    return safe, [p for q in safe for p in groups[q]]


def _connect(previous, current, half, result, active):
    """Require a unique inclusion witness in both candidate lists."""
    edges = []
    for p in previous:
        for q in current:
            if p.sign != q.sign:
                continue
            for x, r, y in ((p.end, p.radius, q.centre), (q.start, q.radius, p.centre)):
                ok = _dist(x, y) + r <= half
                result.links.append(((*x, r, *y, half), ok))
                if ok:
                    edges.append((p, q))
                    break
    outgoing = Counter(p for p, _ in edges)
    incoming = Counter(q for _, q in edges)
    joined = {q: active[p] for p, q in edges if outgoing[p] == incoming[q] == 1}
    result.stats["joined"] += len(joined)
    for q in current:
        if q not in joined:
            joined[q] = []
            result.tracks.append(joined[q])
        joined[q].append(q)
    return joined


def discover(frames, *, origin, spacing, stride, error, lx, ly):
    """Return tracks, accepted slabs and unresolved elementary tiles.

    masked and undecided each give sets of (column, row) indices per
    interval, referring to the lower left corners of elementary tiles.

    The search has no initial positions, target root count or reach parameter.
    Adjacent windows overlap. A mask invalidates every window containing it.
    """
    return _discover(frames, origin=origin, spacing=spacing, stride=stride,
                     error=error, lx=lx, ly=ly, screen=False)


@dataclass(frozen=True)
class Split:
    """Witness of incomplete coverage. Only meaningful above the depth cap."""
    tile: tuple
    missing: bool
    tested: int


def probe(first, last, **grid):
    """Test a splittable interval. Return a full result or a reason to split.

    Use discover at maximum depth, where the caller needs every usable
    patch, even if the remainder of the interval cannot be resolved.
    """
    return _discover((first, last), screen=True, **grid)


def _discover(frames, *, origin, spacing, stride, error, lx, ly, screen):
    ox, oy = map(_fraction, origin)
    spacing, error, lx, ly = map(_fraction, (spacing, error, lx, ly))
    if spacing <= 0 or type(stride) is not int or stride <= 0 or min(error, lx, ly) < 0:
        raise ValueError("invalid grid or error bounds")
    width = stride*spacing
    margin = error+(lx+ly)/(8*stride**2)
    frames = iter(frames)
    a, fa = _frame(next(frames, []), margin, None)
    ny, nx = len(a), len(a[0])
    if min(nx, ny) <= stride:
        raise ValueError("no complete window")
    result = Result()
    active = {}
    for step, frame in enumerate(frames):
        b, fb = _frame(frame, margin, (ny, nx))
        possible, masked = _tiles(fa, fb, result.stats)
        patches = []
        if screen and masked:
            return Split(min(masked), True, 0)
        tested = set()

        def test(i, j):
            tested.add((i, j))
            ii, jj = i+stride, j+stride
            if masked and any((x, y) in masked for y in range(j, jj) for x in range(i, ii)):
                return False
            samples = tuple(parts for plane in (a, b) for parts in
                            zip(plane[j][i], plane[j][ii], plane[jj][ii], plane[jj][i], strict=True))
            check = _window(samples, error, lx, ly)
            inputs = sum(samples, ()) + (error, lx, ly)
            result.cases.append((inputs, check))
            if check is None:
                return False
            left, right, r, sign = check
            x, y = ox+i*spacing+width/2, oy+j*spacing+width/2
            patches.append(Patch(step, (x, y), (x+width*left[0], y+width*left[1]),
                                 (x+width*right[0], y+width*right[1]), r*width, sign, (i, j)))
            return True

        if screen:
            # Once all windows covering one tile have failed, no other
            # fit or duplicate handling can complete the coverage.
            covered = set()
            for tile in sorted(possible):
                if tile in covered:
                    continue
                for i, j in sorted(_origins([tile], nx, ny, stride)-tested):
                    if test(i, j):
                        covered.update((x, y) for y in range(j, j+stride) for x in range(i, i+stride))
                        break
                else:
                    return Split(tile, False, len(tested))

        # A successful first pass still needs all candidates. A later
        # ambiguity can invalidate one of the preliminary witnesses.
        for i, j in sorted(_origins(possible, nx, ny, stride)-tested):
            test(i, j)
        result.stats["accepted"] += len(patches)
        kept, covers = _representatives(patches, width/2, result.stats)
        for p in covers:
            i, j = p.tile
            possible.difference_update((x, y) for y in range(j, j+stride) for x in range(i, i+stride))
        result.masked.append(frozenset(masked))
        result.undecided.append(frozenset(possible))
        active = _connect(result.slabs[-1] if step else [], kept, width/2, result, active)
        result.slabs.append(kept)
        a, fa = b, fb
    if not result.slabs:
        raise ValueError("need at least two frames")
    result.stats["candidates"] = len(result.cases)
    result.stats["unresolved"] = sum(result.unresolved)
    return result


def verify(result):
    """Replay distinct inputs exactly in Lean, checking all recorded decisions."""
    cases = dict(result.cases + result.links)
    lines = [("join " if len(row) == 6 else "") +
             " ".join(f"{x.numerator}/{x.denominator}" for x in row) for row in cases]
    if lines:
        run = subprocess.run(["lean", "--run", "bridge/CheckDiscovery.lean"],
                             cwd=Path(__file__).resolve().parents[1], text=True, check=True,
                             input="\n".join(lines)+"\n", stdout=subprocess.PIPE)
        answers = dict(zip(cases, run.stdout.splitlines(), strict=True))
        for row, check in result.cases:
            if check is None:
                expected = "false"
            else:
                start, end, radius, sign = check
                expected = "true " + " ".join(map(str, (*start, *end, radius, sign)))
            if answers[row] != expected:
                raise AssertionError((row, expected, answers[row]))
        for row, ok in result.links:
            if answers[row] != str(ok).lower():
                raise AssertionError((row, ok, answers[row]))
    return len(result.cases)+len(result.links)
