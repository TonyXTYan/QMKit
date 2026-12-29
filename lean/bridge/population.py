"""A coordinate of a changing observed population. Exact rational arithmetic.

Track numbers identify only confirmed segments. The input displacement
bound applies to any additional true links between the two observations.
All reported positions must share a coordinate system.
"""
from dataclasses import dataclass
from fractions import Fraction as F

from discovery import _fraction
from periodic import Periodic


@dataclass(frozen=True)
class Summary:
    change: F
    change_error: F
    motion: F
    motion_error: F
    selection: F
    selection_error: F
    survivor: F
    survivor_error: F
    lower: F
    upper: F


def member(x, radius, edge):
    """Membership of x ≤ edge for every position in the reported interval."""
    x, radius, edge = map(_fraction, (x, radius, edge))
    if radius < 0:
        raise ValueError("negative radius")
    if x+radius <= edge:
        return True
    if x-radius > edge:
        return False
    return None


def contact(x, y, error, temporal):
    """Direction of a forced crossing and a time interval in centre-radius form.

    x and y measure a continuous scalar level. A bound on temporal curvature
    is scaled to this unit interval. Calling this a unique birth or death
    also needs a strictly monotone level and a justified pair model.
    """
    x, y, e, t = map(_fraction, (x, y, error, temporal))
    if min(e, t) < 0:
        raise ValueError("negative error bound")
    if min(x, y)+e >= 0 or max(x, y)-e <= 0:
        return None
    return ("rising" if x < y else "falling", -x/(y-x), (e+t/8)/abs(y-x))


def observation(result, slab, end, edge):
    """Read the left or right end of a fully covered slab in the field of view.

    An unknown count invalidates the whole observation. The return value
    maps track index to estimated x coordinate and error radius. Track
    indices are local to a result. Compare two ends of the same movie.
    """
    if isinstance(result, Periodic):
        raise ValueError("use periodic_endpoints for unwrapped coordinates")
    if result.masked[slab] or result.undecided[slab]:
        return None
    lookup = {p: k for k, track in enumerate(result.tracks) for p in track}
    seen = {}
    for p in result.slabs[slab]:
        x = (p.end if end else p.start)[0]
        keep = member(x, p.radius, edge)
        if keep is None:
            return None
        if keep:
            seen[result.scope, lookup[p]] = x, p.radius
    return seen


def periodic_endpoints(result, axis=0):
    """Two complete observations in one continuous lift per path.

    A new segment can start in another copy of the periodic cell. Withhold
    the comparison if the paths do not all span the entire recording.
    """
    if not isinstance(result, Periodic) or axis not in (0, 1):
        raise ValueError("expected a periodic run and coordinate axis")
    if any(result.unresolved) or any(len(t) != len(result.slabs) for t in result.tracks):
        return None, None
    before, after = {}, {}
    for k, track in enumerate(result.tracks):
        first, last = track[0][1], track[-1][1]
        before[result.scope, k] = first.start[axis], first.radius
        after[result.scope, k] = last.end[axis], last.radius
    return before, after


def totals(before, after, limit):
    """Input statistics for comparing two maps of coordinate estimates."""
    if before is None or after is None:
        return None
    links = before.keys() & after.keys()
    if not links:
        return None
    limit = _fraction(limit)
    a = {k: (_fraction(x), _fraction(r)) for k, (x, r) in before.items()}
    b = {k: (_fraction(x), _fraction(r)) for k, (x, r) in after.items()}
    if limit < 0 or any(r < 0 for entries in (a, b) for x, r in entries.values()):
        raise ValueError("negative error or displacement bound")
    x, e = map(sum, zip(*a.values(), strict=True))
    y, f = map(sum, zip(*b.values(), strict=True))
    displacement = sum(b[k][0]-a[k][0] for k in links)
    error = sum(a[k][1]+b[k][1] for k in links)
    return len(a), len(b), len(links), x, y, e, f, displacement, error, limit


def compare(before, after, limit):
    """Report displacement and composition effects, withholding missing means."""
    args = totals(before, after, limit)
    if args is None:
        return None
    s, t, n, x, y, e, f, m, err, d = args
    delta = y/t - x/s
    # Compute the contribution of unmatched observations independently.
    residual = (sum(_fraction(after[k][0]) for k in after.keys()-before.keys())
                - sum(_fraction(before[k][0]) for k in before.keys()-after.keys()))
    selection = (residual+(s-t)*x/s)/t
    k = min(s-n, t-n)
    return Summary(delta, e/s+f/t, m/t, err/t, selection, (e+f-err+abs(s-t)*e/s)/t,
                   m/n, err/n, min((m-err)/n, (m-err-k*d)/(n+k)),
                   max((m+err)/n, (m+err+k*d)/(n+k)))
