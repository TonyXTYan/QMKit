"""Experimental periodic version of discovery on a rectangular torus.

Each frame lists one period in each direction, without repeated endpoints.
The sample at (0,0) is the lower left corner. The bounds in discovery must
hold on the periodic extension, including across both seams. Slabs use
canonical cell centres. Tracks contain (integer shift, lifted patch) pairs.
"""
from collections import Counter
from dataclasses import dataclass, field, replace

from discovery import (Result, Patch, _apart, _dist, _fraction, _frame,
                       _swept, _tiles, _window)


@dataclass
class Periodic(Result):
    lifts: list = field(default_factory=list)
    separations: list = field(default_factory=list)


def _nearest(x, u, period):
    return tuple((2*(a-b)+length)//(2*length) for a, b, length in zip(x, u, period, strict=True))


def _move(x, shift, period):
    return tuple(a+k*length for a, k, length in zip(x, shift, period, strict=True))


def lift(x, r, u, h, period):
    """Find the unique translate of the target cell containing the source box."""
    if min(r, h) < 0 or 2*h >= min(period):
        return None
    k = _nearest(x, u, period)
    return k if _dist(x, _move(u, k, period))+r <= h else None


def _translate(p, k, period):
    return replace(p, centre=_move(p.centre, k, period), start=_move(p.start, k, period),
                   end=_move(p.end, k, period))


def _separate(p, q, period):
    # Projection intervals are furthest from disjoint when their midpoints
    # are closest. The two coordinates can be translated independently.
    def mid(a):
        return ((a.start[0]+a.end[0])/2, (a.start[1]+a.end[1])/2)

    return _apart(p, _translate(q, _nearest(mid(p), mid(q), period), period))


def _merge(patches, witness, period, result):
    stats = result.stats
    groups = {}
    for p in sorted(patches, key=lambda p: (_swept(p, p.centre), p.radius, p.tile)):
        for q in groups:
            if p.sign != q.sign:
                continue
            for a, b in ((p, q), (q, p)):
                # Both endpoints in the same translated cell suffice by convexity.
                k = witness(a.start, a.radius, b.centre)
                if k is not None and k == witness(a.end, a.radius, b.centre):
                    groups[q].append(p)
                    stats["redundant"] += 1
                    stats["seam_duplicates"] += k != (0, 0)
                    break
            else:
                continue
            break
        else:
            groups[p] = [p]
    def separate(p, q):
        answer = _separate(p, q, period)
        record = tuple(value for i in (0, 1) for value in
                       (p.start[i], p.end[i], p.radius, q.start[i], q.end[i], q.radius, period[i]))
        result.separations.append((record, answer))
        return answer

    safe = [p for p in groups if all(p == q or separate(p, q) for q in groups)]
    stats["ambiguous"] += len(groups)-len(safe)
    return safe, [q for p in safe for q in groups[p]]


def _join(active, current, witness, period, result):
    edges = []
    for p in active:
        for q in current:
            if p.sign != q.sign:
                continue
            k = witness(p.end, p.radius, q.centre)
            if k is None:
                back = witness(q.start, q.radius, p.centre)
                if back is None:
                    continue
                k = (-back[0], -back[1])
            edges.append((p, q, k))
    outgoing = Counter(p for p, _, _ in edges)
    incoming = Counter(q for _, q, _ in edges)
    joined = {}
    for p, q, k in edges:
        if outgoing[p] == incoming[q] == 1:
            track = active[p]
            old = track[-1][0]
            joined[q] = (track, (old[0]+k[0], old[1]+k[1]))
            result.stats["joined"] += 1
            result.stats["seam_joins"] += k != (0, 0)
    following = {}
    for q in current:
        if q in joined:
            track, shift = joined[q]
        else:
            track, shift = [], (0, 0)
            result.tracks.append(track)
        track.append((shift, _translate(q, shift, period)))
        following[q] = track
    return following


def discover(frames, *, spacing, stride, error, lx, ly):
    """Scan wrapped windows without initial seeds or a prescribed root count."""
    spacing, error, lx, ly = map(_fraction, (spacing, error, lx, ly))
    if spacing <= 0 or type(stride) is not int or stride <= 0 or min(error, lx, ly) < 0:
        raise ValueError("invalid grid or error bounds")
    width = stride*spacing
    margin = error+(lx+ly)/(8*stride**2)
    frames = iter(frames)
    a, fa = _frame(next(frames, []), margin, None)
    ny, nx = len(a), len(a[0])
    if stride >= min(nx, ny):
        raise ValueError("window must be narrower than both periods")
    period = (nx*spacing, ny*spacing)
    result = Periodic()

    def witness(x, r, u):
        k = lift(x, r, u, width/2, period)
        result.lifts.append(((*x, r, *u, width/2, *period), k))
        return k

    def ghost(flags):
        return [row+[row[0]] for row in flags+[flags[0]]]

    def tiles(i, j):
        return (((i+x) % nx, (j+y) % ny) for x in range(stride) for y in range(stride))

    active = {}
    for step, frame in enumerate(frames):
        b, fb = _frame(frame, margin, (ny, nx))
        possible, masked = _tiles(ghost(fa), ghost(fb), result.stats)
        origins = {((x-i) % nx, (y-j) % ny) for x, y in possible
                   for i in range(stride) for j in range(stride)}
        patches = []
        for i, j in sorted(origins):
            if masked and not masked.isdisjoint(tiles(i, j)):
                continue
            ii, jj = (i+stride) % nx, (j+stride) % ny
            samples = tuple(parts for plane in (a, b) for parts in
                            zip(plane[j][i], plane[j][ii], plane[jj][ii], plane[jj][i], strict=True))
            check = _window(samples, error, lx, ly)
            result.cases.append((sum(samples, ())+(error, lx, ly), check))
            if check is not None:
                left, right, r, sign = check
                x, y = (i*spacing+width/2) % period[0], (j*spacing+width/2) % period[1]
                patches.append(Patch(step, (x, y), (x+width*left[0], y+width*left[1]),
                                     (x+width*right[0], y+width*right[1]), r*width, sign, (i, j)))
        result.stats["accepted"] += len(patches)
        kept, covers = _merge(patches, witness, period, result)
        for p in covers:
            possible.difference_update(tiles(*p.tile))
        result.masked.append(frozenset(masked))
        result.undecided.append(frozenset(possible))
        active = _join(active, kept, witness, period, result)
        result.slabs.append(kept)
        a, fa = b, fb
    if not result.slabs:
        raise ValueError("need at least two frames")
    result.stats["candidates"] = len(result.cases)
    result.stats["unresolved"] = sum(result.unresolved)
    return result
