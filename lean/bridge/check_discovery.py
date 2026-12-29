"""Find both zeros using only regularly sampled frames. Score against exact paths afterwards.

The stationary and exchanging movies have identical first and last fields,
including the same bounded measurement errors. Neither grid nor search uses
candidate positions. The additional mask removes the upper half of just
one frame. Fractions keep both the interpolation budget and the controls
independent of floating-point rounding.
"""
from fractions import Fraction as F
from itertools import product

from check_interval import root


N = 128
ORIGIN, SPACING = -F(9, 8), F(1, 32)
SIDE, STRIDE = 73, 4
H = STRIDE * SPACING
NOISE = F(1, 4096)
CURVATURE = F(17, 8) * H**2
# On this grid the two integers give 1024 times the components of z².
GRID = [[(x*x-y*y, 2*x*y) for x in range(-36, 37)] for y in range(-36, 37)]


def frame(k, moving, masked=False):
    """Return a regular array of complex readings as pairs of rationals.

    Multiply z²−w by 1+t/16, changing the slopes with time. In the stationary
    case w=1. For the exchange, w=((1−t)+it)⁴ / ((1−t)²+t²)². Generate w
    directly from the clock, without consulting the scoring trajectories.
    Add a deterministic spatial and temporal bias of at most two units of
    1/8192 to each measured component.
    """
    u, v = (N-k, k) if moving else (N, 0)
    d = (u*u+v*v)**2
    a, b = u**4-6*u*u*v*v+v**4, 4*u*v*(u*u-v*v)
    den = 16*N*1024*d
    unit = den//8192
    scale = 16*N+k
    rows = []
    for j, row in enumerate(GRID):
        if masked and k == N//2 and j > SIDE//2:
            rows.append([None]*SIDE)
            continue
        rows.append([
            (F(scale*(x*d-1024*a) + ((i+3*j+2*k) % 5-2)*unit, den),
             F(scale*(y*d-1024*b) + ((2*i+j+k) % 5-2)*unit, den))
            for i, (x, y) in enumerate(row)
        ])
    return rows


def check_samples():
    # Cross-check the component and coordinate conventions at the corners
    # and an interior point. The oracle is used here only to score data.
    for moving, k in product((False, True), (0, 37, 64, 117, N)):
        t = F(k, N)
        a, b = root(t, moving, 1)
        readings = frame(k, moving)
        for i, j in [(0, 0), (0, 72), (72, 0), (72, 72), (42, 17)]:
            x, y = ORIGIN+i*SPACING, ORIGIN+j*SPACING
            u, v = readings[j][i]
            assert abs(u-(1+t/16)*(x*x-y*y-a*a+b*b)) <= NOISE
            assert abs(v-(1+t/16)*2*(x*y-a*b)) <= NOISE


def frames(moving, masked, steps):
    for k in range(0, N+1, N//steps):
        yield frame(k, moving, masked)


def budgets(steps):
    # For w=exp(2iθ), |θ'|≤4 and |θ''|≤16 imply |w'|≤8 and |w''|≤96.
    # The factor 1+t/16 gives a time curvature bound 17·96/16+2·8/16.
    # Linear interpolation over Δt therefore costs at most 103 Δt²/8.
    # Spatially the second-order remainder has modulus ≤ 17 h² |δ|²/16.
    return dict(origin=(ORIGIN, ORIGIN), spacing=SPACING, stride=STRIDE,
                error=NOISE+F(103, 8*steps**2), lx=CURVATURE, ly=CURVATURE)


def distance(x, y):
    return max(abs(x[0]-y[0]), abs(x[1]-y[1]))


def diagnose(patch, moving):
    """Identify one analytic zero in the reported enclosure at nine exact times.

    These probes check the numerical experiment. Sample-by-sample agreement
    alone cannot establish continuous identity between probes.
    """
    side, worst = None, F(0)
    for j in range(9):
        u = F(j, 8)
        t = (patch.step+u)/N
        p = tuple(a+u*(b-a) for a, b in zip(patch.start, patch.end, strict=True))
        x = root(t, moving, 1)
        d = {1: distance(p, x), -1: distance(p, (-x[0], -x[1]))}
        matches = [s for s in d if d[s] <= patch.radius]
        assert len(matches) == 1, (patch.step, p, patch.radius, d)
        s, = matches
        assert side is None or s == side, (patch.step, side, s)
        side, worst = s, max(worst, d[s])
        # Both true zeros have determinant 4(1+t/16)² > 0.
        assert patch.sign == 1
    return side, worst


def score(result, moving, masked):
    """Report coverage by true branch and interval. Each join must preserve identity."""
    assert len(result.slabs) == N
    found = {}
    for track_id, track in enumerate(result.tracks):
        previous = None
        for patch in track:
            assert patch in result.slabs[patch.step]
            side, worst = diagnose(patch, moving)
            if previous is not None:
                i, old = previous
                assert patch.step == i+1 and side == old, (track_id, i, old, patch.step, side)
            previous = patch.step, side
            key = patch.step, side
            assert key not in found, key
            found[key] = patch, worst, track_id
    assert len(found) == sum(map(len, result.slabs))
    expected = {(i, s) for i in range(N) for s in (-1, 1)}
    if masked:
        # Removing y>0 in one frame must split only the upper trajectory.
        expected -= {(N//2-1, 1), (N//2, 1)}
    assert found.keys() == expected, (expected-found.keys(), found.keys()-expected)
    assert len(result.tracks) == (3 if masked else 2)
    assert result.stats["joined"] == len(found)-len(result.tracks)
    # Each of the two slabs beside the missing half-frame must retain
    # half its tiles as unresolved, even when its other vortex is tracked.
    assert result.unresolved == [
        (SIDE-1)**2//2 if masked and i in (N//2-1, N//2) else 0 for i in range(N)]
    upper = set(product(range(SIDE-1), range(SIDE//2, SIDE-1)))
    for i in range(N):
        assert result.masked[i] == (upper if masked and i in (N//2-1, N//2) else set())
        assert not result.undecided[i]
    return found


def compare(name, result, moving, masked):
    found = score(result, moving, masked)
    max_error = max(e for _, e, _ in found.values())
    max_radius = max(p.radius for p, _, _ in found.values())
    samples = (N+1)*SIDE**2 - (SIDE*(SIDE//2) if masked else 0)
    print(name, samples, "readings,", len(found), "of", 2*N, "branch intervals,",
          len(result.tracks), "tracks,", result.stats["joined"], "joins,",
          "largest probed error", f"{float(max_error):.6g}",
          "largest radius", f"{float(max_radius):.6g}")
    return found


def check():
    import discovery

    check_samples()

    # Both movies have exactly the same measured endpoints. Run their
    # common input once using a coarser lattice with the same cell width.
    ends = list(frames(False, False, 1))
    assert ends == list(frames(True, False, 1))
    coarse = [[row[::STRIDE] for row in values[::STRIDE]] for values in ends]
    args = budgets(1)
    args.update(spacing=H, stride=1)
    result = discovery.discover(coarse, **args)
    assert not result.tracks and not any(result.slabs)
    print("Endpoints only", 2*len(coarse[0])**2, "readings, no tracks")
    verified = discovery.verify(result)

    for name, moving, masked in (("Stationary", False, False), ("Exchange", True, False),
                                 ("Missing upper half", True, True)):
        result = discovery.discover(frames(moving, masked, N), **budgets(N))
        compare(name, result, moving, masked)
        verified += discovery.verify(result)
    print(verified, "decisions replayed in Lean")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
