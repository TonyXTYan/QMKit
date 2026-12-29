"""Check the moving-square decision on independent fields, using exact arithmetic.

The exchange experiment uses a rational change of clock. It samples both
movies at the same two endpoints, then refines to 128 intervals. The Python
checks of centres, roots and joins use the known formulae for these fields.
The Lean interval checker receives eight complex samples and four bounds.
Each refined movie interval must return the independently computed trial
point and radius. We also check the conversion of these three numbers to
the physical coordinates given to the separate Lean join decision.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
HALF, R = F(1, 2), F(1, 4)
CORNERS = [(-HALF, -HALF), (HALF, -HALF), (HALF, HALF), (-HALF, HALF)]


def samples(field):
    """Flatten in endpoint, component, anticlockwise corner order."""
    for t in (0, 1):
        values = [field(x, y, t) for x, y in CORNERS]
        for component in zip(*values, strict=True):
            yield from component


def moving():
    # The true real component x - t + x²/8 - 1/32 is strictly increasing
    # throughout the cell. At every corner it reads x - t before noise.
    # Reflection reverses orientation and swapping both axes tests Ly.
    errors = (F(1, 1024), F(5, 64), F(81, 1024))
    for scale, sign, swap, noise, e in product((F(1, 16), 1, 16), (-1, 1), (False, True),
                                               (False, True), errors):
        def field(x, y, i):
            if swap:
                x, y = y, x
            t = (2*i-1)/F(8)
            bias = (2*i-1)*e if noise else 0
            u, v = scale*(x-t+bias), scale*sign*y
            return (v, u) if swap else (u, v)

        # The threshold follows from e+1/32 ≤ (3/4−4e)/4. It is unchanged
        # on multiplying all values and their error bounds by a common scale.
        ok = e <= F(5, 64)
        if ok:
            radius = (e+F(1, 32))/(F(3, 4)-4*e)
            assert radius <= R
            for j in range(33):
                t = F(j-16, 128)
                centre = t - (8*t*e if noise else 0)
                assert abs(centre) + R <= HALF

                def value(x):
                    return x - t + x*x/8 - F(1, 32)

                # Bracket the true root directly, including interior times.
                assert value(centre-radius) <= 0 <= value(centre+radius)
                # The determinant has the same sign throughout this square.
                det = scale**2 * sign * (1 + (centre-radius)/4)
                assert (1 if det > 0 else -1) == sign
                # The largest speed in this bracket occurs at its left edge.
                assert 1/(1+(centre-radius)/4) <= 1/(F(3, 4)-4*e)
        lx, ly = (0, scale*R) if swap else (scale*R, 0)
        yield f"moving {scale} {sign} {swap} {noise} {e}", (*samples(field), scale*e, lx, ly, R), ok


def controls():
    def affine(end=0, slope=1):
        return tuple(samples(lambda x, y, i: (x-i*end, slope*y)))

    identity = affine()
    yield "zero radius", (*identity, 0, 0, 0, 0), True
    yield "touch cell edge", (*affine(R), 0, 0, 0, R), True
    yield "outside at end", (*affine(R+F(1, 1024)), 0, 0, 0, R), False
    yield "clipped at end", (*affine(1), 0, 0, 0, 0), False
    yield "singular", (*affine(slope=0), 0, 0, 0, R), False
    for i in range(4):
        bounds = [R/16, R/16, R/16, R]
        bounds[i] = -F(1, 1024)
        yield f"negative bound {i}", (*identity, *bounds), False
    for i in range(4):
        def changed(x, y, t):
            d = t*(x if i % 2 == 0 else y)/2**20
            return (x+d, y) if i < 2 else (x, y+d)

        yield f"changed slope {i}", (*samples(changed), 0, 0, 0, R), False

    # Small singular value s gives inverse gain 1/s. Noise e=s/8 is
    # exactly the largest allowed by this test for radius 1/4.
    for s, factor in product((F(1, 2**20), F(1, 10**18)), (0, F(1, 8), F(1, 8)+F(1, 2**24))):
        yield f"weak slope {s} {factor}", (*affine(slope=s), s*factor, 0, 0, R), factor <= F(1, 8)

    # The mixed term vanishes at the trial centre and changes no fitted
    # slope. The bound |c dx dy| ≤ c(dx²+dy²)/2 applies for c ≥ 0.
    # Here η=c/2 and q=2c. Omitting the measured mixed difference would
    # wrongly pass the larger case against this specification.
    for i, c in product(range(4), (R, F(5, 16))):
        def mixed(x, y, t):
            d = c*x*y if t == i//2 else 0
            return (x+d, y) if i % 2 == 0 else (x, y+d)

        yield f"mixed {i} {c}", (*samples(mixed), 0, c, c, R), c <= R


def square(x, y):
    return x*x-y*y, 2*x*y


def root(t, moving_pair, sign):
    # exp(iθ), tan(θ/2) = t/(1−t). Both coordinates are rational.
    u, v = (1-t, t) if moving_pair else (1, 0)
    den = F(u*u+v*v)
    return sign*(u*u-v*v)/den, sign*2*u*v/den


def join_case(name, x, r, y, s, expected):
    """Test containment independently at the four corners of the first square."""
    inside = r >= 0 and s >= 0 and all(
        y[i]-s <= x[i]+delta*r <= y[i]+s for i, delta in product(range(2), (-1, 1)))
    assert inside == expected, name
    return name, (*x, r, *y, s), expected


def join_controls():
    z = (0, 0)
    r = F(1, 8)
    yield join_case("negative error radius", z, -r, z, R, False)
    yield join_case("negative target radius", z, r, z, -R, False)
    yield join_case("equal squares", z, R, z, R, True)
    yield join_case("overlap only", z, R, (r, 0), R, False)
    yield join_case("point at opposite corner", (R, -R), 0, z, R, True)
    yield join_case("wrong order", z, R, z, r, False)
    for axis, sign in product((0, 1), (-1, 1)):
        def offset(d):
            return (sign*d, 0) if axis == 0 else (0, sign*d)

        key = f"{axis} {sign}"
        yield join_case(f"touch {key}", offset(r), r, z, R, True)
        yield join_case(f"miss {key}", offset(r+F(1, 2**70)), r, z, R, False)
        # The intended displacement is ±1/8 across a unit period. Join
        # checks supplied lifts. It does not choose an image of a point.
        before = offset(F(15, 16))
        for lift in (-1, 0, 1):
            after = offset(F(1, 16)+lift)
            yield join_case(f"seam {key} {lift}", before, r, after, R, lift == 1)


def exchange():
    """Verify patches centred on known starting roots for both movies.

    The two positions have the same positive orientation. Here sign labels
    their starting sides. Known analytic centres remove track search from
    this comparison. At every join we compare the previous, tighter square
    of radius h M η/(1−q) with the next uniqueness square of radius h r.
    This uses exact spatial scaling and a per-corner time interpolation
    bound 12 Δt² for these fields. At each shared time the opposite
    branch has the same positive winding. Check that its square fails
    the same containment test. At the last time the reference square
    checks the endpoint separately, without claiming another interval.
    """
    # The field z² - exp(2iθ) has two positive simple zeros ±exp(iθ).
    # |θ'| ≤ 4 and |θ''| ≤ 16, so each component of exp(2iθ) has second
    # derivative bounded by 96. Linear interpolation costs at most 12 Δt².
    # The same loose bound covers the stationary field z² - 1.
    h, r = F(1, 8), F(1, 5)
    coarse, endpoints = {}, {}
    intervals, joins, competitors, terminals = [], [], [], []
    for moving_pair, sign, steps in product((False, True), (-1, 1), (1, 128)):
        error = F(12, steps*steps)
        for i in range(steps):
            start = root(F(i, steps), moving_pair, sign)
            finish = root(F(i+1, steps), moving_pair, sign)
            a, b = start
            assert a*a + b*b == 1
            # Opposite candidate cells are disjoint at every join.
            assert max(abs(2*a), abs(2*b)) > h
            w = square(*start), square(*finish)

            def field(x, y, k):
                u, v = square(a+h*x, b+h*y)
                return u-w[k][0], v-w[k][1]

            data = (*samples(field), error, 2*h*h, 2*h*h, r)
            name = f"exchange {moving_pair} {sign} {steps} {i}"
            if steps == 1:
                if moving_pair:
                    assert data == coarse[sign] and finish == (-sign, 0)
                else:
                    coarse[sign] = data
                    assert finish == (sign, 0)
                intervals.append((name, data, False))
                continue

            # In local coordinates the inverse is division by 2h(a+ib).
            # Its maximum row sum is (|a|+|b|)/(2h). The h² terms in
            # the real part cancel at the corners. The imaginary part
            # contributes a mixed difference of 2h².
            gain = (abs(a)+abs(b))/(2*h)
            q = gain*(4*h*h+4*error)
            assert q < 1
            radius = gain*(h*h+error)/(1-q)
            assert radius <= r
            du, dv = w[1][0]-w[0][0], w[1][1]-w[0][1]
            dx, dy = (a*du+b*dv)/2, (a*dv-b*du)/2
            assert max(abs(dx), abs(dy))/h+r <= HALF
            endpoints[name] = (dx/h, dy/h, radius), start, h
            end = (a+dx, b+dy)
            test = join_case(name, end, h*radius, finish, h*r, True)
            if i+1 == steps:
                terminals.append(test)
            else:
                joins.append(test)
                other = root(F(i+1, steps), moving_pair, -sign)
                competitors.append(join_case(name, end, h*radius, other, h*r, False))
            for j in range(9):
                u = F(j, 8)
                x, y = root((i+u)/steps, moving_pair, sign)
                assert max(abs(x-a-u*dx), abs(y-b-u*dy)) <= h*radius
            intervals.append((name, data, True))
    return intervals, joins, competitors, terminals, endpoints


def check():
    movies, joins, competitors, terminals, endpoints = exchange()
    groups = [
        ("moving", list(moving())), ("controls", list(controls())), ("exchange", movies),
        ("joins", joins), ("competing branches", competitors), ("terminal checks", terminals),
        ("join controls", list(join_controls())),
    ]
    assert [len(group) for _, group in groups] == [72, 27, 516, 508, 508, 4, 26]
    lines = []
    for _, group in groups:
        for _, data, _ in group:
            prefix = "join " if len(data) == 6 else ""
            lines.append(prefix + " ".join(f"{x.numerator}/{x.denominator}" for x in data))
    out = subprocess.run(["lean", "--run", "bridge/CheckInterval.lean"], cwd=ROOT,
                         input="\n".join(lines)+"\n", check=True, text=True, stdout=subprocess.PIPE)
    rows = ((title, *row) for title, group in groups for row in group)
    physical = {}
    for (title, name, data, ok), reply in zip(rows, out.stdout.splitlines(), strict=True):
        decision, *numbers = reply.split()
        assert decision == str(ok).lower(), (title, name, ok, reply)
        if len(data) == 20 and ok:
            x, y, radius = map(F, numbers)
            assert 0 <= radius <= data[-1]
            if title == "exchange":
                expected, (a, b), h = endpoints[name]
                assert (x, y, radius) == expected, (name, expected, numbers)
                physical[name] = (a+h*x, b+h*y, h*radius)
        else:
            assert not numbers
            if title in ("joins", "competing branches", "terminal checks"):
                assert physical[name] == data[:3], (name, physical[name], data[:3])
    assert len(physical) == len(endpoints) == 512
    print(len(physical), "movie endpoint triples agree exactly with the join inputs")
    for title, group in groups:
        print(title, sum(ok for _, _, ok in group), "of", len(group), "accepted")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run with assertions enabled")
    check()
