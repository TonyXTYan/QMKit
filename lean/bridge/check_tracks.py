"""Compare full directed paths and centre fits with the executable Lean models."""
from fractions import Fraction
from math import pi
from pathlib import Path
import subprocess
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "python"))
import qmkit as qm


def number(x):
    return "%d/%d" % float(x).as_integer_ratio()


def stacks():
    yield "empty", (2, 2, 2), False, [0]*8
    for name, delta in (("tie", 0), ("near", 5e-13), ("clear", 2e-12)):
        yield name, (2, 2, 2), False, [0]*7 + [pi - delta]
    yield "six", (2, 2, 2), False, np.array([0, 0, 1, -2, -2, 2, 1, -1]) * (2*pi/5)
    plane = [0, 1.4, -1.4, 3]
    yield "gap", (2, 2, 5), False, plane*2 + [np.nan, pi, 0, 0] + plane*2
    for sign in (-1, 1):
        psi = [x*x + sign*(t*t - .4) + 1j*y
               for t in (-1, 0, 1) for y in (-.5, .5) for x in (-1, 0, 1)]
        yield "loop" if sign == 1 else "fold", (3, 2, 3), False, np.angle(psi)
        yield "skip", (3, 2, 2), False, np.angle(psi[:6] + psi[-6:])
    x = np.arange(8)
    psi = [np.sin(2*pi*(x-s)/8) + 1j*np.sin(2*pi*(x[:, None]-.5)/8) for s in (-.5, .5, 1.5)]
    yield "seam", (8, 8, 3), True, np.angle(psi).ravel()
    rng = np.random.default_rng(617)
    for periodic in (False, True):
        for i in range(40):
            shape = (3+i%3, 3+i%2, 2+i%4)
            phases = rng.integers(-3, 4, size=np.prod(shape)) * (2*pi/7)
            if i % 3 == 0:
                phases[i % len(phases)] = np.nan
            yield f"random {periodic} {i}", shape, periodic, phases


def grid_case(shape, periodic, phases):
    front = ["grid", *shape, int(periodic), number(pi), number(1e-12)]
    return " ".join([*map(str, front), *("?" if np.isnan(v) else number(v) for v in phases)])


def pack(points, scale=1):
    values = [scale*v for p in points for v in p]
    assert all(int(v) == v for v in values)
    return [len(points), *map(int, values)]


def centres():
    # Four anticlockwise corners, with slopes in cell units.
    z = np.array([0, 1, 1+1j, 1j])
    for name, a, b, scale, ok in (
            ("boundary", 1, .5, 1, True), ("clamp", 1.5, -.5, 1, True),
            ("singular", .25, .25, 0, False), ("ill-conditioned", .25, .75, 2**-28, False)):
        x, y = (.5, .5) if scale == 0 else (np.clip(a, 0, 1), np.clip(b, 0, 1))
        yield name, (z.real-a) + 1j*scale*(z.imag-b), x, y, ok
    # A mask isolates a single cell in the production vortex detector.
    gas = qm.fluid.gas(qm.Grid2D.periodic(4, 4))
    mask = np.zeros((4, 4))
    mask[1:3, 1:3] = 1
    for k in range(1, 8):
        for swap in (False, True):
            a = k/8
            b = (8-k)/8
            psi = np.ones_like(mask, dtype=complex)
            vals = z - (a + 1j*b)
            if swap:
                vals = vals.imag + 1j*vals.real
            psi[[1, 2, 2, 1], [1, 1, 2, 2]] = vals
            point, = gas.vortices(psi, mask)
            assert point["sign"] == (-1 if swap else 1)
            x = point["x"] - gas.grid.x[1]
            y = point["y"] - gas.grid.y[1]
            assert (x, y) == (a, b)
            yield f"affine {k} {swap}", vals, x, y, True


def check():
    grids, fits = list(stacks()), list(centres())
    lines = [grid_case(*row[1:]) for row in grids]
    for _, vals, *_ in fits:
        # At unit slope this budget is exactly the requested tolerance.
        lines.append("centre " + " ".join(map(number, (*vals.real, *vals.imag, 2**-16, 2**-16))))
    out = subprocess.run(["lean", "--run", "bridge/CheckTracks.lean"], cwd=ROOT,
                         input="\n".join(lines)+"\n", check=True, text=True, stdout=subprocess.PIPE)
    answers = out.stdout.splitlines()
    assert len(answers) == len(lines)
    counts = dict(paths=0, loops=0, edges=0, masked=0, ambiguous=0)
    for (name, shape, periodic, phases), reply in zip(grids, answers[:len(grids)], strict=True):
        result = qm.fluid.worldlines(phases, shape, periodic)
        paths = result["paths"]
        expected = pack(result["masked"]) + pack(result["ambiguous"])
        for path in paths:
            expected.extend(pack(path, 2))
            counts["edges"] += len(path) - 1
            counts["loops"] += path[-1] == path[0]
        assert list(map(int, reply.split())) == expected, name
        if name in ("six", "near", "tie"):
            assert result["ambiguous"] == [[0, 0, 0]] and not paths
        if name in ("clear", "empty"):
            assert not paths and not result["ambiguous"]
        if name == "loop":
            assert len(paths) == 1 and paths[0][0] == paths[0][-1]
        if name == "gap":
            assert len(result["masked"]) == len(paths) == 2 and not result["ambiguous"]
        if name == "seam":
            assert paths[0][1] == [0, .5, .5]
        for key in ("paths", "masked", "ambiguous"):
            counts[key] += len(result[key])
    for (name, _, x, y, ok), reply in zip(fits, answers[len(grids):], strict=True):
        u, v, accepted = reply.split()
        assert (Fraction(u), Fraction(v), accepted) == (x, y, str(ok).lower()), name
    print(len(grids), "phase stacks", counts)
    print(len(fits), "centre checks including boundary, clipping, singular and near-singular fits")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run with assertions enabled")
    check()
