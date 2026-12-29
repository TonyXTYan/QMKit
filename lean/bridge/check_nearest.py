"""Check both matching rules against the executable Lean scans on periodic pictures."""
from itertools import product
from pathlib import Path
from random import Random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / 'python'))
import qmkit as qm


def pictures():
    # All ordered pairs, including coincident detections and both signs.
    sites = [(0, 0, 1), (1, 0, 1), (7, 0, 1), (1, 0, -1)]
    for a, b, c, d in product(sites, repeat=4):
        yield (8, 8), 2, [a, b], [c, d]
    # Equal lengths with different components, and a later improvement after a tie.
    for left in [[(7, 6, 1), (9, 2, 1)], [(3, 4, 1), (5, 0, 1), (1, 0, 1)]]:
        right = [(0, 0, 1)]
        yield (32, 32), 10, left, right
        yield (32, 32), 10, right, left
    rng = Random(1618)
    for _ in range(200):
        def frame():
            return [(rng.randrange(-25, 26), rng.randrange(-24, 25), rng.choice([-1, 1]))
                    for _ in range(rng.randrange(9))]
        yield (13, 12), rng.randrange(1, 6), frame(), frame()


def encode(frame):
    return " ".join(str(v) for p in frame for v in p)


def check():
    lines, expected = [], []
    for (lx, ly), reach, a, b in pictures():
        lines.append(f"{lx} {ly} {reach} {encode(a)}|{encode(b)}\n")
        def pairs(rule):
            frames = [[dict(x=x, y=y, sign=s) for x, y, s in f] for f in (a, b)]
            result = rule(*frames, reach, (lx, ly))
            return " ".join(f"{e['i']},{e['j']}" for e in result["links"])
        expected.append(pairs(qm.fluid.link) + "|" + pairs(qm.fluid.nearest))
    run = subprocess.run(["lean", "--run", "bridge/CheckNearest.lean"], cwd=ROOT,
                         input="".join(lines), text=True, check=True, stdout=subprocess.PIPE)
    for data, want, got in zip(lines, expected, run.stdout.splitlines(), strict=True):
        if want != got:
            raise AssertionError((data, want, got))
    print(len(lines), "periodic picture pairs agree with both Lean scans")


if __name__ == "__main__":
    check()
