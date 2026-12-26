"""Compare the executable Lean scan and the library with dense integer distances."""
import argparse
from itertools import product
import json
import subprocess

from check_nearest import ROOT, encode, pictures, qm


def cases():
    yield from pictures()
    # All rectangular pictures of up to three detections on three sites.
    sites = [(0, 0, 1), (1, 0, 1), (-1, 0, 1)]
    frames = [p for size in range(4) for p in product(sites, repeat=size)]
    for a, b in product(frames, repeat=2):
        yield (10, 10), 1, a, b
    # A tie in a row still blocks a more distant row in a column.
    # Include exact boundaries, later improvements and multiple windings.
    examples = [
        ([(0, 0, 1), (3, 0, 1)], [(1, 0, 1), (-1, 0, 1)]),
        ([(0, 0, 1)], [(3, 4, 1), (-5, 0, 1), (1, 1, 1)]),
        ([(0, 0, -1)], [(-65, 76, -1), (1, 0, 1)]),
        ([(i % 5, i // 5, 1) for i in range(25)], [(i % 4, i // 4, 1) for i in range(16)]),
    ]
    for a, b in examples:
        for left, right in ((a, b), (b, a), (a[::-1], b[::-1]), (b[::-1], a[::-1])):
            yield (17, 18), 5, left, right


def expected(period, reach, a, b):
    def step(d, length):
        # The half-period tie lies outside the allowed radius.
        return (d + length//2) % length - length//2

    def pair(p, q):
        dx, dy = (step(q[k] - p[k], size) for k, size in enumerate(period))
        square = dx*dx + dy*dy
        if p[2] == q[2] and square <= reach*reach:
            return square, dx, dy
        return None

    def summary(row):
        hits = sorted((entry[0], j) for j, entry in enumerate(row) if entry is not None)
        unique = len(hits) == 1 or len(hits) > 1 and hits[0][0] < hits[1][0]
        return len(hits), hits[0][1] if unique else None

    table = [[pair(p, q) for q in b] for p in a]
    left = [summary(row) for row in table]
    right = [summary(row[j] for row in table) for j in range(len(b))]
    matches = []
    for i, (_, j) in enumerate(left):
        if j is not None and right[j][1] == i:
            _, dx, dy = table[i][j]
            matches.append(dict(i=i, j=j, dx=dx, dy=dy))
    result = dict(before=[n for n, _ in left], after=[n for n, _ in right], links=matches)

    def describe(side):
        return " ".join(f"{n},{'-' if j is None else j}" for n, j in side)

    m, n = len(a), len(b)
    checks = sum(j is not None for _, j in left)
    pairs = " ".join(f"{e['i']},{e['j']}" for e in matches)
    lean = f"{describe(left)}|{describe(right)}|{pairs}|{m*n} {m} {checks} {m+n}"
    return result, lean


def javascript(inputs):
    source = """
        import { readFileSync } from "node:fs";
        import { fluid } from "./js/qmkit.js";
        const frames = JSON.parse(readFileSync(0, "utf8"));
        const results = frames.map(([a, b, reach, period]) => fluid.nearest(a, b, { reach, period }));
        process.stdout.write(JSON.stringify(results));
    """
    run = subprocess.run(["node", "--input-type=module", "-e", source], cwd=ROOT.parent,
                         input=json.dumps(inputs), text=True, check=True, stdout=subprocess.PIPE)
    return json.loads(run.stdout)


def check(js=False, rust=False):
    lines, inputs, results, lean = [], [], [], []
    for period, reach, a, b in cases():
        lines.append(f"{period[0]} {period[1]} {reach} {encode(a)}|{encode(b)}\n")
        frames = [[dict(x=x, y=y, sign=s) for x, y, s in f] for f in (a, b)]
        inputs.append((*frames, reach, period))
        result, output = expected(period, reach, a, b)
        results.append(result)
        lean.append(output)

    def compare(name, want, got):
        for line, ref, value in zip(lines, want, got, strict=True):
            if ref != value:
                raise AssertionError((name, line, ref, value))
        print(len(lines), "periodic picture pairs agree with", name)

    compare("Python", results, (qm.fluid.nearest(*args) for args in inputs))
    if js:
        compare("JavaScript", results, javascript(inputs))
    if rust:
        import qmkit_rs
        compare("Rust", results, (qmkit_rs.fluid.nearest(*args) for args in inputs))
    run = subprocess.run(["lean", "--run", "bridge/CheckNearestScan.lean"], cwd=ROOT,
                         input="".join(lines), text=True, check=True, stdout=subprocess.PIPE)
    compare("the Lean winners, links and work counts", lean, run.stdout.splitlines())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--js", action="store_true", help="include the JavaScript library")
    parser.add_argument("--rust", action="store_true", help="include the installed Rust binding")
    check(**vars(parser.parse_args()))
