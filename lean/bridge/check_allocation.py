"""Compare the executable Lean allocation with exhaustive independent choices."""
from itertools import product
from pathlib import Path
from random import Random
import subprocess

ROOT = Path(__file__).resolve().parents[1]
COSTS = {"2": 2, "3": 3, "4": 4}
ORDERS = {s: len(s) for s in ("22", "211", "121", "112", "1111")}


def exhaustive(rows, alternatives):
    best = {}
    costs = tuple(alternatives.values())
    for plan in product(range(len(costs)), repeat=len(rows)):
        b = sum(costs[i] for i in plan)
        v = sum(row[i] for row, i in zip(rows, plan, strict=True))
        if b not in best or best[b] < v:
            best[b] = v
    return best


def cases():
    rng = Random(87095)
    for choices, depth in ((COSTS, 3), (ORDERS, 2)):
        # Every signed binary table through this depth, including ties and losses.
        for n in range(depth + 1):
            for rows in product(product((-1, 1), repeat=len(choices)), repeat=n):
                yield choices, rows, exhaustive(rows, choices)
        for n in (depth + 1, depth + 2, depth + 4):
            rows = [tuple(rng.randrange(-11, 13) for _ in choices) for _ in range(n)]
            yield choices, rows, exhaustive(rows, choices)

        # An extra picture can hurt, or every plan can tie.
        for rows in ([(6, 6, 6), (3, 4, 7), (2, 3, 1)], [(0, 0, 0)] * 2):
            windows = [tuple(row[k-2] for k in choices.values()) for row in rows]
            yield choices, windows, exhaustive(windows, choices)

        # Large signed scores and a closed form beyond practical enumeration.
        n = 64
        scale = -(2**80)
        rows = [tuple(j + scale*k for k in choices.values()) for j in range(n)]
        yield choices, rows, {b: sum(range(n)) + scale*b for b in range(2*n, 4*n+1)}


def check():
    lines, queries = [], []
    for choices, rows, expected in cases():
        n = len(rows)
        data = [str(n)] + [str(x) for row in rows for x in row]
        if choices == ORDERS:
            data.insert(0, "orders")
        line = " ".join(data)
        lines.append(line)
        queries.append((rows, choices, expected, None))
        lo, hi = min(expected.values()), max(expected.values())
        for target in sorted({lo, 0, (lo + hi)//2, hi, hi + 1}):
            lines.append(f"{line} target {target}")
            queries.append((rows, choices, expected, ("target", target)))
        budgets = list(range(max(0, 2*n-1), 4*n+2)) if n < 64 else [2*n, 3*n, 4*n]
        for budget in budgets:
            lines.append(f"{line} {budget}")
            queries.append((rows, choices, expected, budget))
    run = subprocess.run(["lean", "--run", "bridge/CheckAllocation.lean"], cwd=ROOT, check=True,
                         input="\n".join(lines)+"\n", text=True, stdout=subprocess.PIPE)

    tables = witnesses = targets = impossible = 0
    for (rows, choices, expected, b), result in zip(queries, run.stdout.splitlines(), strict=True):
        n = len(rows)
        if b is None:
            want = [3*n*n, max(1, 4*n)] + [expected[k] for k in range(2*n, 4*n+1)]
            if list(map(int, result.split())) != want:
                raise AssertionError((rows, want, result))
            tables += 1
        elif isinstance(b, tuple):
            first = min((k for k, v in expected.items() if b[1] <= v), default=None)
            answer = "none" if first is None else str(first)
            tests = 2*n + 1 if first is None else first - 2*n + 1
            if result != f"{answer} {tests}":
                raise AssertionError((rows, b, answer, tests, result))
            targets += 1
        elif b not in expected:
            if result != "none":
                raise AssertionError((rows, b, result))
            impossible += 1
        else:
            reported, *plan = result.split()
            spent = sum(choices[step] for step in plan)
            realised = sum(row[tuple(choices).index(step)] for row, step in zip(rows, plan, strict=True))
            if spent != b or realised != expected[b] or int(reported) != realised:
                raise AssertionError((rows, b, expected[b], result))
            witnesses += 1
    print(f"{tables} tables, {targets} targets, {witnesses} optimal plans and {impossible} unattainable budgets agree")


if __name__ == "__main__":
    check()
