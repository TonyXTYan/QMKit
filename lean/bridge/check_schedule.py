"""Compare every flag history through five intervals with the executable Lean scheduler."""
from itertools import product
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "python"))
import qmkit as qm


def observations(short, long, flags):
    time, saved, requests, forced = 0, [], 0, 0
    quota = long
    for _ in range(short + long):
        step = qm.fluid.next_gap(short, long, flags[time])
        requests += flags[time]
        forced += step["gap"] == 2 and not flags[time]
        short, long = step["short"], step["long"]
        time += step["gap"]
        saved.append(time)
    if (short, long, time) != (0, 0, len(flags)):
        raise AssertionError((short, long, time, flags))
    if forced != max(0, quota - requests):
        raise AssertionError((forced, quota, requests, flags))
    return saved


def check():
    lines, expected = [], []
    for m in range(6):
        for n in range(6 - m):
            for bits in product((False, True), repeat=m + 2*n):
                lines.append(" ".join(map(str, [m, n, *map(int, bits)])) + "\n")
                expected.append(" ".join(map(str, observations(m, n, bits))))
    run = subprocess.run(["lean", "--run", "bridge/CheckSchedule.lean"], cwd=ROOT,
                         input="".join(lines), text=True, check=True, stdout=subprocess.PIPE)
    for data, want, got in zip(lines, expected, run.stdout.splitlines(), strict=True):
        if want != got:
            raise AssertionError((data, want, got))
    print(len(lines), "flag histories agree with the Lean observation times")


if __name__ == "__main__":
    check()
