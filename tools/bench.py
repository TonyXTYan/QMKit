#!/usr/bin/env python3
"""Times QMKit in every language that this machine has, on one list of cases, and compares runs.

    tools/bench.py list                                       the tracks that can run here, and the cases
    tools/bench.py run                                        everything, in about four minutes, and a table of it
    tools/bench.py run --tracks rust,julia --cases fluid      some of it
    tools/bench.py run --case "free2d n=512 dt=0.01 steps=20" a case of your own; --cases none leaves out the others
    tools/bench.py run --quick                                a first look, in less than a minute
    tools/bench.py compare before.json after.json             what became slower or faster, beyond the noise
    tools/bench.py show run.json                              the table of a saved run, from here or from the benchmark page
    tools/bench.py accuracy                                   benchmarks/solver: 29 cases against independent references

It needs Python 3.10 and no packages; each track needs what it always needs. benchmarks/cross/README.md has the rest.
"""

import argparse
import datetime
import json
import math
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "benchmarks" / "cross"
SCHEMA = 3
DOUBLE, SINGLE = 1e-9, 1e-5  # how far a check may be from the first track's: by itself if it is below 1, as a share above
ONE_THREAD = {f"{lib}_NUM_THREADS": "1" for lib in ("OPENBLAS", "OMP", "MKL", "BLIS")} | {"VECLIB_MAXIMUM_THREADS": "1"}


def say(*words):
    print(*words, file=sys.stderr, flush=True)


# -- the tracks ------------------------------------------------------------------------------------------------------------------
def answers(command, **more):
    """What a command prints, or None if it is not there or fails."""
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=120, **more)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return done.stdout.strip() if done.returncode == 0 else None


def python_with(module, *candidates):
    return next((p for p in candidates if p and answers([p, "-c", f"import {module}"]) is not None), None)


class Track:
    """`missing` says why it cannot run, or None. `build` makes what it needs, and `command` is its runner."""

    digits = DOUBLE

    def __init__(self, missing, command, build=(), digits=DOUBLE):
        self.missing, self.command, self.build, self.digits = missing, command, build, digits


def tracks():
    """Every track by name, looked for only when it is asked about."""
    node = shutil.which("node")
    cargo = shutil.which("cargo")
    wasm = ["cargo", "build", "--release", "--locked", "--target", "wasm32-unknown-unknown", "-p", "qmkit-wasm"]

    def python():
        found = python_with("numpy", os.environ.get("PYTHON"), sys.executable, "python3")
        return Track(None if found else "no Python with NumPy; name one in PYTHON", [found, HERE / "python.py", "qmkit"])

    def rust_python():
        found = python_with("qmkit_rs", os.environ.get("QMKIT_RS_PYTHON"), os.environ.get("PYTHON"), sys.executable, "python3")
        return Track(None if found else "no Python with qmkit_rs; name one in QMKIT_RS_PYTHON", [found, HERE / "python.py", "qmkit_rs"])

    def javascript():
        return Track(None if node else "no node", [node, HERE / "node.mjs", "js"])

    def webassembly():
        return Track("no node" if not node else None if cargo else "no cargo", [node, HERE / "node.mjs", "wasm"], [(ROOT / "rust", wasm)])

    def webgpu():
        look = 'const { create } = await import(process.env.WEBGPU_MODULE ?? "webgpu"); if (!(await create([]).requestAdapter())) process.exit(1); process.exit(0)'
        there = node and answers([node, "--input-type=module", "-e", look], cwd=ROOT) is not None
        return Track(None if there else "no npm package webgpu, or no graphics card; WEBGPU_MODULE is the way to the package's index.js", [node, HERE / "node.mjs", "webgpu"], digits=SINGLE)

    def rust():
        return Track(None if cargo else "no cargo", [HERE / "native/target/release/qmkit-cross-bench"], [(HERE / "native", ["cargo", "build", "--release", "--locked"])])

    def julia():
        there = shutil.which("julia")
        return Track(None if there else "no julia", [there, f"--project={ROOT / 'julia'}", HERE / "julia.jl"],
                     [(ROOT, ["julia", f"--project={ROOT / 'julia'}", "-e", "using Pkg; Pkg.instantiate()"])])

    def wolfram():
        there = answers(["wolframscript", "-code", "1+1"]) == "2"
        return Track(None if there else "no wolframscript with a licence", ["wolframscript", "-file", HERE / "wolfram.wls"])

    return {"python": python, "js": javascript, "wasm": webassembly, "webgpu": webgpu, "rust": rust, "rust-python": rust_python, "julia": julia, "wolfram": wolfram}


# -- the cases ---------------------------------------------------------------------------------------------------------------------
def read_cases(text):
    """{group: [line]}"""
    groups, group = {}, None
    for line in text.splitlines():
        line = " ".join(line.split("#")[0].split())
        if line.startswith("["):
            group = groups.setdefault(line.strip("[]"), [])
        elif line:
            if group is None:
                raise ValueError(f"a case before the first group: {line}")
            group.append(line)
    return groups


def chosen(groups, group, words, own):
    lines = [line for name, all_ in groups.items() if group in (name, "all") for line in all_]
    if words == ["none"]:
        lines = []
    elif words:
        for word in words:
            if not any(word in line for line in lines):
                raise SystemExit(f"no case has {word!r}; `bench.py list` shows them, and --group all takes in the large ones")
        lines = [line for line in lines if any(word in line for word in words)]
    names = {line.split()[0] for all_ in groups.values() for line in all_}
    for line in own:
        name, *settings = line.split() or [""]
        if name not in names or not all("=" in s for s in settings):
            raise SystemExit(f"not a case: {line!r}. It is a name, one of {', '.join(sorted(names))}, and its settings as in cases.txt")
        lines.append(" ".join(line.split()))
    if not lines:
        raise SystemExit("there is nothing to time")
    return list(dict.fromkeys(lines))


# -- running ------------------------------------------------------------------------------------------------------------------------
def machine():
    system = platform.system()
    if system == "Darwin":
        cpu, memory = answers(["sysctl", "-n", "machdep.cpu.brand_string"]), int(answers(["sysctl", "-n", "hw.memsize"]) or 0)
        name = f"macOS {platform.mac_ver()[0]}"
    else:
        info = Path("/proc/cpuinfo")
        cpu = next((line.split(":")[1].strip() for line in info.read_text().splitlines() if line.startswith("model name")), None) if info.exists() else None
        memory = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") if hasattr(os, "sysconf") else 0
        name = f"{system} {platform.release()}"
    return {"cpu": cpu or platform.processor() or platform.machine(), "threads": os.cpu_count(), "memory_gb": round(memory / 2**30), "system": name}


def load():
    return round(os.getloadavg()[0], 1) if hasattr(os, "getloadavg") else None


def run(args):
    groups = read_cases((HERE / "cases.txt").read_text())
    lines = chosen(groups, args.group, args.cases, args.case)
    every = tracks()
    if unknown := [name for name in args.tracks if name not in every]:
        raise SystemExit(f"no track called {', '.join(unknown)}; there are: {', '.join(every)}")
    here = {}
    for name in args.tracks or every:
        track = every[name]()
        if track.missing is None:
            here[name] = track
        elif args.tracks:
            raise SystemExit(f"{name} cannot run: {track.missing}")
        else:
            say(f"without {name}: {track.missing}")
    if not args.no_build:
        for name, track in here.items():
            for folder, command in track.build:
                say(f"building {name}")
                if subprocess.run(command, cwd=folder, stdout=sys.stderr).returncode:
                    raise SystemExit(f"{name} did not build; `run --tracks` can leave it out")
    policy = {"rounds": args.rounds, "repeats": args.repeats, "warmups": args.warmups, "min_ms": args.min_ms}
    before = load()
    done = {}
    with tempfile.TemporaryDirectory() as folder:
        cases = Path(folder) / "cases.txt"
        cases.write_text("\n".join(lines) + "\n")
        # Round after round, so that what the machine does meanwhile falls on every track.
        for turn in range(args.rounds):
            for name, track in here.items():
                say(f"round {turn + 1} of {args.rounds}: {name}")
                command = [*track.command, cases, args.repeats, args.warmups, args.min_ms]
                out = subprocess.run([str(word) for word in command], stdout=subprocess.PIPE, text=True, env=os.environ | ONE_THREAD, cwd=ROOT)
                if out.returncode:
                    raise SystemExit(f"{name} failed")
                gather(done, name, track.digits, lines, json.loads(out.stdout), turn=turn)
    result = {"schema": SCHEMA, "date": datetime.datetime.now().astimezone().isoformat(timespec="seconds"), "revision": revision(), "machine": machine(),
              "load": [before, load()], "policy": policy, "tracks": list(done.values())}
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(result, indent=1) + "\n")
    print(table(result))
    if args.out:
        say(f"wrote {args.out}")
    return 1 if disagreements(result) else 0


def gather(done, name, digits, lines, said, turn=None):
    """Adds what a runner printed to what the rounds before gave."""
    track = done.setdefault(name, {"track": name, "runtime": said["runtime"], "tolerance": digits, "rows": []})
    rows = {row["case"]: row for row in track["rows"]}
    if turn is None:
        turn = max((len(row["checks"]) for row in rows.values()), default=0)
    for got in said["rows"]:
        case = lines[got["line"]]
        if case not in rows:
            track["rows"].append(rows.setdefault(case, {"case": case, "calls": [], "samples_ms": [], "check": got["check"], "checks": []}))
        rows[case]["calls"].append(got["calls"])
        rows[case]["samples_ms"].append(got["samples_ms"])
        checks = rows[case]["checks"]
        if len(checks) > turn:
            raise ValueError(f"{name} returned {case} twice in round {turn + 1}")
        checks.extend([None] * (turn - len(checks)))
        checks.append(got["check"])


def revision():
    commit = answers(["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"])
    return commit and commit + ("+" if answers(["git", "-C", str(ROOT), "status", "--porcelain", "--untracked-files=no"]) else "")


# -- what it comes to ----------------------------------------------------------------------------------------------------------------
def middle(row):
    """Its time: the median of the round that went best. What else a machine does only ever adds to a time, and it often lasts for a whole round."""
    return min(statistics.median(turn) for turn in row["samples_ms"])


def reach(row):
    """The range in which its time lies: of the medians of the rounds, or of the middle half of the samples if there was one round."""
    if len(row["samples_ms"]) > 1:
        each = [statistics.median(turn) for turn in row["samples_ms"]]
        return min(each), max(each)
    samples = sorted(row["samples_ms"][0])
    return samples[len(samples) // 4], samples[-1 - len(samples) // 4]


def by_case(result):
    """{case: {track: row}}, in the order of the run"""
    out = {}
    for track in result["tracks"]:
        for row in track["rows"]:
            out.setdefault(row["case"], {})[track["track"]] = row
    return out


def disagreements(result):
    """Check each round against the first track with that field, including finite checks on their own."""
    out = []
    digits = {track["track"]: track.get("tolerance") for track in result["tracks"]}
    for case, rows in by_case(result).items():
        first = {}  # (round, field): the first finite value and its track
        for name, row in rows.items():
            if digits[name] is None:
                continue
            checks = row.get("checks", [row.get("check")])  # older schema 3 runs recorded only round one
            if "checks" in row:
                expected = result.get("policy", {}).get("rounds", len(row["samples_ms"]))
                if len(checks) != expected or len(row["samples_ms"]) != expected:
                    out.append(f"{case}: {name} returned checks in {len(row['samples_ms'])} of {expected} rounds")
            expected_fields = set(row.get("check") or {})
            for turn, check in enumerate(checks, 1):
                if not isinstance(check, dict) or not check:
                    out.append(f"{case}, round {turn}: {name} returned no checks")
                    continue
                for key in sorted(expected_fields - check.keys()):
                    out.append(f"{case}, round {turn}: {name} omitted {key}")
                for key, value in check.items():
                    label = f"{case}, round {turn}"
                    if not isinstance(value, (int, float)) or not math.isfinite(value):
                        out.append(f"{label}: {key} is not finite in {name}: {value}")
                        continue
                    ref = first.get((turn, key))
                    if ref is None:
                        first[turn, key] = name, value
                        continue
                    other, want = ref
                    if not abs(value - want) <= max(digits[other], digits[name]) * max(1, abs(want)):
                        out.append(f"{label}: {key} is {value:.12g} in {name} and {want:.12g} in {other}")
    return out


def time_of(ms):
    return f"{ms:#.3g}".rstrip(".") if ms < 1000 else f"{ms:.0f}"


def table(result):
    names = [track["track"] for track in result["tracks"]]
    here = result["machine"]
    policy = result["policy"]
    lines = [
        f"{result['date'][:10]}, {here.get('cpu') or 'a processor that is not named'}, {here.get('system')}" + (f", QMKit {result['revision']}" if result.get("revision") else ""),
        "",
        *[f"- {track['track']}: {track['runtime']}" for track in result["tracks"]],
        "",
        f"Milliseconds a call takes: the median of {policy.get('repeats')} samples of at least {policy.get('min_ms'):g} ms, in the best of {policy.get('rounds', 1)} round(s). The fastest is bold. A + says how much longer it took in the worst round, or in the upper samples of a single one, where that is over 10%.",
        "",
        f"| Case | {' | '.join(names)} |",
        f"|---|{'---:|' * len(names)}",
    ]
    for case, rows in by_case(result).items():
        best = min(middle(row) for row in rows.values())
        cells = []
        for name in names:
            row = rows.get(name)
            if row is None:
                cells.append("")
                continue
            ms, high = middle(row), reach(row)[1]
            cell = f"**{time_of(ms)}**" if ms == best and len(rows) > 1 else time_of(ms)
            more = high / ms - 1 if ms else 0
            cells.append(cell + (f" +{100 * more:.0f}%" if more > 0.1 else ""))
        lines.append(f"| {case} | {' | '.join(cells)} |")
    checked = sum(track.get("tolerance") is not None for track in result["tracks"])
    apart = disagreements(result)
    if apart:
        lines += ["", "**The tracks do not agree:**", "", *[f"- {line}" for line in apart]]
    elif checked > 1:
        legacy = any("checks" not in row and len(row["samples_ms"]) > 1
                     for track in result["tracks"] if track.get("tolerance") is not None for row in track["rows"])
        lines += ["", "The recorded checks agree, within 1e-9 in double precision and 1e-5 in single."]
        if legacy:
            lines += ["Older runs recorded checks only in the first round; later rounds cannot be verified."]
    return "\n".join(lines)


def compare(old, new, threshold):
    """[(case, track, old ms, new ms, "slower", "faster" or "")]. A change counts if it is over the threshold and the ranges do not touch."""
    was = by_case(old)
    out = []
    for case, rows in by_case(new).items():
        for name, row in rows.items():
            before = was.get(case, {}).get(name)
            if before is None:
                continue
            (a, b), (low, high) = (middle(before), middle(row)), (reach(before), reach(row))
            word = ""
            if a > 0 and b > a * (1 + threshold) and high[0] > low[1]:
                word = "slower"
            elif b > 0 and a > b * (1 + threshold) and high[1] < low[0]:
                word = "faster"
            out.append((case, name, a, b, word))
    return out


def told(args):
    old, new = read(args.before), read(args.after)
    if old["machine"] != new["machine"]:
        print("These are from two machines, or from one that has changed, so a difference need not be the code's.\n")
    if old["policy"] != new["policy"]:
        print("They were not timed in the same way: rounds, repeats, warm-ups or the least time differ.\n")
    rows = compare(old, new, args.threshold / 100)
    if not rows:
        raise SystemExit("the two have no case and track in common")
    changed = [row for row in rows if row[4]]
    if changed or args.all:
        print("| Case | Track | Before, ms | After, ms | After / before | |\n|---|---|---:|---:|---:|---|")
        for case, name, a, b, word in rows if args.all else changed:
            print(f"| {case} | {name} | {time_of(a)} | {time_of(b)} | {b / a if a else math.nan:.2f} | {word} |")
        print()
    count = {word: sum(row[4] == word for row in rows) for word in ("slower", "faster")}
    print(f"Of {len(rows)} times {count['slower']} are slower and {count['faster']} faster, by more than {args.threshold:g}% and beyond the noise.")
    return 1 if count["slower"] and args.fail else 0


def read(path):
    result = json.loads(path.read_text())
    if not isinstance(result, dict) or result.get("schema") != SCHEMA:
        raise SystemExit(f"{path} is not a run of this tool or of the benchmark page, schema {SCHEMA}")
    return result


def show(args):
    result = read(args.run)
    print(table(result))
    return 1 if disagreements(result) else 0


def listed(_):
    for name, look in tracks().items():
        print(f"{name:12} {look().missing or 'ready'}")
    for group, lines in read_cases((HERE / "cases.txt").read_text()).items():
        print(f"\n[{group}]", *lines, sep="\n")


def accuracy(args):
    """The solver benchmark in the tracks that it has and that can run here."""
    solver, every = ROOT / "benchmarks" / "solver", tracks()
    with tempfile.TemporaryDirectory() as folder:
        files = []
        for name, script in {"python": "qmkit", "js": "qmkit.js", "rust-python": "qmkit_rs", "wasm": "wasm"}.items():
            track = every[name]()
            if track.missing:
                say(f"without {name}: {track.missing}")
                continue
            for where, command in track.build:
                subprocess.run(command, cwd=where, stdout=sys.stderr, check=True)
            counts = [args.repeats, args.warmups]
            command = [track.command[0], solver / "benchmark.mjs", script, *counts] if name in ("js", "wasm") else \
                [track.command[0], solver / "benchmark.py", "--track", script, "--repeats", counts[0], "--warmups", counts[1]]
            say(f"accuracy: {name}")
            files.append(Path(folder) / f"{name}.json")
            with files[-1].open("w") as out:
                subprocess.run([str(word) for word in command], stdout=out, check=True)
        return subprocess.run([sys.executable, str(solver / "report.py"), *map(str, files)]).returncode


def main(argv=None):
    words = lambda text: [word.strip() for word in text.split(",") if word.strip()]  # noqa: E731
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(required=True, metavar="command")

    def command(name, does, help_):
        p = commands.add_parser(name, help=help_, description=help_)
        p.set_defaults(does=does)
        return p

    def least(low, kind=int):
        def checked(text):
            value = kind(text)
            if not low <= value < math.inf:
                raise argparse.ArgumentTypeError(f"has to be at least {low}")
            return value
        return checked

    command("list", listed, "the tracks that can run here, and the cases")
    p = command("run", run, "time the tracks")
    p.add_argument("--tracks", type=words, default=[], help="only these, with a comma between; one that cannot run is an error then")
    p.add_argument("--cases", type=words, default=[], help="only the cases that have one of these words in their line, such as fluid or n=256")
    p.add_argument("--case", action="append", default=[], metavar="LINE", help="one more case, written as in cases.txt")
    p.add_argument("--group", default="standard", help="the group of cases.txt: standard, large or all (standard)")
    p.add_argument("--rounds", type=least(1), help="how often every track is started (3)")
    p.add_argument("--repeats", type=least(1), help="samples in a round (5)")
    p.add_argument("--warmups", type=least(0), help="samples before those, which do not count (2)")
    p.add_argument("--min-ms", type=least(0, float), help="how long a sample lasts at least; a short call is made many times over (20)")
    p.add_argument("--quick", action="store_true", help="1 round of 3 samples of 5 ms, unless said otherwise")
    p.add_argument("--no-build", action="store_true", help="take what was built before")
    p.add_argument("--out", type=Path, help="write the run here, as JSON")
    p = command("compare", told, "what became slower or faster from one run to another")
    p.add_argument("before", type=Path)
    p.add_argument("after", type=Path)
    p.add_argument("--threshold", type=least(0, float), default=15, help="the least change that counts, in percent (15)")
    p.add_argument("--all", action="store_true", help="every time, not only those that changed")
    p.add_argument("--fail", action="store_true", help="end with 1 if something is slower")
    p = command("show", show, "the table of a saved run")
    p.add_argument("run", type=Path)
    p = command("accuracy", accuracy, "benchmarks/solver: errors against independent references")
    p.add_argument("--repeats", type=least(1), default=5)
    p.add_argument("--warmups", type=least(1), default=2)
    args = parser.parse_args(argv)
    if args.does is run:
        for name, value in {"rounds": 1, "repeats": 3, "warmups": 1, "min_ms": 5.0}.items() if args.quick else {"rounds": 3, "repeats": 5, "warmups": 2, "min_ms": 20.0}.items():
            if getattr(args, name) is None:
                setattr(args, name, value)
    return args.does(args)


if __name__ == "__main__":
    sys.exit(main())
