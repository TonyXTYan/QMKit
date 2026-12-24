#!/usr/bin/env python3
"""Merge cross-language benchmark JSON into comparison tables and agreement checks."""
import argparse
import json
import math
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("runs", nargs="+", type=Path)
args = parser.parse_args()
runs = [json.loads(path.read_text()) for path in args.runs]
tracks = [run["track"] for run in runs]
assert len(tracks) == len(set(tracks)), tracks

library = [run for run in runs if run["track"] not in {"gpu", "scars.js"}]
assert library, "need at least one library track"

keys = [(row["case"], json.dumps(row["params"], sort_keys=True)) for row in library[0]["rows"]]
for run in library:
    got = [(row["case"], json.dumps(row["params"], sort_keys=True)) for row in run["rows"]]
    assert got == keys, (run["track"], "cases differ")
    for row in run["rows"]:
        assert len(row["samples_ms"]) == run["repeats"]
        assert all(math.isfinite(t) and t >= 0 for t in row["samples_ms"])
        assert all(math.isfinite(v) for v in row["check"].values())

print("# Cross-language QMKit benchmark")
print()
print("Each time is the median of repeated public-API calls after warm-up, in milliseconds.")
print()
print("## Environment of each track")
print()
for run in runs:
    bits = [f"{k}={run[k]}" for k in ("runtime", "numpy", "platform", "cpu", "warmups", "repeats") if k in run]
    print(f"- `{run['track']}`: " + "; ".join(bits))
print()

print("## Median wall times")
print()
header = "| Case | Parameters | " + " | ".join(tracks_lib := [run["track"] for run in library]) + " |"
print(header)
print("|---|---|" + "|".join(["---:" for _ in tracks_lib]) + "|")
base = library[0]
for i, row in enumerate(base["rows"]):
    params = ", ".join(f"{k}={v}" for k, v in row["params"].items())
    cells = []
    for run in library:
        cells.append(f"{run['rows'][i]['median_ms']:.3g}")
    print(f"| {row['case']} | {params} | " + " | ".join(cells) + " |")
print()

print("## Speedup against the Python track")
print()
python = next((run for run in library if run["track"] == "qmkit"), library[0])
print("| Case | Parameters | " + " | ".join(run["track"] for run in library) + " |")
print("|---|---|" + "|".join(["---:" for _ in library]) + "|")
for i, row in enumerate(python["rows"]):
    params = ", ".join(f"{k}={v}" for k, v in row["params"].items())
    cells = [f"{python['rows'][i]['median_ms'] / run['rows'][i]['median_ms']:.2f}×" for run in library]
    print(f"| {row['case']} | {params} | " + " | ".join(cells) + " |")
print()

print("## Agreement of check values")
print()
print("Largest absolute difference of each check field against the first library track.")
print()
print("| Case | Parameters | Field | " + " | ".join(run["track"] for run in library[1:]) + " |")
print("|---|---|---|" + "|".join(["---:" for _ in library[1:]]) + "|")
worst = 0.0
for i, row in enumerate(base["rows"]):
    params = ", ".join(f"{k}={v}" for k, v in row["params"].items())
    for field, value in row["check"].items():
        cells = []
        for run in library[1:]:
            other = run["rows"][i]["check"][field]
            delta = abs(other - value)
            scale = max(abs(value), abs(other), 1e-30)
            worst = max(worst, delta if field in {"vortices", "rings", "count"} or scale < 1e-12 else delta / scale)
            cells.append(f"{delta:.3g}")
        print(f"| {row['case']} | {params} | {field} | " + " | ".join(cells) + " |")
print()
print(f"Largest relative or discrete disagreement recorded above: {worst:.3g}.")
print()

gpu = next((run for run in runs if run["track"] == "gpu"), None)
if gpu:
    print("## 2D free packet, including GPU backends")
    print()
    if gpu.get("notes"):
        for key, value in gpu["notes"].items():
            print(f"- {key}: {value or 'available'}")
        print()
    print("| n | Track | Median ms | Apart from JavaScript |")
    print("|---:|---|---:|---:|")
    for row in gpu["rows"]:
        print(f"| {row['params']['n']} | {row['track']} | {row['median_ms']:.3g} | {row['check'].get('apart', 0):.3g} |")
    print()

scars = next((run for run in runs if run["track"] == "scars.js"), None)
if scars:
    print("## Quantum scars (JavaScript demo only)")
    print()
    print("| Case | Median ms | Min ms | Spread ms | States | First k | Last k |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for row in scars["rows"]:
        check = row["check"]
        print(f"| {row['case']} | {row['median_ms']:.3g} | {row['min_ms']:.3g} | {row['spread_ms']:.3g} | {check['count']} | {check['k0']:.6g} | {check['kLast']:.6g} |")
    print()
