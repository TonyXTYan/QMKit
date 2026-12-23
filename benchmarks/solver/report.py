#!/usr/bin/env python3
"""Check numerical sanity and produce an accuracy/time report from one or more raw JSON runs."""
import argparse
import json
import math
from pathlib import Path

p=argparse.ArgumentParser()
p.add_argument("runs",nargs="+",type=Path)
args=p.parse_args()
runs=[json.loads(f.read_text()) for f in args.runs]
names=[x["track"] for x in runs]
assert len(names)==len(set(names)), "duplicate tracks"
assert all(len(x["rows"])==29 for x in runs)
assert len({x["source_revision"] for x in runs})==1, "source revisions differ"
assert len({(x["repeats"],x["warmups"]) for x in runs})==1, "timing policy differs"
rows=runs[0]["rows"]
for run in runs:
    for a,b in zip(rows,run["rows"]):
        assert (a["case"],a["params"],a["error_kind"],a["invariant_kind"])==(b["case"],b["params"],b["error_kind"],b["invariant_kind"])
        assert len(b["samples_ms"])==run["repeats"] and all(math.isfinite(t) and t>=0 for t in b["samples_ms"])
        assert math.isfinite(b["error"]) and b["error"]>=0
        assert math.isfinite(b["invariant_error"]) and b["invariant_error"]<1e-5, b
    # Independent references; tolerances leave ample room for machine precision and known coarse-grid error.
    families={k:[x for x in run["rows"] if x["case"]==k] for k in {r["case"] for r in rows}}
    for key,limit in {"free1d":1e-9,"free2d":1e-9,"harmonic1d_time":2e-5,"eigen1d_box":8e-6,
                      "eigen2d_box":.0015,"rectangular_barrier":1e-9,"bragg_square":1e-9}.items():
        assert families[key][-1]["error"]<limit,(run["track"],key,families[key][-1])
    for key in ("eigen1d_box","eigen2d_box"):
        assert max(q["stencil_error"] for q in families[key])<1e-7,(run["track"],key)
    for key,target,indices in [("harmonic1d_time",2,[0,1,2,3]),("eigen1d_box",2,[0,1,2,3]),
                               ("eigen2d_box",2,[1]),("bragg_square",4,[0,1,2,3])]:
        q=families[key]
        for i in indices:
            order=math.log2(q[i]["error"]/q[i+1]["error"])
            assert abs(order-target)<.25, (run["track"],key,order)

print("# Solver benchmark: measured results")
print()
print("Exact library source:",runs[0]["source_revision"])
print()
print("All supplied tracks passed the numerical sanity checks in report.py; this is not full QMKit test coverage.")
print()
print("## Environment")
print()
for run in runs:
    print(f"- {run['track']}: {run['runtime']}; {run['platform']}; {run.get('cpu')}; affinity {run.get('affinity')}; warmups {run['warmups']}; repeats {run['repeats']}; numpy {run.get('numpy','n/a')}.")
print()
print("## Matched median wall times and errors")
print()
print("Each entry is median milliseconds / error against the independent reference. Compare errors only within the same case and row. See README for definitions.")
print()
print("| Case | Parameters | "+" | ".join(names)+" |")
print("|---|---|"+"---:|"*len(names))
for i,r in enumerate(rows):
    params=", ".join(f"{k}={v}" for k,v in r["params"].items())
    print(f"| {r['case']} | {params} | "+" | ".join(f"{x['rows'][i]['median_ms']:.3g} / {x['rows'][i]['error']:.3g}" for x in runs)+" |")
print()
print("## Worst invariant and stencil residual")
print()
print("| Track | Max probability/norm/orthonormality error across all cases | Max relative eigensolver error vs discrete stencil |")
print("|---|---:|---:|")
for run in runs:
    print(f"| {run['track']} | {max(x['invariant_error'] for x in run['rows']):.3g} | {max(x.get('stencil_error',0) for x in run['rows']):.3g} |")
print()
print("All runs are local wall-clock API timings; they include constructor/step or solve and wrapper data copies. They exclude input preparation and reference calculations. Timing comparisons are illustrative, not release gates.")

