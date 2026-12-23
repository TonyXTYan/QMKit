#!/usr/bin/env python3
"""Matched CPU solver benchmark; independent refs, no core changes. See README.md."""
import argparse
import importlib
import json
import math
import os
from pathlib import Path
import platform
import subprocess
import sys
from time import perf_counter_ns

# Fixed one-thread BLAS per invocation; no implicit multithread speedup.
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[k] = "1"
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
p = argparse.ArgumentParser()
p.add_argument("--track", choices=["qmkit", "qmkit_rs"], default="qmkit")
p.add_argument("--repeats", type=int, default=5)
p.add_argument("--warmups", type=int, default=2)
args = p.parse_args()
if args.repeats < 1 or args.warmups < 1:
    p.error("positive repeats/warmups required")
qm = importlib.import_module(args.track)
rows = []


def measure(case, params, run, metrics):
    for _ in range(args.warmups):
        run()
    samples = []
    for _ in range(args.repeats):
        start = perf_counter_ns()
        out = run()
        samples.append((perf_counter_ns() - start) / 1e6)
    row = dict(case=case, params=params, samples_ms=samples,
               median_ms=float(np.median(samples)), min_ms=min(samples), **metrics(out))
    if not all(math.isfinite(x) for x in [row["median_ms"], row["error"], row["invariant_error"]]):
        raise ValueError(f"nonfinite output: {case}, {params}")
    rows.append(row)


def gaussian(x, t, sigma, x0, k):
    z = 1 + 1j * t / (2 * sigma**2)
    return ((2 * np.pi * sigma**2)**(-0.25) / np.sqrt(z)
            * np.exp(-(x - x0 - k * t)**2 / (4 * sigma**2 * z) + 1j * k * (x - x0 - k * t / 2)))


def wave_metrics(out, exact, measure):
    psi = np.asarray(out)
    return dict(error_kind="weighted_l2_complex", error=float(np.sqrt(np.sum(abs(psi - exact)**2) * measure)),
                invariant_kind="abs(norm_squared-1)", invariant_error=float(abs(np.sum(abs(psi)**2) * measure - 1)))


for n in [64, 128, 256, 512, 1024]:
    g = qm.Grid.periodic(n, 32)
    x = np.asarray(g.x)
    psi0, exact, zero = gaussian(x, 0, .6, -4, 5), gaussian(x, 1, .6, -4, 5), np.zeros(n)
    measure("free1d", dict(n=n, dt=.01, steps=100),
            lambda: qm.evolve1d.split_step(g, zero, dt=.01).step(psi0, 100),
            lambda value: wave_metrics(value, exact, g.dx))

g = qm.Grid.periodic(512, 20)
x = np.asarray(g.x)
psi0 = np.pi**(-.25) * np.exp(-x*x/2) + 0j
exact = psi0 * np.exp(-1j)
V = .5 * x*x
for steps in [10, 20, 40, 80, 160]:
    dt = 2/steps
    measure("harmonic1d_time", dict(n=512, dt=dt, steps=steps),
            lambda: qm.evolve1d.split_step(g, V, dt=dt).step(psi0, steps),
            lambda value: wave_metrics(value, exact, g.dx))

for n in [32, 64, 128, 256]:
    g = qm.Grid2D.periodic((n, n), (24, 24))
    x,y = np.asarray(g.x), np.asarray(g.y)
    psi0 = np.outer(gaussian(x,0,.7,-3,2), gaussian(y,0,.8,1,-1))
    exact = np.outer(gaussian(x,1,.7,-3,2), gaussian(y,1,.8,1,-1))
    V = np.zeros((n,n))
    measure("free2d", dict(n=n, dt=.025, steps=40),
            lambda: qm.evolve2d.split_step(g,V,dt=.025).step(psi0,40),
            lambda value: wave_metrics(value,exact,g.dA))


def eig_metrics(out, continuum, discrete, measure):
    energy = np.asarray(out["energies"])
    states = np.array(out["states"]).reshape(len(energy), -1)
    return dict(error_kind="max_relative_continuum_energy", error=float(np.max(abs(energy/continuum-1))),
                stencil_error=float(np.max(abs(energy/discrete-1))),
                invariant_kind="max_abs_orthonormality_error",
                invariant_error=float(np.max(abs(states @ states.T * measure - np.eye(len(energy))))))


for n in [63,127,255,511,1023]:
    g = qm.Grid.dirichlet(n,0,1)
    levels = np.arange(1,4)
    E = (np.pi*levels)**2/2
    Ed = 2*np.sin(np.pi*levels/(2*(n+1)))**2/g.dx**2
    V = np.zeros(n)
    measure("eigen1d_box",dict(n=n,count=3),
            lambda: qm.solve1d.eigen(V,g,count=3),
            lambda value: eig_metrics(value,E,Ed,g.dx))

for n in [12,24,48,72]:
    g = qm.Grid2D.periodic((n,n),(3,2))
    V=np.zeros((n,n))
    levels=np.arange(1,n)
    cont=(np.pi*levels/3)**2/2
    conty=(np.pi*levels/2)**2/2
    E=np.sort(np.add.outer(cont,conty).ravel())[:6]
    dc=2*np.sin(np.pi*levels/(2*n))**2
    Ed=np.sort(np.add.outer(dc/g.dx**2,dc/g.dy**2).ravel())[:6]
    measure("eigen2d_box",dict(n=n,count=6),
            lambda: qm.solve2d.eigen(V,g,count=6),
            lambda value: eig_metrics(value,E,Ed,g.dA))


a=1.3
energies=[.2,.8,1.0,1.0+1e-10,1.2,4.0]*20
def barrier_ref(E):
    z=E-1
    if z==0:
        return 1/(1+a*a/2)
    w=math.sqrt(2*abs(z))*a
    v=math.sinh(w) if z<0 else math.sin(w)
    return 1/(1+v*v/(4*E*abs(z)))
expected=np.array([barrier_ref(E) for E in energies])
def scatter_run():
    b=qm.scatter.piecewise([0,a],[0,1,0])
    return [(s.T,s.R) for E in energies for s in [b.solve(E)]]
def scatter_metrics(out):
    v=np.asarray(out)
    return dict(error_kind="max_abs_transmission_error",error=float(np.max(abs(v[:,0]-expected))),
                invariant_kind="max_abs(T+R-1)",invariant_error=float(np.max(abs(v.sum(axis=1)-1))))
measure("rectangular_barrier",dict(energies=len(energies),height=1,width=a),scatter_run,scatter_metrics)

# Independent exp(-i H t) in a 64-component odd-momentum ladder, confirmed at 24 and 48 components.
# Reproduce with scipy.linalg.expm; see README. Same matrix across all tracks, no QMKit reference.
P_REF=0.88335341101115
for step in [.1,.05,.025,.0125,.00625]:
    def run():
        return qm.bragg.pulse(1,4.,.8,"square",step=step).amplitudes(.13)
    def metrics(out):
        orders=np.asarray(out["orders"])
        probs=abs(np.asarray(out["psi"]))**2
        return dict(error_kind="abs_transfer_probability_error", error=float(abs(probs[orders==1][0]-P_REF)),
                    transfer=float(probs[orders==1][0]),
                    invariant_kind="abs(sum_probability-1)",invariant_error=float(abs(probs.sum()-1)))
    measure("bragg_square",dict(order=1,rabi=4,width=.8,offset=.13,step=step),run,metrics)


def read_text(path):
    try: return Path(path).read_text().strip()
    except OSError: return None
def revision():
    try: return subprocess.check_output(["git","-C",str(ROOT),"rev-parse","HEAD"],text=True).strip()
    except (OSError,subprocess.CalledProcessError): return None
cpu=read_text("/proc/cpuinfo") or ""
model=next((line.split(":",1)[1].strip() for line in cpu.splitlines() if line.startswith("model name")),platform.processor())
print(json.dumps(dict(schema=1,track=args.track,source_revision=revision(),runtime=sys.version.split()[0],
                      numpy=np.__version__,platform=platform.platform(),cpu=model,cpu_quota=read_text("/sys/fs/cgroup/cpu.max"),
                      warmups=args.warmups,repeats=args.repeats,blas_threads=1,
                      affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else None,rows=rows),indent=2,allow_nan=False))

