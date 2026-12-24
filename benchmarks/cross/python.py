#!/usr/bin/env python3
"""Cross-language QMKit benchmark: Python track (`qmkit`) or Rust-backed Python (`qmkit_rs`)."""
import argparse
import importlib
import json
import math
import os
import platform
import subprocess
import sys
from pathlib import Path
from time import perf_counter_ns

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

parser = argparse.ArgumentParser()
parser.add_argument("--track", choices=["qmkit", "qmkit_rs"], default="qmkit")
parser.add_argument("--repeats", type=int, default=5)
parser.add_argument("--warmups", type=int, default=2)
args = parser.parse_args()
if args.repeats < 1 or args.warmups < 1:
    parser.error("positive repeats/warmups required")

qm = importlib.import_module(args.track)
rows = []


def median(values):
    ordered = sorted(values)
    mid = len(ordered) // 2
    return ordered[mid] if len(ordered) % 2 else 0.5 * (ordered[mid - 1] + ordered[mid])


def measure(case, params, run, check):
    for _ in range(args.warmups):
        run()
    samples = []
    out = None
    for _ in range(args.repeats):
        start = perf_counter_ns()
        out = run()
        samples.append((perf_counter_ns() - start) / 1e6)
    got = check(out)
    row = dict(
        case=case,
        params=params,
        samples_ms=samples,
        median_ms=float(median(samples)),
        min_ms=float(min(samples)),
        max_ms=float(max(samples)),
        spread_ms=float(max(samples) - min(samples)),
        check=got,
    )
    if not all(math.isfinite(x) for x in [row["median_ms"], *got.values()]):
        raise ValueError(f"nonfinite output: {case} {params} {got}")
    rows.append(row)


def gaussian(x, t, sigma, x0, k):
    z = 1 + 1j * t / (2 * sigma**2)
    return ((2 * np.pi * sigma**2) ** (-0.25) / np.sqrt(z)
            * np.exp(-(x - x0 - k * t) ** 2 / (4 * sigma**2 * z) + 1j * k * (x - x0 - k * t / 2)))


def wave_check(psi, exact, measure):
    psi = np.asarray(psi)
    err = float(np.sqrt(np.sum(np.abs(psi - exact) ** 2) * measure))
    norm = float(np.sum(np.abs(psi) ** 2) * measure)
    return {"l2": err, "norm": norm}


for n in (64, 128, 256, 512, 1024):
    grid = qm.Grid.periodic(n, 32)
    x = np.asarray(grid.x)
    psi0 = gaussian(x, 0, 0.6, -4, 5)
    exact = gaussian(x, 1, 0.6, -4, 5)
    zero = np.zeros(n)
    measure(
        "free1d",
        dict(n=n, dt=0.01, steps=100),
        lambda grid=grid, psi0=psi0, zero=zero: qm.evolve1d.split_step(grid, zero, dt=0.01).step(psi0, 100),
        lambda value, exact=exact, grid=grid: wave_check(value, exact, grid.dx),
    )

grid = qm.Grid.periodic(512, 20)
x = np.asarray(grid.x)
psi0 = np.pi ** (-0.25) * np.exp(-x * x / 2) + 0j
exact = psi0 * np.exp(-1j)
potential = 0.5 * x * x
for steps in (10, 20, 40, 80, 160):
    dt = 2 / steps
    measure(
        "harmonic1d_time",
        dict(n=512, dt=dt, steps=steps),
        lambda dt=dt, steps=steps: qm.evolve1d.split_step(grid, potential, dt=dt).step(psi0, steps),
        lambda value, grid=grid: wave_check(value, exact, grid.dx),
    )

for n in (32, 64, 128, 256):
    grid = qm.Grid2D.periodic((n, n), (24, 24))
    x, y = np.asarray(grid.x), np.asarray(grid.y)
    psi0 = np.outer(gaussian(x, 0, 0.7, -3, 2), gaussian(y, 0, 0.8, 1, -1))
    exact = np.outer(gaussian(x, 1, 0.7, -3, 2), gaussian(y, 1, 0.8, 1, -1))
    zero = np.zeros((n, n))
    measure(
        "free2d",
        dict(n=n, dt=0.025, steps=40),
        lambda grid=grid, psi0=psi0, zero=zero: qm.evolve2d.split_step(grid, zero, dt=0.025).step(psi0, 40),
        lambda value, exact=exact, grid=grid: wave_check(value, exact, grid.dA),
    )

for n in (63, 127, 255, 511, 1023):
    grid = qm.Grid.dirichlet(n, 0, 1)
    levels = np.arange(1, 4)
    continuum = (np.pi * levels) ** 2 / 2
    zero = np.zeros(n)
    measure(
        "eigen1d_box",
        dict(n=n, count=3),
        lambda grid=grid, zero=zero: qm.solve1d.eigen(zero, grid, count=3),
        lambda value, continuum=continuum: {
            "energy0": float(np.asarray(value["energies"])[0]),
            "rel": float(np.max(np.abs(np.asarray(value["energies"]) / continuum - 1))),
        },
    )

for n in (12, 24, 48, 72):
    grid = qm.Grid2D.periodic((n, n), (3, 2))
    zero = np.zeros((n, n))
    levels = np.arange(1, n)
    continuum = np.sort(np.add.outer((np.pi * levels / 3) ** 2 / 2, (np.pi * levels / 2) ** 2 / 2).ravel())[:6]
    measure(
        "eigen2d_box",
        dict(n=n, count=6),
        lambda grid=grid, zero=zero: qm.solve2d.eigen(zero, grid, count=6),
        lambda value, continuum=continuum: {
            "energy0": float(np.asarray(value["energies"])[0]),
            "rel": float(np.max(np.abs(np.asarray(value["energies"]) / continuum - 1))),
        },
    )

width = 1.3
energies = [0.2, 0.8, 1.0, 1.0 + 1e-10, 1.2, 4.0] * 20


def barrier_ref(energy):
    z = energy - 1
    if z == 0:
        return 1 / (1 + width * width / 2)
    w = math.sqrt(2 * abs(z)) * width
    v = math.sinh(w) if z < 0 else math.sin(w)
    return 1 / (1 + v * v / (4 * energy * abs(z)))


expected = np.array([barrier_ref(energy) for energy in energies])


def scatter_run():
    barrier = qm.scatter.piecewise([0, width], [0, 1, 0])
    return [(shot.T, shot.R) for energy in energies for shot in [barrier.solve(energy)]]


measure(
    "rectangular_barrier",
    dict(energies=len(energies), height=1, width=width),
    scatter_run,
    lambda out: {
        "T": float(out[5][0]),
        "max_abs": float(np.max(np.abs(np.array(out)[:, 0] - expected))),
        "flux": float(np.max(np.abs(np.array(out).sum(axis=1) - 1))),
    },
)

P_REF = 0.88335341101115
for step in (0.1, 0.05, 0.025, 0.0125, 0.00625):
    measure(
        "bragg_square",
        dict(order=1, rabi=4, width=0.8, offset=0.13, step=step),
        lambda step=step: qm.bragg.pulse(1, 4.0, 0.8, "square", step=step).amplitudes(0.13),
        lambda out: {
            "transfer": float(np.abs(np.asarray(out["psi"])[np.asarray(out["orders"]) == 1][0]) ** 2),
            "abs_err": float(abs(np.abs(np.asarray(out["psi"])[np.asarray(out["orders"]) == 1][0]) ** 2 - P_REF)),
        },
    )


def vortices_for(n):
    side = 0.89 * n
    place = lambda i, by: (((i * by) % 1) - 0.5) * 0.9 * side
    return [
        {"x": place(i + 0.5, 0.7548776662466927), "y": place(i + 0.5, 0.5698402909980532), "sign": 1 if i % 2 else -1}
        for i in range(48)
    ]


def fluid_start(n):
    grid = qm.Grid2D.periodic((n, n), (n, n))
    gas = qm.fluid.gas(grid)
    side = 0.89 * n
    walls = qm.fluid.box(grid, side, 5)
    still = gas.settle(np.sqrt(np.maximum(1 - walls, 0)), walls, 4)
    psi = gas.settle(gas.imprint(still, vortices_for(n), side), walls, 2)
    return grid, gas, walls, psi


for n, steps in ((128, 80), (256, 80)):
    grid, gas, walls, psi = fluid_start(n)
    measure(
        "fluid_evolve",
        dict(n=n, dt=0.25, steps=steps),
        lambda grid=grid, walls=walls, psi=psi, steps=steps: qm.evolve2d.split_step(grid, walls, dt=0.25, g=1).step(psi, steps),
        lambda value, gas=gas, walls=walls: {
            "energy": float(gas.energy(value, walls)),
            "vortices": float(len(gas.vortices(value))),
            "norm": float(gas.grid.dA * np.sum(np.abs(value) ** 2)),
        },
    )
    evolved = qm.evolve2d.split_step(grid, walls, dt=0.25, g=1).step(psi, steps)
    measure(
        "fluid_spectra",
        dict(n=n),
        lambda gas=gas, evolved=evolved: gas.spectra(evolved),
        lambda out: {
            "sound": float(np.sum(out["sound"])),
            "vortical": float(np.sum(out["vortical"])),
            "rings": float(len(out["k"])),
        },
    )


def revision():
    try:
        return subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


print(json.dumps(dict(
    schema=2,
    track=args.track,
    source_revision=revision(),
    runtime=sys.version.split()[0],
    numpy=np.__version__,
    platform=platform.platform(),
    cpu=platform.processor() or platform.machine(),
    warmups=args.warmups,
    repeats=args.repeats,
    blas_threads=1,
    rows=rows,
), indent=2, allow_nan=False))
