"""Runner of tools/bench.py for `qmkit` and `qmkit_rs`:  python.py qmkit|qmkit_rs cases.txt repeats warmups min_ms"""
import functools
import importlib
import json
import math
import os
import sys
from pathlib import Path
from time import perf_counter_ns

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"

import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "python"))
track, path, repeats, warmups, min_ms = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
qm = importlib.import_module(track)


def batch(run, calls):
    """Milliseconds a call takes, over `calls` of them, and the last answer."""
    start = perf_counter_ns()
    for _ in range(calls):
        out = run()
    return (perf_counter_ns() - start) / 1e6 / calls, out


def measure(run):
    run()
    calls = 1
    for _ in range(warmups + 1):  # each a better guess of how many calls last min_ms
        ms, _ = batch(run, calls)
        calls = max(1, math.ceil(min_ms / max(ms, 1e-6)))
    samples = []
    for _ in range(repeats):
        ms, out = batch(run, calls)
        samples.append(ms)
    return calls, samples, out


def gaussian(x, t, sigma, x0, k):
    z = 1 + 1j * t / (2 * sigma**2)
    return (2 * np.pi * sigma**2) ** (-0.25) / np.sqrt(z) * np.exp(-(x - x0 - k * t) ** 2 / (4 * sigma**2 * z) + 1j * k * (x - x0 - k * t / 2))


def wave_check(exact, cell):
    return lambda psi: {"l2": np.sqrt(np.sum(np.abs(psi - exact) ** 2) * cell), "norm": np.sum(np.abs(psi) ** 2) * cell}


def level_check(continuum):
    return lambda out: {"energy0": out["energies"][0], "rel": np.max(np.abs(np.asarray(out["energies"]) / continuum - 1))}


def free1d(n, dt, steps):
    grid = qm.Grid.periodic(n, 32)
    x, zero = np.asarray(grid.x), np.zeros(n)
    psi0 = gaussian(x, 0, 0.6, -4, 5)
    return lambda: qm.evolve1d.split_step(grid, zero, dt=dt).step(psi0, steps), wave_check(gaussian(x, dt * steps, 0.6, -4, 5), grid.dx)


def harmonic1d(n, dt, steps):
    grid = qm.Grid.periodic(n, 20)
    x = np.asarray(grid.x)
    V, psi0 = x * x / 2, np.pi**-0.25 * np.exp(-x * x / 2) + 0j
    return lambda: qm.evolve1d.split_step(grid, V, dt=dt).step(psi0, steps), wave_check(psi0 * np.exp(-0.5j * dt * steps), grid.dx)


def free2d(n, dt, steps):
    grid = qm.Grid2D.periodic((n, n), (24, 24))
    zero = np.zeros((n, n))
    at = lambda t: np.outer(gaussian(np.asarray(grid.x), t, 0.7, -3, 2), gaussian(np.asarray(grid.y), t, 0.8, 1, -1))  # noqa: E731
    psi0 = at(0)
    return lambda: qm.evolve2d.split_step(grid, zero, dt=dt).step(psi0, steps), wave_check(at(dt * steps), grid.dA)


def eigen1d(n, count):
    grid, zero = qm.Grid.dirichlet(n, 0, 1), np.zeros(n)
    return lambda: qm.solve1d.eigen(zero, grid, count=count), level_check((np.pi * np.arange(1, count + 1)) ** 2 / 2)


def eigen2d(n, count):
    grid, zero, j = qm.Grid2D.periodic((n, n), (3, 2)), np.zeros((n, n)), np.pi * np.arange(1, n)
    return lambda: qm.solve2d.eigen(zero, grid, count=count), level_check(np.sort(np.add.outer((j / 3) ** 2 / 2, (j / 2) ** 2 / 2).ravel())[:count])


def barrier(energies, width):
    each = [[0.2, 0.8, 1.0, 1.0 + 1e-10, 1.2, 4.0][i % 6] for i in range(energies)]

    def right(e):
        if e == 1:
            return 1 / (1 + width**2 / 2)
        w = math.sqrt(2 * abs(e - 1)) * width
        return 1 / (1 + (math.sinh(w) if e < 1 else math.sin(w)) ** 2 / (4 * e * abs(e - 1)))

    def run():
        thing = qm.scatter.piecewise([0, width], [0, 1, 0])
        return [thing.solve(e) for e in each]

    return run, lambda out: {"T": out[-1].T, "max_abs": max(abs(s.T - right(e)) for s, e in zip(out, each)), "flux": max(abs(s.T + s.R - 1) for s in out)}


def bragg(order, rabi, width, offset, step):
    return (lambda: qm.bragg.pulse(order, rabi, width, "square", step=step).amplitudes(offset),
            lambda out: {"transfer": abs(np.asarray(out["psi"])[np.asarray(out["orders"]) == order][0]) ** 2})


@functools.lru_cache(1)
def fluid_start(n):
    grid = qm.Grid2D.periodic((n, n), (n, n))
    gas, side = qm.fluid.gas(grid), 0.89 * n
    V = qm.fluid.box(grid, side, 5)
    place = lambda i, by: (((i + 0.5) * by) % 1 - 0.5) * 0.9 * side  # noqa: E731
    vortices = [{"x": place(i, 0.7548776662466927), "y": place(i, 0.5698402909980532), "sign": 1 if i % 2 else -1} for i in range(48)]
    still = gas.settle(np.sqrt(np.maximum(1 - V, 0)), V, 4)
    return grid, gas, V, gas.settle(gas.imprint(still, vortices, side), V, 2)


def fluid(n, dt, steps):
    grid, gas, V, psi = fluid_start(n)
    return (lambda: qm.evolve2d.split_step(grid, V, dt=dt, g=1).step(psi, steps),
            lambda out: {"energy": gas.energy(out, V), "norm": grid.dA * np.sum(np.abs(out) ** 2)})


def spectra(n, dt, steps):
    _, gas, _, _ = fluid_start(n)
    psi = fluid(n, dt, steps)[0]()
    return lambda: gas.spectra(psi), lambda out: {"sound": np.sum(out["sound"]), "vortical": np.sum(out["vortical"]), "rings": len(out["k"])}


CASES = {f.__name__: f for f in (free1d, harmonic1d, free2d, eigen1d, eigen2d, barrier, bragg, fluid, spectra)}
rows = []
for number, line in enumerate(Path(path).read_text().splitlines()):
    name, *settings = line.split()
    if name in CASES:
        settings = {k: float(v) if set(v) & set(".e") else int(v) for k, v in (s.split("=") for s in settings)}
        run, check = CASES[name](**settings)
        calls, samples, out = measure(run)
        rows.append({"line": number, "calls": calls, "samples_ms": samples, "check": {k: float(v) for k, v in check(out).items()}})
print(json.dumps({"runtime": f"Python {sys.version.split()[0]}, NumPy {np.__version__}", "rows": rows}, allow_nan=False))
