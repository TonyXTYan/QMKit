# QMKit solver accuracy and performance benchmark

This benchmark is a measured, reproducible first slice of QMKit's numerical test coverage. It complements the existing [accuracy guide](../../docs/accuracy.md), property tests and oracle; it does not replace them. The initial measurements use library source `01f56a44391891e4a634dd795870a2b20a2b3c97`. No physics implementation was changed to obtain these results.

## Reproduce

From the repository root, with Python 3.10+ / NumPy, Node 20.19+, and optionally the pinned Rust toolchain, Python development environment and maturin:

```sh
python3 benchmarks/solver/benchmark.py --track qmkit > python.json
node benchmarks/solver/benchmark.mjs qmkit.js > js.json

# Build only the Rust artifacts (no CI, no release).
(cd rust && cargo build --release --locked --target wasm32-unknown-unknown -p qmkit-wasm)
node benchmarks/solver/benchmark.mjs wasm > wasm.json

# In an isolated virtualenv with NumPy and maturin installed:
(cd rust/qmkit-py && maturin develop --release --locked)
python3 benchmarks/solver/benchmark.py --track qmkit_rs > rust-python.json

python3 benchmarks/solver/report.py python.json js.json rust-python.json wasm.json > results.md
```

`report.py` writes the tables. The interpretation and the second run at the end of `RESULTS.md` were written by hand.

The Python scripts accept `--repeats N --warmups N`. The Node script accepts positional repeat and warm-up counts following the track. Defaults: five measured runs, two warm-ups. The recorded run used nine measured runs and five warm-ups, pinned to logical CPU 2; e.g. use `--repeats 9 --warmups 5` and Node arguments `9 5`. Missing optional backends fail explicitly if requested, rather than silently substituting a different implementation. Julia and Wolfram are not yet included in this matched timing harness. Both should gain their own comparably defined runners, not have their performance inferred from the other tracks.

For lower jitter on Linux, use the same available logical CPU for each invocation, e.g. `taskset -c 2 python3 ...` and `taskset -c 2 node ...`. Each Python run sets BLAS thread limits to one before importing NumPy. Compare only results from the same machine, affinity and repeat policy. Do not pin a different machine's CPU number blindly.

## Matched cases and independent references

Units are $\hbar = m = 1$ except Bragg, which uses QMKit's recoil units. Input preparation and reference calculation precede timing. The timed unit is one public API construction plus one solve or full evolution, not a raw FFT or Rust kernel. Barrier timing comprises 120 calls; Bragg timing is one full pulse to final amplitudes. All returned results are used. Timings therefore include allocation, language-boundary copies and backend-specific data conversion; for PyO3 and WASM this is the user's actual public API, not pure Rust kernel speed. A new solver object is constructed every measured repetition; reuse of a persistent stepper may be faster and is a separate benchmark.

| Case | Independent reference | Error column |
|---|---|---|
| Free 1D packet, 64 to 1024 samples | Infinite-line complex Gaussian, $\psi_0 = (2\pi\sigma^2)^{-1/4} \exp[-(x-x_0)^2/(4\sigma^2) + ik(x-x_0)]$, time evolution using complex width $1 + it/(2\sigma^2)$; $L = 32$, $\sigma = 0.6$, $x_0 = -4$, $k = 5$, $t = 1$ | Weighted complex L2 error, including phase. Small-grid aliasing intentionally visible. |
| Harmonic oscillator time convergence | Ground state $\pi^{-1/4} \exp(-x^2/2) \exp(-it/2)$, $V = x^2/2$, $n = 512$, $L = 20$, $t = 2$; $dt$ halved from .2 to .0125 | Weighted complex L2 error. Strang split should converge as $dt^2$. |
| Free 2D packet, $32^2$ to $256^2$ | Cartesian product of the independent infinite-line Gaussians, $L_x = L_y = 24$, $t = 1$ | Weighted complex L2 error. Finite periodic domain is chosen to make images negligible for fine grids in this case. |
| 1D box eigenpairs | First 3 energies $(j\pi)^2/2$; independent discrete stencil $2\sin^2\big(j\pi/(2(n+1))\big)/dx^2$ | Maximum relative energy error versus continuum; separately record error versus the exact discretized problem and orthonormality. |
| 2D rectangular box eigenpairs | First 6 sorted sums of two 1D box energies, $L_x = 3$, $L_y = 2$; 2D API treats the periodic seam as a Dirichlet wall, so $n$ intervals on each axis | Maximum relative energy error versus continuum; separate stencil error and orthonormality. At coarse $n$ the order of close levels can change. |
| Rectangular barrier | Analytic transmission for $V_0 = 1$, width $a = 1.3$, $E$ below/equal/above threshold. $T = 1/\big(1 + \sin^2(k'a)/[4E(E-1)]\big)$ for $E > 1$, replace $\sin$ with $\sinh$ and denominator by $4E(1-E)$ for $E < 1$; limiting $T = 1/(1 + a^2/2)$ at $E = 1$. | Max absolute transmission error of general piecewise solver; flux conservation $T + R = 1$. |
| Square Bragg pulse | Independent exact matrix exponential of a time-independent odd-momentum ladder, $m = -63, -61, \dots, 63$, diagonal $(m + 0.13)^2$, nearest-neighbour coupling 2, initial $m = -1$, duration 0.8, reference $P(+1) = 0.88335341101115$. Verified truncation at ±23 and ±47. | Absolute transfer probability error; total probability conservation. Requested step is an upper bound, solver may enforce smaller stability step. |

Reproduce the Bragg reference with independent SciPy (not QMKit):

```python
import numpy as np
from scipy.linalg import expm
for edge in (23, 47, 63):
    m=np.arange(-edge,edge+1,2)
    H=np.diag((m+.13)**2)+2*(np.eye(len(m),k=1)+np.eye(len(m),k=-1))
    v=expm(-.8j*H)[:, list(m).index(-1)]
    print(edge, abs(v[list(m).index(1)])**2)
```

Numerical sanity checks in report.py verify coverage, consistency of cases, finite values, probability/orthonormality errors and expected 2nd/4th-order slopes in selected asymptotic intervals. They use loose fine-grid bounds and exact stencil comparison to distinguish physical discretization from numerical solver error. They do **not** enforce timing thresholds or establish correctness for arbitrary geometry, gauge fields, interactions, or all QMKit API functions. Raw JSON includes every sample and environment metadata. In addition to these benchmarks, full existing tests remain the release gate.

## Initial run

See [RESULTS.md](RESULTS.md) for all measured rows, numerical and timing interpretation, and exact runtime metadata. Raw samples are in `results/`. Measured on a cloud x86-64 CPU, not mobile hardware. Rust 1.85.1 (the pinned version; release profile) built both actual artifacts. On the initial cloud host the Python package was imported from a disposable directory containing the unchanged wrapper and `cargo build --release --locked --features pyo3/extension-module` shared library (the host Python's reported libpython link path was not present); maturin remains the recommended normal installation path. The Rust core and WASM use the same QMKit operations. Browser WASM performance may differ from Node; no browser/GPU timings are included. Hardware GPU, Julia and Wolfram are not measured. Future work: larger hard-wall/evolution domains, smooth vs discontinuous potentials, true stepper reuse, memory/allocations, native Rust kernel-only timing, real browser/WebGPU, Julia/Wolfram, multi-threaded CPU profiling and operation-level batching. The initial numbers are only the measured cases and profile; do not extrapolate a universal ranking or research-accuracy guarantee.
