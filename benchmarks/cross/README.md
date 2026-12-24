# Cross-language QMKit benchmark

Times the same public-API work in every implementation that can run on the machine: the Python track, JavaScript, native Rust, WebAssembly, Rust-backed Python, Julia, and Wolfram. It also times the quantum-fluid workloads that sit on that API, the JavaScript-only quantum-scars stadium, and 2D steps on WebGPU where a device is present.

Wolfram runs where there is a `wolframscript` with a licence, and is left out otherwise.

## What is timed

Input preparation is outside the clock, except where a public call builds its own solver, as in [`../solver`](../solver/README.md). Each case warms up, then records repeated wall times. The report keeps the median, the minimum, the maximum and the spread.

| Case | What one timed call does |
|---|---|
| `free1d`, `harmonic1d_time`, `free2d` | split-step evolution against a closed-form packet |
| `eigen1d_box`, `eigen2d_box` | lowest eigenpairs of a box |
| `rectangular_barrier` | 120 piecewise transmissions |
| `bragg_square` | one square Bragg pulse |
| `fluid_evolve` | construct the stepper, then 80 Gross–Pitaevskii steps of a 48-vortex fluid |
| `fluid_spectra` | energy spectra of that evolved fluid |
| `scars_*` | 500 states of the stadium or the circle, JavaScript only |
| `gpu_free2d` | the same 2D packet on JavaScript, WASM and WebGPU |

Python pins BLAS to one thread. Julia pins both BLAS and FFTW to one thread. Wolfram is asked for one thread by its own option and by the environment. Compare only runs from the same machine and the same repeat policy. A skipped optional track is left out of that run's report.

## Reproduce

```sh
# Python track
python3 -m pip install numpy

# Rust tracks
(cd rust && cargo build --release --locked --target wasm32-unknown-unknown -p qmkit-wasm)
(cd benchmarks/cross/native && cargo build --release --locked)
python3 -m venv .venv && .venv/bin/pip install numpy maturin
(cd rust/qmkit-py && ../../.venv/bin/maturin develop --release --locked)

# Julia
julia --project=julia -e 'using Pkg; Pkg.instantiate()'

# WebGPU in Node, optional
npm install --prefix /tmp/qmkit-gpu webgpu
export WEBGPU_MODULE=/tmp/qmkit-gpu/node_modules/webgpu/index.js

QMKIT_RS_PYTHON=$PWD/.venv/bin/python benchmarks/cross/run.sh 5 2
```

Raw JSON and the merged tables go to `benchmarks/cross/results/`. Those there are from a virtual machine; [`results/m5-max/`](results/m5-max/RESULTS.md) has a run on an Apple M5 Max with macOS 27. The existing solver harness in [`../solver`](../solver/README.md) remains the accuracy-focused 29-case suite; this one adds Julia, native Rust, fluid, scars and GPU.
