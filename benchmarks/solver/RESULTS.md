# Solver benchmark: measured results

Exact library source: 01f56a44391891e4a634dd795870a2b20a2b3c97

All supplied tracks passed the numerical sanity checks in report.py; this is not full QMKit test coverage.

## Environment

- qmkit: 3.12.16; Linux-6.18.64-x86_64-with-glibc2.41; AMD EPYC 9V74 80-Core Processor; affinity [2]; warmups 5; repeats 9; numpy 2.3.5.
- qmkit.js: v24.24.0; linux 6.18.64 x64; AMD EPYC 9V74 80-Core Processor; affinity 2; warmups 5; repeats 9; numpy n/a.
- qmkit_rs: 3.12.16; Linux-6.18.64-x86_64-with-glibc2.41; AMD EPYC 9V74 80-Core Processor; affinity [2]; warmups 5; repeats 9; numpy 2.3.5.
- wasm: v24.24.0; linux 6.18.64 x64; AMD EPYC 9V74 80-Core Processor; affinity 2; warmups 5; repeats 9; numpy n/a.

## Matched median wall times and errors

Each entry is median milliseconds / error against the independent reference. Compare errors only within the same case and row. See README for definitions.

| Case | Parameters | qmkit | qmkit.js | qmkit_rs | wasm |
|---|---|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | 1.63 / 0.346 | 0.565 / 0.346 | 0.104 / 0.346 | 0.309 / 0.346 |
| free1d | n=128, dt=0.01, steps=100 | 1.96 / 1.65e-10 | 1.04 / 1.65e-10 | 0.166 / 1.65e-10 | 0.52 / 1.65e-10 |
| free1d | n=256, dt=0.01, steps=100 | 2.87 / 6.5e-15 | 2.08 / 1.54e-14 | 0.281 / 1.18e-14 | 1.05 / 9.36e-15 |
| free1d | n=512, dt=0.01, steps=100 | 2.57 / 9.34e-15 | 4.54 / 1.68e-14 | 0.584 / 9.23e-15 | 1.89 / 1.04e-14 |
| free1d | n=1024, dt=0.01, steps=100 | 3.45 / 9.45e-15 | 9.74 / 1.68e-14 | 1.17 / 1.31e-14 | 4.39 / 9.44e-15 |
| harmonic1d_time | n=512, dt=0.2, steps=10 | 0.217 / 0.00363 | 0.425 / 0.00363 | 0.205 / 0.00363 | 0.448 / 0.00363 |
| harmonic1d_time | n=512, dt=0.1, steps=20 | 0.567 / 0.000906 | 0.913 / 0.000906 | 0.241 / 0.000906 | 0.611 / 0.000906 |
| harmonic1d_time | n=512, dt=0.05, steps=40 | 0.745 / 0.000226 | 1.8 / 0.000226 | 0.321 / 0.000226 | 0.949 / 0.000226 |
| harmonic1d_time | n=512, dt=0.025, steps=80 | 1.99 / 5.66e-05 | 3.97 / 5.66e-05 | 0.498 / 5.66e-05 | 1.63 / 5.66e-05 |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | 5.07 / 1.41e-05 | 7.21 / 1.41e-05 | 0.827 / 1.41e-05 | 3.15 / 1.41e-05 |
| free2d | n=32, dt=0.025, steps=40 | 3.26 / 0.0399 | 2.23 / 0.0399 | 0.511 / 0.0399 | 1.54 / 0.0399 |
| free2d | n=64, dt=0.025, steps=40 | 6.87 / 2.64e-10 | 9.92 / 2.64e-10 | 2.18 / 2.64e-10 | 8.92 / 2.64e-10 |
| free2d | n=128, dt=0.025, steps=40 | 23.9 / 1.04e-14 | 47.1 / 8.57e-15 | 10.6 / 1.13e-14 | 39.8 / 1.07e-14 |
| free2d | n=256, dt=0.025, steps=40 | 122 / 1.16e-14 | 194 / 1.15e-14 | 76.4 / 1.45e-14 | 169 / 1.23e-14 |
| eigen1d_box | n=63, count=3 | 0.326 / 0.00181 | 0.292 / 0.00181 | 0.0898 / 0.00181 | 0.124 / 0.00181 |
| eigen1d_box | n=127, count=3 | 1.49 / 0.000452 | 0.397 / 0.000452 | 0.21 / 0.000452 | 0.204 / 0.000452 |
| eigen1d_box | n=255, count=3 | 8.61 / 0.000113 | 0.74 / 0.000113 | 0.459 / 0.000113 | 0.296 / 0.000113 |
| eigen1d_box | n=511, count=3 | 38.4 / 2.82e-05 | 1.58 / 2.82e-05 | 0.786 / 2.82e-05 | 0.612 / 2.82e-05 |
| eigen1d_box | n=1023, count=3 | 280 / 7.06e-06 | 2.96 / 7.06e-06 | 1.57 / 7.06e-06 | 1.26 / 7.06e-06 |
| eigen2d_box | n=12, count=6 | 2.14 / 0.0651 | 6.81 / 0.0651 | 3.14 / 0.0651 | 5.83 / 0.0651 |
| eigen2d_box | n=24, count=6 | 18.8 / 0.0105 | 28.8 / 0.0105 | 4.56 / 0.0105 | 7.99 / 0.0105 |
| eigen2d_box | n=48, count=6 | 56.6 / 0.00264 | 44.2 / 0.00264 | 15.5 / 0.00264 | 21.8 / 0.00264 |
| eigen2d_box | n=72, count=6 | 118 / 0.00117 | 141 / 0.00117 | 38.1 / 0.00117 | 57.6 / 0.00117 |
| rectangular_barrier | energies=120, height=1, width=1.3 | 0.66 / 1.11e-16 | 0.252 / 1.11e-16 | 2.65 / 1.67e-16 | 2.17 / 1.67e-16 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | 2.99 / 1.28e-06 | 1.09 / 1.28e-06 | 0.0741 / 1.28e-06 | 0.0728 / 1.28e-06 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | 5.11 / 7.86e-08 | 0.127 / 7.86e-08 | 0.0825 / 7.86e-08 | 0.0823 / 7.86e-08 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | 8.89 / 4.89e-09 | 0.199 / 4.89e-09 | 0.104 / 4.89e-09 | 0.0539 / 4.89e-09 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | 15.9 / 3.05e-10 | 0.353 / 3.05e-10 | 0.131 / 3.05e-10 | 0.093 / 3.05e-10 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | 26.3 / 1.9e-11 | 0.402 / 1.9e-11 | 0.184 / 1.9e-11 | 0.204 / 1.9e-11 |

## Worst invariant and stencil residual

| Track | Max probability/norm/orthonormality error across all cases | Max relative eigensolver error vs discrete stencil |
|---|---:|---:|
| qmkit | 6.8e-08 | 2.08e-11 |
| qmkit.js | 6.8e-08 | 7.62e-12 |
| qmkit_rs | 6.8e-08 | 7.62e-12 |
| wasm | 6.8e-08 | 7.62e-12 |

All runs are local wall-clock API timings; they include constructor/step or solve and wrapper data copies. They exclude input preparation and reference calculations. Timing comparisons are illustrative, not release gates.

## Interpretation of this run

- **Native Rust helped substantially** for the measured large 1D free packet (1.17 vs 3.45 ms NumPy), 72² box eigenstates (38.1 vs 118 ms NumPy), and the finest square Bragg step (0.184 vs 26.3 ms NumPy). The latter also has substantial Python loop overhead. On the 1023-point 1D eigenproblem, native Rust was about 179× faster than NumPy, but this is primarily an algorithm difference: NumPy forms and diagonalizes the dense matrix; the other solvers specialize in the lowest eigenpairs. Do not attribute this to language alone.
- **For web use**, Node WASM versus direct JS was about 2.22× faster for 1024-point free propagation, 2.29× for the fine harmonic time step, 2.36× for 1023-point box eigenstates and 2.44× for 72² eigenstates. At 256² free propagation it was only 1.15× (169 vs 194 ms), with overlapping run-to-run ranges. The tiny 120-solve barrier workload favored JS (0.252 vs 2.17 ms WASM, very noisy individual WASM samples); marshaling/host overhead is a candidate explanation, not isolated by this benchmark. No blanket backend replacement recommendation.
- **Accuracy:** at fine grid all tracks reached roughly 1e-14 weighted complex L2 error on the free packets; harmonic and 1D/2D box continuum errors converged at second order in the selected intervals. Bragg transfer probability error fell by about 16× per halving of the requested step (fourth order), reaching about 1.9e-11, with no material inter-track accuracy difference. The 2D box's finest tested continuum error is still 0.117%, despite code-vs-stencil discrepancy at ~1e-11: grid resolution, not floating point, dominates. The worst advertised invariant deviation (6.8e-8) occurs at the intentionally coarse 32² Gaussian grid, and includes sampling/normalization error of the continuum initial state, not simply dynamical conservation drift.
- **Limits:** timings include public API object construction and copying, do not include graphics or end-to-end frame time, and show real noise even with pinned CPU and warm-up. Report medians, not best cases; raw samples retain the variation. Measure sustained repeated step calls, actual browser WASM/JS and WebGPU on Apple hardware before production renderer decisions. No Julia, Wolfram, native Metal, or hardware GPU measurements have been made. Use runtime/accuracy tolerances and matched grids, not a universal speedup factor.

## A second run, on another machine

The merge review ran the same scripts again on 24 December 2026, on another virtual x86-64 machine with other work beside it (Node 22, five runs, two warm-ups, no fixed CPU), with the library as it then was. Every error came out as in the table above, to the digits shown. The tests of the scripts passed, and SciPy gave the Bragg reference again.

The times differ, and with them what they suggest:

- **What held:** native Rust was fastest on every free packet and harmonic step, and NumPy slowest by about 150 times on the 1023-point eigenproblem. WASM took half the time of JS for the 1024-point packet, the fine harmonic step and the 72² eigenproblem.
- **What did not:** at 256² the free packet took WASM slightly longer than JS (109 against 101 ms), and the 120 barriers took WASM half as long as JS instead of nine times as long. Treat those two rows as undecided.
- In the JS column the two coarsest Bragg steps are the slowest, most likely because they come first and the code is still being compiled. Compare only the later ones.
