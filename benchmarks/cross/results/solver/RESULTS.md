# Solver benchmark: measured results

Exact library source: 111adaf862303fba1113de0372cbce7c32cbce42

All supplied tracks passed the numerical sanity checks in report.py; this is not full QMKit test coverage.

## Environment

- qmkit: 3.14.8; macOS-26.6.2-arm64-arm-64bit-Mach-O; arm; affinity None; warmups 2; repeats 5; numpy 2.5.5.
- qmkit.js: v24.22.1; darwin 25.6.0 arm64; Apple M5 Pro (Virtual); affinity None; warmups 2; repeats 5; numpy n/a.
- qmkit_rs: 3.14.8; macOS-26.6.2-arm64-arm-64bit-Mach-O; arm; affinity None; warmups 2; repeats 5; numpy 2.5.5.
- wasm: v24.22.1; darwin 25.6.0 arm64; Apple M5 Pro (Virtual); affinity None; warmups 2; repeats 5; numpy n/a.

## Matched median wall times and errors

Each entry is median milliseconds / error against the independent reference. Compare errors only within the same case and row. See README for definitions.

| Case | Parameters | qmkit | qmkit.js | qmkit_rs | wasm |
|---|---|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | 0.504 / 0.346 | 0.213 / 0.346 | 0.0475 / 0.346 | 0.268 / 0.346 |
| free1d | n=128, dt=0.01, steps=100 | 0.532 / 1.65e-10 | 0.335 / 1.65e-10 | 0.0773 / 1.65e-10 | 0.201 / 1.65e-10 |
| free1d | n=256, dt=0.01, steps=100 | 0.633 / 7.01e-15 | 0.558 / 1.56e-14 | 0.144 / 8.5e-15 | 0.327 / 9.36e-15 |
| free1d | n=512, dt=0.01, steps=100 | 0.84 / 1.03e-14 | 1.13 / 1.68e-14 | 0.292 / 1.22e-14 | 0.638 / 1.04e-14 |
| free1d | n=1024, dt=0.01, steps=100 | 1.27 / 9.93e-15 | 2.43 / 1.66e-14 | 0.612 / 8.44e-15 | 1.36 / 9.44e-15 |
| harmonic1d_time | n=512, dt=0.2, steps=10 | 0.101 / 0.00363 | 0.126 / 0.00363 | 0.067 / 0.00363 | 0.132 / 0.00363 |
| harmonic1d_time | n=512, dt=0.1, steps=20 | 0.173 / 0.000906 | 0.234 / 0.000906 | 0.0917 / 0.000906 | 0.185 / 0.000906 |
| harmonic1d_time | n=512, dt=0.05, steps=40 | 0.352 / 0.000226 | 0.454 / 0.000226 | 0.142 / 0.000226 | 0.291 / 0.000226 |
| harmonic1d_time | n=512, dt=0.025, steps=80 | 0.674 / 5.66e-05 | 0.892 / 5.66e-05 | 0.243 / 5.66e-05 | 0.507 / 5.66e-05 |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | 1.24 / 1.41e-05 | 1.78 / 1.41e-05 | 0.444 / 1.41e-05 | 0.927 / 1.41e-05 |
| free2d | n=32, dt=0.025, steps=40 | 0.774 / 0.0399 | 0.584 / 0.0399 | 0.22 / 0.0399 | 0.602 / 0.0399 |
| free2d | n=64, dt=0.025, steps=40 | 1.64 / 2.64e-10 | 2.32 / 2.64e-10 | 1.16 / 2.64e-10 | 2.53 / 2.64e-10 |
| free2d | n=128, dt=0.025, steps=40 | 6.76 / 1.05e-14 | 12.3 / 8.51e-15 | 5.2 / 1.09e-14 | 10.3 / 1.07e-14 |
| free2d | n=256, dt=0.025, steps=40 | 30.5 / 1.19e-14 | 55.3 / 1.14e-14 | 22.9 / 1.23e-14 | 47.3 / 1.23e-14 |
| eigen1d_box | n=63, count=3 | 0.169 / 0.00181 | 0.113 / 0.00181 | 0.055 / 0.00181 | 0.0978 / 0.00181 |
| eigen1d_box | n=127, count=3 | 0.62 / 0.000452 | 0.195 / 0.000452 | 0.107 / 0.000452 | 0.198 / 0.000452 |
| eigen1d_box | n=255, count=3 | 2.41 / 0.000113 | 0.306 / 0.000113 | 0.215 / 0.000113 | 0.223 / 0.000113 |
| eigen1d_box | n=511, count=3 | 11.3 / 2.82e-05 | 0.59 / 2.82e-05 | 0.436 / 2.82e-05 | 0.444 / 2.82e-05 |
| eigen1d_box | n=1023, count=3 | 60.8 / 7.06e-06 | 1.25 / 7.06e-06 | 0.892 / 7.06e-06 | 0.919 / 7.06e-06 |
| eigen2d_box | n=12, count=6 | 0.786 / 0.0651 | 2.09 / 0.0651 | 0.921 / 0.0651 | 2.61 / 0.0651 |
| eigen2d_box | n=24, count=6 | 5.21 / 0.0105 | 3.38 / 0.0105 | 1.47 / 0.0105 | 3.22 / 0.0105 |
| eigen2d_box | n=48, count=6 | 16.8 / 0.00264 | 12.6 / 0.00264 | 5.16 / 0.00264 | 7.49 / 0.00264 |
| eigen2d_box | n=72, count=6 | 35.2 / 0.00117 | 36.3 / 0.00117 | 14.5 / 0.00117 | 18.5 / 0.00117 |
| rectangular_barrier | energies=120, height=1, width=1.3 | 0.203 / 2.22e-16 | 0.166 / 1.11e-16 | 0.581 / 1.67e-16 | 0.131 / 1.67e-16 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | 0.657 / 1.28e-06 | 0.107 / 1.28e-06 | 0.02 / 1.28e-06 | 0.0288 / 1.28e-06 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | 1.11 / 7.86e-08 | 0.109 / 7.86e-08 | 0.0217 / 7.86e-08 | 0.0403 / 7.86e-08 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | 1.96 / 4.89e-09 | 0.0608 / 4.89e-09 | 0.0271 / 4.89e-09 | 0.0668 / 4.89e-09 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | 3.57 / 3.05e-10 | 0.11 / 3.05e-10 | 0.0354 / 3.05e-10 | 0.12 / 3.05e-10 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | 6.19 / 1.9e-11 | 0.197 / 1.9e-11 | 0.0514 / 1.9e-11 | 0.204 / 1.9e-11 |

## Worst invariant and stencil residual

| Track | Max probability/norm/orthonormality error across all cases | Max relative eigensolver error vs discrete stencil |
|---|---:|---:|
| qmkit | 6.8e-08 | 4.6e-11 |
| qmkit.js | 6.8e-08 | 7.62e-12 |
| qmkit_rs | 6.8e-08 | 7.62e-12 |
| wasm | 6.8e-08 | 7.62e-12 |

All runs are local wall-clock API timings; they include constructor/step or solve and wrapper data copies. They exclude input preparation and reference calculations. Timing comparisons are illustrative, not release gates.
