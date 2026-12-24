# Cross-language QMKit benchmark

Each time is the median of repeated public-API calls after warm-up, in milliseconds.

## Environment of each track

- `qmkit`: runtime=3.14.7; numpy=2.5.5; platform=macOS-27.3-arm64-arm-64bit-Mach-O; cpu=arm; warmups=5; repeats=15
- `qmkit.js`: runtime=v22.23.1; platform=darwin 27.3.0 arm64; cpu=Apple M5 Max; warmups=5; repeats=15
- `wasm`: runtime=v22.23.1; platform=darwin 27.3.0 arm64; cpu=Apple M5 Max; warmups=5; repeats=15
- `qmkit-core`: runtime=rustc; warmups=5; repeats=15
- `qmkit_rs`: runtime=3.14.7; numpy=2.5.5; platform=macOS-27.3-arm64-arm-64bit-Mach-O; cpu=arm; warmups=5; repeats=15
- `julia`: runtime=1.13.4; platform=Darwin arm64-apple-darwin27.2.0; cpu=apple-m1; warmups=5; repeats=15
- `gpu`: warmups=5; repeats=15
- `scars.js`: warmups=5; repeats=15

## Median wall times

| Case | Parameters | qmkit | qmkit.js | wasm | qmkit-core | qmkit_rs | julia |
|---|---|---:|---:|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | 0.414 | 0.114 | 0.18 | 0.0367 | 0.0465 | 0.037 |
| free1d | n=128, dt=0.01, steps=100 | 0.477 | 0.253 | 0.164 | 0.122 | 0.0765 | 0.0721 |
| free1d | n=256, dt=0.01, steps=100 | 0.558 | 0.557 | 0.343 | 0.253 | 0.146 | 0.122 |
| free1d | n=512, dt=0.01, steps=100 | 0.757 | 1.15 | 0.63 | 0.324 | 0.294 | 0.247 |
| free1d | n=1024, dt=0.01, steps=100 | 1.18 | 2.48 | 1.37 | 0.691 | 0.604 | 0.507 |
| harmonic1d_time | n=512, dt=0.2, steps=10 | 0.0908 | 0.128 | 0.144 | 0.0406 | 0.0669 | 0.0378 |
| harmonic1d_time | n=512, dt=0.1, steps=20 | 0.166 | 0.24 | 0.197 | 0.0719 | 0.0924 | 0.0633 |
| harmonic1d_time | n=512, dt=0.05, steps=40 | 0.314 | 0.465 | 0.303 | 0.136 | 0.143 | 0.108 |
| harmonic1d_time | n=512, dt=0.025, steps=80 | 0.617 | 0.918 | 0.517 | 0.263 | 0.244 | 0.201 |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | 1.2 | 1.85 | 0.949 | 0.516 | 0.449 | 0.383 |
| free2d | n=32, dt=0.025, steps=40 | 0.751 | 0.587 | 0.459 | 0.232 | 0.219 | 0.148 |
| free2d | n=64, dt=0.025, steps=40 | 1.62 | 2.36 | 2.57 | 1.21 | 1.18 | 0.769 |
| free2d | n=128, dt=0.025, steps=40 | 6.65 | 12.3 | 10.3 | 4.87 | 5.24 | 6.58 |
| free2d | n=256, dt=0.025, steps=40 | 30.7 | 55.7 | 47.6 | 21.6 | 23 | 38.7 |
| eigen1d_box | n=63, count=3 | 0.176 | 0.142 | 0.0967 | 0.0492 | 0.056 | 0.0204 |
| eigen1d_box | n=127, count=3 | 0.662 | 0.172 | 0.11 | 0.101 | 0.108 | 0.0446 |
| eigen1d_box | n=255, count=3 | 2.6 | 0.281 | 0.226 | 0.211 | 0.216 | 0.137 |
| eigen1d_box | n=511, count=3 | 12 | 0.549 | 0.461 | 0.432 | 0.441 | 0.321 |
| eigen1d_box | n=1023, count=3 | 63.2 | 1.16 | 0.944 | 0.903 | 0.91 | 0.555 |
| eigen2d_box | n=12, count=6 | 0.797 | 1.95 | 3.41 | 0.901 | 0.944 | 3.41 |
| eigen2d_box | n=24, count=6 | 5.26 | 3.43 | 3.91 | 1.47 | 1.52 | 1.86 |
| eigen2d_box | n=48, count=6 | 17.1 | 12.9 | 8.17 | 5.12 | 5.22 | 7.38 |
| eigen2d_box | n=72, count=6 | 35.4 | 38.1 | 19 | 14.5 | 14.6 | 19.8 |
| rectangular_barrier | energies=120, height=1, width=1.3 | 0.203 | 0.177 | 0.086 | 0.0121 | 0.615 | 0.0258 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | 0.68 | 0.294 | 0.025 | 0.00437 | 0.0187 | 0.0486 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | 1.15 | 0.0709 | 0.0378 | 0.00679 | 0.022 | 0.09 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | 2.05 | 0.0636 | 0.0644 | 0.0119 | 0.0274 | 0.175 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | 3.69 | 0.0673 | 0.0403 | 0.0213 | 0.0358 | 0.367 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | 6.22 | 0.111 | 0.0678 | 0.0374 | 0.0518 | 0.728 |
| fluid_evolve | n=128, dt=0.25, steps=80 | 34 | 28.5 | 24.4 | 14.7 | 15.2 | 22 |
| fluid_spectra | n=128 | 1.09 | 1.51 | 6.2 | 0.658 | 0.675 | 0.878 |
| fluid_evolve | n=256, dt=0.25, steps=80 | 144 | 125 | 111 | 65.2 | 64.8 | 113 |
| fluid_spectra | n=256 | 4.66 | 6.7 | 25.8 | 2.78 | 2.92 | 5.45 |

## Speedup against the Python track

| Case | Parameters | qmkit | qmkit.js | wasm | qmkit-core | qmkit_rs | julia |
|---|---|---:|---:|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | 1.00× | 3.64× | 2.29× | 11.28× | 8.90× | 11.21× |
| free1d | n=128, dt=0.01, steps=100 | 1.00× | 1.88× | 2.90× | 3.91× | 6.23× | 6.61× |
| free1d | n=256, dt=0.01, steps=100 | 1.00× | 1.00× | 1.63× | 2.20× | 3.84× | 4.58× |
| free1d | n=512, dt=0.01, steps=100 | 1.00× | 0.66× | 1.20× | 2.34× | 2.57× | 3.06× |
| free1d | n=1024, dt=0.01, steps=100 | 1.00× | 0.48× | 0.87× | 1.71× | 1.96× | 2.33× |
| harmonic1d_time | n=512, dt=0.2, steps=10 | 1.00× | 0.71× | 0.63× | 2.24× | 1.36× | 2.40× |
| harmonic1d_time | n=512, dt=0.1, steps=20 | 1.00× | 0.69× | 0.84× | 2.31× | 1.80× | 2.63× |
| harmonic1d_time | n=512, dt=0.05, steps=40 | 1.00× | 0.67× | 1.04× | 2.31× | 2.19× | 2.90× |
| harmonic1d_time | n=512, dt=0.025, steps=80 | 1.00× | 0.67× | 1.19× | 2.34× | 2.52× | 3.07× |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | 1.00× | 0.65× | 1.27× | 2.33× | 2.68× | 3.14× |
| free2d | n=32, dt=0.025, steps=40 | 1.00× | 1.28× | 1.64× | 3.24× | 3.44× | 5.09× |
| free2d | n=64, dt=0.025, steps=40 | 1.00× | 0.69× | 0.63× | 1.34× | 1.37× | 2.11× |
| free2d | n=128, dt=0.025, steps=40 | 1.00× | 0.54× | 0.64× | 1.37× | 1.27× | 1.01× |
| free2d | n=256, dt=0.025, steps=40 | 1.00× | 0.55× | 0.64× | 1.42× | 1.33× | 0.79× |
| eigen1d_box | n=63, count=3 | 1.00× | 1.24× | 1.82× | 3.58× | 3.14× | 8.64× |
| eigen1d_box | n=127, count=3 | 1.00× | 3.84× | 5.99× | 6.52× | 6.14× | 14.82× |
| eigen1d_box | n=255, count=3 | 1.00× | 9.24× | 11.50× | 12.32× | 12.04× | 18.96× |
| eigen1d_box | n=511, count=3 | 1.00× | 21.88× | 26.07× | 27.83× | 27.24× | 37.36× |
| eigen1d_box | n=1023, count=3 | 1.00× | 54.58× | 66.94× | 69.97× | 69.47× | 113.86× |
| eigen2d_box | n=12, count=6 | 1.00× | 0.41× | 0.23× | 0.88× | 0.84× | 0.23× |
| eigen2d_box | n=24, count=6 | 1.00× | 1.53× | 1.35× | 3.58× | 3.46× | 2.82× |
| eigen2d_box | n=48, count=6 | 1.00× | 1.32× | 2.09× | 3.33× | 3.27× | 2.31× |
| eigen2d_box | n=72, count=6 | 1.00× | 0.93× | 1.87× | 2.44× | 2.42× | 1.79× |
| rectangular_barrier | energies=120, height=1, width=1.3 | 1.00× | 1.15× | 2.36× | 16.81× | 0.33× | 7.86× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | 1.00× | 2.31× | 27.25× | 155.47× | 36.36× | 13.99× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | 1.00× | 16.27× | 30.48× | 169.80× | 52.42× | 12.81× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | 1.00× | 32.18× | 31.76× | 171.70× | 74.63× | 11.69× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | 1.00× | 54.80× | 91.57× | 173.29× | 102.97× | 10.06× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | 1.00× | 55.91× | 91.66× | 166.18× | 120.06× | 8.54× |
| fluid_evolve | n=128, dt=0.25, steps=80 | 1.00× | 1.19× | 1.39× | 2.31× | 2.24× | 1.54× |
| fluid_spectra | n=128 | 1.00× | 0.72× | 0.18× | 1.65× | 1.61× | 1.24× |
| fluid_evolve | n=256, dt=0.25, steps=80 | 1.00× | 1.15× | 1.30× | 2.21× | 2.22× | 1.27× |
| fluid_spectra | n=256 | 1.00× | 0.70× | 0.18× | 1.68× | 1.59× | 0.86× |

## Agreement of check values

Largest absolute difference of each check field against the first library track.

| Case | Parameters | Field | qmkit.js | wasm | qmkit-core | qmkit_rs | julia |
|---|---|---|---:|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | l2 | 9.44e-16 | 1.94e-15 | 1.05e-15 | 1.11e-15 | 3.89e-16 |
| free1d | n=64, dt=0.01, steps=100 | norm | 1.62e-14 | 1.27e-14 | 6e-15 | 6.22e-15 | 6.66e-16 |
| free1d | n=128, dt=0.01, steps=100 | l2 | 2.52e-17 | 2.7e-16 | 5.52e-17 | 4.77e-17 | 2.36e-17 |
| free1d | n=128, dt=0.01, steps=100 | norm | 1.35e-14 | 8.88e-16 | 1.11e-15 | 8.88e-16 | 1.02e-14 |
| free1d | n=256, dt=0.01, steps=100 | l2 | 8.68e-15 | 2.63e-15 | 1.53e-15 | 1.49e-15 | 2.1e-15 |
| free1d | n=256, dt=0.01, steps=100 | norm | 3.55e-15 | 2.22e-15 | 2.22e-15 | 2e-15 | 5.11e-15 |
| free1d | n=512, dt=0.01, steps=100 | l2 | 6.07e-15 | 3.29e-16 | 1.77e-15 | 1.87e-15 | 2.39e-15 |
| free1d | n=512, dt=0.01, steps=100 | norm | 8.66e-15 | 5.55e-15 | 8.88e-16 | 8.88e-16 | 2e-15 |
| free1d | n=1024, dt=0.01, steps=100 | l2 | 6.75e-15 | 7.45e-16 | 1.49e-15 | 1.48e-15 | 2.27e-15 |
| free1d | n=1024, dt=0.01, steps=100 | norm | 1.29e-14 | 1.2e-14 | 9.1e-15 | 8.22e-15 | 6.44e-15 |
| harmonic1d_time | n=512, dt=0.2, steps=10 | l2 | 6.81e-17 | 5.85e-17 | 1.52e-17 | 1.69e-17 | 4.08e-17 |
| harmonic1d_time | n=512, dt=0.2, steps=10 | norm | 8.88e-16 | 6.66e-16 | 0 | 0 | 8.88e-16 |
| harmonic1d_time | n=512, dt=0.1, steps=20 | l2 | 7.44e-17 | 4.25e-16 | 1.97e-16 | 1.96e-16 | 8.24e-17 |
| harmonic1d_time | n=512, dt=0.1, steps=20 | norm | 1.89e-15 | 1.55e-15 | 1.33e-15 | 6.66e-16 | 1.89e-15 |
| harmonic1d_time | n=512, dt=0.05, steps=40 | l2 | 5.8e-18 | 5.52e-16 | 4.26e-16 | 4.26e-16 | 2.36e-16 |
| harmonic1d_time | n=512, dt=0.05, steps=40 | norm | 4.22e-15 | 2.66e-15 | 1.78e-15 | 1.78e-15 | 4.44e-15 |
| harmonic1d_time | n=512, dt=0.025, steps=80 | l2 | 8.66e-17 | 1.26e-15 | 1.01e-15 | 1.01e-15 | 3.03e-17 |
| harmonic1d_time | n=512, dt=0.025, steps=80 | norm | 8.99e-15 | 6e-15 | 4.88e-15 | 4.88e-15 | 8.88e-15 |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | l2 | 3.45e-16 | 2.67e-15 | 1.96e-15 | 1.96e-15 | 1.21e-15 |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | norm | 1.78e-14 | 8.88e-15 | 7.22e-15 | 7.66e-15 | 1.51e-14 |
| free2d | n=32, dt=0.025, steps=40 | l2 | 5.55e-17 | 6.94e-17 | 6.25e-16 | 6.38e-16 | 2.08e-16 |
| free2d | n=32, dt=0.025, steps=40 | norm | 1.55e-15 | 3.11e-15 | 6.88e-15 | 6.66e-15 | 2.44e-15 |
| free2d | n=64, dt=0.025, steps=40 | l2 | 5.39e-17 | 8.77e-17 | 1.05e-18 | 1.42e-17 | 3.7e-18 |
| free2d | n=64, dt=0.025, steps=40 | norm | 1.29e-14 | 9.1e-15 | 5.77e-15 | 2.44e-15 | 4.88e-15 |
| free2d | n=128, dt=0.025, steps=40 | l2 | 1.94e-15 | 2.34e-16 | 4.73e-16 | 3.91e-16 | 1.5e-15 |
| free2d | n=128, dt=0.025, steps=40 | norm | 1.73e-14 | 9.99e-15 | 7.55e-15 | 6.66e-16 | 3.33e-15 |
| free2d | n=256, dt=0.025, steps=40 | l2 | 5.5e-16 | 3.7e-16 | 4.41e-16 | 3.16e-16 | 9.22e-16 |
| free2d | n=256, dt=0.025, steps=40 | norm | 1.18e-14 | 1.13e-14 | 6.22e-15 | 8.88e-16 | 6.66e-16 |
| eigen1d_box | n=63, count=3 | energy0 | 4.13e-13 | 4.13e-13 | 4.13e-13 | 4.13e-13 | 1.19e-12 |
| eigen1d_box | n=63, count=3 | rel | 4.44e-16 | 4.44e-16 | 4.44e-16 | 4.44e-16 | 5.11e-15 |
| eigen1d_box | n=127, count=3 | energy0 | 2.4e-12 | 2.4e-12 | 2.4e-12 | 2.4e-12 | 2.68e-12 |
| eigen1d_box | n=127, count=3 | rel | 6.61e-14 | 6.61e-14 | 6.61e-14 | 6.61e-14 | 3.64e-14 |
| eigen1d_box | n=255, count=3 | energy0 | 1.27e-11 | 1.27e-11 | 1.27e-11 | 1.27e-11 | 1.81e-11 |
| eigen1d_box | n=255, count=3 | rel | 2.3e-13 | 2.3e-13 | 2.3e-13 | 2.3e-13 | 3.37e-13 |
| eigen1d_box | n=511, count=3 | energy0 | 5.23e-11 | 5.23e-11 | 5.23e-11 | 5.23e-11 | 5.62e-11 |
| eigen1d_box | n=511, count=3 | rel | 1.25e-12 | 1.25e-12 | 1.25e-12 | 1.25e-12 | 1.2e-12 |
| eigen1d_box | n=1023, count=3 | energy0 | 1.49e-10 | 1.49e-10 | 1.49e-10 | 1.49e-10 | 1.37e-10 |
| eigen1d_box | n=1023, count=3 | rel | 3.62e-12 | 3.62e-12 | 3.62e-12 | 3.62e-12 | 3.23e-12 |
| eigen2d_box | n=12, count=6 | energy0 | 5.55e-15 | 6e-15 | 4.88e-15 | 4.88e-15 | 4.22e-15 |
| eigen2d_box | n=12, count=6 | rel | 7.77e-16 | 0 | 2.22e-16 | 2.22e-16 | 1.67e-15 |
| eigen2d_box | n=24, count=6 | energy0 | 2.22e-15 | 2.44e-15 | 8.88e-16 | 8.88e-16 | 6.66e-16 |
| eigen2d_box | n=24, count=6 | rel | 9.99e-16 | 4.44e-16 | 0 | 0 | 1.11e-15 |
| eigen2d_box | n=48, count=6 | energy0 | 7.77e-15 | 2.22e-16 | 6.66e-16 | 6.66e-16 | 0 |
| eigen2d_box | n=48, count=6 | rel | 4.77e-15 | 7.77e-15 | 6.44e-15 | 6.44e-15 | 2e-15 |
| eigen2d_box | n=72, count=6 | energy0 | 9.1e-15 | 2e-15 | 2.44e-15 | 2.44e-15 | 3.33e-15 |
| eigen2d_box | n=72, count=6 | rel | 6.66e-16 | 2.21e-14 | 2.1e-14 | 2.1e-14 | 5.55e-16 |
| rectangular_barrier | energies=120, height=1, width=1.3 | T | 1.11e-16 | 1.11e-16 | 1.11e-16 | 1.11e-16 | 1.11e-16 |
| rectangular_barrier | energies=120, height=1, width=1.3 | max_abs | 1.11e-16 | 5.55e-17 | 5.55e-17 | 5.55e-17 | 1.11e-16 |
| rectangular_barrier | energies=120, height=1, width=1.3 | flux | 1.11e-16 | 2.22e-16 | 1.11e-16 | 1.11e-16 | 1.11e-16 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | transfer | 1.55e-15 | 1.55e-15 | 1.55e-15 | 1.55e-15 | 1.19e-14 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | abs_err | 1.55e-15 | 1.55e-15 | 1.55e-15 | 1.55e-15 | 1.19e-14 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | transfer | 1.44e-15 | 1.44e-15 | 1.44e-15 | 1.44e-15 | 3.19e-14 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | abs_err | 1.44e-15 | 1.44e-15 | 1.44e-15 | 1.44e-15 | 3.19e-14 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | transfer | 7.77e-16 | 7.77e-16 | 7.77e-16 | 1.11e-15 | 5.68e-14 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | abs_err | 7.77e-16 | 7.77e-16 | 7.77e-16 | 1.11e-15 | 5.68e-14 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | transfer | 1.78e-15 | 1.78e-15 | 1.78e-15 | 1.78e-15 | 1.11e-13 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | abs_err | 1.78e-15 | 1.78e-15 | 1.78e-15 | 1.78e-15 | 1.11e-13 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | transfer | 6.66e-16 | 6.66e-16 | 6.66e-16 | 6.66e-16 | 2.25e-13 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | abs_err | 6.66e-16 | 6.66e-16 | 6.66e-16 | 6.66e-16 | 2.25e-13 |
| fluid_evolve | n=128, dt=0.25, steps=80 | energy | 5.46e-12 | 6.82e-12 | 5.46e-12 | 5.46e-12 | 0 |
| fluid_evolve | n=128, dt=0.25, steps=80 | vortices | 0 | 0 | 0 | 0 | 0 |
| fluid_evolve | n=128, dt=0.25, steps=80 | norm | 2.2e-10 | 8e-11 | 1.82e-11 | 3.46e-11 | 8.73e-11 |
| fluid_spectra | n=128 | sound | 2.27e-12 | 2.17e-12 | 2.33e-12 | 2.3e-12 | 1.34e-12 |
| fluid_spectra | n=128 | vortical | 1.93e-10 | 7.64e-11 | 2.36e-11 | 2.18e-11 | 6.73e-11 |
| fluid_spectra | n=128 | rings | 0 | 0 | 0 | 0 | 0 |
| fluid_evolve | n=256, dt=0.25, steps=80 | energy | 1.82e-12 | 4.55e-11 | 4.73e-11 | 4.73e-11 | 0 |
| fluid_evolve | n=256, dt=0.25, steps=80 | vortices | 0 | 0 | 0 | 0 | 0 |
| fluid_evolve | n=256, dt=0.25, steps=80 | norm | 2.69e-10 | 3.27e-10 | 2.18e-10 | 2.91e-11 | 2.47e-10 |
| fluid_spectra | n=256 | sound | 1.43e-11 | 1.74e-11 | 1.28e-11 | 1.28e-11 | 1.15e-11 |
| fluid_spectra | n=256 | vortical | 2.4e-10 | 2.44e-10 | 7.28e-12 | 7.28e-12 | 1.13e-10 |
| fluid_spectra | n=256 | rings | 0 | 0 | 0 | 0 | 0 |

Largest relative or discrete disagreement recorded above: 0.0119.

## 2D free packet, including GPU backends

- webgpu: available
- wasm: available

| n | Track | Median ms | Apart from JavaScript |
|---:|---|---:|---:|
| 128 | qmkit.js | 17.4 | 0 |
| 128 | wasm | 10.3 | 4.58e-15 |
| 128 | webgpu | 0.712 | 4.88e-07 |
| 256 | qmkit.js | 73.2 | 0 |
| 256 | wasm | 47.5 | 3.07e-15 |
| 256 | webgpu | 1.09 | 4.69e-07 |
| 512 | qmkit.js | 355 | 0 |
| 512 | wasm | 203 | 4.87e-15 |
| 512 | webgpu | 2.72 | 4.65e-07 |
| 1024 | qmkit.js | 1.65e+03 | 0 |
| 1024 | wasm | 1.31e+03 | 4.68e-15 |
| 1024 | webgpu | 9.63 | 5.25e-07 |

## Quantum scars (JavaScript demo only)

| Case | Median ms | Min ms | Spread ms | States | First k | Last k |
|---|---:|---:|---:|---:|---:|---:|
| scars_stadium | 457 | 451 | 20.1 | 500 | 0.595085 | 10.1109 |
| scars_circle | 165 | 164 | 2.54 | 500 | 0.801599 | 15.2121 |

## What this run shows

Measured on 25 December 2026 on an Apple M5 Max with 18 cores and 128 GB of RAM, macOS 27.3. Python 3.14.7 with NumPy 2.5.5, Node 22.23.1, Rust 1.85.1, Julia 1.13.4. Fifteen timed repeats after five warm-ups. Python BLAS and Julia BLAS/FFTW used one thread. The machine was in ordinary use, with a load average of about 7.

- The order of the tracks on the larger cases is that of the [virtual machine](../RESULTS.md): native Rust is fastest on large 2D packets and fluids, and Julia on 1D eigenpairs.
- Python, Rust-backed Python and Julia agree with the virtual machine to about 5% on average.
- Cases under a millisecond are not settled by this run. Native Rust took up to twice as long on the 1D packets as on the virtual machine, and longer than the same core called from Python, which can only be the state of the machine.
- WebGPU, through Dawn in Node, is about 24× faster than JavaScript at 128² and about 170× at 1024², including the copy back.
- The large 2D packets of the GPU comparison and the scars took 7 to 40% longer in JavaScript than on the virtual machine. Node is 22 here and 24 there; whether that is the cause was not tested.
