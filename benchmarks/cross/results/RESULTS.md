# Cross-language QMKit benchmark

Each time is the median of repeated public-API calls after warm-up, in milliseconds.

## Environment of each track

- `qmkit`: runtime=3.14.8; numpy=2.5.5; platform=macOS-26.6.2-arm64-arm-64bit-Mach-O; cpu=arm; warmups=2; repeats=5
- `qmkit.js`: runtime=v24.22.1; platform=darwin 25.6.0 arm64; cpu=Apple M5 Pro (Virtual); warmups=2; repeats=5
- `wasm`: runtime=v24.22.1; platform=darwin 25.6.0 arm64; cpu=Apple M5 Pro (Virtual); warmups=2; repeats=5
- `qmkit-core`: runtime=rustc; warmups=2; repeats=5
- `qmkit_rs`: runtime=3.14.8; numpy=2.5.5; platform=macOS-26.6.2-arm64-arm-64bit-Mach-O; cpu=arm; warmups=2; repeats=5
- `julia`: runtime=1.13.5; platform=Darwin arm64-apple-darwin25.6.0; cpu=apple-m1; warmups=2; repeats=5
- `gpu`: warmups=2; repeats=5
- `scars.js`: warmups=2; repeats=5

## Median wall times

| Case | Parameters | qmkit | qmkit.js | wasm | qmkit-core | qmkit_rs | julia |
|---|---|---:|---:|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | 0.405 | 0.213 | 0.252 | 0.0305 | 0.0446 | 0.0352 |
| free1d | n=128, dt=0.01, steps=100 | 0.438 | 0.318 | 0.211 | 0.0567 | 0.0712 | 0.0667 |
| free1d | n=256, dt=0.01, steps=100 | 0.533 | 0.56 | 0.313 | 0.114 | 0.134 | 0.114 |
| free1d | n=512, dt=0.01, steps=100 | 0.745 | 1.08 | 0.629 | 0.241 | 0.28 | 0.234 |
| free1d | n=1024, dt=0.01, steps=100 | 1.15 | 2.25 | 1.37 | 0.525 | 0.577 | 0.503 |
| harmonic1d_time | n=512, dt=0.2, steps=10 | 0.107 | 0.116 | 0.137 | 0.0326 | 0.0632 | 0.0357 |
| harmonic1d_time | n=512, dt=0.1, steps=20 | 0.158 | 0.219 | 0.211 | 0.0571 | 0.086 | 0.058 |
| harmonic1d_time | n=512, dt=0.05, steps=40 | 0.296 | 0.436 | 0.322 | 0.106 | 0.133 | 0.101 |
| harmonic1d_time | n=512, dt=0.025, steps=80 | 0.582 | 0.844 | 0.545 | 0.197 | 0.233 | 0.187 |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | 1.13 | 1.71 | 0.926 | 0.385 | 0.432 | 0.364 |
| free2d | n=32, dt=0.025, steps=40 | 0.711 | 0.585 | 0.519 | 0.172 | 0.214 | 0.16 |
| free2d | n=64, dt=0.025, steps=40 | 1.52 | 2.2 | 2.53 | 1.02 | 1.14 | 0.882 |
| free2d | n=128, dt=0.025, steps=40 | 6.51 | 12.1 | 9.85 | 4.66 | 5.08 | 6.13 |
| free2d | n=256, dt=0.025, steps=40 | 28.5 | 53.9 | 47.8 | 20.5 | 22.2 | 36.4 |
| eigen1d_box | n=63, count=3 | 0.185 | 0.113 | 0.111 | 0.0461 | 0.0515 | 0.0191 |
| eigen1d_box | n=127, count=3 | 0.64 | 0.186 | 0.212 | 0.0949 | 0.102 | 0.0421 |
| eigen1d_box | n=255, count=3 | 2.45 | 0.294 | 0.413 | 0.195 | 0.201 | 0.129 |
| eigen1d_box | n=511, count=3 | 11.6 | 0.596 | 0.521 | 0.409 | 0.408 | 0.304 |
| eigen1d_box | n=1023, count=3 | 62.5 | 1.17 | 0.853 | 0.822 | 0.842 | 0.636 |
| eigen2d_box | n=12, count=6 | 0.824 | 2.04 | 2.51 | 0.823 | 0.854 | 3.19 |
| eigen2d_box | n=24, count=6 | 5.1 | 3.3 | 3.08 | 1.35 | 1.44 | 2.03 |
| eigen2d_box | n=48, count=6 | 16.8 | 12 | 7.06 | 4.8 | 4.89 | 7.43 |
| eigen2d_box | n=72, count=6 | 35.2 | 34.3 | 17.6 | 13.9 | 13.9 | 22.1 |
| rectangular_barrier | energies=120, height=1, width=1.3 | 0.187 | 0.178 | 0.119 | 0.0126 | 0.57 | 0.0356 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | 0.646 | 0.0988 | 0.0312 | 0.00408 | 0.0197 | 0.0452 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | 1.08 | 0.0946 | 0.0417 | 0.00654 | 0.0249 | 0.102 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | 1.89 | 0.121 | 0.0663 | 0.0112 | 0.0247 | 0.209 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | 3.62 | 0.192 | 0.119 | 0.02 | 0.0341 | 0.373 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | 6.33 | 0.487 | 0.193 | 0.035 | 0.0493 | 0.609 |
| fluid_evolve | n=128, dt=0.25, steps=80 | 35.4 | 27.1 | 23.7 | 14.4 | 14.6 | 23.2 |
| fluid_spectra | n=128 | 1.03 | 1.39 | 5.27 | 0.607 | 0.637 | 0.975 |
| fluid_evolve | n=256, dt=0.25, steps=80 | 140 | 120 | 107 | 61.9 | 62.9 | 117 |
| fluid_spectra | n=256 | 4.35 | 7.66 | 21.5 | 2.65 | 2.85 | 5.48 |

## Speedup against the Python track

| Case | Parameters | qmkit | qmkit.js | wasm | qmkit-core | qmkit_rs | julia |
|---|---|---:|---:|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | 1.00× | 1.90× | 1.60× | 13.28× | 9.07× | 11.50× |
| free1d | n=128, dt=0.01, steps=100 | 1.00× | 1.38× | 2.07× | 7.72× | 6.15× | 6.57× |
| free1d | n=256, dt=0.01, steps=100 | 1.00× | 0.95× | 1.70× | 4.67× | 3.97× | 4.67× |
| free1d | n=512, dt=0.01, steps=100 | 1.00× | 0.69× | 1.19× | 3.09× | 2.66× | 3.19× |
| free1d | n=1024, dt=0.01, steps=100 | 1.00× | 0.51× | 0.84× | 2.18× | 1.99× | 2.28× |
| harmonic1d_time | n=512, dt=0.2, steps=10 | 1.00× | 0.92× | 0.78× | 3.28× | 1.70× | 3.00× |
| harmonic1d_time | n=512, dt=0.1, steps=20 | 1.00× | 0.72× | 0.75× | 2.76× | 1.83× | 2.72× |
| harmonic1d_time | n=512, dt=0.05, steps=40 | 1.00× | 0.68× | 0.92× | 2.78× | 2.23× | 2.93× |
| harmonic1d_time | n=512, dt=0.025, steps=80 | 1.00× | 0.69× | 1.07× | 2.96× | 2.49× | 3.11× |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | 1.00× | 0.66× | 1.22× | 2.94× | 2.62× | 3.11× |
| free2d | n=32, dt=0.025, steps=40 | 1.00× | 1.21× | 1.37× | 4.12× | 3.32× | 4.45× |
| free2d | n=64, dt=0.025, steps=40 | 1.00× | 0.69× | 0.60× | 1.48× | 1.33× | 1.72× |
| free2d | n=128, dt=0.025, steps=40 | 1.00× | 0.54× | 0.66× | 1.40× | 1.28× | 1.06× |
| free2d | n=256, dt=0.025, steps=40 | 1.00× | 0.53× | 0.60× | 1.39× | 1.28× | 0.78× |
| eigen1d_box | n=63, count=3 | 1.00× | 1.64× | 1.67× | 4.02× | 3.60× | 9.69× |
| eigen1d_box | n=127, count=3 | 1.00× | 3.44× | 3.02× | 6.74× | 6.30× | 15.21× |
| eigen1d_box | n=255, count=3 | 1.00× | 8.33× | 5.93× | 12.60× | 12.23× | 19.07× |
| eigen1d_box | n=511, count=3 | 1.00× | 19.48× | 22.26× | 28.36× | 28.43× | 38.15× |
| eigen1d_box | n=1023, count=3 | 1.00× | 53.64× | 73.30× | 76.08× | 74.29× | 98.25× |
| eigen2d_box | n=12, count=6 | 1.00× | 0.40× | 0.33× | 1.00× | 0.97× | 0.26× |
| eigen2d_box | n=24, count=6 | 1.00× | 1.54× | 1.66× | 3.79× | 3.55× | 2.52× |
| eigen2d_box | n=48, count=6 | 1.00× | 1.40× | 2.38× | 3.50× | 3.44× | 2.26× |
| eigen2d_box | n=72, count=6 | 1.00× | 1.02× | 2.00× | 2.52× | 2.52× | 1.59× |
| rectangular_barrier | energies=120, height=1, width=1.3 | 1.00× | 1.05× | 1.57× | 14.90× | 0.33× | 5.27× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | 1.00× | 6.54× | 20.68× | 158.23× | 32.86× | 14.29× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | 1.00× | 11.42× | 25.92× | 165.11× | 43.42× | 10.60× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | 1.00× | 15.64× | 28.48× | 168.58× | 76.60× | 9.04× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | 1.00× | 18.81× | 30.32× | 180.46× | 105.99× | 9.68× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | 1.00× | 12.99× | 32.72× | 180.67× | 128.33× | 10.39× |
| fluid_evolve | n=128, dt=0.25, steps=80 | 1.00× | 1.31× | 1.49× | 2.46× | 2.42× | 1.53× |
| fluid_spectra | n=128 | 1.00× | 0.74× | 0.20× | 1.70× | 1.62× | 1.06× |
| fluid_evolve | n=256, dt=0.25, steps=80 | 1.00× | 1.16× | 1.30× | 2.26× | 2.22× | 1.20× |
| fluid_spectra | n=256 | 1.00× | 0.57× | 0.20× | 1.64× | 1.52× | 0.79× |

## Agreement of check values

Largest absolute difference of each check field against the first library track.

| Case | Parameters | Field | qmkit.js | wasm | qmkit-core | qmkit_rs | julia |
|---|---|---|---:|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | l2 | 8.88e-16 | 1.83e-15 | 1.05e-15 | 1.11e-15 | 3.89e-16 |
| free1d | n=64, dt=0.01, steps=100 | norm | 1.62e-14 | 1.11e-14 | 6e-15 | 6.22e-15 | 6.66e-16 |
| free1d | n=128, dt=0.01, steps=100 | l2 | 9.14e-17 | 1.69e-16 | 5.52e-17 | 4.77e-17 | 2.36e-17 |
| free1d | n=128, dt=0.01, steps=100 | norm | 1.38e-14 | 2e-15 | 1.11e-15 | 8.88e-16 | 1.02e-14 |
| free1d | n=256, dt=0.01, steps=100 | l2 | 8.59e-15 | 2.35e-15 | 1.53e-15 | 1.49e-15 | 2.1e-15 |
| free1d | n=256, dt=0.01, steps=100 | norm | 5.11e-15 | 3.55e-15 | 2.22e-15 | 2e-15 | 5.11e-15 |
| free1d | n=512, dt=0.01, steps=100 | l2 | 6.45e-15 | 1.38e-16 | 1.77e-15 | 1.87e-15 | 2.39e-15 |
| free1d | n=512, dt=0.01, steps=100 | norm | 8.88e-15 | 5.77e-15 | 8.88e-16 | 8.88e-16 | 2e-15 |
| free1d | n=1024, dt=0.01, steps=100 | l2 | 6.65e-15 | 4.9e-16 | 1.49e-15 | 1.48e-15 | 2.27e-15 |
| free1d | n=1024, dt=0.01, steps=100 | norm | 1.35e-14 | 1.11e-14 | 9.1e-15 | 8.22e-15 | 6.44e-15 |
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
| free2d | n=32, dt=0.025, steps=40 | l2 | 1.73e-16 | 9.02e-17 | 6.25e-16 | 6.38e-16 | 2.08e-16 |
| free2d | n=32, dt=0.025, steps=40 | norm | 2e-15 | 2.44e-15 | 6.88e-15 | 6.66e-15 | 2.44e-15 |
| free2d | n=64, dt=0.025, steps=40 | l2 | 5.79e-17 | 6.95e-17 | 1.05e-18 | 1.42e-17 | 3.7e-18 |
| free2d | n=64, dt=0.025, steps=40 | norm | 1.32e-14 | 9.1e-15 | 5.77e-15 | 2.44e-15 | 4.88e-15 |
| free2d | n=128, dt=0.025, steps=40 | l2 | 2.02e-15 | 1.75e-16 | 4.73e-16 | 3.91e-16 | 1.5e-15 |
| free2d | n=128, dt=0.025, steps=40 | norm | 1.73e-14 | 1.11e-14 | 7.55e-15 | 6.66e-16 | 3.33e-15 |
| free2d | n=256, dt=0.025, steps=40 | l2 | 5.69e-16 | 3.75e-16 | 4.41e-16 | 3.16e-16 | 9.22e-16 |
| free2d | n=256, dt=0.025, steps=40 | norm | 1.2e-14 | 1.05e-14 | 6.22e-15 | 8.88e-16 | 6.66e-16 |
| eigen1d_box | n=63, count=3 | energy0 | 9.31e-13 | 9.31e-13 | 9.31e-13 | 9.31e-13 | 1.56e-13 |
| eigen1d_box | n=63, count=3 | rel | 1.05e-14 | 1.05e-14 | 1.05e-14 | 1.05e-14 | 5e-15 |
| eigen1d_box | n=127, count=3 | energy0 | 3.91e-12 | 3.91e-12 | 3.91e-12 | 3.91e-12 | 3.63e-12 |
| eigen1d_box | n=127, count=3 | rel | 5.33e-14 | 5.33e-14 | 5.33e-14 | 5.33e-14 | 8.29e-14 |
| eigen1d_box | n=255, count=3 | energy0 | 1.3e-11 | 1.3e-11 | 1.3e-11 | 1.3e-11 | 7.66e-12 |
| eigen1d_box | n=255, count=3 | rel | 3.35e-13 | 3.35e-13 | 3.35e-13 | 3.35e-13 | 2.28e-13 |
| eigen1d_box | n=511, count=3 | energy0 | 5.1e-11 | 5.1e-11 | 5.1e-11 | 5.1e-11 | 4.71e-11 |
| eigen1d_box | n=511, count=3 | rel | 1.06e-12 | 1.06e-12 | 1.06e-12 | 1.06e-12 | 1.12e-12 |
| eigen1d_box | n=1023, count=3 | energy0 | 2.65e-10 | 2.65e-10 | 2.65e-10 | 2.65e-10 | 2.77e-10 |
| eigen1d_box | n=1023, count=3 | rel | 5.68e-12 | 5.68e-12 | 5.68e-12 | 5.68e-12 | 6.07e-12 |
| eigen2d_box | n=12, count=6 | energy0 | 1.31e-14 | 1.35e-14 | 1.24e-14 | 1.24e-14 | 1.31e-14 |
| eigen2d_box | n=12, count=6 | rel | 2.22e-16 | 5.55e-16 | 7.77e-16 | 7.77e-16 | 0 |
| eigen2d_box | n=24, count=6 | energy0 | 2.44e-15 | 2.22e-15 | 6.66e-16 | 6.66e-16 | 4.44e-16 |
| eigen2d_box | n=24, count=6 | rel | 9.99e-16 | 4.44e-16 | 0 | 0 | 1.33e-15 |
| eigen2d_box | n=48, count=6 | energy0 | 6.22e-15 | 1.78e-15 | 2.22e-15 | 2.22e-15 | 1.78e-15 |
| eigen2d_box | n=48, count=6 | rel | 5.33e-15 | 8.33e-15 | 6.99e-15 | 6.99e-15 | 2.44e-15 |
| eigen2d_box | n=72, count=6 | energy0 | 7.11e-15 | 0 | 4.44e-16 | 4.44e-16 | 5.55e-15 |
| eigen2d_box | n=72, count=6 | rel | 5.55e-16 | 2.22e-14 | 2.11e-14 | 2.11e-14 | 6.66e-16 |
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

No track is further than 3.3 × 10⁻¹⁰ from the first. `l2`, `rel`, `max_abs`, `flux` and `abs_err` are errors themselves, some of them no more than rounding; the other values agree to 6 × 10⁻¹¹ of their size.

## 2D free packet, including GPU backends

- webgpu: available
- wasm: available

| n | Track | Median ms | Apart from JavaScript |
|---:|---|---:|---:|
| 128 | qmkit.js | 12.6 | 0 |
| 128 | wasm | 11 | 4.32e-15 |
| 128 | webgpu | 2.37 | 4.88e-07 |
| 256 | qmkit.js | 58.4 | 0 |
| 256 | wasm | 49.9 | 3.31e-15 |
| 256 | webgpu | 2.58 | 4.69e-07 |
| 512 | qmkit.js | 287 | 0 |
| 512 | wasm | 212 | 5.33e-15 |
| 512 | webgpu | 4.14 | 4.65e-07 |
| 1024 | qmkit.js | 1.3e+03 | 0 |
| 1024 | wasm | 1.25e+03 | 4.78e-15 |
| 1024 | webgpu | 14.6 | 5.25e-07 |

## Quantum scars (JavaScript demo only)

| Case | Median ms | Min ms | Spread ms | States | First k | Last k |
|---|---:|---:|---:|---:|---:|---:|
| scars_stadium | 425 | 423 | 3.91 | 500 | 0.595085 | 10.1109 |
| scars_circle | 154 | 154 | 2.86 | 500 | 0.801599 | 15.2121 |

## What this run shows

Measured on 24 December 2026 on an Apple Virtual Machine with a virtual Apple M5 Pro, 6 cores and 10 GB of RAM, macOS 26.6.2. Python 3.14.8 with NumPy 2.5.5, Node 24.22.1, Rust 1.85.1, Julia 1.13.5. Five timed repeats after two warm-ups. Python BLAS and Julia BLAS/FFTW used one thread. Each timed fluid evolution constructs its stepper, as the other evolution cases do.

- Native Rust (`qmkit-core`) is the fastest CPU track on almost every evolution and Bragg case. Julia is close on 1D packets and 1D eigenpairs, and slower on large 2D packets.
- NumPy is competitive on large FFTs, and far behind on the 1D box: `solve1d.eigen` in the Python track diagonalizes a dense matrix, while the other tracks find only the lowest levels.
- `qmkit_rs` pays a Python marshalling cost. On 120 barrier solves that cost is larger than the work, so it is slower than plain Python. On Bragg pulses and grids it is still much faster than NumPy.
- JavaScript is often slower than NumPy on large 1D and 2D packets on this machine. WebAssembly helps, but not enough to beat native Rust.
- WASM `fluid_spectra` is slow because the spectra leave WebAssembly through the public wrapper. Native Rust and `qmkit_rs` do not pay that copy.
- WebGPU, through Dawn in Node, is about 5× faster than JavaScript at 128² and about 90× at 1024² for 40 free 2D steps, including the copy back. The wave differs from JavaScript by about 5×10⁻⁷ of its peak, as single precision predicts.
- Quantum scars exist only in the JavaScript demo. 500 stadium states took 425 ms.
- Wolfram is not installed. Chrome headless on this VM has WebGL 2 and no WebGPU; Safari was not driven. The WebGPU numbers above are Dawn on the VM's paravirtualized Metal device, not a browser page.

