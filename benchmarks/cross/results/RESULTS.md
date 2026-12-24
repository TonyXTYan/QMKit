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
| free1d | n=64, dt=0.01, steps=100 | 0.435 | 0.246 | 0.392 | 0.0293 | 0.0483 | 0.0381 |
| free1d | n=128, dt=0.01, steps=100 | 0.471 | 0.341 | 0.232 | 0.0588 | 0.0767 | 0.0718 |
| free1d | n=256, dt=0.01, steps=100 | 0.56 | 0.575 | 0.325 | 0.12 | 0.144 | 0.121 |
| free1d | n=512, dt=0.01, steps=100 | 0.766 | 1.31 | 0.648 | 0.256 | 0.321 | 0.241 |
| free1d | n=1024, dt=0.01, steps=100 | 1.19 | 2.54 | 1.4 | 0.544 | 0.719 | 0.5 |
| harmonic1d_time | n=512, dt=0.2, steps=10 | 0.0922 | 0.131 | 0.143 | 0.0325 | 0.0773 | 0.0439 |
| harmonic1d_time | n=512, dt=0.1, steps=20 | 0.166 | 0.265 | 0.215 | 0.0572 | 0.104 | 0.0641 |
| harmonic1d_time | n=512, dt=0.05, steps=40 | 0.316 | 0.476 | 0.365 | 0.115 | 0.142 | 0.122 |
| harmonic1d_time | n=512, dt=0.025, steps=80 | 0.616 | 0.948 | 0.536 | 0.207 | 0.244 | 0.252 |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | 1.19 | 1.98 | 0.946 | 0.407 | 0.447 | 0.433 |
| free2d | n=32, dt=0.025, steps=40 | 0.764 | 0.6 | 0.539 | 0.184 | 0.224 | 0.177 |
| free2d | n=64, dt=0.025, steps=40 | 1.64 | 2.4 | 2.61 | 1.07 | 1.16 | 0.754 |
| free2d | n=128, dt=0.025, steps=40 | 6.88 | 12.7 | 11 | 4.82 | 5.26 | 7.04 |
| free2d | n=256, dt=0.025, steps=40 | 30 | 56.5 | 50.1 | 21.3 | 24.1 | 41.2 |
| eigen1d_box | n=63, count=3 | 0.168 | 0.112 | 0.0961 | 0.0492 | 0.0545 | 0.0201 |
| eigen1d_box | n=127, count=3 | 0.623 | 0.186 | 0.195 | 0.101 | 0.106 | 0.0449 |
| eigen1d_box | n=255, count=3 | 2.47 | 0.299 | 0.222 | 0.207 | 0.217 | 0.138 |
| eigen1d_box | n=511, count=3 | 11.6 | 0.599 | 0.444 | 0.436 | 0.436 | 0.324 |
| eigen1d_box | n=1023, count=3 | 62.1 | 1.23 | 1.09 | 0.877 | 0.889 | 0.613 |
| eigen2d_box | n=12, count=6 | 0.792 | 2.1 | 2.83 | 0.832 | 1.08 | 4.7 |
| eigen2d_box | n=24, count=6 | 5.32 | 3.44 | 3.41 | 1.38 | 1.51 | 2.1 |
| eigen2d_box | n=48, count=6 | 17.5 | 12.5 | 7.75 | 4.93 | 5.5 | 8.53 |
| eigen2d_box | n=72, count=6 | 37.1 | 36.8 | 19.7 | 14.3 | 15.7 | 27.2 |
| rectangular_barrier | energies=120, height=1, width=1.3 | 0.198 | 0.171 | 0.126 | 0.0138 | 0.601 | 0.0293 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | 0.665 | 0.0874 | 0.0278 | 0.00437 | 0.0209 | 0.0612 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | 1.14 | 0.109 | 0.0409 | 0.00688 | 0.0221 | 0.0903 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | 1.98 | 0.117 | 0.0662 | 0.012 | 0.0275 | 0.192 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | 3.61 | 0.19 | 0.118 | 0.0213 | 0.0358 | 0.377 |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | 6.2 | 0.351 | 0.202 | 0.0372 | 0.0598 | 0.813 |
| fluid_evolve | n=128, dt=0.25, steps=80 | 36.5 | 29.2 | 25.9 | 14.7 | 16.2 | 23.2 |
| fluid_spectra | n=128 | 1.07 | 1.87 | 5.71 | 0.627 | 0.683 | 0.833 |
| fluid_evolve | n=256, dt=0.25, steps=80 | 151 | 132 | 116 | 62.5 | 68.1 | 119 |
| fluid_spectra | n=256 | 4.93 | 6.47 | 24.3 | 2.99 | 3.07 | 5.51 |

## Speedup against the Python track

| Case | Parameters | qmkit | qmkit.js | wasm | qmkit-core | qmkit_rs | julia |
|---|---|---:|---:|---:|---:|---:|---:|
| free1d | n=64, dt=0.01, steps=100 | 1.00× | 1.77× | 1.11× | 14.86× | 9.01× | 11.42× |
| free1d | n=128, dt=0.01, steps=100 | 1.00× | 1.38× | 2.03× | 8.01× | 6.14× | 6.56× |
| free1d | n=256, dt=0.01, steps=100 | 1.00× | 0.97× | 1.72× | 4.68× | 3.89× | 4.64× |
| free1d | n=512, dt=0.01, steps=100 | 1.00× | 0.59× | 1.18× | 2.99× | 2.39× | 3.18× |
| free1d | n=1024, dt=0.01, steps=100 | 1.00× | 0.47× | 0.85× | 2.18× | 1.65× | 2.37× |
| harmonic1d_time | n=512, dt=0.2, steps=10 | 1.00× | 0.70× | 0.64× | 2.84× | 1.19× | 2.10× |
| harmonic1d_time | n=512, dt=0.1, steps=20 | 1.00× | 0.62× | 0.77× | 2.90× | 1.59× | 2.58× |
| harmonic1d_time | n=512, dt=0.05, steps=40 | 1.00× | 0.66× | 0.87× | 2.75× | 2.22× | 2.59× |
| harmonic1d_time | n=512, dt=0.025, steps=80 | 1.00× | 0.65× | 1.15× | 2.97× | 2.53× | 2.45× |
| harmonic1d_time | n=512, dt=0.0125, steps=160 | 1.00× | 0.60× | 1.26× | 2.92× | 2.66× | 2.75× |
| free2d | n=32, dt=0.025, steps=40 | 1.00× | 1.27× | 1.42× | 4.16× | 3.41× | 4.32× |
| free2d | n=64, dt=0.025, steps=40 | 1.00× | 0.68× | 0.63× | 1.53× | 1.41× | 2.17× |
| free2d | n=128, dt=0.025, steps=40 | 1.00× | 0.54× | 0.63× | 1.43× | 1.31× | 0.98× |
| free2d | n=256, dt=0.025, steps=40 | 1.00× | 0.53× | 0.60× | 1.41× | 1.25× | 0.73× |
| eigen1d_box | n=63, count=3 | 1.00× | 1.50× | 1.74× | 3.40× | 3.07× | 8.33× |
| eigen1d_box | n=127, count=3 | 1.00× | 3.35× | 3.20× | 6.17× | 5.86× | 13.89× |
| eigen1d_box | n=255, count=3 | 1.00× | 8.26× | 11.11× | 11.92× | 11.41× | 17.89× |
| eigen1d_box | n=511, count=3 | 1.00× | 19.40× | 26.22× | 26.65× | 26.65× | 35.92× |
| eigen1d_box | n=1023, count=3 | 1.00× | 50.43× | 57.19× | 70.79× | 69.84× | 101.33× |
| eigen2d_box | n=12, count=6 | 1.00× | 0.38× | 0.28× | 0.95× | 0.73× | 0.17× |
| eigen2d_box | n=24, count=6 | 1.00× | 1.55× | 1.56× | 3.87× | 3.53× | 2.54× |
| eigen2d_box | n=48, count=6 | 1.00× | 1.39× | 2.26× | 3.55× | 3.18× | 2.05× |
| eigen2d_box | n=72, count=6 | 1.00× | 1.01× | 1.89× | 2.59× | 2.36× | 1.37× |
| rectangular_barrier | energies=120, height=1, width=1.3 | 1.00× | 1.16× | 1.58× | 14.41× | 0.33× | 6.75× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.1 | 1.00× | 7.61× | 23.88× | 151.90× | 31.77× | 10.85× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.05 | 1.00× | 10.45× | 27.97× | 166.32× | 51.68× | 12.66× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.025 | 1.00× | 16.95× | 29.90× | 165.52× | 71.98× | 10.33× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.0125 | 1.00× | 18.99× | 30.63× | 169.76× | 100.79× | 9.57× |
| bragg_square | order=1, rabi=4, width=0.8, offset=0.13, step=0.00625 | 1.00× | 17.65× | 30.69× | 166.34× | 103.63× | 7.62× |
| fluid_evolve | n=128, dt=0.25, steps=80 | 1.00× | 1.25× | 1.41× | 2.47× | 2.25× | 1.57× |
| fluid_spectra | n=128 | 1.00× | 0.57× | 0.19× | 1.71× | 1.57× | 1.29× |
| fluid_evolve | n=256, dt=0.25, steps=80 | 1.00× | 1.15× | 1.30× | 2.42× | 2.22× | 1.27× |
| fluid_spectra | n=256 | 1.00× | 0.76× | 0.20× | 1.65× | 1.61× | 0.89× |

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
| eigen2d_box | n=48, count=6 | energy0 | 6.22e-15 | 1.78e-15 | 2.22e-15 | 2.22e-15 | 2.44e-15 |
| eigen2d_box | n=48, count=6 | rel | 5.33e-15 | 8.33e-15 | 6.99e-15 | 6.99e-15 | 3e-15 |
| eigen2d_box | n=72, count=6 | energy0 | 7.11e-15 | 0 | 4.44e-16 | 4.44e-16 | 5.33e-15 |
| eigen2d_box | n=72, count=6 | rel | 5.55e-16 | 2.22e-14 | 2.11e-14 | 2.11e-14 | 9.99e-16 |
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
| 128 | qmkit.js | 12.3 | 0 |
| 128 | wasm | 10.3 | 4.32e-15 |
| 128 | webgpu | 2.21 | 4.88e-07 |
| 256 | qmkit.js | 61.4 | 0 |
| 256 | wasm | 47.3 | 3.31e-15 |
| 256 | webgpu | 1.99 | 4.69e-07 |
| 512 | qmkit.js | 276 | 0 |
| 512 | wasm | 202 | 5.33e-15 |
| 512 | webgpu | 4.76 | 4.65e-07 |
| 1024 | qmkit.js | 1.32e+03 | 0 |
| 1024 | wasm | 1.3e+03 | 4.78e-15 |
| 1024 | webgpu | 13.4 | 5.25e-07 |

## Quantum scars (JavaScript demo only)

| Case | Median ms | Min ms | Spread ms | States | First k | Last k |
|---|---:|---:|---:|---:|---:|---:|
| scars_stadium | 410 | 406 | 8.9 | 500 | 0.595085 | 10.1109 |
| scars_circle | 145 | 145 | 0.486 | 500 | 0.801599 | 15.2121 |

## What this run shows

Measured on 24 December 2026 on an Apple Virtual Machine with a virtual Apple M5 Pro, 6 cores and 10 GB of RAM, macOS 26.6.2. Python 3.14.8 with NumPy 2.5.5, Node 24.22.1, Rust 1.85.1, Julia 1.13.5. Five timed repeats after two warm-ups. BLAS and FFTW used one thread.

- Native Rust (`qmkit-core`) is the fastest CPU track on almost every evolution and Bragg case. Julia is close on 1D packets and 1D eigenpairs, and slower on large 2D packets.
- NumPy is competitive on large FFTs, and far behind on the 1D box: `solve1d.eigen` in the Python track diagonalizes a dense matrix, while the other tracks find only the lowest levels.
- `qmkit_rs` pays a Python marshalling cost. On 120 barrier solves that cost is larger than the work, so it is slower than plain Python. On Bragg pulses and grids it is still much faster than NumPy.
- JavaScript is often slower than NumPy on large 1D and 2D packets on this machine. WebAssembly helps, but not enough to beat native Rust.
- WASM `fluid_spectra` is slow because the spectra leave WebAssembly through the public wrapper. Native Rust and `qmkit_rs` do not pay that copy.
- WebGPU, through Dawn in Node, is about 5× faster than JavaScript at 128² and about 100× at 1024² for 40 free 2D steps, including the copy back. The wave differs from JavaScript by about 5×10⁻⁷ of its peak, as single precision predicts.
- Quantum scars exist only in the JavaScript demo. 500 stadium states took 410 ms.
- Wolfram is not installed. Chrome headless on this VM has WebGL 2 and no WebGPU; Safari was not driven. The WebGPU numbers above are Dawn on the VM's paravirtualized Metal device, not a browser page.

