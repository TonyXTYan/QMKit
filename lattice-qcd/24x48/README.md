# Hybrid flux tubes on a 24³ × 48 lattice

This branch holds a headless numerical experiment based on the QMKit lattice QCD backend.
The [report](results.md) compares a new, quenched SU(3) ensemble with [M. Cardoso, N. Cardoso and P. Bicudo, Phys. Rev. D 81, 034504 (2010)](https://doi.org/10.1103/PhysRevD.81.034504).
The [profile table](results/figure8.csv) contains all 300 published markers in Fig. 8. The [field table](results/fields.csv) gives the measured planes in lattice units.

## Reanalyse the archived run

The compact `assets-only` branch carries the report, plots, CSVs, plaquette history and [reproduction scripts](reproduce.zip). The [measurement branch](https://github.com/TonyXTYan/QMKit/tree/assets-lattice-qcd-24x48/lattice-qcd/24x48/data) adds all 266 sets of Wilson-loop and plaquette moments, about 210 MiB. Start with that branch to repeat the analysis.

```sh
git clone --single-branch --branch assets-lattice-qcd-24x48 https://github.com/TonyXTYan/QMKit.git qmkit-qcd48
cd qmkit-qcd48/lattice-qcd/24x48
sha256sum -c SHA256SUMS
sha256sum -c data/SHA256SUMS
unzip reproduce.zip
```

Run the remaining commands in `lattice-qcd/24x48`. Use Python 3.10 or newer with NumPy and Matplotlib. The analysis ran with Python 3.12.14, NumPy 2.5.5 and Matplotlib 3.11.2. No compiler, gauge generation, QMKit installation or PDF is needed to repeat the analysis of the archived data.

```sh
python analysis/summarise.py --output reproduced
python checks/archive.py --output reproduced
python analysis/plot.py --output reproduced
```

These commands read `data/block-*.npz`, `data/trace.csv` and `results/fig8-digitised.csv`. The check recalculates the Lagrangian and its errors by explicit omission of each block. It covers every site of each source plane and all 405 source-path comparisons to 300 markers. To extract the paper data again, use the vector publisher PDF and Poppler's `pdftocairo`.

```sh
python analysis/digitise.py PhysRevD.81.034504.pdf extracted.csv
cmp results/fig8-digitised.csv extracted.csv
```

The extractor reads error-bar cap pairs from the four panels on page 5 and checks the ticks, curve counts, reflections and crossings. It assigns the vertical L arm in Fig. 8d to y in accordance with Fig. 3 and Sec. III B. The printed axis says x. Half-widths come from the graphic. One coincident pair of caps has a blank half-width. Finite plotting resolution limits the precision to about 10⁻⁶ in Fig. 8a and 10⁻⁵ elsewhere. The measured densities are compared directly without a fitted amplitude, spatial shift or interpolation.

## Repeat the gauge simulation

The production driver is a fixed-size C++20 implementation of the QMKit hybrid-loop example, included in `reproduce.zip`. It adds a subgroup sampler, explicit SIMD and FFT-based spatial averaging. The Python reference backend supplies independent calculations in `checks/`. The original library API is unchanged.

The native build targets x86-64 Linux with AVX-512, GCC, OpenMP, glibc vector maths and the single-precision FFTW 3 runtime. The tested versions are GCC 14.2, glibc 2.41 and FFTW 3.3.10. The native binary is CPU-specific. Use a fresh directory with at least 1 GiB free and allow several GiB of RAM. Use separate directories for separate runs.

```sh
make warm run
export OMP_NUM_THREADS=4
./warm simulation 150
./run simulation 416
python analysis/summarise.py --raw simulation --data replay --output reproduced
python checks/archive.py --data replay --output reproduced
python analysis/plot.py --data replay --output reproduced
```

The target is the cumulative cycle number. The first command with `./warm` can be omitted when using `./run` from cycle zero. A checkpoint records the links, streams and cycle every ten cycles and at a requested stop. Resume with the same executable and directory. The driver truncates the trace to the checkpoint and replaces later moment files on replay. Use a fresh directory if interrupted before the first checkpoint. Checkpoints depend on the native memory layout and are excluded from version control. The archived measurements support reanalysis of these operators, including the paired T checks. New operators require regenerated links. Floating-point instructions, compiler versions and vector maths can change the Markov trajectory.

### Sampling choices

* One periodic lattice contains 663,552 sites and four positive links per site. The action is β times the sum of `1 − Re Tr U□ / 3` over positive plaquettes, β = 6.2. The identity field is the cold start. SplitMix64 initialises one xoshiro128++ stream per site from seed `810345042448266`.
* A cycle is one Cabibbo–Marinari heat-bath sweep and two microcanonical overrelaxation sweeps. Each sweep visits each direction and both site parities, then the three colour pairs for each link. A Kennedy–Pendleton proposal is attempted once per subgroup. A rejection leaves that subgroup unchanged. Its acceptance probability depends on the subgroup staple norm, which is constant along that orbit. The overrelaxation update squares the alignment rotation. Each subgroup step preserves the target in exact arithmetic. The fixed sweep order need not be reversible.
* We discard 150 cycles (450 sweeps). We measure once per subsequent cycle through 416 (1,248 sweeps). All 266 measured configurations belong to the same trajectory. The paper reports the update families and lattice parameters but gives no thermalisation length or saving interval. Its original MILC v6 configurations are unavailable here.
* Matrix arithmetic, smearing and FFTs use single precision. Links are reunitarised after each update. Means and sums over Fourier products use double precision. Source and probe means are removed before each FFT and the disconnected product is restored afterwards. This reduces loss of precision in small connected signals. The sampler is specialised to this nonzero coupling and assumes nondegenerate subgroup projections.

### Operators and geometry

Place the gluon at (0, 0). Distances are in units of the lattice spacing. The paper assigns a = 0.07261(85) fm, so an eight-link separation is about 0.581 fm. No conversion factor enters the tables.

| Label | Quark and antiquark | Spatial path from the gluon |
|---|---|---|
| U0 | Both at (0, 8) | Straight, adjoint limit |
| U2, U4, U6 | (−d/2, 8) and (+d/2, 8) | Staircase with horizontal links at heights 4 for d = 2, 2 and 6 for d = 4, or 1, 4 and 7 for d = 6 |
| U2-corner, U4-corner, U6-corner | Same endpoints as the corresponding U | Across d/2 links first, then up eight links |
| L0, L2, L4, L6, L8 | (0, 8) and (r₁, 0) | Two straight lines, with the meson limit at r₁ = 0 |

The staircase is carried over from the shorter run. The across-first path at d = 6 was included from the start. We extended this diagnostic to d = 2 and 4 after inspecting early configurations, then replayed from the end of thermalisation. Only the complete replay is in the archive. The paper specifies source positions, leaving the link-by-link U route and temporal extent open.

* Following Eqs. (5) and (6), each source uses 25 spatial smearing passes at weight 0.2, four purely spatial staples per link and an SU(3) polar projection with a determinant phase correction. A common positive normalisation factor cancels under the projection. This interprets “in the spatial direction” as excluding temporal staples. Time links and field probes remain unsmeared.
* A and B denote transport from the gluon to each endpoint, up in time and back to the gluon. C is the straight gluon time line. The weight is `Re[Tr(A C†) Tr(C B†) − Tr(A B†)/3]`. Complex parts are retained through the multiplication. U0 gives `|Tr(A C†)|² − 1` and L0 gives `(8/3) Re Tr(A C†)`.
* The main sample uses T = 2 with all 48 times and all 24³ spatial origins. At each origin we average over the 24 ordered signed spatial axis pairs. U and L0 use x reflection to avoid duplicate loop calculations. For matched T = 2, 3, 4, configuration i uses eight common time origins starting at `(i−1) mod 6` and then every sixth slice. All directions, translations and durations remain paired within each configuration.
* Each probe is a scalar plaquette deficit averaged about the specified site and the temporal midpoint. For even T we average the four adjacent squares of each plane. At odd T, electric plaquettes straddle the half-integer midpoint and are averaged on both spatial sides. Magnetic plaquettes are averaged over the two neighbouring time slices. Probe centring and the SU(3) projection algorithm are implementation choices.
* We use Eqs. (7)–(11). For each component form `D = ⟨P⟩ − ⟨WP⟩ / ⟨W⟩` from pooled moments. The first three components give E² and the last three give −B². With sums over spatial components, `H = (E² + B²)/2` and `ℒ = (E² − B²)/2`. Signed subtracted fluctuations are kept, including negative estimates.

### Data and uncertainty

Each of the 19 lossless NPZ files contains 14 consecutive measurements. The `moments` array has shape `(14, 4, 12, 3463)` in configuration, time sample, source and moment order. Axis labels, indices, sweep numbers and paired offsets are in each file. The last axis holds W, the six P means and 3,456 WP means reshaped in C order as `(6, 24, 24)` for component, y, x. Components run in xt, yt, zt, yz, zx, xy order. Use coordinates modulo 24. The CSVs place the gluon at the origin. Only the maps shift the display as in Fig. 9.

The point estimate uses all measurements. Recompute the entire statistic, including each ratio or paired difference, after deleting each block in turn. The quoted variance is `(B−1)/B` times the sum of squares about the mean of the B leave-one-block-out estimates, with B = 19. This retains same-configuration correlations. It measures simulation sampling error only. The paper's plot bars are recorded separately. Repeated crossings and reflected points preclude treating the 300 markers as independent measurements.

| Output in `results/` | Contents |
|---|---|
| `fields.csv` | T = 2 full planes with eight signed observables and blocked standard errors |
| `figure8.csv`, `residuals.csv` | Each Fig. 8 point, both U paths where different, and residual summaries per curve |
| `regions.csv` | Equal-weight signed mean, mean absolute and root mean square errors by geometry, panel and distance from the nearest charge. On source is distance zero, near is strictly between zero and two, away is at least two. U0 appears once in each path comparison |
| `contrasts.csv`, `weights.csv` | Paired differences, midpoints, orientations, U splitting, duration checks and mean loop weights |
| `casimir.csv` | U0 and L0 energies on x = 0. Report ratios only when the denominator exceeds three standard errors and remains positive in every deletion. Also test the linear difference H(U0) − 2.25 H(L0) |
| `stability.csv` | Exact early and late estimates and uncertainty with blocks of 1, 7, 14, 19 and 38 configurations |
| `diagnostics.csv` | Plaquette, weights and linearised midpoint fluctuations. Positive-pair autocorrelation times and effective counts are rough diagnostics for this fixed-order chain |

## Numerical checks

The native tests exercise the conditional sampler, action conservation and direct sums against the FFT calculation. The optional Python reference checks require a separate QMKit checkout with the lattice backend in `python/qmkit/qcd.py`. Set `PYTHONPATH` to its Python directory. The reported reference file hash is in [the validation log](checks/validation.txt). The archive analysis and the native simulation run independently of that checkout.

```sh
make subgroup speed correlation fieldcheck
./subgroup
./speed
./correlation
export PYTHONPATH=/path/to/QMKit/python
python checks/loops.py
./fieldcheck simulation/state.bin seam
python checks/field.py simulation/state.bin seam
OPENBLAS_NUM_THREADS=1 python checks/paired.py simulation/state.bin simulation/moments-266.bin
```

The last test accepts any saved production checkpoint with a matching moment file. It evaluates all 24 orientations and eight paired time origins using QMKit smearing, plaquettes, scalar loop checks and connected fields with direct sums at three probe sites for five sources. To exercise the time seam exactly as in the recorded test, pause at target 180, use `moments-30.bin` and then continue to 416. See [check results](checks/validation.txt).
