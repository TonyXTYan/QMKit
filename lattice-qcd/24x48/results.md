# U and L flux tubes on the paper’s lattice

**The new ensemble reproduces the L profile and the split U profile closely at loop duration T = 2, provided the U paths run horizontally first.** At the same endpoints, a staircase path gives the opposite curvature at the U6 midpoint. The longer loops do not establish convergence to a common ground-state profile.

We generated 266 quenched SU(3) configurations on a periodic 24³ × 48 lattice at β = 6.2. We discarded 450 sweeps after a cold start, then saved measurements every three sweeps. The calculation uses 25 spatial smearing passes at weight 0.2 on the source only. The reference is [Cardoso, Cardoso and Bicudo, Phys. Rev. D 81, 034504 (2010)](https://doi.org/10.1103/PhysRevD.81.034504), especially Figs. 8 and 9.

![Measured Lagrangian density for the four U and four nondegenerate L configurations](results/across-first.png)

Each square is one measured site. The colour range highlights the tubes and saturates at the charges. The [staircase maps](results/flux-tubes.png) use the same scale. Both sets use identical gauge fields. All rotations, translations and reflections are averaged within a configuration.

## Agreement with the published profiles

All densities, density differences and errors in this report use **10⁻³ lattice units**, except where explicitly dimensionless. Errors after ± are one blocked jackknife standard error from this simulation. The paper values are estimates from the vector graphic, with no amplitude adjustment or interpolation.

| Path | Fig. 8 points | Root mean square error | Mean absolute error | Root mean square error at least two sites from a charge |
|---|---:|---:|---:|---:|
| L, straight | 160 | 0.0284 ± 0.0033 | 0.0227 ± 0.0029 | 0.0258 ± 0.0021 |
| U, across first | 140 | 0.0285 ± 0.0031 | 0.0232 ± 0.0029 | 0.0285 ± 0.0029 |
| U, staircase | 140 | 0.2216 ± 0.0047 | 0.1264 ± 0.0032 | 0.1994 ± 0.0050 |

These summaries give equal weight to every plotted marker. They include symmetry partners and intersections of cuts. The two U rows share U0. The published data covariance and meaning of the error bars are unspecified, so the residuals are descriptive. The errors on them hold the published markers fixed. See [all markers and plotted half-widths](results/figure8.csv), [scores per curve](results/residuals.csv) and [scores by distance from charges](results/regions.csv).

![Transverse U profiles and the interiors of the L arms against the published curves](results/profiles.png)

The midpoint is at (x, y) = (0, 4) with the gluon at (0, 0). Figure 8a supplies the U values and Fig. 8d the L values. A dash indicates that the same straight path applies.

| Source | Paper | Straight L or staircase U | Across-first U |
|---|---:|---:|---:|
| U0 | 1.805 | 1.833 ± 0.036 | — |
| U2 | 1.490 | 1.696 ± 0.017 | 1.545 ± 0.017 |
| U4 | 0.993 | 1.466 ± 0.021 | 1.043 ± 0.020 |
| U6 | 0.588 | 1.207 ± 0.016 | 0.605 ± 0.017 |
| L0 | 0.862 | 0.852 ± 0.009 | — |
| L2 | 0.883 | 0.872 ± 0.010 | — |
| L4 | 0.903 | 0.893 ± 0.012 | — |
| L6 | 0.919 | 0.903 ± 0.012 | — |
| L8 | 0.883 | 0.894 ± 0.011 | — |

The largest relative midpoint difference is 1.7% for L and 5.1% for the across-first U family. Agreement varies by point. For example, across-first U2 exceeds the central marker by 0.055 with a simulation error of 0.017. The plotted half-width there is only 0.004. U6 has a much wider published half-width of 0.221. The U6 midpoint alone is a weak test.

The earlier 32-configuration, 24³ × 12 pilot gave 0.347 ± 0.116 for L8 and 0.596 ± 0.186 for U0. Both move much closer to the paper in this run. The volume, sampler, thermalisation and statistics all changed, so the improvement cannot be attributed to one change.

## Where the U splits

For the U, the quark and antiquark sit at (±d/2, 8). We compare ℒ(2, y) with ℒ(0, y) on the same configurations. A positive difference means the density two sites to either side exceeds the central value. The table uses the across-first path, which goes d/2 steps horizontally before rising eight steps. The first row uses the plotted difference in Fig. 8a.

| Side minus centre | d = 0 | d = 2 | d = 4 | d = 6 |
|---|---:|---:|---:|---:|
| Paper, y = 4 | −0.923 | −0.557 | −0.060 | +0.196 |
| Simulation, y = 4 | −0.892 ± 0.037 | −0.593 ± 0.016 | −0.104 ± 0.018 | +0.207 ± 0.011 |
| Simulation, y = 5 | −1.009 ± 0.026 | −0.572 ± 0.018 | +0.060 ± 0.016 | +0.341 ± 0.017 |
| Simulation, y = 6 | −2.041 ± 0.033 | −0.749 ± 0.018 | +0.558 ± 0.013 | +0.537 ± 0.017 |

At d = 4 the profile is nearly flat near the axis at y = 4. One step to the side the difference is −0.007 ± 0.012. By y = 5 there is a dip, consistent with Sec. III C. At d = 6 we see two peaks already at the halfway plane. Their signal at (2, 4) is 0.812 ± 0.014, compared with 0.784 in the paper.

The staircase operator instead crosses at several heights along the arm. At d = 6 and y = 4 it gives a side-minus-centre difference of **−0.235 ± 0.013**. Changing just the path to across-first lowers the central density by **0.602 ± 0.009** and raises the contrast by **0.442 ± 0.014**. At d = 4 and y = 5 the staircase contrast is still −0.272 ± 0.017. The clear dependence on the spatial path at short T limits any inference about a physical splitting threshold.

The staircase was the original operator. The d = 6 alternative was planned from the start and we added the d = 2 and 4 alternatives after looking at early measurements. Those additional comparisons are exploratory. The paper leaves the precise lattice path open.

## The two L arms and the energy ratio

For L8, ℒ(0, 4) exceeds the interior ℒ(4, 4) by **0.742 ± 0.017**. The equal-arm geometry makes the horizontal measurement equivalent under interchange of the axes. Increasing the horizontal separation from 0 to 8 changes the vertical midpoint by only 0.041 ± 0.007. At the gluon itself L8 gives 25.083 ± 0.023, compared with 25.111 in the paper.

At the vertical midpoint the longitudinal electric signal exceeds the transverse one by 0.282 ± 0.011. The transverse magnetic magnitude exceeds the longitudinal one by 0.051 ± 0.009, using the negative signs of the subtracted magnetic signals. This is the component ordering described in Sec. III B. The [L8](results/components-L8.png), [across-first U6](results/components-U6-corner.png) and [staircase U6](results/components-U6.png) panels use a common scale. The [field table](results/fields.csv) retains all signs and the full range.

The dimensionless midpoint **energy** ratio H(U0)/H(L0) is **2.09 ± 0.16**. The paired difference H(U0) − 2.25 H(L0) is −0.031 ± 0.031. This is compatible with 9/4 at the midpoint. At the charges the ratio is 2.216 ± 0.002, a small but resolved deviation. The [full energy profile](results/casimir.csv) does not support exact pointwise scaling.

## How stable is the comparison?

The main T = 2 estimate uses all 48 temporal origins. To test time dependence, we repeated T = 2, 3, 4 using the same eight origins per configuration for each duration, rotating those origins along the chain. All three use the same 266 configurations and every spatial translation.

| Matched midpoint | T = 2 | T = 3 | T = 4 |
|---|---:|---:|---:|
| U6, staircase | 1.136 ± 0.042 | 0.952 ± 0.188 | −0.561 ± 0.540 |
| U6, across first | 0.567 ± 0.039 | 0.528 ± 0.196 | −1.041 ± 0.851 |
| L8 | 0.875 ± 0.046 | 0.825 ± 0.147 | 1.417 ± 0.467 |

The matched T = 3 minus T = 2 change is −0.039 ± 0.191 for across-first U6. Its mean loop weight falls from about 0.18 to 0.005 at T = 4, amplifying noise in the connected ratio. The staircase U6 shift from T = 2 to 4 is −1.697 ± 0.539. Negative estimates are retained. These data do not establish a plateau. The odd T stencil also differs because the midpoint lies between time slices. See [weights](results/weights.csv) and [paired differences](results/contrasts.csv).

![Splitting at three heights and matched loop-duration estimates](results/sensitivity.png)

The dimensionless mean plaquette was 0.613632 ± 0.000018. Its means in the two halves were 0.613640 and 0.613624. Its estimated integrated autocorrelation time of 1.58 configurations corresponds to roughly 84 independent measurements of that observable. Effective counts differ by observable. These checks cannot certify equilibration of every slow mode of a single chain.

Errors use 19 contiguous blocks of 14 configurations with the entire ratio recomputed for each deletion. Varying the block length from 1 to 38 gives standard errors of 0.0168–0.0195 for the across-first U6 midpoint and 0.0108–0.0156 for the L8 midpoint. The U6 contrast remains positive for the across-first path in both halves (+0.225, +0.190) and negative for the staircase (−0.221, −0.250). See [the plaquette history](results/history.png), [correlations](results/diagnostics.csv) and [split and block checks](results/stability.csv).

## Reproducibility

This is an independent simulation with a specialised C++ driver checked against QMKit Python. The original authors used MILC v6. The measurements depend on the assumed loop duration, smearing convention, probe centring, update schedule and source paths. A direct QMKit calculation at five sources and three probe sites across eight time origins on saved configuration 30 agreed within 5.46 × 10⁻⁹ lattice units. Separately, direct block omission reproduced all 6,912 Lagrangian values and uncertainties. The [check log](checks/validation.txt) and [instructions](README.md) describe the tests and how to rebuild the tables from per-configuration moments.

For a ground-state comparison, the next measurement would need enough precision at larger T to test convergence of the two paths, ideally on independently thermalised chains. The current result supports a quantitative comparison of the finite-duration fields.
