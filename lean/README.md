# Proofs about QMKit's algorithms

Lean 4 proofs about the algorithms of QMKit: that a recurrence, a loop, a search or a sum gives what it is meant to give, and how far off it can be. [`coverage.md`](coverage.md) goes through the library function by function. Nothing else in QMKit
needs Lean: not the library, not the site, not `tools/check_all.sh`. Lean and Mathlib are v4.36.0.

## What is proved

These are the main statements about the time step, the grid, the solvers, feedback, the fluid and four labs, and gauge theories. Those about the rest of the library are in [`coverage.md`](coverage.md), and those about Feynman diagrams, from the symmetries up to the rates, in [`standard-model.md`](standard-model.md). The proofs use exact arithmetic and include error models for the search for levels and for `density.expect` in JavaScript. They use no `sorry` and no axioms beyond Lean's three standard ones.

| Statement | Lean | Used by |
|---|---|---|
| The transform inverts, and $\sum\lvert X\rvert^2 = n \sum\lvert x\rvert^2$; the inverse by conjugation is the inverse | `idft_dft`, `dft_idft`, `sumSq_dft`, `idft_eq_conj_dft_conj` | every grid |
| The fast transforms of `js/qmkit.js` give that sum: radix 2, the transform along the rows of a 2D grid, which leaves its output in bit-reversed order, the way back from there, and Bluestein's for every other length. Two stages done in one are the two stages | `radix2_eq`, `down_eq`, `up_eq`, `up_down`, `fourDown_eq`, `fourUp_eq`, `bluestein_eq` | every grid in JavaScript |
| The index arithmetic in `toK` and the one in `splitStep` give each FFT bin the same momentum, $n$ even or odd; every bin is read once | `freq_src`, `srcJS_eq_src`, `srcEquiv`, `freq_of_even`, `freq_mem` | every grid |
| `toK` is $\phi(k_m) = \frac{dx}{\sqrt{2\pi}} \sum \psi_j e^{-ik_m x_j}$; `fromK` undoes it; $`\sum\lvert\phi\rvert^2\,dk = \sum\lvert\psi\rvert^2\,dx`$ | `Grid.toK_eq`, `Grid.fromK_toK`, `Grid.toK_parseval` | every grid |
| With $V = 0$ the time step is exact for every plane wave on the grid | `Grid.kinetic_planeWave` | `evolve1d`, `evolve2d` |
| A `linspace(-π/dx, π/dx, n)` axis is too wide by $n/(n-1)$ | `Grid.linspace_spacing` | nothing here; the slip that section 8 of [`docs/notes/design.md`](../docs/notes/design.md) warns of |
| The step conserves the norm for every real $V$ and every $dt$, in 1D, in 2D and with a vector potential | `step_keeps`, `turnBins_keeps`, `kinetic2D_keeps`, `kineticA_keeps`, `gauge_keeps` | `evolve1d`, `evolve2d` |
| A step by $-dt$ undoes a step by $dt$, vector potential or not, if there is no mask | `step_back`, `turnBins_neg`, `kinetic2D_neg`, `kineticA_neg` | `evolve1d`, `evolve2d` |
| Merging the half steps, and changing gauge only at the ends, give the plain steps | `merged_eq`, `merged_gauge` | `evolve2d` |
| What is left plus what `absorbed` holds is constant, for any real mask | `books_close`, `absorbed_density` | `evolve2d` |
| One Strang step is within $dt^3\big(\lVert[A,[A,B]]\rVert/24 + \lVert[B,[A,B]]\rVert/12\big)$ of $e^{dt(A+B)}$, and $N$ steps within $N$ times that | `Strang.strang_error`, `Strang.strang_global_error` | any split step |
| The same for the 1D loop itself against $e^{-iHt/\hbar}$, $H$ the grid's Hamiltonian | `strang_mulVec`, `Grid.evolve1d_error` | `evolve1d` |
| The same for the 2D loop, for the one with a vector potential, whose two splittings add up, and for one with a mask $w = e^{-\gamma dt} > 0$, which is the potential $-i\hbar\gamma$ | `evolve2d_error`, `evolve2d_error_field`, `masked_error`, `masked_error_inside` | `evolve2d`, `evolve1d` with a mask |
| **The 1D loop against the Schrödinger equation** on a ring as long as the grid. To the error of the step comes $`t\,\frac{\hbar\,dk^2}{2m}\,\varepsilon\sqrt n`$, with $\varepsilon$ the largest that $\sum k^2\lvert c_k\rvert$ gets over the Fourier coefficients $c_k$ which the grid does not keep. The kinetic energy of all others is exact | `Grid.evolve1d_continuum`, `Grid.samples_error`, `Grid.grid_kinetic`, `Grid.wave_curve` | `evolve1d` |
| No two momenta on a 2D grid can be coupled by a resonance of the step when $dt \cdot E_\text{max}/\hbar < 2\pi$, $E_\text{max}$ taken over both axes | `no_step_resonance` | the choice of $dt$ in the site's labs |
| Kinks up to $R$ either side of the straight path miss the propagator by at most $(2/\pi) \texttt{zone}/R$ of its size | `Paths.fresnel`, `Paths.kinks_error` | the path-integral lab |
| `variances` stand still under the filter, nothing else with $\texttt{xx} \ge 0$ does, uncertainty allows them, and `purity` is their $\hbar/2\sqrt{\det}$ | `Atom.settled`, `Atom.settled_unique`, `Atom.settled_physical`, `Atom.purity_eq` | `feedback.oscillator` |
| The variances get there from every start. How far off they are, as $\mathrm{tr}(V^{-1}V') + \mathrm{tr}(V'^{-1}V) - 4$, falls at the rate $4\eta k\cdot\texttt{xx}$ at least | `Atom.settles`, `Atom.apart_le` | the same |
| No force that holds a steady state has a mean energy below `floor`, whatever it makes of the record, and every `control` is above it | `Atom.floor_le`, `Atom.floor_lt_energy` | the same |
| The loop is stable for every $\texttt{gain} > 0$ and $\texttt{stiffness} > -\omega^2$, and `wander` is the only state in which it rests | `Atom.loop_stable`, `Atom.wander_rests`, `Atom.wander_unique` | `control` |
| At one price on the force squared, `control(gain)` with its usual stiffness costs least of all forces that hold a steady state | `Atom.control_is_best` | `control` |
| `_push` and `_stir` are the integrals over the step of what a force and the kicks do | `Atom.push_eq`, `Atom.stir_eq` | `stepper` |
| A step of any length turns a state that uncertainty allows into one that it allows, so a run is never refused half way | `Atom.after_physical` | `stepper` |
| $ℒ - \tfrac12 \sum ℬ^2$ is $\rho\to G\rho + \rho G^\dagger + \sum(1 - \eta)L\rho L^\dagger$ with the `G` of the code, and a jump without its middle is the same equation | `Monitor.split_eq`, `Monitor.middle_out`, `Monitor.middle_tells` | `lindblad.monitor` |
| Whatever the records say and however long the step is, a density matrix comes out as one, and its trace is never 0 | `Monitor.step_state` | the same |
| **The mean of a step** over its records, each with the chance that the step itself gives it, is the master equation's to within a constant times $dt^3$. These chances add up to 1 to the same order, not exactly. It is a Strang step with the parts $ℒ - \tfrac12ℬ^2$ and $\tfrac12ℬ^2$. For one watched jump beside any number that are not | `Monitor.mean_step`, `Monitor.mean_step_error`, `Monitor.chances_whole`, `Monitor.mean_raw`, `Monitor.gauss_exp` | the same |
| With nothing missed a pure state stays pure, and the step done on $\psi$ is the same step | `Monitor.step_pure` | the same |
| A step of the Gross–Pitaevskii equation keeps the atoms and can be undone, whatever the potentials. Its kick is the exact motion without the kinetic energy | `Fluid.fluidStep_keeps`, `Fluid.fluidStep_back`, `Fluid.kick_solves` | `evolve2d` with `g`, `js/fluid.js` |
| The fluid at rest stays calm if $`\hbar(\pi^2/dx^2 + \pi^2/dy^2)\,dt/2m + 2\arctan(g n_0\,dt/\hbar) < \pi`$, and a wave past that limit grows in every step | `Fluid.calm_on_grid`, `Fluid.ripple_calm`, `Fluid.ripple_boils` | `longestStep`, and `longest_step` of `fluid.gas` |
| For a given displacement the sign and distance select candidates. Only mutual sole candidates survive, with each endpoint used at most once and earlier indices in order | `FluidLink.candidate_iff`, `FluidLink.mem_links_iff`, `FluidLink.matching`, `FluidLink.links_ordered` | `fluid.link` |
| At a periodic seam the shortest step reverses sign on reversal, even at a tie. A scan of $m$ against $n$ detections makes $mn$ candidate tests and returns the same ordered pairs as the matching rule | `FluidPeriodic.shortest`, `FluidPeriodic.step_neg`, `FluidScan.comparisons`, `FluidScan.links_eq` | `fluid.link` in exact arithmetic |
| A fixed budget of short and long intervals fixes the last observation time. Decisions only require flags at observed times | `FluidSchedule.spend`, `FluidSchedule.budget`, `FluidSchedule.causal`, `FluidSchedule.endpoint` | `fluid.next_gap` |
| One pair query per cell suffices for both directions. For arbitrary pair oracles, no deterministic exact algorithm can always use fewer | `FluidNearestScan.links_eq`, `FluidQuery.optimal`, `FluidStream.scheduled` | `fluid.nearest` and an exact streaming model |
| How to choose the spacing of nine noisy measurements, including the sharp error and the cost of bisection | `FluidResolution.minimax`, `FluidResolution.finite_optimum`, `FluidResolution.comparisons_sharp`, `FluidResolution.response_rate` | exact stencil and response model |
| The best additive score at each exact frame count, the smallest sufficient count, and the loss from imperfect scores | `FluidAllocation.work`, `FluidAllocation.leastBudget_spec`, `FluidAllocation.order_regret`, `FluidAllocation.order_schedule` | executable Lean planner |
| Mutual strict minima reject ties even in a crowded picture and include all sole links | `FluidNearest.scan_iff`, `FluidNearest.mem_links_iff`, `FluidNearest.matching`, `FluidNearest.of_sole` | `fluid.nearest` |
| A speed bound, position error and spacing suffice for recovery in complete periodic pictures. Skipping pictures preserves identity if every gap on both schedules satisfies the bounds | `FluidSampling.safe_of_motion`, `FluidSampling.recover`, `FluidSampling.thinning` | `fluid.nearest` on periodic frames |
| A loop that answers $\gamma_k \partial n_k/\partial t$ with no $\gamma_k < 0$ never raises the energy, whatever the state | `FluidLoop.energy_rate`, `FluidLoop.loop_rate`, `FluidLoop.loop_cools` | `cool`, and `loop` of `fluid.gas` |
| Sound under the loop fades as $e^{-\Gamma t}$; an answer $T$ late damps at $\Gamma\cos\omega T$ to first order in $\Gamma$ | `FluidLoop.fades`, `FluidLoop.fades_within`, `FluidLoop.late_rate` | the same |
| A loop that looks every $\tau$ and holds its answer cools a wave exactly up to a certain $\Gamma$, given in closed form, whether it takes the rate from two looks or knows it | `FluidLoop.look_limit`, `FluidLoop.look_never`, `FluidLoop.followed_fades` | `fastestFading`, and `fastest_fading` of `fluid.gas` |
| A continuously damped sound mode loses exactly the recorded energy at any step size. Error in state and loss is at most a constant times $1/N^2$ for $N$ steps over a fixed time. The loop and its setup take $7+10N$ scalar arithmetic operations | `DampedMode.balance`, `DampedMode.fixed_time`, `DampedMode.loss_error`, `DampedMode.work` | `fluid.damped_mode` |
| Light that is only on or off, by the sign of $\partial n/\partial t$ at each place itself, takes energy out at any strength, if it answers at once | `FluidLoop.switch_cools` | `cool` with `switched` |
| A loop with a camera that looks every $\tau$: its gains are those at which the Kalman filter stands still, for light of any strength above 0, some noise, and $\omega\tau$ no multiple of $\pi$ | `Camera.steadyGains_rest` | `steadyGains` |
| But for new noise, what that filter has wrong is multiplied at every look by a matrix whose eigenvalues both have the size $\rho < 1$. So it dies out in the long run, though it may grow from one look to the next, and filter and loop together cool a wave exactly up to the limit of a loop that knows the rate | `Camera.error_shrinks`, `Camera.error_alone`, `Camera.camera_loop` | `cool` with `camera` |
| With a camera that looks all the time, its gains are those of the settled filter of `feedback.oscillator` | `FluidLoop.camera_gains` | the same |
| In a tridiagonal matrix less $\lambda$, as many pivots are negative as there are levels below $\lambda$. With `tiny` for a pivot of 0 the count is still between those below $\lambda - \texttt{tiny}$ and those below $\lambda$ | `Levels.count_eq_below`, `Levels.guarded_count` | `sturmCount` |
| **With every operation rounded**, and pivots that overflow, the count lies between the levels below $\lambda - \delta$ and those below $\lambda + \delta$. For the matrix of the code $\delta$ is about $10^{-16}$ of the range that its levels can lie in | `Levels.sturmCount_between` | the same |
| So no level is left out: the $i$-th number of the list is within $\delta + (i + 1)w$ of the $i$-th level, $w$ the width at which the halving ends, which is the last digit | `Levels.lowest_exact`, `Levels.lowest_rounded` | `solve1d.eigen` and `lattice` in JavaScript and Rust |
| **The levels of the grid against those of the Schrödinger equation**, for $V$ continuous, $V \ge v$ and $V'' \le M$ with $M \ge 0$. If a true state with $i$ zeros has the energy $E$, the level $i$ of the grid is nowhere below $E - dx^2\big(m(E - v)^2/3\hbar^2 + M/12\big)$. Nor is it above $E + dx^2\big(m(E - v)^2/3\hbar^2 + M/8\big)/(1 - \kappa)$, if $`\kappa = m(E - v)\,dx^2/3\hbar^2`$ is below 1 | `GridError.grid_error`, `GridError.level_ge`, `GridError.level_le` | `solve1d.eigen` in every language |
| **The same with jumps in $V$**, as in a finite well. Each jump of the height $J$ adds at most $\lvert J\rvert\min\big(\tfrac q2,\ \lvert\delta\rvert q + q^{3/2}\big)$ on either side, with $`q = dx\sqrt{2m(E - v)}/\hbar`$ and $\delta$ how far the jump is off the middle between two points, as a share of $dx$. Where a point is right at the jump, $\delta$ is $\theta - \tfrac12$ if $V$ there holds the share $\theta$ of it | `GridError.grid_error_jumps`, `GridError.grid_levels` | the same |
| **Sturm's theorem.** For every number of zeros there is a true state, in a potential made of any finite number of continuous pieces. It is the only one of its energy, and more zeros mean more energy. So the number of zeros says which level is which | `GridError.exists_state`, `GridError.one_state`, `GridError.more_zeros_lt` | the same |
| **The states of the grid.** If all levels but the $i$-th are $g$ or more away from the true energy, the state $i$ is the true one up to a factor and an error of the length $`\sqrt L\,\hbar^2 D\,dx^2/24mg`$, where $D$ is the largest $\lvert\psi''''\rvert$ and $L$ the distance of the walls | `GridError.state_near`, `GridError.grid_state`, `GridError.curve_twice` | the same |
| Each round of the inverse iteration makes the share of every other state smaller by $a/g$ against that of the wanted one, $a$ and $g$ the distances of the shift from its level and from the nearest of the others that are not taken out | `GridError.inverse_iteration` | `solve1d.eigen` in JavaScript and Rust |
| **Numerov's rule.** `mismatch` is 0 exactly at the $n$ levels of a symmetric matrix, unless $V - E$ is exactly $`6\hbar^2/m\,dx^2`$ at some point, where the rule divides by 0. One of them is within $`\tfrac{7}{960}\,\hbar^2 K\,dx^4\sqrt L/m`$ of each true level, for a state normalised on the grid with $`\lvert\psi^{(6)}\rvert \le K`$. None is below the same level of `eigen`, and the values that the code makes up for $V$ at the walls change none | `GridError.mismatch_zero`, `GridError.numerov_near`, `GridError.numerov_level`, `GridError.numerov_ge`, `GridError.walls_do_not_count` | `solve1d.shoot` |
| In an empty box the levels are $`(2\hbar^2/m\,dx^2)\sin^2\theta`$ with $\theta = (i + 1)\pi/2(n + 1)$: too low by a share between $\tfrac13\theta^2(1 - \tfrac{2}{15}\theta^2)$ and $\tfrac13\theta^2$ | `GridError.box_level`, `GridError.box_error`, `GridError.box_state` | the same |
| `piecewise`: a region's matrix carries $\psi$ and $\psi'$ across, has the determinant 1, and is real where the wave number is imaginary too. The `r` and `t` of the code are the only ones for which neither jumps anywhere, and nothing is divided by 0 | `Transfer.region_solves`, `Transfer.total_good`, `Transfer.matching`, `Transfer.matching_unique`, `Transfer.den_ne` | `scatter`, the tunnelling lab |
| $R + T = 1$ for any number of steps, wells and barriers in a row, and $R = 1$ if nothing can get out on the right | `Transfer.flux`, `Transfer.all_back` | the same |
| `period` gives the period $r$ of the powers of $a$ if the reading is the whole number next to $kQ/r$, $k$ and $r$ have no common factor and $Q \ge N^2$. Whatever the reading, it gives 0 or a multiple of $r$ | `Shor.period_found`, `Shor.period_multiple`, `Shor.loop_convergent` | `shor` |
| If $r$ is even and $a^{r/2}$ is not $-1$ modulo $N$, the first greatest common divisor in `factors` is a proper factor of $N$ | `Shor.factor_found` | the same |
| The closed forms of `amplitude` and `probability` are the Fourier transform of the comb and its mean over all offsets, and `power` gives $a^e \bmod N$ | `Shor.comb_eq`, `Shor.amplitude_eq`, `Shor.probability_eq`, `Shor.power_eq` | the same |
| Flow along $k$, flow across it and quantum pressure add up to the kinetic energy, where $\psi$ is not 0 and for the slopes that are put in | `Fluid.along_across`, `Fluid.flow_and_pressure` | `spectra` |
| The slit lab's wave solves the free Schrödinger equation. Along each path of the pilot wave the share of $\lvert\psi\rvert^2$ below the particle stays the same, so the paths land where Born's rule puts the dots | `SlitPaths.wave_moves`, `SlitPaths.share_kept` | the interpretations lab |
| Two paths never meet, and behind slits placed like mirror images none crosses the middle | `SlitPaths.never_meet`, `SlitPaths.middle_kept` | the same |
| From the double commutator of CSL to the loss of a body moved by $\Delta$: the sum over pairs with $e^{-s^2/4r_C^2} - e^{-(s-\Delta)^2/4r_C^2}$, factors of $\pi$ and 2 included | `Collapse.double_commutator`, `Collapse.loss_shifted`, `Collapse.loss_point` | the collapse lab |
| That loss is never negative, and never more than for a point of the same mass | `Collapse.loss_nonneg`, `Collapse.loss_le_point` | the same |
| Its mean over directions, and for a point its mean over a flight | `Collapse.directions`, `Collapse.directions_close`, `Collapse.flight_mean` | `share`, `meanShare` |
| Light from six sides pushes a slow atom near the middle of a quadrupole field by $-\alpha v - \kappa z$, in every direction, for the code's own sum over 18 parts of the light | `Cooling.slow_push`, `Cooling.damping_pos` | `cooling`, the cooling arcade |
| The kicks of single photons and that friction balance at `kT`, which is nowhere below $\hbar\gamma/2$, and lowest at one detuning | `Cooling.balance`, `Cooling.coldest_least`, `Cooling.coldest_only` | the same |
| Perturbation theory: Bloch's recursion solves $`(H_0 + \lambda V)\,\Omega = \Omega\,a`$ in every power of $\lambda$, and its Hermitian form has orthonormal states | `Perturbation.solves`, `Perturbation.solves_hermitian`, `Perturbation.orthonormal`, `Perturbation.hermitian` | `perturb.expand` |
| An energy of the sum up to the order $N$ is within $C\lvert\lambda\rvert^{N+1}$ of a true level, for small $\lambda$ | `Perturbation.close` | `Series.at` in `perturb` |
| Light through filters and wave plates: the four numbers that the lab keeps are those of the field, for any row and any mixture. Perfect filters leave half the product of $\cos^2$ from each to the next, so 0 for two that are crossed, an eighth with a third at 45° between them, and at least $`\tfrac12(1 - \pi^2/4N)`$ for $N$ equal steps | `Polarisers.filter_right`, `Polarisers.plate_right`, `Polarisers.row_eq`, `Polarisers.crossed`, `Polarisers.eighth`, `Polarisers.ladder_least` | the three polarisers |
| Two masses joined by gravity: twice the size of what comes out negative in the partial transpose is $\max\big(0, g\lvert\sin(\Phi/2)\rvert - (1 - g^2)/2\big)$, for any four phases | `Gravity.turned_ge`, `Gravity.turned_least` | `entanglement`, `known` |
| Where that is above 0 the pair is no mixture of states in which each mass has its own, so it is entangled | `Gravity.entangled` | the same |
| That number is the pair's concurrence: the least mean over all ways to mix the pair from pure states. Where it is 0 the pair is such a mixture, so it is not entangled | `Gravity.conc_ge`, `Gravity.conc_reached`, `Gravity.not_entangled` | the same |
| It is above 0 where $`\lvert\sin(\Phi/2)\rvert > \sinh\gamma t`$: never if $\gamma$ is at least half the rate of $\Phi$, and from the start if it is less | `Gravity.entangles_iff`, `Gravity.never`, `Gravity.soon` | `entangles`, `verdict` |
| A clock of two levels in two places: its contrast, when it is first gone, and that with uneven levels it never is | `Clock.part_sq`, `Clock.half_part`, `Clock.not_before`, `Clock.part_ge` | the clock lab |
| With many parts at the lab's rates the fringe never comes back whole | `Clock.overlap_whole`, `Clock.rates_irrational`, `Clock.never_whole` | `overlap`, `rates` |
| The squeezed ion's formula is the size of the paper's, never below $1/\sqrt{\cosh 2r}$, and whole again after half a turn and not before | `Clock.squeezed`, `Clock.squeezed_least`, `Clock.squeezed_between` | the scheme `ion` |
| Three places: the chance as one beat for each pair, how two beats add up, and the difference between the two steps up | `Clock.three_places`, `Clock.beats`, `Clock.bend` | the scheme `three` |
| A chip with a mirror outside reflects as one mirror, and its light follows the chip's own modes by $1/F$ of what they move. A Gaussian beam turned by $\alpha$ keeps $e^{-(\pi w\alpha/\lambda)^2}$ of itself | `Laser.front_best`, `Laser.phase_slope`, `Laser.follows`, `Laser.tilted_right` | the laser lab |
| Above threshold the light in a pumped crystal has exactly one strength at which gain and loss are equal, also if the crystal takes some of its own light, and exactly one share of excited ions balances the photons of a fibre | `Laser.net_falls`, `Laser.settles_once`, `Laser.threshold_right`, `Laser.fibre_once` | the same |
| Between two mirrors a beam stays if $0 < g_1g_2 < 1$, and after switching on the light rings with $\omega^2 = (r - 1)k/\tau\tau_c - \gamma^2$ | `Laser.stable_iff`, `Laser.beam_returns`, `Laser.axis_only`, `Laser.rings` | the same |
| A pulse from a laser that is held back leaves exactly one share of the gain, less of it the more it finds. The pulse $\mathrm{sech}(t/T)^{1+i\beta}$ of a laser whose modes run in step comes back to itself after a round trip, as Haus's equation asks | `LaserPulses.left_once`, `LaserPulses.left_less`, `LaserPulses.haus`, `LaserPulses.soliton` | the same |
| Weak light grows to $Gn_0 + S$ photons in an amplifier, with a spread that no amplifier avoids: the noise figure is at least $2 - 1/G$. Strong light follows Frantz and Nodvik's formula | `LaserAmplifier.mean_right`, `LaserAmplifier.spread_right`, `LaserAmplifier.figure_least`, `LaserAmplifier.frantz` | [`LaserAmplifier.lean`](QMKitChecks/LaserAmplifier.lean) |
| **Bose and Fermi, in general.** The mean numbers $1/(e^x + 1)$ and $1/(e^x - 1)$ from the weights of a level, the first also for a level among any others. Each differs from the classical $e^{-x}$ by itself times $e^{-x}$, one below and one above | `Statistics.fermi_level`, `Statistics.bose_mean`, `Statistics.classical_sub_fermi`, `Statistics.bose_sub_classical`, `Statistics.alike` | `fermi`, `condensate`, the Fermi lab |
| One fermion in each of the lowest levels has the least energy of all fillings, and if no two levels are equal no other has it. At a temperature, Fermi's mean number is the only one with the least free energy | `Statistics.lowest_filling`, `Statistics.lowest_unique`, `Statistics.free_energy_least`, `Statistics.free_energy_unique` | the same |
| $N$ fermions on levels at equal distances have the fillings of $N$ bosons, each with $N(N-1)/2$ more energy. So one sum of states serves both, $\prod 1/(1 - q^k)$, and one draw | `TrapLine.staircase_energy`, `TrapLine.sum_bosons`, `TrapLine.sum_fermions`, `TrapLine.draw_iff` | the Fermi lab |
| **A trapped Fermi gas** has one chemical potential for each temperature, and each of its atoms more than $3kT$ and more than $\tfrac34E_F$, however cold. Its picture adds up to its atoms | `FermiTrap.level_root`, `FermiTrap.energy_gt_classical`, `FermiTrap.energy_gt_floor`, `FermiTrap.column_adds` | `fermi` |
| Fermions and a condensate mix as long as $k_F < 2\pi m_r^2a_{BB}/m_Fm_Ba_{BF}^2$, whether they push or pull. The two can lie side by side, each pure, exactly from $\tfrac{15}8$ of that on. Two spin states of one density are stable up to $k_F\lvert a\rvert = \pi/2$ | `Mixture.bent_iff`, `Mixture.limit_si`, `Mixture.apart_iff`, `Mixture.spins_iff`, `Mixture.stoner` | the Fermi lab |
| On a square lattice in a field: the hop back is the conjugate, with no field the energies lie in $[-4, 4]$, at half a flux quantum $E^2 = 4(\cos^2 k_x + \cos^2 k_y)$ and so $\lvert E\rvert \le 2\sqrt2$, the large gap at every $p/q$ has $t = 1$, and no edge state is faster than 2 | `Hofstadter.hop_conj`, `Hofstadter.square_bound`, `Hofstadter.half_flux_char`, `Hofstadter.half_flux_bound`, `Hofstadter.main_gap`, `Hofstadter.speed_bound` | the Hofstadter lab |
| **Which anomalies a gauge theory can have.** For any product of simple groups and U(1)s and any fermions, all triangles vanish exactly if the sums of $A$, $T q$ and $q q' q''$ over states do, and one boson with two gravitons exactly if the sums of $q$ do | `Anomalies.free_iff`, `Anomalies.gravity_iff` | `anomalies` of `js/gauge.js` |
| $T$ and $A$ of every representation of SU(3), of two indices of SU($n$), and the parity that Witten's condition asks for | `GaugeReps.su3_square`, `GaugeReps.su3_cube`, `GaugeReps.pairs`, `GaugeReps.doublets` | `representation` |
| Every solution of $dg/d\ln\mu = bg^3/16\pi^2$ has a straight $1/\alpha$ and ends before its pole, and several U(1)s run in a straight matrix | `GaugeRunning.straight`, `GaugeRunning.pole`, `GaugeRunning.mixed_iff` | `run` |
| The Standard Model is free of anomalies for any number of generations, and with other hypercharges it is not | `GaugeTheories.sm_free`, `GaugeTheories.sm_only` | the tests |
| At every filling of the Standard Model's vertices charge, quarks and leptons are kept, and so they are over the outer lines of any diagram, loops or not | `StandardModel.vertices_balance`, `StandardModel.diagram_balance` | the Standard Model lab |
| The equation for the strong coupling is its running with two loops, and has one solution | `StandardModel.running_solves`, `StandardModel.running_one` | the same |
| How much of a particle the $W$ meets, for which forces and speeds a mirror image is what nature does, and the angles of what flies out | `Handedness.left_part`, `Handedness.same_iff`, `Handedness.both_swapped`, `Handedness.cosine_solves` | the same |
| The seven diagrams of the electron's magnetism with two loops add up to the same in every gauge | `TwoLoops.sum_seven` | the same |
| Any number of qubits in any state, entangled with each other and with anything else, arrive when they are teleported one by one, up to the half turns of `register`. Every list of answers is equally likely, and without it Bob's qubits are an even mixture | `TeleportRegister.register_goes`, `TeleportRegister.register_eq`, `TeleportRegister.register_chance`, `TeleportRegister.register_early` | `teleport`, the teleportation lab |
| Entanglement swapped with two worn pairs: the outer two are in the state that the middle's answer names, the wears multiply, and over all answers nothing is left. Without entanglement the sizes of the three correlations add up to 1 at most | `TeleportRegister.swapped`, `TeleportRegister.swap_eq`, `TeleportRegister.swap_unsorted`, `TeleportRegister.separate_le` | the same |
| The waves in a crystal with one optic axis or three indices, their walk-off, the $\sin x/x$ of a crystal's length and the $2/\pi$ of poling | `Crystals.extra_root`, `Crystals.fresnel_root`, `Crystals.walk_off`, `Crystals.slices`, `Crystals.poled` | `js/crystals.js`, [photon pairs](../docs/spdc.md) |
| A photon's purity is 1 at most, and 1 for a product. Half-entangled polarisations have the best Bell value $2\sqrt{1 + V^2}$. Doubling keeps the power, and $\tanh$ solves it. A focus gives at most what a wide beam would | `Crystals.purity_most`, `Crystals.purity_product`, `Crystals.bell_most`, `Crystals.power_kept`, `Crystals.doubled`, `Crystals.focus_most`, `Crystals.round_beam` | the same |
| In [quantum pool](../docs/quantum-pool.md), `meets` gives the first time at which two balls touch, and a hit keeps momentum, energy and angular momentum and undoes itself | `Pool.meets_first`, `Pool.meets_never`, `Pool.knock_keeps`, `Pool.knock_twice` | the pool lab |
| Beams drawn from a Gaussian wave are spread as the wave is, whenever it is cut, and those that have met nothing land where $\lvert\psi\rvert^2$ says | `Pool.beam_law`, `Pool.flight_law`, `Pool.beams_land` | the same |
| Thinning the branches by lot gives every branch its own weight on average, keeps exactly as many as there is room for, and leaves the sum of the weights as it was | `Pool.kept_mean`, `Pool.kept_whole`, `Pool.room_right` | the same |
| The collapse leaves every branch its weight on average, until the code drops those below a millionth, which moves no chance by more than what is dropped. What it does to a wave is what a weak reading of its place does, the kick $\hbar^2/4V$ included | `Pool.weigh_mean`, `Pool.drop_small`, `Pool.read_wave`, `Pool.read_square`, `Pool.read_rate` | the same |
| **What the pool leaves out.** A cushion's fringes move no chance by more than $e^{-d^2/2\sigma^2}$, with $d$ the distance of the wave's middle from it. Branches added as chances and not as waves move none by more than the overlaps of the other balls' waves, $e^{-d^2/8s^2}$ for one whose middle is $d$ apart in two of them | `Pool.mirror_error`, `Pool.records`, `Pool.recoil` | the same |
| **Gravity from gravitons**, for [the lab of universes](../docs/universe.md#gravity): from the Lagrangian of a faint wave, in any coordinates, two bodies at rest pull by Newton's law. For the same $G$ in the action, a mass of the graviton makes that 4/3 as strong close by and Brans and Dicke's field $`1 + 1/(2\omega + 3)`$ times, and what is as fast as light feels neither, but that a mass lets gravity fade far away | `Gravitons.newton`, `Gravitons.heavy_newton`, `Gravitons.scalar_rest`, `Gravitons.fast_same` | `weakness` |
| A graviton has two states, and five with a mass | `Gravitons.two_states`, `Gravitons.five_states` | the same lab |
| With $n$ extra dimensions its copies below $E$ are as many as the volume of a ball says, and gravity is as strong as can be between $M_D$ and $2M_D$, for $n$ from 2 to 6 | `PlanckLine.copies`, `PlanckLine.own_scale` | `weakness`, `reaches` |
| No kind of dark matter in that lab tips a scale, and an axion has the mass that pions give it | `DarkMatter.kinds_free`, `DarkMatter.axion_mass` | `withDark`, `axionMass` |
| Its film of matter that clumps solves Newton's law in a universe that grows, and a flat box is as good as space until sheets of matter cross | `Clumping.in_log`, `Clumping.sheets_push`, `Clumping.sheets_move` | `grown`, `Growing` |
| For [a galaxy that turns](../docs/galaxy.md): only what is within the orbit pulls, the curve is level exactly if the density falls as $1/r^2$, and the halos have the mass that the code gives | `Galaxy.mean_newton`, `Galaxy.flat_iff`, `Galaxy.cusp_mass`, `Galaxy.lump_mass` | the universe lab |
| A graviton with a mass never makes an orbit faster, a scalar field at most by $\sqrt{1+\alpha}$, and a rolled-up dimension of the size $R$ by about $e^{-r/R}$. With MOND $`\sqrt{GMa_0} \le v^2 \le GM/r + \sqrt{GMa_0}`$ | `Galaxy.faded_le`, `Galaxy.scalar_speed`, `Galaxy.rolled_near`, `Galaxy.mond_floor`, `Galaxy.mond_roof` | the same |

## Variable time steps and event times

[`AdaptiveODE.lean`](QMKitChecks/AdaptiveODE.lean) gives textbook bounds in exact arithmetic, independent of the library's fixed-step routines.

- `AdaptiveODE.global_error` applies to a sequence of accepted steps. If each step of length $h$ amplifies differences by at most $1+Lh$ and its local error is at most $rh$, then over time $T$ the error from exact initial data is at most $rT e^{LT}$.
- For forward Euler, a change in velocity bounded by $Ks$ after time $s$ gives a local error at most $Kh^2/2$ (`euler_defect`). Thus a maximum step $H$ gives $r=KH/2$ (`euler_error`). Alternatively, `controlled_error` chooses $h=2r/K$ using each interval's own bound, clipped to the remaining time. If $K=0$ it takes all the time left. With every $K$ at most $M$, at most $MT/(2r)$ steps end strictly before the horizon (`steps_before_end`). Obtaining the bounds costs extra.
- `event_error` needs a continuous event function increasing at least as fast as $m>0$, certified endpoint signs and a uniform sample error $ε$ including between mesh points. Starting with bracket radius $R$, at most $n$ midpoint evaluations give a time error at most the larger of $R/2^n$ and $2ε/m$. The search stops early if a sample cannot resolve the sign. `accelerated_crossing` proves this for the Euler line of $y'=2t$ at the threshold $y=20$.

### Hamiltonian variations

[HamiltonianVariation.lean](QMKitChecks/HamiltonianVariation.lean) follows the signed area between two tangent columns for one canonical pair. They use the same symmetric Hessian at each step, which may change between steps. An exact implicit midpoint solve preserves the area (`midpoint_keeps`). For inexact solves, `trajectory_error` bounds the total area drift by a sum of products of the measured increment residuals and midpoint components. This controls area, without providing a trajectory error estimate. Forward Euler multiplies the area by one plus the squared step times the determinant of the Hessian (`euler_area`).

## What is not

- **The code.** The theorems are about the definitions in these files. `bridge/compare.py` holds the Python, JavaScript and Rust
  code against those definitions on random inputs, and `tools/check_all.sh` runs it. That is sampling, not proof: change a
  formula in the code and it fails, but only the Lean file says what the new formula conserves.
- **Rounding.** The precision bounds for `density.expect` assume finite results and the scalar rounding rule. They do not cover overflow. In the search for levels each operation may be off by a share $u$ and, where numbers underflow, by a little more, and may
  give $\pm\infty$ beyond some size. That double precision is like that is the standard's promise, and an assumption here.
- **Rounding in the states.** `inverse_iteration` is in exact arithmetic, and says nothing where the start has no share of the wanted state. Tests hold the states against each other. Python and Julia find levels and states with LAPACK. The proofs about counting and rounding do not cover that. Those about the grid do, but for LAPACK's own rounding, because the matrix is the same.
- **Other people's fast transforms.** The proofs are about the ones in `js/qmkit.js`. Rust uses `rustfft`, Python NumPy's, Julia FFTW and the graphics card a radix 2 of its own. That these give the same sum is tested.
- **That a solution of the Schrödinger equation is smooth enough.** `evolve1d_continuum` takes one whose Fourier coefficients fall off as given. That a smooth potential keeps them so is known, and not proved here. In 2D the loop is compared with the exact evolution of the grid only.
- **Levels where $V$ has a corner that points down**, or no largest $V''$ for another reason than a jump, such as $1/x$. A corner that points up is fine.
- **The states where $V$ jumps, and Numerov's rule there.** `grid_state` needs a $\psi$ with four derivatives and `numerov_near` one with six. With a jump Numerov's levels are no better than those of `eigen`. Which level of the rule is the one near $E$ is known where the levels lie further apart than the errors (`numerov_level`).
- **That a jump halfway between two points costs only $dx^2$.** It does in every example tried, and $dx^{3/2}$ is what is proved.
- **From the master equation to the filter.** That a watched oscillator stays Gaussian, and that its means and variances obey the equations
  that `Feedback.lean` starts from, needs Itô's calculus, which Mathlib does not have yet. SymPy derives it instead. "Holds a steady state" means here that the
  averages of $x^2$, $p^2$ and $xp$ of the estimates stand still, by those equations. That the filter's equation has a solution is taken for granted.
- **That the spectra hold all the energy of a state on the grid.** They do not, and `Rings.rings_miss` says exactly what is missing: the waves two points long, which have no slope on the grid but their full $k^2$ in a step and in `energy`, the corners beyond the last ring, and the slopes at points where $\psi$ is exactly 0.
  In a fluid that the grid resolves neither holds much: 0.4% of the kinetic energy for two vortices and some sound on 64 × 64 points.
- **How far off a single run of `monitor` is, and its mean with several watched jumps.** `mean_step` is about one. The code draws its record from a normal law, whose mean and spread are those of the step's own chances but for a power of $dt$. What that adds is not bounded. SymPy finds the order of the mean error on small systems with fractions for entries.
- **How long sound stays linear.** That a small wave of the Gross–Pitaevskii equation obeys $\ddot n = -\omega^2n - k^2V$, from which `FluidLoop.lean` starts, is proved, with a bound on what the equation does besides at one moment (`SmallWaves.sound`, `SmallWaves.rest_le`, `SmallWaves.step_slope`). How long a solution stays near such a wave is not.
  That the equations have a solution is taken for granted, and the loop has no greatest depth here.
- **The camera's gains with a blur.** No filter of its kind has less wrong in the long run than the one with `steadyGains`, and the best one gets there from every start (`BestGains.best_le`, `BestGains.gains_settle`). The blur of the camera and the least gain that `memory` sets are not in it.
- **A mask that is 0, and the loop with $g$.** `masked_error` needs $w > 0$ everywhere. The equation with $g\lvert\psi\rvert^2$ is not linear, and its step has no bound here.
- **The path integrator of the pilot wave.** There is exactly one path from each start (`SlitPaths.path_exists`, `SlitPaths.path_unique`), and the lab's tables of chance say where it ends. How well the lab's steps follow it is tested: the share at the end of a path is that at its start to better than $10^{-8}$.
- **The sum behind `share` for a ball.** The integral that it adds up is proved, for every body and for the ball (`Collapse.loss_ball`). That 10 or 20 points on each stretch are enough is tested. The limits that experiments set have no proof.
- **Waves that bend round a pool ball.** The beams hit as hard discs do. `tests/symbolic/pool.py` holds them against the exact waves in numbers, and [the guide](../docs/quantum-pool.md) has the table. That 400 and 10 beams are enough is tested. Readings are proved for a table without edges (`Pool.read_square`). That the code then sets a middle beyond a cushion on it, and moves apart balls that lie in each other, are rules of the lab.
- **The clocks' physics.** The redshifts are to first order in $1/c^2$, and the proofs start from them. What the lasers do to the phase of a falling atom itself is not in them.

The error bound shows the order for certain, and is a useful number only for smooth potentials or coarse grids: it is about
7 to 16 times the worst case on small 1D examples, and says nothing for the tunnelling lab's wall (bound 23, true error 0.002).
That is the time step. For a jump the bound is 20 to 300 times the true error, the more the finer the grid if the jump is halfway between two points. The bound on the grid's levels is otherwise about twice the true error in an empty box, 5 times for the lowest levels of an oscillator, and 40 times for the lowest pair of the double well in
[`docs/states.md`](../docs/states.md#any-potential), where $V''$ is largest at the walls and the wave is not.

## What turned up

In the lab of universes, three slips, all too small to see. The line of gravity with a scalar field was below Einstein's by the share $`1/(2\omega + 3)`$, which is four in a million, and has to be above by as much: the measured
$G$ holds the scalar's pull already, and what is fast doesn't feel it. In the film of matter that clumps the gas got half a push before light let it go, which made ripples 0.3% stronger and hid most of an error of 0.4% from
the length of the steps. Both are gone, with shorter steps. And `grown` let the gas go one stage of a step too soon, which was 0.003%.

In `js/fluid.js`, three limits that early versions had wrong. The first took steps up to $dx^2/\pi$, which leaves out the push of the atoms on each other, so
a fluid at rest boiled within 200 steps of 0.29 with points 1 apart, where the limit is 0.2657. And its loop pulled on waves too short for the pace at which
it looks, which heated a thin fluid at some settings of the lab. The third was in the filter for the camera. It used the gains of a camera that looks all the time, multiplied by the time
between looks, and in strong light those feed the filter's own errors. `steadyGains` has replaced them.

Light that only switches on and off does not heat by itself, however strong it is (`switch_cools`). It does when a filter stands between the fluid and the switch, for which `fluid.py` has an
example, or when it holds its answer for too long.

In `lowest`, which finds levels and states in JavaScript and Rust, the levels were right and two kinds of state were wrong. Where two levels differ by less than about $10^{-12}$, as in two wells with a high wall between them, both got the same
state, or two that overlap. And where a level is on the diagonal of the matrix to the last bit, as the middle one of an empty box with 3 points, its state was not a number, because a pivot of 0 made numbers too large to square.
Each level now starts its search from another place and is kept apart from those just below it, twice in each round. Once was not enough for three or more equal levels under walls of $10^{16}$. And that pivot is replaced by one of the size of the rounding.

In the four labs on interpretations, collapse, gravity and clocks, no mistake. The story of the clock with many parts says that its hands hardly ever all meet again. With the lab's rates that is never.

[`docs/states.md`](../docs/states.md#any-potential) said that the energies on a grid are too low. On a fine grid they are. On one of a few points they can be too high as well: the fourth level of the oscillator between
walls at $\pm6$ comes out at 3.60 with 9 points, not 3.50. The guide now says so.

In `lattice`, a real one. With an even number of cells, rounding could put the crystal momentum $-\pi/d$ at the other edge of the zone, where the same state has its plane waves one place further on. `packet` and `populations` then looked for them in the wrong place: in 12.8% of random settings with up to 38 cells the shares of the bands came out wrong, for that one momentum.
The fold now has a slack of $10^{-9}$ of the zone.

In the tunnelling lab, `averageT` added up 1200 wave numbers. Behind two thick walls far apart a resonance can be narrower than the distance between them: at the energy 9, two walls of 16, 1 thick and 5 apart, with a packet of the spread 1, it gave 0.0076 where 0.0026 is right. In 45 of 889 random settings with two walls it was off by more than 0.0005. It now looks closer wherever the phase of $t$ turns, which it does by half a turn across every resonance.

Smaller ones: `wells.finite` divided by 0 for a well of the depth $10^{-16}$, and lost digits of the energy before that. `levels.follow` in Python ended in a recursion error where $H$ jumps right at the time 0. The Galton lab said that a board that is watched at every row gives the bell curve. With the ball coming in from both sides and a phase between them its first peg still interferes, and the curve is another one (`Galton.first_peg`).

In quantum pool, two, both found by comparing the odds with many ordinary shots, and mended before the lab was published. A look gave a ball a sharp place and left its velocity just as sharp, which Heisenberg does not allow: right after the strike it made one shot go in 91% of the time instead of 77%.
And of a ball that lies against a cushion, the beams that started beyond the cushion had not been turned round, so it dropped in 3% of the shots instead of 5%.

In the other algorithms, no mistake. One note: the comment on `TUNNEL` in `demos/parts/sim.js` sets the limit on $dt$ from $k_x$
alone. That is right for a straight wall, which does not touch $k_y$. A pillar couples both, and `no_step_resonance` then asks
for $dt$ below 0.01357, just under the 0.014 in use. Running the lab's own code at 0.014, with the default pillar and with a high
wide one, less than one part in ten million of the wave ends up at the spurious energies, so nothing on the page is wrong.

## Symbolic checks

These SymPy scripts in [`tests/symbolic/`](../tests/symbolic) run with the other tests and need neither Lean nor Wolfram.

- `feedback.py` starts from the master equation of a watched oscillator and derives every closed form of `feedback`: the filter, `variances`, `purity`, `control`
  and its price, `energy`, `floor`, their limits, and the integrals in `stepper`. It holds them against the library's own Python code, which it runs on symbols.
- `monitor.py` derives the split step for any jumps, the mean and the spread of its record, and the four ways to write a strength. Then it does the step as a power
  series in $\sqrt{dt}$. On average it is off by $dt^3$ if the watched jumps commute, and by $dt^2$ in an example where they do not.
- `fluid.py` starts from the Gross–Pitaevskii equation and derives the formulas of [the quantum fluid](../docs/quantum-fluid.md): its units, the balance of atoms, momentum and
  energy, sound and what the loop does to it, the limits on the step and on the loop, the camera's heat, noise and gains, the budget between scales, the spectra at any wave number, a
  vortex's spectrum, other ways to damp, and a vortex between round walls.
  `fluid.wls` does most of it once more in the Wolfram Language.
- `gauge.py` works out $T$, $A$ and $b$ for [gauge theories](../docs/gauge.md) from the states themselves, every triangle of one generation and of SU(5) from matrices, and the three numbers
  of one loop. `gauge.wls` does it a third way.
- `standard-model.py` derives the rules of $W$, $Z$, photon and Higgs from the Lagrangian, and with them and traces of $\gamma$ matrices works out ten reactions of [the Standard Model lab](../docs/standard-model.md) a second time, every interference included. `standard-model-equations.py` reads the equations and the Lagrangian that the lab writes beside a diagram, and works them out. `standard-model.wls` derives the textbook formulas that the lab's own tests use. `standard-model-madgraph.mjs` compares $\lvertℳ\rvert^2$ with MadGraph5_aMC@NLO, for every choice of helicities in 47 reactions.
- `spdc.py` derives the waves in a crystal and what the photons of a pair share for [photon pairs](../docs/spdc.md), and works out indices, periods, purities and rates a second time. `spdc.wls` does the derivations a third way.
- `two-loops.py` works out the seven diagrams of the electron's magnetism with two loops in any covariant gauge, from traces in $D$ dimensions and integration by parts, and counts the diagrams with up to 13 loops.
- `teleport.py` sends qubits one by one and measures the middle of two worn pairs, from the state of all of them, and holds `register`, `swap` and `intact` against what is left. `teleport.wls` does it for three qubits in the Wolfram Language.

The Wolfram paclet's own tests have a few of the same formulas by another route, such as the best force from `RiccatiSolve`. They are a second opinion: nothing here rests on them.

## Expectation values in JavaScript

[`Expectation.lean`](QMKitChecks/Expectation.lean) follows both loops of `density.expect` in [`js/qmkit.js`](../js/qmkit.js). A state vector of length $n>1$ takes $2n^2$ complex products. A density matrix takes $n^2$. A single entry always takes the matrix branch. Both take $n^2$ complex additions, counting the first addition to zero (`state_cost`, `matrix_cost`). The counts exclude indexing, conjugation and argument checks.

For a state vector, let $P$ be the sum of the absolute values of the supplied amplitudes and $D$ the sum of their absolute error bounds. Suppose the supplied matrix entries have absolute value at most $M$ and error at most $E$. At each pair of indices, let $R$, $S$ and $T$ bound the absolute errors in forming the amplitude product, multiplying by the matrix entry and adding to the running total, each on its computed operands. Then `state_bound` bounds the absolute error in the expectation by

```math
M(2PD+D^2) + E(P+D)^2 + n^2(MR+S+T).
```

The state need not be normalised. With separate bounds for each entry, `state_error` and `matrix_error` give the corresponding sums for both loops.

### From the precision to the error

[`ExpectationRoundoff.lean`](QMKitChecks/ExpectationRoundoff.lean) starts with `Levels.Rounds`. Assume each real operation with exact result $x$ gives a finite number within $u|x|+\eta$ of it. The bound includes all four products and two sums or differences within a complex multiplication, and the two additions to the running total. For round-to-nearest binary64, use $u=2^{-53}$ and $\eta=2^{-1075}$ when the operations stay finite.

Put $m=n^2$, $G=(1+2u)^m$, $r=4u+2u^2$ and $b=(6+4u)\eta$. Let $W$ be the sum of the absolute values of the terms before rounding. For a matrix these are $|\rho_{ij}||A_{ji}|$, and for a vector they are $|A_{ij}||\psi_i||\psi_j|$. The absolute errors on the supplied inputs are at most

```math
\begin{aligned}
\text{matrix}\quad & [G(1+r)-1]W + Gm(b+2\eta),
\\ \text{vector}\quad & [G(1+r)^2-1]W + G\left[m(b+2\eta) + b(1+r)\sum_{ij}|A_{ij}|\right].
\end{aligned}
```

The extra term in `state_roundoff` is there because the first product can underflow before multiplication by the matrix entry. Neither this bound nor `matrix_roundoff` divides by the expectation. Use the input terms of `state_error` or `matrix_error` as well if the supplied values are uncertain.

For a bound linear in the number of terms, take $k=1$ for a density matrix and $k=2$ for a state vector. When $4u(m+2k) \le 1$, `factor_linear` bounds the coefficient of $W$ by $4u(m+2k)$. In this range `matrix_linear` and `state_linear` give the simpler bounds

```math
\begin{aligned}
\text{matrix}\quad & 4u(m+2)W + 18m\eta,
\\ \text{vector}\quad & 4u(m+4)W + 18m\eta + 14\eta \sum_{ij}|A_{ij}|.
\end{aligned}
```

Only the coefficients have this scaling. Both $W$ and the sum of absolute entries may grow with the size of the problem. [The comparison](bridge/expectation_roundoff.py) uses exact rational arithmetic to check the bounds on JavaScript results, including cancellation and underflow.

## Coverage

[`coverage.md`](coverage.md) lists every public function of the library, what only JavaScript has, and what the labs work out themselves, with what is proved about each, where, and what is open. `bridge/coverage.py` holds the list against the code and the proofs.
It fails for a public function without a row there. A row may say that nothing is proved yet.

[`physlib_QuantumMechanics`](https://github.com/TonyXTYan/physlib_QuantumMechanics) and
[`physlib_QuantumOptics`](https://github.com/TonyXTYan/physlib_QuantumOptics) prove many of the closed forms, among them the wells, barriers, Rabi
oscillations, Bragg pulses, Bell's inequality and two photons at a mirror.
[`physlib_ColdAtoms`](https://github.com/TonyXTYan/physlib_ColdAtoms) gives the structure factor of a uniform gas, the energy in a moving frame and the motion of a vortex pair.
[`docs/proofs.md`](../docs/proofs.md) relates each result to the formula it covers and explains the assumptions behind the vortex paths.

### Locating and following zeros

[FluidCentre](QMKitChecks/FluidCentre.lean) models the four corners in anticlockwise order. A nearly singular plane fit can locate a zero poorly even if each reading is accurate. The separate accuracy check takes the largest absolute row sum of the inverse slopes after conversion to physical units. It refuses a singular fit even though the locator itself returns the middle of the cell.

[FluidFaces](QMKitChecks/FluidFaces.lean), [FluidWalk](QMKitChecks/FluidWalk.lean) and [FluidTracks](QMKitChecks/FluidTracks.lean) follow the phase samples all the way to the ordered paths. The [comparison](bridge/check_tracks.py) checks the complete result against Python, including the coordinates of every masked and ambiguous cell. It also checks the locator on affine fields with either orientation.

[FluidStability](QMKitChecks/FluidStability.lean) tests whether each visible edge stays clear of a half turn after allowing for phase error at both ends and rounding in both subtractions. An accepted stack keeps the same ordered result even if a phase wraps. The missing samples must stay missing and all other samples must stay visible.

[FluidInclusion](QMKitChecks/FluidInclusion.lean) starts at the clipped centre and tests whether a square around it lies in the cell and admits a contraction. It bounds the first step and the derivative of the correction across the square. The caller supplies bounds on the field error at the centre and the derivative error on the square. [The comparisons](bridge/check_stability.py) exercise both tests, including curved fields whose corner readings agree with an affine field.

[FluidInterval](QMKitChecks/FluidInterval.lean) tests four complex readings at each of two times. This first test requires the same fitted slopes at both times. Even a small change in a slope can cause refusal while the zero stays still, as [one example](QMKitChecks/FluidIntervalCheck.lean) shows. The two clipped centres define a straight path for a square, while the zero inside can move nonlinearly. [The proof](QMKitChecks/FluidIntervalCheck.lean) uses measurement and curvature bounds to control the first step and spatial contraction at every intermediate time. [The join test](QMKitChecks/FluidIntervalJoin.lean) checks that an endpoint error square fits in the next uniqueness square, using common coordinates.

[The examples](bridge/check_interval.py) include two positive zeros that stay fixed or exchange places between identical endpoint fields. They start from known analytic positions and test proposed intervals and joins. They include competing branches and a seam with supplied coordinate lifts.

[FluidSlope](QMKitChecks/FluidSlope.lean) lets the fitted slopes change. It replaces each pair by its mean and charges the largest change to any corner component to the error budget. This charge is the smallest possible for equalising the slopes. [FluidRadius](QMKitChecks/FluidRadius.lean) then computes the least radius that passes this test, if any radius passes.

The [grid search](bridge/discovery.py) takes a rectangular sequence of complex readings as pairs of numbers, with `None` for missing data. It uses neither starting positions nor a target count. Rows run towards increasing y. For a square window of side `stride * spacing`, supply `error` including temporal interpolation and two spatial Taylor bounds `lx` and `ly` in window coordinates. These must cover mixed variation. Each elementary tile must satisfy the same hypotheses with the spatial bounds divided by `stride²`. The grid has no periodic wrap. Use exact fractions for measurements or include input rounding in the error.

[FluidExclusion](QMKitChecks/FluidExclusion.lean) rules out a zero throughout a tile when all eight readings of one component lie strictly on the same side beyond the error margin. [FluidFlags](QMKitChecks/FluidFlags.lean) proves that four bits per sample suffice. [FluidSearch](QMKitChecks/FluidSearch.lean) proves that no unmasked window containing a zero is skipped under sound exclusion. The number of distinct windows tested is bounded by the number of surviving unmasked tiles times the square of the stride. This bound excludes the grid scan and pairwise comparisons.

The [experiment](bridge/check_discovery.py) searches overlapping windows in noisy stationary and exchanging fields with changing slopes. It drops duplicate paths by containment, requires separation of retained paths and joins only unambiguous neighbours. The result lists tracks and two sets of tile indices per interval, `masked` and `undecided`. Gaps give no evidence for creation or loss. The comparison replays the local decisions, centres, radii, signs and endpoint containments in Lean. The Python search and the regularity bounds of the synthetic movies are checked separately. This experiment does not change `Gas.vortices` or `worldlines`.

[Adaptive time sampling](bridge/check_refinement.py) begins with two measurements, bisecting any interval with unresolved tiles up to a depth cap. Midpoints are fresh readings. [FluidTimeSearch](QMKitChecks/FluidTimeSearch.lean) proves that the time intervals cover the input span and that each failed leaf reaches the cap. With a cap of d the search requests at most 2ᵈ + 1 frames. For n final intervals it uses n + 1 frames and runs 2n − 1 spatial tests. This counts calls, excluding the cost of the work inside each call. Each of the four measured schedules is replayed in Lean from its spatial verdicts.

On the noisy exchange, depth seven recovered both paths with 64 frames and 45,728 window tests. [Early stopping](QMKitChecks/FluidPrune.lean) reduced this to 4,849 tests with identical tracks, links, frames and unresolved tiles. A single masked tile or a tile with no passing window forces a split. At the depth cap the search still reports all usable patches. The regular grid took 129 frames and 6,392 tests. These counts exclude the grid scan and the cost of comparing windows.

### Comparing populations across frames

The [periodic experiment](bridge/check_periodic.py) extends the grid across each boundary. Use one period per axis, omitting the repeated endpoint, and supply bounds valid across both seams. [FluidLift](QMKitChecks/FluidLift.lean) finds the unique translation that puts an endpoint error square inside a uniqueness square narrower than a period. Half-period ties are refused. For separation of swept boxes, testing the nearest translation of the two midpoints suffices on each axis. The four measured paths travel through nine seam joins, including three at corners.

The [population comparison](bridge/check_population.py) follows three zeros moving to the right. The observed mean falls when the rightmost zero leaves the region. [FluidPopulation](QMKitChecks/FluidPopulation.lean) separates the sum of matched displacements divided by the final count from the remaining effect of changing membership. It also reports the mean displacement per confirmed pair. A limit on each additional displacement gives an interval for the survivor mean under all extensions of the matching. The inputs must include a genuine partial matching and reliable error radii.

Use two observations from the same search. An uncertainty interval crossing the viewing boundary, an unresolved tile or a missing reading prevents a complete observation. At least one confirmed pair is needed. For periodic coordinates use `periodic_endpoints` on a complete run so the same lift is used throughout each path.

[FluidContact](QMKitChecks/FluidContact.lean) brackets zero crossings of a separately measured scalar level. Strictly opposite signs after allowing for the reading errors guarantee at least one crossing for a continuous level. A temporal Taylor bound encloses all such times. Counting one pair creation or disappearance requires extra evidence about the model and uniqueness of the crossing. These experiments are independent of the production tracking API.

Three further checks explore what a measurement can establish. These are Lean models and experiments in the bridge.

- [FluidEvents](QMKitChecks/FluidEvents.lean) looks for a turn in time with evidence on both sides. Independent counts and a continuous fold parameter can then place a contact between two sections.
- [FluidRefine](QMKitChecks/FluidRefine.lean) asks for a fresh midpoint sample whenever the bound on phase change is too large. At maximum depth $d$ it asks for at most $2^d+1$ distinct positions. The guarantee needs valid local rate bounds and a bound on the circular measurement error.
- [FluidObservation](QMKitChecks/FluidObservation.lean) compares [two pairs of intensity readings](bridge/check_observation.py) under a calibrated change. The sign decision is withheld if the resulting interval includes zero.

### How a core responds to a perturbation

The [moving-zero check](bridge/core_protocol.md) is an algorithm experiment in the bridge. The input is a three by three patch of density, the orientation of a simple zero and bounds on the errors.
For a field written as a pair of real functions, let $J$ be its spatial derivative. Compare two motions with the same $J$ at a zero, when the partial time derivative changes by $-b$ times the first column of $J$ turned anticlockwise by a right angle.
For a density Hessian $H$ and known orientation $s$, the velocity change is $s b (-H_{xy}, H_{xx})/\sqrt{\det H}$. This is an instantaneous comparison.

- [FluidCurvature](QMKitChecks/FluidCurvature.lean) proves exactness on quadratics and sharp noise bounds for the three second differences.
- [FluidResponse](QMKitChecks/FluidResponse.lean) checks whether the determinant stays positive and both error bounds fit. Its rational test agrees with the real one.
- [FluidCore](QMKitChecks/FluidCore.lean) combines sample, mesh and centring errors. For an entry with a bound $a h^2+c/h^2$, halving both spacings improves the bound exactly when the truncation term exceeds four times the noise term.
- [FluidCurvatureError](QMKitChecks/FluidCurvatureError.lean) bounds the clean differences by fourth derivatives. Bounds on the change of curvature between the fitted centre and the zero cover a misplaced centre.
- [FluidLimit](QMKitChecks/FluidLimit.lean) proves convergence and eventual acceptance for positive definite curvature and any fixed positive tolerance. The centre error must vanish and the sample error divided by the square of the smaller spacing must tend to zero. With fixed positive noise and bounded measured leading curvature, refinement eventually forces refusal.
- [FluidResponseRound](QMKitChecks/FluidResponseRound.lean) checks each rounded operation by its residual. An accepted result includes the rounding error of the velocity. A rejection proves the exact guard would refuse. Ambiguous cases stay undecided.

The [moving cores](bridge/check_core.py) have known solutions. [One check](bridge/CoreGuard.lean) starts with the nine samples as exact rationals. [Another](bridge/check_rounded.py) replays binary64 operations and repeats the test after charging the discrepancy between the exact stencil and the stored entries.
The proofs require derivative bounds, a bound on the location error and a supplied orientation. The replay assumes exact residual checks and faithfully reported operations. The binary64 simulator and the field sampler are tested separately.

## Checking

With [elan](https://github.com/leanprover/elan), which fetches the pinned Lean by itself, in this folder:

```sh
lake exe cache get                        # Mathlib, already built; without it the build takes most of an hour
lake build
lake env python3 bridge/check_core.py --lean  # synthetic moving zeros and rational decisions, with NumPy
lake env python3 bridge/check_rounded.py       # rounded replay and boundary cases
lake env python3 bridge/check_interval.py      # moving squares and joins between frames
lake env python3 bridge/check_search.py        # exhaustive small grids, folds and masks
lake env python3 bridge/check_discovery.py     # finding both paths in noisy movies
lake env python3 bridge/check_periodic.py      # repeated boundary and corner crossings
lake env python3 bridge/check_schedule.py      # every flag history for blocks of up to five intervals
lake env python3 bridge/check_nearest_scan.py # streaming versus dense, with ties and unequal sizes
lake env python3 bridge/check_resolution.py   # exact spacing selection versus exhaustive search
lake env python3 bridge/check_allocation.py   # exact budgets, threshold searches and optimal plans
lake env python3 bridge/check_nearest.py       # both matching rules on periodic pictures
lake env python3 bridge/check_population.py    # movement, membership and level crossings
lake env python3 bridge/check_refinement.py    # longer comparison with early stopping
lake env python3 bridge/check_stability.py     # phase errors and squares around fitted centres
lake env python3 bridge/check_tracks.py        # ordered paths, masks and four-corner fits
lake env python3 bridge/check_observation.py   # calibrated pairs of intensity images
lake env lean scripts/CheckAxioms.lean    # fails on `sorry` or any axiom beyond Lean's three standard ones
```

[`lean.yml`](../.github/workflows/lean.yml) runs these on GitHub when something in this folder changes.

Without Lean, from the top of the repository:

```sh
python3 lean/bridge/compare.py            # the code against the formulas; needs NumPy and Node
python3 lean/bridge/coverage.py           # is every function in coverage.md, and every theorem there in Lean?
python3 lean/bridge/leading_term.py       # the error's first term is -[A,[A,B]]/24 - [B,[A,B]]/12; needs SymPy
python3 tests/symbolic/feedback.py        # the formulas of `feedback`, from the master equation; needs SymPy
python3 tests/symbolic/monitor.py         # the step of `lindblad.monitor`; needs SymPy and NumPy
python3 tests/symbolic/fluid.py           # the formulas of the quantum fluid; needs SymPy and NumPy
python3 tests/symbolic/laser.py           # the formulas of the laser lab; needs SymPy
python3 tests/symbolic/hofstadter.py      # the formulas of the Hofstadter lab; needs SymPy
python3 tests/symbolic/standard-model.py  # the diagrams of the Standard Model lab; needs SymPy, NumPy and Node
python3 tests/symbolic/standard-model-equations.py  # the equations that it writes; needs NumPy and Node
python3 tests/symbolic/two-loops.py       # the electron's magnetism with two loops; needs SymPy and Node
python3 tests/symbolic/spdc.py            # crystals and photon pairs; needs SymPy and NumPy
python3 tests/symbolic/pool.py            # the formulas of quantum pool, and its beams against exact waves; needs SymPy and NumPy
python3 tests/symbolic/teleport.py        # a register sent one by one, and entanglement swapped; needs SymPy
```

`bridge/model.py` is the Lean definitions written out in NumPy by hand, and so is each `_model.py` in `bridge/parts/`, which goes with the cases beside it. If a definition changes in one, change it in the other.
