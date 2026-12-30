# What is proved about each function

One section for each module of the library, then the code that only JavaScript has, then the labs. `Fock.counts` is the theorem `counts` in [`QMKitChecks/Fock.lean`](QMKitChecks/Fock.lean), and what a theorem says
exactly stands above it there. *Physlib* means a theorem from one of the three physics libraries that [`docs/proofs.md`](../docs/proofs.md) links to. The proofs use exact arithmetic and include error models for the search for levels and for `density.expect` in JavaScript.

A row says what a mistake in the code would run into. **Open** under a table is what has no proof, and why. [`bridge/compare.py`](bridge/compare.py) holds the code against the definitions that the theorems are about, and checks that every
public function of the library is on this page and that every theorem named here exists.

## bell

| Function | What is proved | Theorem |
|---|---|---|
| `probabilities`, `correlation` | they follow from the singlet itself, mixed with white noise until `visibility` is left | `Plain.singlet_chance`, `Plain.singlet_correlation` |
| `local_correlation` | it is the mean over a hidden arrow, each side telling the half that it lies in | `Records.local_eq` |
| `chsh` | 2 at most for that model, $2\sqrt2$ times the visibility at most for the singlet, and that much is reached | `Records.local_chsh`, `Plain.chsh_most`, `Plain.chsh_reached` |
| `estimate` | `sigma_E` is the spread that is left for $E$ after the counts, if all chances were alike before | `Records.estimate_eq` |

## bragg

| Function | What is proved | Theorem |
|---|---|---|
| `Pulse.drive`, `Pulse.envelope` | the tones and the shapes, and their areas | `Bragg.tones_eq`, `Bragg.two_tones`, `Bragg.rise_le`, `Bragg.areas` |
| `Pulse.amplitudes`, `Pulse.transfer`, `Pulse.trace` | every step is unitary to $10^{-16}$, meets the conditions of the fourth order, and is exact without light or without energies | `Bragg.carry_error`, `Bragg.fourth_order`, `Bragg.light_exact`, `Bragg.no_light`, `Bragg.no_turning`, `Bragg.step_length` |
| `effective_rabi`, `two_level` | the products and the sine that they stand for. For order 1 and a square pulse *physlib* bounds what leaving out the other states costs | `Bragg.effectiveRabi_eq`, `Bragg.detuning`, `Bragg.twoLevel_share` |

**Open:** a number for the error of a step where light and energies both act, and what cutting the ladder costs. Counting hops gives a bound larger than 1 for the pulses in use.

## cavity

| Function | What is proved | Theorem |
|---|---|---|
| `JaynesCummings.excited`, `JaynesCummings.rabi` | the sum is the chance to find the atom excited, from the solution of the Schrödinger equation for light with any amplitudes | `Cavity.atom_moves`, `Cavity.excited_eq` |
| `JaynesCummings.levels`, `jaynes_cummings` | the two energies of each pair, and there are no others | `Cavity.levels_eq` |

## condensate

| Function | What is proved | Theorem |
|---|---|---|
| `slab_mode` | for a fixed profile, scaling thickness and coupling together preserves the interaction energy, and the squared frequency gives the Bogoliubov dispersion | `SlabMode.scale`, `SlabMode.dispersion` |
| `polylog` | the sum and both expansions near 1 are within $2\cdot10^{-15}$ of $`\mathrm{Li}_s`$ | `Polylog.loop_error`, `Polylog.li_two_near`, `Polylog.li_three_near`, `Polylog.li_four_near` |
| `Trap.chemical` | the parabola with this chemical potential holds the condensed atoms | `Trap.chemical_holds` |
| `Trap.fraction`, `Trap.fugacity` | each equation has one root, and the halving comes to it. At the critical temperature the thermal cloud holds all atoms and no more | `Trap.critical`, `Trap.fraction_root`, `Trap.fraction_halves`, `Trap.fugacity_root`, `Trap.fugacity_halves` |
| `Trap.scales` | the closed form without interaction, and with it that the loop is the method of Runge and Kutta | `Trap.free_growth`, `Trap.step_kutta`, `Trap.step_line`, `Trap.growth_energy` |
| `Trap.cloud`, `Trap.core`, `Trap.column` | each picture adds up to the atoms it stands for | `Trap.thermal_adds`, `Trap.core_adds`, `Trap.core_free_adds`, `Trap.core_depth` |

**Open:** how far `scales` is from the exact motion with interaction. That the condensed part obeys $f + kf^{2/5} = 1 - t^3$ is a model.

## conventions

| Function | What is proved | Theorem |
|---|---|---|
| `convert` | there and back, and through any third convention, gives the same, and the numbers in the tables name one thing | `Edges.turn_back`, `Edges.turn_through`, `Edges.widths_agree`, `Edges.decays_agree`, `Edges.depths_agree` |
| `Fourier.from_core`, `Fourier.to_core`, `fourier` | they undo each other and keep the weight | `Edges.fourier_core`, `Edges.fourier_back`, `Edges.fourier_weight` |
| `InfiniteWell.k`, `InfiniteWell.mean_x`, `InfiniteWell.sigma_x`, `InfiniteWell.sigma_p`, `InfiniteWell.x_matrix`, `FiniteWell` | the signs of a centred well. The rest is `wells` with the letters changed | `Edges.centred_sign` |

## cooling

| Function | What is proved | Theorem |
|---|---|---|
| `trap`: `LightTrap.rates` | how each beam is divided among the three lines, the steady state of the optical Bloch equations for an atom at rest, and that no part is taken faster than $\gamma/2$ | `Cooling.share_light`, `Cooling.share_alike`, `Cooling.at_rest`, `Cooling.taken_most` |
| `LightTrap.force`, `damping`, `stiffness` | slow atoms near the middle feel this friction and this spring, in every direction | `Cooling.slow_push`, `Cooling.force_rest`, `Cooling.damping_pos` |
| `kT` | where the kicks of the photons and the friction balance, and where every mean energy goes | `Cooling.balance`, `Cooling.out_third`, `Cooling.warms` |
| `coldest` | the lowest `kT` for its light, and at no other detuning | `Cooling.coldest_least`, `Cooling.coldest_only`, `Cooling.doppler_limit` |

**Open:** which light saturates a *moving* atom. The formula goes between two limits that are right, and [the guide](../docs/laser-cooling.md#which-light-saturates-an-atom) holds it against the optical Bloch equations in numbers.

## density

| Function | What is proved | Theorem |
|---|---|---|
| `reduce`, `partial_trace`, `pure` | the two agree, count every state of the whole once, keep the trace, and make a state of a state | `Density.covers`, `Density.reduce_eq`, `Density.trace_kept`, `Density.stays_state` |
| `expect` | it is $`\mathrm{Tr}\,\rho A`$, and real where it should be | `Plain.expect_trace`, `Plain.expect_pure`, `Plain.expect_real` |
| `expect` in JavaScript | errors in the input and in each complex operation. The state and matrix loops take $2n^2$ and $n^2$ complex products respectively, with $n^2$ additions each | `Expectation.state_exact`, `Expectation.matrix_exact`, `Expectation.state_cost`, `Expectation.matrix_cost`, `Expectation.state_error`, `Expectation.matrix_error`, `Expectation.state_bound` |
| [`expect` in JavaScript](README.md#expectation-values-in-javascript) | absolute rounding error from the input and the precision, if each real operation is finite and satisfies `Levels.Rounds`. This includes cancellation and the allowance for underflow | `ExpectationRoundoff.matrix_roundoff`, `ExpectationRoundoff.state_roundoff`, `ExpectationRoundoff.product_error_bound`, `ExpectationRoundoff.sum_roundoff` |
| `expect` in JavaScript | the factor multiplying the sum of absolute terms grows at most linearly in the number of terms while the bound on that factor is at most one | `ExpectationRoundoff.factor_linear`, `ExpectationRoundoff.matrix_linear`, `ExpectationRoundoff.state_linear` |
| `purity`, `entropy` | between $1/n$ and 1, and between 0 and $\log n$ | `Density.purity_ge`, `Density.purity_le`, `Density.entropy_nonneg`, `Density.entropy_le` |
| `concurrence` | its square is twice what the purity of either part lacks | `Density.concurrence_eq` |

## eraser

| Function | What is proved | Theorem |
|---|---|---|
| `Slits.total`, `Slits.joint` | they are the squares of the Fourier transform of the slits, with the partner's answer, and add up to 1 over the screen | `Records.slit_wave`, `Records.joint_eq`, `Records.joint_sum`, `Zener.total_adds`, `Zener.joint_adds` |
| `visibility`, `distinguishability` | $V^2 + D^2 \le 1$, and the partner's answer names the slit with the chance $(1 + D)/2$ | `Records.budget`, `Records.names_slit` |

## evolve1d

| Function | What is proved | Theorem |
|---|---|---|
| `split_step`, `SplitStep.step` | it keeps the norm, can be undone, and is within a given bound of the Schrödinger equation | `SplitStep.step_keeps`, `SplitStep.step_back`, `StepError.evolve1d_error`, `Continuum.evolve1d_continuum` |
| the same with `mask` | the same bound against a potential that absorbs | `StepBounds.masked_error` |
| the same with `g` | it keeps the atoms and can be undone, and its kick is exact | `Fluid.fluidStep_keeps`, `Fluid.fluidStep_back`, `Fluid.kick_solves` |
| `coupled`, `Coupled.step` | the half step is the exponential at each point. It keeps the norm, can be undone, and has the same bound | `Coupled.half_exp`, `Coupled.coupled_keeps`, `Coupled.coupled_back`, `Coupled.coupled_error` |
| `absorbing_mask` | between 0 and 1, and 1 inside | `Edges.mask_mem`, `Edges.mask_inside` |

**Open:** the error of a step with `g`, whose equation is not linear, and with a mask that is exactly 0.

## evolve2d

| Function | What is proved | Theorem |
|---|---|---|
| `split_step`, `SplitStep.step`, `SplitStep.potential` | the merged loop is the plain one, it keeps the norm, can be undone, and has a bound, with a vector potential and a mask too | `SplitStep.merged_eq`, `SplitStep.merged_gauge`, `SplitStep.kinetic2D_keeps`, `SplitStep.kineticA_keeps`, `StepBounds.evolve2d_error`, `StepBounds.evolve2d_error_field` |
| `step` with `absorbed` | what is left and what was taken add up | `SplitStep.books_close`, `SplitStep.absorbed_density` |
| `flux_tube` | a uniform field inside, none outside, and the right phase once around | `Edges.tube_field`, `Edges.tube_round` |
| `absorbing_mask` | the product of the two masks, and in range | `Sums.mask_two` |

## feedback

| Function | What is proved | Theorem |
|---|---|---|
| `filtered_moments` | the returned moments solve the stationary covariance equations, and the excess energy above the displacement estimate is half the mass times the gain, bandwidth and position variance | `SlabMode.stationary`, `SlabMode.energy_gap` |
| `oscillator`, `Oscillator.thermal`, `Oscillator.energy` | `variances` is where the filter settles, from every start, and nowhere else. `floor` holds for every force | `Feedback.settled`, `Feedback.settled_unique`, `Settle.settles`, `Feedback.floor_le`, `Feedback.purity_eq` |
| `Oscillator.stepper`, `Stepper.step`, `Stepper.follow` | the closed forms are the integrals over the step, and no step leaves a state that uncertainty forbids | `Feedback.push_eq`, `Feedback.stir_eq`, `Feedback.after_physical` |
| `Oscillator.control`, `Control.force` | the loop is stable, rests in one state, and costs least at its price | `Feedback.loop_stable`, `Feedback.wander_rests`, `Feedback.wander_unique`, `Feedback.control_is_best` |

**Open:** that the equations for the means and variances follow from the master equation. That needs Itô's calculus, which Mathlib does not have. SymPy derives them.

## fermi

| Function | What is proved | Theorem |
|---|---|---|
| `integral` | the formula from polylogarithms between 0 and 1, and the ones for $u > 0$: each order is the slope of the next, at $u = 0$ too, and all begin at 0. So they are the integrals of Fermi's mean number, and written out as such | `FermiTrap.dual`, `FermiTrap.f2_deriv`, `FermiTrap.f3_deriv`, `FermiTrap.f4_deriv`, `FermiTrap.f1_is`, `FermiTrap.f3_is`, `FermiTrap.f4_is` |
| `Trap.chemical` | one solution at every temperature above 0, between the two ends from which it is halved: a classical gas's and the Fermi energy | `FermiTrap.level_root` |
| `Trap.occupation` | Fermi's mean number from its weights, for one level and for one among any others, always between 0 and 1, and a step at absolute zero | `Statistics.fermi_mean`, `Statistics.fermi_level`, `Statistics.fermi_lt_one`, `Statistics.fermi_step_below`, `Statistics.fermi_step_above` |
| `Trap.energy` | $3kT\cdot F_4/F_3$, above an ordinary gas's $3kT$ and above $\tfrac34E_F$ at every temperature, which it is at 0 | `FermiTrap.energy_eq`, `FermiTrap.energy_gt_classical`, `FermiTrap.energy_gt_floor`, `FermiTrap.energy_cold` |
| `Trap.edge`, `Trap.cloud` | the stretching in flight | `Trap.free_growth` |
| `Trap.column` | the picture adds up to the atoms, at absolute zero and above it | `FermiTrap.column_adds`, `FermiTrap.column_cold_adds` |

**Open:** how far a trap with finitely many levels is from $E^2/2$ of them for each energy. `FermiTrap.states_below` counts those of a round trap one by one. That the density of the cloud is Fermi's distribution summed over the line of sight is the model.

## field

| Function | What is proved | Theorem |
|---|---|---|
| `scalar`, `Scalar.frequency`, `Scalar.velocity` | $E^2 = p^2c^2 + m^2c^4$. The velocity is the slope of $\omega$, below $c$ with a mass and exactly $c$ without one, and how fast the lag goes as the mass does | `Field.einstein`, `Field.speed_slope`, `Field.slower`, `Field.level`, `Field.level_iff`, `Field.behind`, `Field.crests` |
| `Scalar.evolve` | each wave moves as an oscillator does, and in no other way, and together they solve the field equation between the points as well | `Field.evolve_eq`, `Field.turn_moves`, `Field.push_moves`, `Field.turn_only`, `Field.solves` |
| `Scalar.energy` | it adds up to the energy of the waves, and none of them loses any | `Field.energy_whole`, `Field.energy_wave` |
| `Scalar.ripple`, `Scalar.quanta`, `Scalar.particle` | `quanta` finds what `ripple` put in, the ripple moves as `evolve` says, and each particle costs $\hbar\omega$, alone or in a ripple | `Field.quanta_of`, `Field.ripple_turns`, `Field.ripple_energy`, `Field.particle_energy` |
| `Scalar.correlation`, `Scalar.sample` | $\hbar/2\omega$ is the spread with the least energy, and the samples have the correlations | `Field.least`, `Field.least_iff`, `Field.correlation_eq`, `Field.sample_spread` |
| `Scalar.zero_point` | it grows at least as the square of the number of points | `Field.rest_grows` |

A chain of real balls would be slower than light even without a mass (`Field.chain_moves`, `Field.chain_slope`, `Field.chain_slower`, `Field.chain_below`), and the code has none.

**Open:** that the coherent state and the one with one particle have the mean field and the energy that `ripple` and `particle` give is the usual definition, not a theorem here. That nothing gets out of the light cone, which the tests check by numbers.

## fluid

| Function | What is proved | Theorem |
|---|---|---|
| `vortex_pair` | the explicit orbit solves the equal-circulation point vortex equations in the open plane, with constant separation and midpoint | [`rotating_pair`](../docs/proofs.md#modes-motion-and-vortices) |
| `damped_mode` | one step solves the implicit equations and accounts for energy, a disturbance cannot grow, the state and loss converge at second order, and the scalar arithmetic count is exact | `DampedMode.from_sound`, `DampedMode.power`, `DampedMode.midpoint`, `DampedMode.balance`, `DampedMode.stability`, `DampedMode.trace_error`, `DampedMode.fixed_time`, `DampedMode.loss_error`, `DampedMode.work` |
| `flat`, `box` | $g$ from the lowest state of the squeezing trap, and the height of the walls | `FluidParts.flat_strength`, `FluidParts.box_eq`, `FluidParts.scales_mu`, `FluidParts.scales_units` |
| `Gas.frequency` | Bogoliubov's $\omega$, from the Gross–Pitaevskii equation for small waves | `SmallWaves.sound`, `SmallWaves.frequency_units`, `SmallWaves.step_slope` |
| `Gas.bogoliubov` | the two amplitudes obey $u^2-v^2=1$ and give the static structure factor of a uniform gas for nonzero wave number | `amp_sq_sub`, `structureFactor_eq`, `structureFactor_bounds` |
| `Gas.fastest_fading`, `Gas.loop`, `Loop.look` | the loop never heats if it answers at once, fades sound as asked, and the limit when it looks now and then | `FluidLoop.loop_cools`, `FluidLoop.fades`, `FluidLoop.look_limit`, `FluidLoop.switch_cools` |
| `Gas.motion` | momentum weights give the same total mass as in position space. For positive total mass the centre-of-mass frame uniquely minimises kinetic energy | `FreeFlight.parseval2`, `FreeFlight.at_momentum`, `energy_about_centre`, `frameEnergy_min_iff` |
| `Gas.energy` | the equation keeps it | `FluidParts.energy_kept` |
| `Gas.spectra`, `Gas.spectra_at` | what the rings hold and what they miss, exactly, and the sums for $J_0$ and $J_2$ below 14 | `Rings.rings_miss`, `Rings.along_le`, `Rings.directions`, `Rings.bessel_tail` |
| `Gas.vortices` | the windings on squares are integers and sum to zero over the full periodic grid | `Rings.turns_whole`, `Rings.turns_cancel`, `Rings.plane_zero` |
| `link` | given displacements, the sign and distance test and the exact mutual-choice rule give an injective partial matching in first-picture order | `FluidLink.candidate_iff`, `FluidLink.mem_links_iff`, `FluidLink.matching`, `FluidLink.links_ordered` |
| `link` across a seam | shortest image, signed half-period ties, invariance of the pairs under a change of image and of their displacements for reach below half each period | `FluidPeriodic.shortest`, `FluidPeriodic.tie`, `FluidPeriodic.step_neg`, `FluidPeriodic.links_shift`, `FluidPeriodic.linked_shift`, `FluidPeriodic.links_reverse` |
| `next_gap` | the preferred available interval is used, with exact counts and final time. Only flags at previous and current observations affect a decision. Under the per-gap bounds, the tracker reaches the intended endpoint | `FluidSchedule.stop`, `FluidSchedule.honours_choice`, `FluidSchedule.spend`, `FluidSchedule.budget`, `FluidSchedule.causal`, `FluidSchedule.forced_long`, `FluidSchedule.endpoint` |
| `nearest` by streaming rows | each pair is read once, ties and link order agree with the dense rule, and the working summaries take linear space. The matching query lower bound assumes an arbitrary cost oracle | `FluidNearestScan.links_eq`, `FluidStream.batch_cost`, `FluidStream.storage`, `FluidStream.scheduled`, `FluidQuery.optimal` |
| `nearest` | a running minimum rejects ties, allows a later improvement and keeps only mutual unique minima. Each sole candidate in both directions survives | `FluidNearest.scan_iff`, `FluidNearest.mem_links_iff`, `FluidNearest.row_tie`, `FluidNearest.column_tie`, `FluidNearest.matching`, `FluidNearest.of_sole`, `FluidNearest.ordered` |
| `nearest` on a periodic grid | reversal, a local isolation check, recovery for a complete population under speed and localisation bounds, and the same endpoint on any two schedules satisfying the bounds | `FluidSampling.triangle`, `FluidSampling.nearest_reverse`, `FluidSampling.local_link`, `FluidSampling.safe_of_motion`, `FluidSampling.safe_of_observed`, `FluidSampling.both_iff`, `FluidSampling.follow_correct`, `FluidSampling.thinning` |
| `link` by rows | the counts and the ordered result of delayed acceptance, exactly $mn$ candidate tests and at most $m$ provisional pairs | `FluidScan.counts`, `FluidScan.links_eq`, `FluidScan.comparisons`, `FluidScan.storage`, `FluidScan.cost`, `FluidScan.empty_side` |
| `worldlines` | under the phase-rate and error bounds, winding agrees with the continuous boundary winding. Regular cells with two crossings each form disjoint open paths and loops under consistent gluing | `winding_of_rate`, `exists_zero_of_winding`, `exists_zero_in_convex_face`, `decomposition`, `region_decomposition` |
| `Gas.vortices` after the winding test | unique least-squares planes, the error of clipping and the centre fallback. The extra error test needs an in-cell zero and an approximation bound | `FluidCentre.minimiser`, `FluidCentre.root_iff`, `FluidCentre.clip_error`, `FluidCentre.fallback`, `FluidCentre.checked_bound`, `FluidCentre.approximation`, `FluidCentre.centre_variation` |
| `Gas.vortices` fitted centre | the rational square test agrees with the real one. Given field and derivative error bounds, it implies cell containment, a bound on the first step and a uniform contraction bound | `FluidInclusion.accept_rat`, `FluidInclusion.contained`, `FluidInclusion.initial_bound`, `FluidInclusion.defect_bound`, `FluidInclusion.uniform_error` |
| `Gas.vortices` in two frames | one cell, equal fitted slopes and supplied regularity bounds. The rational decision controls the first step everywhere along the estimated path and the derivative error throughout the cell | `FluidInterval.accept_rat`, `FluidInterval.threshold`, `FluidSampleBounds.value_bound`, `FluidSampleBounds.slope_bound`, `FluidIntervalTime.interpolation`, `FluidIntervalFit.first_step`, `FluidIntervalBounds.derivative`, `FluidIntervalCheck.bounds`, `FluidIntervalCheck.moving_slope` |
| Two frames with changing slopes | least worst change to any corner component when matching slopes, preservation of previous acceptances and transfer of the original field bounds | `FluidSlope.drift_iff`, `FluidSlope.of_accept`, `FluidSlope.transfer`, `FluidSlope.accept_rat` |
| Radius of the moving square | the least passing radius whenever one exists, with agreement between rational and real decisions | `FluidRadius.least`, `FluidRadius.check_iff`, `FluidRadius.radius_rat`, `FluidRadius.check_rat` |
| Exclusion on a tile | a strict margin in one component excludes every zero for the whole interval. Four flags per sample suffice. Equality can hide a zero | `FluidExclusion.zero_free`, `FluidExclusion.exclude_rat`, `FluidExclusion.equality_case`, `FluidFlags.skip` |
| Searching overlapping windows | exact candidate set, bound on distinct windows and preservation of unmasked windows containing zeros under sound exclusion | `FluidSearch.mem_candidates`, `FluidSearch.work`, `FluidSearch.no_loss` |
| Adaptive time sampling | coverage and duration of the search interval, unresolved leaves at the depth cap, distinct frame requests, number of spatial tests and recursion depth | `FluidTimeSearch.cover`, `FluidTimeSearch.duration`, `FluidTimeSearch.decision`, `FluidTimeSearch.work`, `FluidTimeSearch.masked_half` |
| Early time splits | one failed tile suffices, testing new origins reuses earlier work and sound early refusal preserves the full sampling schedule | `FluidPrune.options_iff`, `FluidPrune.marginal`, `FluidPrune.cache_size`, `FluidPrune.obstruction`, `FluidPrune.schedule` |
| Periodic joins and separation | exact rational translations, unique inclusion, half-period ties, shortest midpoint translation and conditional recovery from bounded motion | `FluidLift.find_rat`, `FluidLift.find_iff`, `FluidLift.unique`, `FluidLift.refuse_tie`, `FluidLift.separate_iff`, `FluidLift.travel_complete` |
| A coordinate in a changing population | rational and real summaries agree, membership is certain on acceptance and ambiguous on refusal for a nonnegative radius | `FluidPopulation.valid_rat`, `FluidPopulation.summary_rat`, `FluidPopulation.selection_eq`, `FluidPopulation.member_sound`, `FluidPopulation.ambiguous` |
| A measured level crossing | strict opposite endpoint signs give existence by continuity and a sharp timing bound with supplied temporal regularity | `FluidContact.cast`, `FluidContact.signs`, `FluidContact.exists_contact`, `FluidContact.locates`, `FluidContact.sharp` |
| `worldlines` and proposed joins | extra test in common coordinates. The endpoint error square must fit in the next uniqueness square. Overlap alone allows two different zeros | `FluidIntervalJoin.join_rat`, `FluidIntervalJoin.join_iff`, `FluidIntervalJoin.endpointRadius_rat`, `FluidIntervalJoin.finish_bound`, `FluidIntervalJoin.same_zero`, `FluidIntervalJoin.overlap` |
| `worldlines` stability | with fixed masks and a strict margin, bounded circular phase errors and subtraction errors preserve the entire ordered result, including loops and omissions | `FluidStability.rounding_accurate`, `FluidStability.tracks_stable`, `FluidStability.exact_tracks`, `FluidStability.across_cut`, `FluidStability.equality_fails` |
| `worldlines` cells | missing values take precedence over half turns, the two crossings have opposite signs, shared faces have the same keys and the endpoints are unique on each side | `FluidFaces.masked_iff`, `FluidFaces.uncertain`, `FluidFaces.ambiguous_iff`, `FluidFaces.oriented`, `FluidFaces.shared`, `FluidFaces.endpoints` |
| `worldlines` traversal | open paths first, loops from the first remaining segment, closure by the repeated starting key, exactly one removal per segment | `FluidWalk.open_order`, `FluidWalk.loop_order`, `FluidWalk.second_pass`, `FluidWalk.open_simple`, `FluidTracks.exact_edges`, `FluidTracks.work` |
| `worldlines` storage | two adjacent planes suffice for a cell, space for their periodic copies, at most one segment per cell and one final point per path | `FluidTracks.two_planes`, `FluidTracks.plane_bound`, `FluidTracks.segment_bound`, `FluidWalk.output_size` |
| `Gas.flux` | what is held at a wave number changes by its four terms and by flow from place to place only | `FluidParts.scales_balance` |
| `Gas.imprint`, `Gas.settle` | no flow goes through three of the walls. The steps of `settle` are short enough | `FluidParts.mirror_left`, `FluidParts.mirror_right`, `FluidParts.mirror_below`, `FluidParts.settle_steps`, `FluidParts.settle_toward` |
| `likeness` | a half on average for signs drawn by lot | `FluidParts.likeness_mean` |

[The hypotheses and conventions](../docs/proofs.md#from-pictures-to-paths) matter. The proofs leave open floating-point rounding at periodic edges and at the reach threshold, the treatment of the Nyquist mode in `motion`, the hardware error bounds and decisions inside the half-turn margin and the recovery of physical identities between frames. A pair can disappear and another appear between identical pictures.

The [core response experiment](README.md#how-a-core-responds-to-a-perturbation) uses a separate estimator in the bridge. It does not change the four-corner locator of `Gas.vortices`.

| Algorithm in the bridge | What is proved | Theorem |
|---|---|---|
| Nine density samples | missing data, exactness on quadratics, sharp input noise bounds | `FluidCurvature.estimate_none`, `FluidCurvature.quadratic`, `FluidCurvature.noise`, `FluidCurvature.sharp` |
| Acceptance test | rational and real decisions agree, the guard is invariant under a positive change of density units, and both errors fit the tolerance under the stated bounds | `FluidResponse.accept_rat`, `FluidResponse.accept_scale`, `FluidResponse.accept_iff`, `FluidCore.patch_enclosure` |
| Choice of spacing | for a sum of quadratic and inverse quadratic errors, when halving the spacing improves the bound and where the minimum lies | `FluidCore.halve_iff`, `FluidCore.balanced_min` |
| Clean stencil and misplaced centre | fourth derivative bounds for unequal spacings, variation of the entries along a segment and a sharp quartic | `FluidCurvatureError.consistent`, `FluidCurvatureError.mixed_error`, `FluidCurvatureError.centre_error`, `FluidCurvatureError.centre_error_l1`, `FluidCurvatureError.quartic` |
| Refinement | convergence and eventual acceptance with sufficiently small noise, eventual refusal with a fixed noise allowance and bounded leading curvature | `FluidLimit.refinement`, `FluidLimit.noise_floor`, `FluidLimit.noise_example` |
| Rounded response | charge the discrepancy of the stored entries, check a replay with exact residuals, enclose both rounded components or distinguish refusal from uncertainty | `FluidResponseRound.stored_within`, `FluidResponseRound.rounded_enclosure`, `FluidResponseRound.rejected`, `FluidResponseRound.uncertain`, `FluidResponseRound.assess_rat` |
| Adaptive edge samples | a strict half-turn margin on accepted subintervals, error after summing, number of positions requested, uniform depth and the noise floor | `FluidRefine.accepted_edges`, `FluidRefine.sound`, `FluidRefine.requests`, `FluidRefine.sufficient_depth`, `FluidRefine.depth_exists`, `FluidRefine.noise_limit`, `FluidRefine.hidden_turn` |
| Turns in time | two-sided evidence, time reversal, missing ends, the independent counts needed to bracket contact in a continuous fold | `FluidEvents.reflect`, `FluidEvents.supported`, `FluidEvents.broken`, `FluidEvents.reverse_bracket`, `FluidEvents.contact` |
| Four intensity readings | refusal when the interval includes zero, signal error, registration error and conditional identification of the orientation | `FluidObservation.covers_zero`, `FluidObservation.signal_error`, `FluidObservation.observation_sound`, `FluidObservation.registration`, `FluidObservation.identified`, `FluidObservation.affine_identified` |

**Open:** how long a solution stays near a small wave of the linear equation, Hankel's expansion from 14 on, the wall on the far side in `imprint`, and that each step of `settle` lowers the energy.

## fock

| Function | What is proved | Theorem |
|---|---|---|
| `beat_weight` | distinct boson modes give the joint number moment plus half the two means, and multiplying their Wigner intensities adds a quarter | *Physlib* [`beat_product`, `beat_weight`, `intensity_offset`](../docs/proofs.md#larger-spins-and-number-states) |
| `lower` | it counts quanta and has the right commutator, but for the last state | `Fock.counts`, `Fock.commutator` |
| `poisson`, `coherent` | the loop gives the closed form, and `lost` is the weight that was cut off, in both ways to work it out | `Fock.poisson_eq`, `Fock.coherent_eq`, `Fock.coherent_lowered`, `Fock.lost_rest`, `Fock.lost_tail` |
| `modes`, `fermions` | they commute and anticommute as they must, for any number of modes, and JavaScript's bits make the same matrices | `Fock.modes_commute`, `Fock.mode_commutator`, `Fock.anticommute`, `Fock.anticommute_adjoint`, `Fock.fermion_bits` |
| `beam_splitter` | it is the exponential, exact for what stays below the sizes, and turns the operators as promised | `Fock.split_exact`, `Fock.split_norm`, `Fock.first_quantum`, `Fock.second_quantum` |

## fourier

| Function | What is proved | Theorem |
|---|---|---|
| `box`, `Box.psi`, `Box.phi` | one is the transform of the other, also where the code uses a series | `Closed.box_phi` |
| `Box.series_coeff` | the coefficient of the series on the interval | `Closed.box_series` |

## frames

| Function | What is proved | Theorem |
|---|---|---|
| `change` | every amplitude goes to the right place. Three changes give the state back, and no distance between two of the three bodies becomes more or less likely | `Frames.seen_from`, `Frames.change_three`, `Frames.norm_kept`, `Frames.distances_kept` |
| `purity` | the same for both particles, between $1/n$ and 1 | `Frames.purity_either`, `Frames.purity_between` |

## ghost

| Function | What is proved | Theorem |
|---|---|---|
| `Source.joint`, `Source.beam`, `Source.parts` | they are normal densities, and the beam is the joint one summed over the partner | `Ghost.pair_normal`, `Ghost.beam_marginal` |
| `Source.click`, `Source.image` | the integrals over the rectangles of the object | `Ghost.click_eq`, `Ghost.image_eq` |
| `entangled`, `classical`, `thermal` | the product of the two widths in each case, the least that there is for entangled pairs, and the bunching of thermal light | `Ghost.entangled_product`, `Ghost.classical_product`, `Ghost.thermal_product`, `Ghost.entangled_pure`, `Ghost.thermal_bunched` |

## grid

| Function | What is proved | Theorem |
|---|---|---|
| `Grid.periodic`, `Grid.dirichlet`, `Grid.to_k`, `Grid.from_k` | the axes, the order of the bins, that one undoes the other, and that the weight is kept | `Grid.toK_eq`, `Grid.fromK_toK`, `Grid.toK_parseval`, `Grid.srcJS_eq_src`, `Grid.freq_mem` |
| `Grid.coverage` | exact for constants and straight lines, and to $`0.0321\,dx^3`$ for $x^2$, wherever the edges fall, two points or more from the ends | `Edges.cover_exact`, `Edges.cover_square`, `Edges.cover_inside` |
| `Grid.integrate` | exact for all waves that turn less than $n$ times, and the trapezoid rule between walls | `Sums.integrate_exact`, `Sums.trapezoid` |
| `Grid.norm`, `Grid.normalize`, `Grid.overlap` | exact for all waves that the grid keeps | `Sums.norm_exact`, `Sums.overlap_exact`, `Sums.normalize_norm`, `Sums.overlap_le` |
| `Grid.moments`, `Grid.moments_k` | the mean and the spread, and that the mean in $k$ is that of $`-i\,\partial/\partial x`$ | `Sums.spread_eq`, `Sums.mean_between`, `Sums.norm_both`, `Sums.mean_momentum` |

## grid2d

| Function | What is proved | Theorem |
|---|---|---|
| `pair`, `Grid2D.periodic`, `Grid2D.product` | a product has the product of the norms | `Sums.product_whole` |
| `Grid2D.integrate`, `Grid2D.norm`, `Grid2D.normalize`, `Grid2D.overlap`, `Grid2D.marginals`, `Grid2D.moments` | two dimensions are one after the other, and both marginals hold the whole | `Sums.integrate_two`, `Sums.norm_two`, `Sums.mean_two` |

## grover

| Function | What is proved | Theorem |
|---|---|---|
| `Search.amplitudes`, `Search.success` | the two numbers are what $k$ steps make of a state with one amplitude for each place | `Search.run_eq`, `Search.amplitudes_eq`, `Search.success_eq` |
| `Search` (`best`) | no whole number of steps comes nearer to the first top | `Search.best_nearest`, `Search.best_success` |
| `Search.classical` | the share of all ways to open so many places | `Search.classical_eq` |

## hbt

| Function | What is proved | Theorem |
|---|---|---|
| `g2`, `length` | how often two atoms from a Gaussian source are found that far apart, blur included | `Meeting.pairs_eq`, `Meeting.blur_eq` |
| `filling` | the most that any state holds | `Plain.filling_top` |

## hom

| Function | What is proved | Theorem |
|---|---|---|
| `probabilities`, `visibility` | from the wave of two particles of one kind, bosons and fermions, at any mirror. With finitely many states *physlib* has it too | `Meeting.coincidence_eq`, `Meeting.probabilities_sum`, `Meeting.mixture`, `Meeting.visibility_eq` |
| `overlap` | the overlap of two Gaussian packets, and its mean over a jitter where the purity is below 1 | `Meeting.overlap_pure`, `Meeting.overlap_jitter`, `Meeting.purity_reached` |
| `classical` | two light pulses, with every phase between them equally likely | `Plain.classical_eq` |

## hubbard

| Function | What is proved | Theorem |
|---|---|---|
| `chain`, `Chain.numbers`, `Chain.variance` | every way to put the atoms is there once, in order, and hops go to the right places | `Chain.occupations_once`, `Chain.occupations_order`, `Chain.hop_is`, `Chain.numbers_sum`, `Chain.variance_eq` |
| `Chain.ground` | the matrix is the Hamiltonian. For $J > 0$ it has one ground state, of one sign, and the search ends in it. Its stop rule says how far off it is | `Chain.act_is`, `Chain.one_ground`, `Chain.even_start`, `Lanczos.basis_normal`, `Lanczos.stop_rule`, `Lanczos.ground_found` |
| `Chain.evolve` | $e^{-iHT/\hbar}\psi$ to about $N\sqrt n\cdot10^{-16}$, in $N$ parts on $n$ states | `SeriesUse.chain_error` |
| `Chain.coherence`, `Chain.momentum` | what is asked of a density matrix and of a density | `Chain.coherence_is`, `Chain.coherence_positive`, `Chain.momentum_nonneg`, `Chain.momentum_sum` |
| `lobe` | where the insulator of mean-field theory ends | `Chain.lobe_second_order`, `Chain.lobe_inside`, `Chain.lobe_outside` |

## hydrogen

| Function | What is proved | Theorem |
|---|---|---|
| `Hydrogen.energy`, `Hydrogen.radial`, `hydrogen` | the recurrence gives solutions of the radial equation with this energy, normalised and orthogonal | `HydrogenWaves.solves`, `HydrogenWaves.overlap`, `HydrogenWaves.continuous` |
| `Hydrogen.polar`, `Hydrogen.psi` | the same for Legendre's equation | `Harmonics.solves`, `Harmonics.overlap`, `Harmonics.continuous` |
| `Hydrogen.mean_r` | *physlib* | [`mean_radius`](../docs/proofs.md#hydrogen) |
| `Hydrogen.position_matrix`, `Hydrogen.r_matrix` | the parts that come from the angles are the integrals over the sphere, for all states | `Harmonics.position`, `Harmonics.along`, `Harmonics.across` |

**Open:** that hydrogen has no other levels, and what the sum in `r_matrix` leaves out of the integral over $r$.

## ions

| Function | What is proved | Theorem |
|---|---|---|
| `Gate.displacement`, `Gate.phase` | the motion that each spin state pushes stays coherent, moves by the one and turns by the other, which is the area of its path | `Gate.moves`, `Gate.phase_area` |
| `Gate.blur`, `Gate.populations`, `Gate.fidelity` | what the spins' density matrix gives, for a warm start too | `Gate.blur_eq`, `Gate.both0_eq`, `Gate.odd_eq`, `Gate.fidelity_eq`, `Gate.populations_sum` |
| `design` | every loop closes, and without heating the pair ends entangled for certain | `Gate.loop_closes`, `Gate.design_works` |

**Open:** that heating blurs by the integral which `blur` takes.

## lattice

| Function | What is proved | Theorem |
|---|---|---|
| `Optical.potential`, `Optical.energy` | the matrix is the Schrödinger equation on the kept waves, the bands repeat, and 12 waves each way leave the lowest band right to $10^{-18}$ recoil energies at ten of depth | `Lattice.on_waves`, `Lattice.energy_periodic`, `Lattice.energy_even`, `Lattice.more_waves_le`, `LatticeBands.cut_off` |
| `Optical.velocity`, `Optical.bloch_period`, `Optical.swing` | the slope of the band, and the way back and forth that follows from it | `LatticeBands.band_velocity`, `LatticeBands.bloch_period_eq`, `LatticeBands.swings` |
| `Optical.packet`, `Optical.populations` | no momentum is counted twice, and all bands together have what lies on the kept waves | `LatticeBands.cells_once`, `LatticeBands.shares_add`, `LatticeBands.packet_in_band` |
| `Optical.zener` | it is Landau and Zener's formula for the right gap and pace, and the Schrödinger equation gives its exponent for a weak coupling | `Zener.two_waves`, `Zener.lines_part`, `Zener.zener_eq`, `Zener.weak_coupling` |

**Open:** Landau and Zener's formula for any coupling. It needs functions of the parabolic cylinder, which Mathlib does not have.

## levels

| Function | What is proved | Theorem |
|---|---|---|
| `evolve` | every step is unitary, exact for an $H$ that stands still, and off by the seventh power of its length. The rougher step beside it is off by the fifth, which is what sets the length | `Magnus.go_unitary`, `Magnus.exponent_still`, `Magnus.gauss`, `Magnus.step_order`, `MagnusError.fine_order`, `MagnusError.rough_order`, `Series.turnLevels_error` |
| `follow` | the lines are a rearrangement of the levels, with orthonormal states | `Lines.rearranged`, `Lines.made_orthonormal`, `Lines.clear_enough` |

**Open:** a number for the error of a whole run, and that `follow` finds every crossing.

## lindblad

| Function | What is proved | Theorem |
|---|---|---|
| `evolve`, `stepper`, `Stepper.step` | $e^{tℒ}\rho$ to a given share, which is a state again, and errors never grow | `Master.exp_state`, `Master.never_apart`, `Master.flowCode_error` |
| `steady` | the turns converge to a state that stands still, and `count` is how many there are | `Steady.fixed_iff`, `Steady.iterate_rate`, `Steady.steady_found`, `SteadyCount.count_steady` |
| `trajectory` | the halving finds the click, and the mean over all runs is the master equation | `Runs.click_found`, `Runs.which_share`, `Runs.runs_mean` |
| `monitor`, `Monitor.step`, `Monitor.follow` | a state stays a state whatever the record says, and the mean of a step is the master equation's to $dt^3$ | `Monitor.step_state`, `Monitor.step_pure`, `MeanStep.mean_step_error` |

**Open:** the error of a single run of `monitor`.

## matrix

| Function | What is proved | Theorem |
|---|---|---|
| `eigh` | what it does to the phase of a state. The levels come from LAPACK | `Frames.fixed_eq`, `Frames.fixed_same` |
| `evolve` | $e^{-iHt/\hbar}$, and it keeps the norm | `Frames.evolve_eq`, `Frames.evolve_keeps` |
| `kron` | the first system is where `density` looks for it | `Plain.kron_vector`, `Plain.kron_first`, `Plain.kron_second` |

## packets

| Function | What is proved | Theorem |
|---|---|---|
| `free_gaussian`, `FreeGaussian.psi` | it solves the free equation: *physlib* | [`packet_solves`](../docs/proofs.md#the-free-packet) |
| `FreeGaussian.phi`, `FreeGaussian.density`, `FreeGaussian.sigma`, `FreeGaussian.mean_x` | the transform at every time and for every start, and the Gaussian that the density is | `Closed.packet_transform`, `Closed.packet_density` |

## paths

| Function | What is proved | Theorem |
|---|---|---|
| `action`, `Kinked.action`, `Free.action`, `Free.kernel`, `Kinked.straight` | the action along a kinked path, and that all kinks together give the propagator | `PathTail.fresnel`, `LabPaths.one_slice` |
| `Kinked.arrow`, `Kinked.opening` | what kinks further out than $R$ add | `PathTail.kinks_error` |
| `mean_arrow` | the mean arrow of paths that wander at random | `LabPaths.mean_arrow` |

## perturb

| Function | What is proved | Theorem |
|---|---|---|
| `expand` | the recursion solves $`(H_0 + \lambda V)\,\Omega = \Omega\,a`$ in every power of $\lambda$, also for levels taken together. Made Hermitian, `states` has orthonormal columns, `h` is Hermitian and belongs to them, and `energies` are its traces, in every power. For one level the first two orders are the sums of the textbooks | `Perturbation.solves`, `Perturbation.root_square`, `Perturbation.root_inverse`, `Perturbation.orthonormal`, `Perturbation.hermitian`, `Perturbation.solves_hermitian`, `Perturbation.energies`, `Perturbation.first_order`, `Perturbation.second_order` |
| `Series.at` | each energy of the sum up to the order $N$ is within $C\lvert\lambda\rvert^{N+1}$ of a level of $H_0 + \lambda V$, for every strength up to some $\delta$ | `Perturbation.close` |
| `mixing` | the amplitudes are the first order of the state, and the parts add up to the second order of the energy, which never raises the lowest level | `Perturbation.first_state`, `Perturbation.second_order`, `Perturbation.second_lowers` |
| `radius` | for two levels, where they meet and how far from 0 that is. The function itself is an estimate | `Perturbation.two_meet`, `Perturbation.two_reach` |

**Open:** numbers for $C$ and $\delta$, that the series of a level converges up to the nearest strength at which it meets another and no further (Kato), what stops levels that are taken together, and how near `radius` comes to it.

## phase_space

| Function | What is proved | Theorem |
|---|---|---|
| `wigner` | the sum is real, and adds up to $\lvert\psi\rvert^2$ over the momenta, exactly | `PhaseSpace.row_real`, `PhaseSpace.wigner_density`, `PhaseSpace.wigner_norm` |
| `cat`, `Cat.amplitude`, `Cat.coherence` | the closed form solves the master equation with loss | `PhaseSpace.cat_damps` |
| `Cat.wigner`, `Cat.density`, `Cat.mean_n`, `Cat.purity` | they are the Wigner function, density, mean and purity of that state | `PhaseSpace.cat_wigner`, `PhaseSpace.cat_density`, `PhaseSpace.mean_n_eq`, `PhaseSpace.purity_eq` |

## qubit

| Function | What is proved | Theorem |
|---|---|---|
| `bloch`, `p1` | the arrow says all about the state | `Plain.bloch_state`, `Plain.p1_bloch` |
| `rotate`, `rabi` | what the Schrödinger equation does to the arrow, signs and halves included | `Plain.drive_solves`, `Plain.bloch_turns`, `Plain.rabi_eq` |
| `ramsey` | a pulse, a free turn and a pulse | `Frames.ramsey_eq` |

## scatter

| Function | What is proved | Theorem |
|---|---|---|
| `barrier`, `well`, `step`, `Barrier.T`, `Barrier.R`, `Barrier.T_wide`, `Well.T`, `Well.R`, `Step.T`, `Step.R` | *physlib* | [`barrier_below`, `barrier_top`, `barrier_above`, `slab_transmission`, `step_iff`](../docs/proofs.md#steps-barriers-and-wells) |
| `piecewise`, `Piecewise.solve`, `Solution.psi` | the only wave that fits at every edge, and $R + T = 1$ | `Transfer.matching`, `Transfer.matching_unique`, `Transfer.flux`, `Transfer.all_back` |

## shor

| Function | What is proved | Theorem |
|---|---|---|
| `power`, `order`, `qubits` | the power modulo $N$. `order` counts up until it is 1, and `qubits` is the size that `period_found` asks for | `ShorRegister.power_eq`, `Shor.period_found` |
| `Register.teeth`, `Register.amplitude`, `Register.probability`, `Register.probabilities` | the Fourier transform of the comb, and its mean over all offsets | `ShorRegister.comb_eq`, `ShorRegister.amplitude_eq`, `ShorRegister.probability_eq` |
| `convergents`, `period` | the period from a reading next to $kQ/r$, and never anything but 0 or a multiple | `Shor.loop_convergent`, `Shor.period_found`, `Shor.period_multiple` |
| `factors` | a proper factor | `Shor.factor_found` |
| `chance` | nothing. It adds up how often a run succeeds | `Shor.period_found` says which readings do |

**Open:** `chance` is a count over all readings, with no closed form to hold it against. Tests count again by brute force.

## solve1d

| Function | What is proved | Theorem |
|---|---|---|
| `eigen` | how far every level is from the true one, jumps in $V$ included, which level is which, and how good the states are | `GridError.grid_error`, `GridJump.grid_error_jumps`, `Sturm.exists_state`, `GridState.grid_state` |
| `eigen` in JavaScript and Rust | no level is left out, with rounding | `Levels.lowest_rounded`, `Levels.sturmCount_between`, `GridState.inverse_iteration` |
| `shoot` | its zeros are the levels of a matrix, and within $dx^4$ of the true ones | `Numerov.mismatch_zero`, `Numerov.numerov_near`, `Numerov.numerov_ge` |
| `condensate` | the way that is taken goes down, a small `gain` means that the equation nearly holds, and for $g \ge 0$ a solution that is lowest in its own density has the least energy of all | `Minimise.goes_down`, `Minimise.step_lowers`, `Minimise.residual_small`, `Minimise.equation_holds`, `Minimise.mu_right`, `Minimise.least_energy` |
| `Ring` in JavaScript, which `condensate` uses | it solves its equation, and `ok` is true exactly where the matrix is positive | `Elimination.ring_solves`, `Elimination.ok_iff` |

**Open:** that the search of `condensate` always arrives. Where the slope is 0 more than once on a circle the halving may end at a later zero. In 488 000 random circles that happened 802 times, and the energy never rose.

## solve2d

| Function | What is proved | Theorem |
|---|---|---|
| `eigen`, the walls | the connected pieces are found, and the levels of the whole are those of the pieces | `Shapes.pieces_right`, `Shapes.whole_levels`, `Shapes.piece_state`, `Shapes.share_between`, `Shapes.entry_symmetric` |
| `eigen`, the solver | the elimination is the inverse, by rows and, in JavaScript, by single places | `Shapes.pivot_positive`, `Shapes.piece_inverse`, `Elimination.factorise_solves`, `Elimination.box_solved` |
| `eigen`, the search | each energy that meets the stop rule is within about $10^{-9}$ of a level, and none is below the one of its place | `Lanczos.stop_rule_blocks`, `Lanczos.energies_of_blocks`, `Lanczos.blocks_never_below` |

**Open:** how far the levels of the five-point grid are from those of the region, and a value that settles early on a higher level than its place says.

## spin

| Function | What is proved | Theorem |
|---|---|---|
| `matrices` | the commutators, and $J^2 = j(j+1)$ | `SpinTurn.x_y`, `SpinTurn.y_z`, `SpinTurn.z_x`, `SpinTurn.whole_spin`, `SpinTurn.hermitian` |
| `rotation`, `grow` | $e^{-i\theta J_y}$ for every spin and angle | `SpinTurn.rotation_eq`, `SpinTurn.turn_add`, `SpinTurn.turn_orthogonal`, `SpinTurn.more_up`, `SpinTurn.more_down` |
| `kernel` | the difference equation up to the last place, orthonormal multipoles, and a sum of 1 | `SpinKernel.solves`, `SpinKernel.orthonormal`, `SpinKernel.kernel_sum`, `SpinKernel.kernel_husimi` |
| `twisted`, `twist` | norm 1, and the closed forms for its mean and spread | `SpinTwist.twisted_norm`, `SpinTwist.twisted_moments`, `SpinTwist.twist_eq` |
| `moments`, `squeezing` | the means and covariances of the matrices, and the least and the most over all directions across the arrow. `fisher` is the best of all directions | `SpinTwist.moments_eq`, `SpinTwist.squeezing_eq`, `Zener.fisher_most`, `Zener.fisher_reached` |
| `evolve` | $e^{-iHt}\psi$ to $2\cdot10^{-12}$ | `SeriesUse.act_eq`, `SeriesUse.spinEvolve_error` |

**Open:** that the lists of `kernel` are the diagonals of the spherical tensors, by name.

## superpose

| Function | What is proved | Theorem |
|---|---|---|
| `superpose`, `Superposition.psi`, `Superposition.density`, `Superposition.psi_map` | the two ways to work it out agree | `Closed.map_eq` |
| `Superposition` (`mean_energy`, `delta_energy`), `Superposition.mean_x` | the means of $`i\hbar\,\partial_t`$ and $x$ in an orthonormal basis, for a normalised state | `Closed.mean_energy`, `Closed.delta_energy`, `Closed.mean_x` |
| `Superposition.beat_period` | the density of two levels comes back after it | `Closed.beat` |

## teleport

| Function | What is proved | Theorem |
|---|---|---|
| `arrows`, `fix` | worked out on three qubits, noise in the pair included. Without the answer nothing arrives | `Teleport.protocol`, `Teleport.fix_turns`, `Teleport.fixed`, `Teleport.nothing_early` |
| `fidelity` | how well a pure state arrives | `Teleport.fidelity_eq` |
| `register` | $n$ qubits in any state, entangled with each other and with anything else, sent one by one: all of it arrives, up to these half turns, and the same again undoes them. Every list of answers has the chance $4^{-n}$, and without it Bob's qubits are an even mixture | `TeleportRegister.register_goes`, `TeleportRegister.register_eq`, `TeleportRegister.register_twice`, `TeleportRegister.register_chance`, `TeleportRegister.register_early` |
| `swap` | from four qubits, wear included: the outer two are in the state that the answer names. Over all answers they are an even mixture, and without entanglement the three numbers come to 1 at most | `TeleportRegister.swapped`, `TeleportRegister.swap_eq`, `TeleportRegister.swap_unsorted`, `TeleportRegister.separate_le` |
| `intact` | the share of $n$ perfect pairs in $n$ worn ones | `TeleportRegister.pair_mix`, `TeleportRegister.intact_eq` |

## uncertainty

| Function | What is proved | Theorem |
|---|---|---|
| `covariance` | it gives a matrix that errors can have | `Errors.covariance_possible`, `Errors.never_refused`, `Errors.accepted_near` |
| `propagate` | $`J\,\mathrm{cov}\,J^T`$ for straight lines, five points exact up to the ninth power, and `sigma_error` bounds what is left out for polynomials of the kinds named there | `Errors.propagate_linear`, `Errors.five_exact`, `Errors.slope_exact`, `Errors.stray_exact`, `Errors.derivative_near`, `Errors.quadratic_exact` |
| `propagate` by samples | normal numbers with the right covariance | `Errors.normals_law`, `Errors.root_exact`, `Errors.samples_spread` |

**Open:** the mean and spread of finitely many samples, which are random themselves.

## units

| Function | What is proved | Theorem |
|---|---|---|
| `convert` | there and back, through any third system, and by factors | `Edges.convert_back`, `Edges.convert_through`, `Edges.convert_product` |
| `UnitSystem`, `scaled`, `recoil`, `relativistic` | their constants are those of nature, and what is said to be 1 is 1 | `Edges.constants_convert`, `Edges.scaled_ones`, `Edges.recoil_ones`, `Edges.relativistic_ones`, `Edges.atomic_ones` |

## wells

| Function | What is proved | Theorem |
|---|---|---|
| `infinite`, `InfiniteWell.k`, `InfiniteWell.energy`, `InfiniteWell.psi`, `InfiniteWell.mean_x`, `InfiniteWell.sigma_x`, `InfiniteWell.sigma_p`, `InfiniteWell.x_matrix` | *physlib* | [`eigenfunction_tise`, `quantisation`, `variance_x_mul_p`, `positionElement_self`](../docs/proofs.md#the-infinite-well) |
| `finite`, `FiniteWell.bound_states` | as many brackets as there are states, one root in each, and the halving comes to it | `FiniteWell.count_eq`, `FiniteWell.found`, `FiniteWell.halving` |
| `FiniteWell.energy`, `FiniteWell.psi` | the wave solves the equation, walls included, and has norm 1 | `FiniteWell.solves`, `FiniteWell.norm_one` |
| `harmonic`, `Harmonic.energy`, `Harmonic.psi` | the recurrence solves the equation for every $n$, normalised and orthogonal | `Oscillator.solves`, `Oscillator.overlap` |
| `Harmonic.x_matrix`, `Harmonic.mean_x`, `Harmonic.sigma_x`, `Harmonic.sigma_p` | the matrix elements here, the spreads in *physlib* | `Oscillator.position` |

The recurrences of `wells`, `hydrogen` and `fock` move the size of their numbers into an exponent on the way, which changes nothing: `Recurrence.run_whole`, `Recurrence.tame_same`, `Recurrence.tame_small`.

## zeno

| Function | What is proved | Theorem |
|---|---|---|
| `driven`, `population` | the chance over all looks, and at the last one. Both go to 1 | `Watching.driven_eq`, `Watching.population_eq`, `Watching.driven_ge`, `Watching.driven_mono`, `Watching.driven_to_one` |
| `Decay.amplitude`, `Decay.survival` | the only solution for a band with a Lorentz curve, and Fermi's rule in the limit | `Decay.amplitude_moves`, `Decay.amplitude_unique`, `Decay.band_shape`, `Decay.golden_limit`, `Decay.zeno_time_eq` |
| `Decay.watched`, `Decay.watched_rate` | the chance over all looks, with logarithms that keep their digits | `WatchedDecay.watched_eq`, `WatchedDecay.watched_rate_eq`, `WatchedDecay.log_survival_eq` |

## Only in JavaScript

| Function | What is proved | Theorem |
|---|---|---|
| `fft` and the transforms in 2D | radix 2, the order of the bits, and Bluestein's for all other lengths are the sum that they stand for | `Fft.radix2_eq`, `Fft.fourDown_eq`, `Fft.fourUp_eq`, `Fft.bluestein_eq` |
| [`js/fluid.js`](../js/fluid.js): the step, `longestStep` | it keeps the atoms, and the fluid at rest stays calm up to that step and not beyond | `Fluid.fluidStep_keeps`, `Fluid.calm_on_grid`, `Fluid.ripple_boils`, `SmallWaves.ripple_is_step` |
| `fastestFading`, `steadyGains`, the filter | the limit on the loop, and that no filter of its kind has less wrong in the long run | `FluidLoop.look_limit`, `Camera.steadyGains_rest`, `Camera.camera_loop`, `BestGains.best_le`, `BestGains.gains_settle`, `BestGains.steady_least` |
| `Waves`, `bessel`, `Directions` | two real fields in one transform come apart as they should, the sums below 14, and how distances are shared out | `Rings.two_in_one`, `Rings.one_for_two`, `Rings.bessel_tail`, `FluidParts.shares_exact`, `FluidParts.around_all` |
| `rubidium`, `scales`, `likeness` | the units belong together | `FluidParts.scales_mu`, `FluidParts.scales_units`, `FluidParts.likeness_mean` |
| [`js/free-flight.js`](../js/free-flight.js) | `at` is an exact solution on the grid, and `detector` the propagator of open space for the sampled source. Late enough it shows the momentum | `FreeFlight.at_solves`, `FreeFlight.at_norm`, `FreeFlight.detector_fresnel`, `FreeFlight.detector_density`, `FreeFlight.detector_limit` |
| [`js/rice-mele.js`](../js/rice-mele.js): each step | the exact motion for an $H$ that stands still, off by the square of the step in all, and the current is what crosses the edge of a cell | `RiceMele.rotate_moves`, `RiceMele.flow_current`, `PumpSteps.spin_step`, `PumpSteps.charge_step` |
| the same: `minimumGap`, `idealIndex`, `berryIndex` | the least gap, which is 0 exactly for $\lvert b\rvert = \Delta$, and the whole number that a slow cycle carries | `RiceMele.gap_least`, `RiceMele.gap_closes`, `PumpWinding.whole_cycle`, `PumpIndex.pump_carries`, `PumpMesh.mesh_whole` |
| [`js/stirap.js`](../js/stirap.js) | the dark state, the method of Runge and Kutta to the fourth order, books that close, and a slow transfer that stays dark and arrives | `Stirap.dark_only`, `Stirap.drive_eq`, `StirapRun.evolve_error`, `StirapRun.books_close`, `StirapRun.stays_dark`, `StirapRun.delivery` |
| [`js/gauge.js`](../js/gauge.js): `anomalies` | its conditions are all there are, for any product of groups, and how a field with charges under several of them counts in each | `Anomalies.free_iff`, `Anomalies.gravity_iff`, `Anomalies.cube_field`, `Anomalies.square_field`, `GaugeReps.doublets` |
| the same: `representation` | $T$ and $A$ for all of SU(2) and SU(3), for two indices and the adjoint of SU($n$), the 16 of SO(10) and the 27 of E₆ | `GaugeReps.doublet_index`, `GaugeReps.su3_states`, `GaugeReps.su3_square`, `GaugeReps.su3_cube`, `GaugeReps.pairs`, `GaugeReps.adjoint`, `GaugeReps.spinor_square`, `GaugeReps.spinor_cube`, `GaugeReps.e6_square`, `GaugeReps.e6_cube` |
| the same: `beta`, `run`, `crossing` | the three numbers of one loop, straight lines and nothing else, poles, several U(1)s, and when three lines meet | `GaugeRunning.share`, `GaugeRunning.straight`, `GaugeRunning.solves`, `GaugeRunning.pole`, `GaugeRunning.mixed_iff`, `GaugeRunning.mixed_pole`, `GaugeRunning.meet_iff`, `GaugeTheories.sm_beta` |
| [`js/crystals.js`](../js/crystals.js): `Cut`, `cut`, `index` | a wave exists in a crystal exactly where `kz` is, for one optic axis and for three indices. What it is straight ahead, and the walk-off. `fall` with `fallBy` is what it falls short of that to the sides | `Crystals.one_axis`, `Crystals.extra_root`, `Crystals.extra_exists`, `Crystals.three_indices`, `Crystals.fresnel_root`, `Crystals.straight_index`, `Crystals.fresnel_straight`, `Crystals.walk_off`, `Crystals.extra_fall`, `Crystals.third_fall` |
| the same: `matching` | slices alike all along add up to $\sin x/x$, a Gaussian with their spread to the other profile, and poling leaves $2/\pi$ | `Crystals.slices`, `Crystals.slices_spread`, `Crystals.gauss_slices`, `Crystals.poled` |
| the same: `schmidt`, `purity`, `exchange` | a purity and an overlap are 1 at most, and 1 for a product and for two photons that can be exchanged | `Crystals.purity_most`, `Crystals.purity_product`, `Crystals.shared_most`, `Crystals.shared_all` |
| the same: `double` | its equations keep the power, and with perfect matching $\tanh^2$ solves them | `Crystals.power_kept`, `Crystals.doubled`, `Crystals.doubled_first` |
| the same: `focusing`, `given`, `doubleBeam` | the integral over a focus is real and at most the length, and what a round beam gives when it is used up. Open: that 1.068 is the most | `Crystals.focus_real`, `Crystals.focus_part`, `Crystals.focus_most`, `Crystals.round_beam` |

**Open:** the blur of the camera, `trust` and `memory`, with which `cool` may leave the best gains. For the pump and for STIRAP the theorems say that slow enough is good enough, without a number for how slow, and that `berryIndex` is a whole number, not that it is the right one for a given mesh. For `gauge.js`, Weyl's formula and that for $A$ beyond SU(3), and which of the representations named by a number is meant: both are held against sums over all states of 81 representations. For `crystals.js`, that the search for angles, periods, temperatures, colours and rings finds every root, how far a purity is off on its grid, and `rate`, a published formula that a second integration and three experiments are held against. What is measured of the crystals has no proof.

## The labs

What the files in [`demos/parts/`](../demos/parts) and the pages in [`demos/`](../demos) work out themselves. Drawing is left out, and so are tables of data: `elements.js`, the lines and strengths in `spectra.js` and `helium.js`, and the limits that experiments set in `collapse.js`.

| File | What is proved | Theorem |
|---|---|---|
| `sim.js`: tunnelling | how short its step has to be | `SplitStep.no_step_resonance` |
| `sim.js`: the solenoid | the phase of the packet, and the moved fringes | `Fades.turn_polar`, `Fades.turn_round`, `Fades.fringe_phase`, `Fades.moved_rows` |
| `sim.js`: carpet, cat, qubit | revivals and mirror images, when half is gone, the motion with $T_1$ and $T_2$, and the pulses of a sequence | `Fades.returned_whole`, `Fades.mirrored`, `Fades.half_interference`, `Fades.fade_solves`, `Fades.along_steady`, `Fades.ramsey_curve` |
| `sim.js`: runs that draw dots, pairs and clicks | every outcome comes with its chance, and what faulty detectors do to a Bell test | `Clicks.pick_chance`, `Clicks.lands_eq`, `Clicks.heard_eq`, `Clicks.local_below_two`, `Clicks.missed_limit`, `Clicks.contrast_true`, `Normal.pair_normal` |
| `path-sums.js` | slices of time put together give the exact kernel, a force only moves the picture, and the zigzags are drawn with the right width | `LabPaths.slices_join`, `LabPaths.slices_tend`, `LabPaths.force_shift`, `LabPaths.walk_action`, `LabPaths.walk_spread` |
| `slits.js`, `slit-paths.js` | the wave behind the slits, one path from each start, and that it ends where the tables of chance say | `SlitPaths.wave_moves`, `SlitPaths.share_kept`, `SlitExist.path_exists`, `SlitExist.path_unique`, `SlitExist.end_of_path`, `SlitExist.two_never_dark` |
| `bets.js` | the bets are predictive chances, and learning is Bayes's rule | `Bets.chances_eq`, `Bets.chances_whole`, `Bets.bayes`, `Bets.told_eq` |
| `branches.js` | the weight of all branches with as many bright dots, and what tends to Born's rule and what does not | `Branches.histories`, `Branches.pile_left`, `Branches.born_rule`, `Branches.count_elsewhere` |
| `collapse.js` | the loss of any body and of a solid ball, and its averages over directions and a flight | `Collapse.loss_shifted`, `BallPairs.loss_body`, `BallPairs.loss_ball`, `BallPairs.mean_apart`, `Collapse.directions`, `CollapseSums.erf_sum` |
| `quantum-field.js` | the speeds of the race, and the chances of one wave with a number of particles in it or with a swing. Open: the rings of a poke, which the tests hold against Poisson's formula, and the vacuum on a sheet, whose sum is that of `field` with one more axis | `Field.slower`, `Field.level`, `Field.behind`, `Oscillator.overlap`, `LabWaves.coherent_is` |
| `epr.js` | the least product of widths for its entangled pairs, and 1 for those that are not | `Ghost.entangled_product`, `Ghost.entangled_pure`, `Ghost.classical_product` |
| `polarisers.js` | what a filter and a plate do to the four numbers is what they do to the field, for mixtures too. The row of any angles, an eighth, and all of the first filter's light in the limit of small steps. What plates do, and that they can be undone. The two ways out of the beam splitter add up to the light that came. A photon's chances multiply to the share of the beam. Open: `field`, whose phase is free | `Polarisers.filter_right`, `Polarisers.plate_right`, `Polarisers.filter_mix`, `Polarisers.row_eq`, `Polarisers.eighth`, `Polarisers.ladder_least`, `Polarisers.ladder_limit`, `Polarisers.half_wave`, `Polarisers.plate_across`, `Polarisers.split_whole`, `Polarisers.split_linear`, `Polarisers.photons` |
| `spdc.js` | the odds behind two polarisers, and that `bellOf` is the most that any four settings give | `Crystals.both_pass`, `Crystals.bell_most`, `Crystals.bell_reached` |
| `gravity.js` | `known` is the pair's concurrence, above 0 exactly where it is entangled. The Bell test, the witness, and the best moment | `Gravity.turned_least`, `Gravity.entangled`, `Concurrence.conc_reached`, `Concurrence.not_entangled`, `BellTest.bell_bound`, `BellTest.bell_reached`, `Witness.witness_known`, `Witness.witness_mixture`, `BestMoment.most_top` |
| `clock-schemes.js` | the six schemes: a clock in two places, three places, a late pulse, one that falls, two that travel, and the clouds of a squeezed ion | `Clock.part_sq`, `Clock.three_places`, `Clock.never_whole`, `ClockSchemes.late_pulse`, `ClockSchemes.falling_total`, `ClockSchemes.twin_home`, `Clouds.clouds_overlap`, `Clouds.slower` |
| `standard-model.js`, `feynman-sandbox.js` | every vertex keeps charge, quarks and leptons, so every diagram does, and the equation of `strong` | `StandardModel.vertices_balance`, `StandardModel.diagram_balance`, `StandardModel.running_solves`, `StandardModel.running_one` |
| `handedness.js` | the share of a spinor that the W meets, when a mirror image is what nature does, and the angles that are drawn. Open: the two laws for how electrons leave, which SymPy has | `Handedness.left_part`, `Handedness.same_iff`, `Handedness.both_swapped`, `Handedness.cosine_solves`, `Handedness.cosine_range` |
| `loops.js` | the sum of the seven diagrams with two loops in every gauge, and the sets in which the gauge drops out. Open: the formula of each diagram, and that the search finds them all | `TwoLoops.sum_seven`, `TwoLoops.crossed_ladder`, `TwoLoops.corner_self`, `TwoLoops.yennie` |
| `feynman.js` | from the Lagrangian: every rule, spinor, polarisation and colour, and that the diagrams with their signs are the answer ([the chain](standard-model.md)). The momenta, the points of `gauss`, and what some of the diagrams give without the others. Open: the widths of lines inside | `StandardTheory.standard_model`, `Diagrams.lab_sum`, `StandardModel.momentum_energy`, `Quadrature.exact`, `StandardModel.subset_sum` |
| `rates.js` | from the integral on, what loops do to the charge and to the Higgs in light and gluons. The Higgs into matter, W and Z. Open: the factors for the strong force | `Loops.loop_eq`, `Loops.chains`, `HiggsLoops.half_loop`, `HiggsLoops.one_loop`, `Textbook.higgs_rate`, `HiggsDecays.off_shell` |
| `decay.js` | the matrix for each diagonal is the master equation, for loss, warmth, blur and any number of qubits | `DecayLab.bands_eq`, `DecayLab.after_eq`, `DecayLab.after_state`, `DecayLab.quanta_rate`, `DecayLab.qubit_jumps` |
| `qubit-noise.js` | what the jumps of each kind do to the Bloch vector, the exponentials that follow from it, that damping keeps every state in the ball, and why $T_2 \le 2T_1$. For the single qubits: every step leaves them pure and has the right mean, for turns about one axis, for turns from all sides with the variance of `shakeOf`, and for leaks, and so have any number of steps of the turns. In cold surroundings, how many have jumped after any number of steps, and in the limit. Open: the error where kinds that disturb each other take turns in a step, which the tests work out for 2,160 sets of rates | `Noise.dephased`, `Noise.depolarised`, `Noise.damped`, `Noise.fades`, `Noise.fades_only`, `Noise.inside`, `Noise.limit_iff`, `Noise.times_iff`, `NoiseRuns.turn_keeps`, `NoiseRuns.dephased_mean`, `NoiseRuns.dephased_steps`, `NoiseRuns.shaken_mean`, `NoiseRuns.shaken_steps`, `NoiseRuns.exists_shake`, `NoiseRuns.four_steps`, `Noise.leak_whole`, `Noise.leak_across`, `Noise.leak_height`, `Noise.leak_pure`, `NoiseRuns.leak_pure_warm`, `NoiseRuns.quiet_chance`, `NoiseRuns.quiet_end` |
| `ball-image.js` | how many states of a qubit lie where if it is part of a random pure state (complex amplitudes, whose real and imaginary parts are independent normal numbers of one variance) with any number $K \ge 2$ of other levels, how thick that looks, and that it looks so on the ellipse of any linear map that doesn't flatten it. The sharp skin and its light are drawing | `NoiseCloud.arrow_state`, `NoiseCloud.cloud_law`, `NoiseCloud.cloud_size`, `NoiseCloud.column`, `NoiseCloud.column_thickness`, `NoiseCloud.seen_through` |
| `ladder.js` | a pulse in every frame, the picture of the cloud, the phase of falling, and what is left of the other atom of a pair | `Ladder.hit_frame`, `Ladder.mix_exact`, `Ladder.fringe_right`, `Ladder.look_right`, `Ladder.fall_three`, `Ladder.halves_right`, `Ladder.partner_right` |
| `atoms.js` | the equation on the grid, how zeros find the level, the push of the other electrons, and exchange | `Atoms.radial`, `Atoms.nodes_grow`, `Atoms.level_right`, `Atoms.wave_steps`, `Atoms.field_right`, `Atoms.exchange_rate`, `Atoms.settled_near` |
| `shapes.js` | inside or outside, the distance to the wall, and the levels of a box that is pulled long | `Nucleus.turns_right`, `Nucleus.depth_far`, `Nucleus.depth_reached`, `Nucleus.squeeze_right`, `Nucleus.cleared`, `Nucleus.turned_near` |
| `billiard.js` | the rule of Gauss, and the waves and rates from which the levels come | `Billiard.gauss_exact`, `Billiard.wave_solves`, `Billiard.grows_right`, `Billiard.off_right`, `Billiard.windows_cover` |
| `phase-space.js` | the states, the picture on the sphere, and its averages | `LabWaves.coherent_is`, `LabWaves.squeezed_whole`, `LabWaves.spin_points`, `LabWaves.picture_is`, `LabWaves.rule_exact` |
| `noughts-rules.js` | a loop is found exactly when there is one, it settles in exactly two ways, and the search plays by the worth of the game | `Game.path_iff`, `Game.outcomes_two`, `Game.never_two`, `GamePlay.own_values`, `GamePlay.points_same`, `GameSearch.search_answers`, `GameWorth.search_plays` |
| `pins.js`, `table.js` | the score by the rules, the walls, and a look that moves no chance about | `Pins.score_game`, `Pins.knock_energy`, `TableLab.segment_least`, `TableLab.look_mean`, `TableLab.find_chance`, `TableLab.weigh_whole` |
| `pool.js`: motion, hits, cushions | the first time at which two balls touch, a hit that keeps momentum, energy and angular momentum, the spreads of a wave in flight and in its image, and the root of a table of spreads | `Pool.meets_first`, `Pool.meets_never`, `Pool.knock_keeps`, `Pool.knock_along`, `Pool.spreads_eq`, `Pool.wave_along`, `Pool.resting_least`, `Pool.cushion_flies`, `Pool.roots_eq`, `Pool.film_slows` |
| `pool.js`: beams and chances | beams that are spread as the wave is whenever it is cut, thinning that keeps every chance right on average, and a collapse that does until it drops the branches below a millionth, with a bound for what that moves | `PoolOdds.beam_law`, `PoolOdds.flight_law`, `PoolOdds.point_law`, `PoolOdds.kept_mean`, `PoolOdds.kept_whole`, `PoolOdds.room_right`, `PoolOdds.weigh_mean`, `PoolOdds.drop_small`, `PoolOdds.read_bayes`, `PoolOdds.read_square`, `PoolOdds.read_code`, `PoolOdds.given_spread` |
| `pool.js`: against the wave | beams that land as $\lvert\psi\rvert^2$ says, a reading of the wave itself, and bounds for what is lost at a cushion and by adding branches as chances | `PoolWaves.beams_land`, `PoolWaves.read_wave`, `PoolWaves.read_rate`, `PoolWaves.mirror_error`, `PoolWaves.records`, `PoolWaves.recoil`, `PoolWaves.near_misses` |
| `universe-dark.js`: dark matter | that each kind tips no scale, which particles have a state without electric charge and which of these feel the Z boson, and the axion's mass to lowest order and as $1/f_a$ | `DarkMatter.kinds_free`, `DarkMatter.kinds_even`, `DarkMatter.pair_free`, `DarkMatter.neutral_iff`, `DarkMatter.neutral_z`, `DarkMatter.axion_mass`, `DarkMatter.axion_scale` |
| `universe-dark.js`: gravity | the states of a graviton, the pull with a mass, with a scalar field and in more dimensions, the number of copies, the size of the dimensions, and a line that falls and is at 1 once. How MOND's Lagrangian changes with the slope, and what that gives around a round mass | `Gravitons.two_states`, `Gravitons.five_states`, `Gravitons.newton`, `Gravitons.heavy_newton`, `Gravitons.fast_same`, `Gravitons.scalar_rest`, `Gravitons.scalar_fast`, `PlanckLine.scalar_line`, `PlanckLine.ball_volume`, `PlanckLine.copies`, `PlanckLine.size_right`, `PlanckLine.strength_rises`, `PlanckLine.own_scale`, `PlanckLine.cutoff`, `PlanckLine.mond_slope`, `PlanckLine.mond_deep` |
| `clumping.js`: the equations | the rate and the age of a universe, how faint ripples grow, beside light too, why a flat box will do, and the speed and the turns of sound | `Clumping.rate_drag`, `Clumping.age_right`, `Clumping.age_steps`, `Clumping.in_log`, `Clumping.beside_light`, `Clumping.alone`, `Clumping.sheets_push`, `Clumping.sheets_move`, `Clumping.sound_speed`, `Clumping.swing` |
| `clumping.js`: the mesh | how it blurs waves, both parts of the force from one transform, no particle that pushes itself, how large the first waves are, and the ball of $\sigma_8$ | `Clumping.hat_weights`, `Clumping.hat_wave`, `Clumping.both_forces`, `Clumping.force_right`, `Clumping.none_pushed`, `Clumping.waves_lumpy`, `Clumping.ball_wave` |
| `galaxy.js`: orbits and halos | from circles and shells to $v^2$, which density gives a level curve, the mass of the usual halo and of a wave's core, and a halo with one warmth that rests | `Galaxy.orbit`, `Galaxy.mean_newton`, `Galaxy.flat_iff`, `Galaxy.cusp_mass`, `Galaxy.halo_falls`, `Galaxy.lump_mass`, `Galaxy.warm_rests`, `Galaxy.warm_flat` |
| `galaxy.js`: other gravities | shells of a graviton with a mass, which never makes an orbit faster, the most that a scalar field can do, how little a rolled-up dimension does, and MOND between its two limits | `Galaxy.mean_yukawa`, `Galaxy.shell_out`, `Galaxy.shell_in`, `Galaxy.faded_le`, `Galaxy.fading_near`, `Galaxy.boost_eq`, `Galaxy.scalar_speed`, `Galaxy.tower`, `Galaxy.rolled_right`, `Galaxy.rolled_near`, `Galaxy.mond_ge`, `Galaxy.mond_le`, `Galaxy.deep` |
| `fluid-run.js`, `spectra.js`, `helium.js` | a grid and a step for which the fluid stays calm, colours that a screen can show, and the lattice of two beams | `FluidParts.lab_calm`, `FluidParts.density_for`, `LabWaves.light_shows`, `BestMoment.lattice_right`, `BestMoment.spins_right` |
| `meter.js`, `meter-run.js`, `two-mode.js` | what a push and a phase shift leave of a coherence, when two splits of the atoms give one reading, the closed form of the continuous limit by Itô's rule, a step of Kalman's filter and its variance after any number, how far a reading pulls the state, that repulsion in two wells is $J_z^2$, and how far a run of coherent pulses is off the straight line | `Meter.push_overlap`, `Meter.turn_overlap`, `Meter.folds`, `Meter.limit_jump`, `Meter.limit_drift`, `Meter.kalman_bayes`, `Meter.kalman_variance`, `Meter.pull`, `Meter.estimates_narrow`, `Meter.two_mode`, `Meter.bend_le`, `Meter.bend_gone` |
| `meter-run.js`: from pulses to the limit | that exact pulses of coherent light are the limit times an error with a bound, for every record, that a push with Gaussian light has none, how near the chances of whole records are, the stochastic master equation by Itô's rule, light that is lost, and that no weak pulse tells more than it disturbs | `MeterLimit.turned_state`, `MeterLimit.turned_turns`, `MeterLimit.turned_run`, `MeterLimit.error_re`, `MeterLimit.error_im`, `MeterLimit.turned_tends`, `MeterLimit.push_run`, `MeterLimit.record_near`, `MeterLimit.master_jump`, `MeterLimit.master`, `MeterLimit.lost_fades`, `MeterLimit.tells_le` |
| `meter.js`: an exchange, and the grid | that $J_z$ plus the photons stays on a cut list of levels, that no eigenvalue is beyond the bound, and that a sum over a Gaussian on the grid is its integral | `MeterSwap.swap_keeps`, `MeterSwap.swap_bound`, `MeterSwap.grid_gauss` |
| `stern-gerlach.js`, `zeno.js` | every chain of magnets by its projectors, and a detector that misses by all its patterns | `SternGerlach.chain_right`, `SternGerlach.fly_right`, `Patchy.patchy_eq` |
| `laser.js` | the facet and the mirror outside as one, how far the light follows the chip, a beam that comes back turned, one strength of the light in a crystal and its threshold, the beam between two mirrors, what rings, and the balance of photons in a fibre | `Laser.front_best`, `Laser.front_slope`, `Laser.phase_slope`, `Laser.follows`, `Laser.share_front`, `Laser.tilted_right`, `Laser.grating_turns`, `Laser.net_falls`, `Laser.settles_once`, `Laser.threshold_right`, `Laser.beam_returns`, `Laser.axis_only`, `Laser.rings`, `Laser.gain_by_mean`, `Laser.fibre_once` |
| `pulses.js` | the gain that a giant pulse leaves, that its light goes with the gain as the rate equations say, and that at most one excitation comes back from pulse to pulse; that the pulse of a laser whose modes run in step comes back to itself, its limits as a soliton and without dispersion, its chirp and the width of its spectrum; the comb's offset from a doubled line | `LaserPulses.left_once`, `LaserPulses.left_less`, `LaserPulses.one_rhythm`, `LaserPulses.burst_right`, `LaserPulses.burst_rates`, `LaserPulses.burst_top`, `LaserPulses.haus`, `LaserPulses.soliton`, `LaserPulses.plain`, `LaserPulses.chirp_right`, `LaserPulses.half_wide`, `LaserPulses.doubled`, `LaserPulses.counted` |
| `doubling.js` | two thirds for a pulse of $\mathrm{sech}^2$, as long as little is used up. The crystal itself is under `js/crystals.js` | `Crystals.pulse_share` |
| `amplify.js` | how the mean number of photons and its square change, that the guide's mean and spread solve that, that the noise figure is at least $2 - 1/G$; that Frantz and Nodvik's formula gives as many photons in each stretch as atoms fall there; the chance of an atom that goes both ways | `LaserAmplifier.turns_mean`, `LaserAmplifier.turns_square`, `LaserAmplifier.mean_right`, `LaserAmplifier.spread_right`, `LaserAmplifier.even_right`, `LaserAmplifier.figure_least`, `LaserAmplifier.figure_plain`, `LaserAmplifier.frantz`, `LaserAmplifier.frantz_weak`, `LaserAmplifier.frantz_most`, `LaserAmplifier.both_ways`, `LaserAmplifier.both_ways_half` |
| `perturbed.js` | the exact levels of two states, which never meet at a real strength, and how far their series reaches | `Perturbation.two_levels`, `Perturbation.two_apart`, `Perturbation.two_meet`, `Perturbation.two_reach` |
| `harper.js`, `hofstadter.js` | the hop in a field, the reach of the energies, the bands at half a flux quantum, the number of the large gap, and the most speed that an edge state has | `Hofstadter.hop_conj`, `Hofstadter.square_bound`, `Hofstadter.half_flux_char`, `Hofstadter.half_flux_bound`, `Hofstadter.main_gap`, `Hofstadter.speed_bound` |
| `fillings.js` | fillings of fermions are those of bosons on a staircase, at a cost of $N(N-1)/2$ whatever the filling, so both have one sum of states. The number drawn for each step comes with its chance, and never grows on cooling | `TrapLine.staircase_energy`, `TrapLine.steps_energy`, `TrapLine.sum_bosons`, `TrapLine.sum_fermions`, `TrapLine.chance_product`, `TrapLine.chance_mean`, `TrapLine.draw_iff`, `TrapLine.draw_length`, `TrapLine.draw_mono` |
| `mixture.js` | what a place holds is at rest, the root of the cubic by its formula, the densities up to which two gases mix, from where they can lie side by side, and Stoner's limit for two spin states. Open: that Newton's method arrives, and that the state found is the least of all | `Mixture.still_bosons`, `Mixture.climb_solves`, `Mixture.climb_only`, `Mixture.bent_iff`, `Mixture.bent_not`, `Mixture.limit_si`, `Mixture.apart_iff`, `Mixture.spins_iff`, `Mixture.stoner`, `Mixture.virial` |
| `mot.js` | its shorter sum for slow atoms, the number of photons in a step, a step that is short enough, and helium atoms that vanish in pairs. The push is that of `cooling` | `Cooling.quick_right`, `Cooling.quick_sums`, `Cooling.drawn`, `Cooling.step_short`, `Cooling.pairs_right` |
| `galton.js` | the walk of a wave down the pegs, and when it is the bell curve | `Galton.pure_chances`, `Galton.watched_bins`, `Galton.bell_only` |
| `number-states.js` | what an answer teaches on average, and what leaks | `Photons.after_mean`, `Photons.worth_right`, `Photons.leaked_right`, `Photons.taken_mean` |
| `hanbury-brown-twiss.js`, `hong-ou-mandel.js` | fermions are drawn with the chance of their determinant, and two other lines of light | `Fermions.slater`, `HomLines.square_right`, `HomLines.decay_right` |
| `squeezing.js`, `grover.js` | reading a spin little by little, and a search that never misses | `Readings.results_right`, `Readings.record_right`, `Readings.read_right`, `Turned.success_right`, `Turned.never_misses` |
| `bragg.js`, `superposed-bragg.js` | half a cloud is enough, and the fringes of a pair at two resonances | `Mirrored.half_right`, `Mirrored.phase_moves`, `Tones.fringes_right`, `Tones.imprint_right` |
| `calm-condensate.js`, `feedback-cooling.js` | the breathing, the kick of the light, and what a picture tells | `Calming.breath_right`, `Calming.kick_right`, `Calming.reading_right`, `Hills.moments_right`, `Hills.hill_whole` |
| `jaynes-cummings.js`, `qubit-decoherence.js` | the pair at any time, revivals, $T_1$ and $T_2$ | `Swings.turn_moves`, `Swings.revival_near`, `Hills.qubit_times` |
| `density-matrix.js` | where one entry may go, and the nearest density matrix | `Pulling.room_right`, `Pulling.pulled_right`, `Pulling.unread_right` |
| the searches of several pages | they close in on the one place that there is | `Hunts.closing_in`, `Hunts.golden`, `Hunts.halved`, `Hunts.place_found` |
| `teleport-cat.js`, `swapping.js` | what a worn pair does to the digits of a pixel, a lost pair with a coin in its place as a worn one, a drawn wave that is never more than what is there, and a middle that looks at its qubits one by one | `TeleportRegister.digit_flips`, `TeleportRegister.pair_lost`, `TeleportRegister.pair_none`, `TeleportRegister.wave_le`, `TeleportRegister.apart_eq` |
| `reference-frames.js`, `teleportation.js`, `scars.js`, `interferometer.js` and others | short sums, one theorem each | `Pages.carry_adds`, `Pages.arrives_right`, `Pages.nearest_right`, `Pages.averaged_right`, `Pages.chsh_fringe` |
| `stirap-courier.js`, `topological-conveyor.js` | the scores, and that going back gives what a straight run gives | `Contracts.courier_won`, `Contracts.conveyor_range`, `Contracts.never_depends` |

The other pages draw, and call what is above.

**Open,** beyond what the files say themselves:

- `averageT` of the tunnelling lab, a sum over wave numbers that looks closer where the phase of $t$ turns, as it does across a resonance. A test holds it against a million of them.
- The steps of the pilot wave's integrator and of a fading pulse. Both are tested against finer steps.
- That iterations arrive, where only their end is proved: the atoms' fields, Newton's steps to the zeros of a Legendre polynomial, and Jacobi's sweeps.
- For `universe-dark.js`, that Einstein's action gives the Lagrangian of a faint wave, and Brans and Dicke's theirs: SymPy and Wolfram expand both. That a massive graviton's scalar terms can be made to cancel, the masses that dark matter would need, and all limits are from the literature.
- For `clumping.js`, the steps in time and the mesh, which are tested against the equation for faint ripples, what the ripples do once they close in, and the fits for their shape and for where sound fades.
- In `galaxy.js`, that a disc may count as shells, that the solver for a halo that scatters arrives, and the fits to the measured speeds. The first two are tested, against the exact disc and by the equation itself. That halos have the shapes they are given is a finding of simulations.
- That pulling at a density matrix comes to rest. The lab stops after 600 rounds, and close to an entry of one half it can still be 0.02 from the nearest matrix.
- In the Standard Model lab, that diagrams with a loop give their integrals, why $`|ℳ|^2`$ is a rate, and the widths of lines inside ([what else is open](standard-model.md#what-is-not-proved)).
- Weyl's law for the number of levels, Rellich's formula for a norm on the wall, and how nearly the scaling of a billiard's states holds.
- For `epr.js`, how far a prediction from one particle of a pair is off for the other, and that the Wigner function gives the odds of every pair of readings. SymPy derives both from the wave function.
- For `meter.js`, that the grid of the light is wide enough, that Chebyshev's sum for an exchange is long enough, and the continuous limit for light that is not coherent or is read at another angle. Itô's rule is put in by hand. `meter-run.js` runs pulses and limit side by side, and tests hold the exact ones against dense matrices. For `two-mode.js`, that Chebyshev's sum is long enough, the splitting into steps, and the filter for a spin that moves: these are tested only.
- For `spdc.js`, the light on the camera, a sum over cells of colour, and that the pairs drawn follow it. A test draws 40,000.
- For `pool.js`, how far beams that hit as hard discs are from waves that bend round a ball. That is worked out in numbers, from the exact waves. So are the errors of a cut into finitely many beams and of moving apart those that start inside another ball. The collapse of a wave is proved along one axis. For two linked axes SymPy has it, and Lean has Bayes' rule without the kick. Both are for a table without edges: that `read` sets a middle beyond a cushion on it is a rule of the lab, which the bridge has and no theorem.
- For `harper.js`, that the momenta enter the polynomial of $q$ rows only as a constant, and that the number of a gap is its Chern number. SymPy shows the first up to $q = 5$, and the second is tested against the Berry curvature. For `hofstadter.js`, the error of a step.
- For `laser.js`, that its search finds every mode in reach and that `shared` comes out right with 24 points. Tests hold both against finer ones. The width of the line, the rate equations and the gain curves are taken as known, and the tapered amplifier is a curve through measurements. That a fast change dies out with the light at rest is proved for small ones only.
- For `pulses.js`, that the search over lengths finds the pulse that a laser would settle to, and that the pulse is stable: the lab asks only that weak light beside it dies out. That the spectrum of $\mathrm{sech}^{1+i\beta}$ is what `spectrum` says is tested against a sum of waves. `lasing.js` is a game of chance, tested by running it.
- For `doubling.js`, what is left of pulses that lag in the crystal. SymPy's file adds up the slices one by one.
- For `amplify.js`, `odds`, which adds up chances atom by atom, and the pulses themselves, which go by chance. Tests hold ten thousand of them against `odds`, and SymPy has the whole distribution for weak light.
- For `gate-rules.js`, that its nine signed products follow the state through every gate and measurement. A test holds them against all 512 amplitudes.
- The contour by which `decay.js` works out an exponential, the opening book of noughts and crosses, and the search's own quick ways to settle a loop. Tests hold them against another route.
