# What is proved about each function

One section for each module of the library that is done. `Records.local_eq` is the theorem `local_eq` in [`QMKitChecks/Records.lean`](QMKitChecks/Records.lean), and what a theorem says
exactly stands above it there. *Physlib* means a theorem of the two physics libraries that [`docs/proofs.md`](../docs/proofs.md) links to. Everything is in exact arithmetic, but for the search for levels.

A row says what a mistake in the code would run into. **Open** under a table is what has no proof, and why. [`bridge/compare.py`](bridge/compare.py) holds the code against the definitions that the theorems are about.

Not listed yet: `bell`, `density`, `eraser`, `evolve2d`, `fluid`, `grid`, `grid2d`, `hbt`, `hom`, `lattice`, `matrix`, `paths`, `qubit`, `solve1d`, `solve2d`, `spin`, and the code of the labs. What [the README](README.md#what-is-proved) says about them is proved.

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
| `polylog` | the sum and both expansions near 1 are within $2\cdot10^{-15}$ of $`\mathrm{Li}_s`$ | `Polylog.loop_error`, `Polylog.li_two_near`, `Polylog.li_three_near` |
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

## evolve1d

| Function | What is proved | Theorem |
|---|---|---|
| `split_step`, `SplitStep.step` | it keeps the norm, can be undone, and is within a given bound of the Schrödinger equation | `SplitStep.step_keeps`, `SplitStep.step_back`, `StepError.evolve1d_error`, `Continuum.evolve1d_continuum` |
| the same with `mask` | the same bound against a potential that absorbs | `StepBounds.masked_error` |
| the same with `g` | it keeps the atoms and can be undone, and its kick is exact | `Fluid.fluidStep_keeps`, `Fluid.fluidStep_back`, `Fluid.kick_solves` |
| `coupled`, `Coupled.step` | the half step is the exponential at each point. It keeps the norm, can be undone, and has the same bound | `Coupled.half_exp`, `Coupled.coupled_keeps`, `Coupled.coupled_back`, `Coupled.coupled_error` |
| `absorbing_mask` | between 0 and 1, and 1 inside | `Edges.mask_mem`, `Edges.mask_inside` |

**Open:** the error of a step with `g`, whose equation is not linear, and with a mask that is exactly 0.

## feedback

| Function | What is proved | Theorem |
|---|---|---|
| `oscillator`, `Oscillator.thermal`, `Oscillator.energy` | `variances` is where the filter settles, from every start, and nowhere else. `floor` holds for every force | `Feedback.settled`, `Feedback.settled_unique`, `Settle.settles`, `Feedback.floor_le`, `Feedback.purity_eq` |
| `Oscillator.stepper`, `Stepper.step`, `Stepper.follow` | the closed forms are the integrals over the step, and no step leaves a state that uncertainty forbids | `Feedback.push_eq`, `Feedback.stir_eq`, `Feedback.after_physical` |
| `Oscillator.control`, `Control.force` | the loop is stable, rests in one state, and costs least at its price | `Feedback.loop_stable`, `Feedback.wander_rests`, `Feedback.wander_unique`, `Feedback.control_is_best` |

**Open:** that the equations for the means and variances follow from the master equation. That needs Itô's calculus, which Mathlib does not have. SymPy derives them.

## fock

| Function | What is proved | Theorem |
|---|---|---|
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

## grover

| Function | What is proved | Theorem |
|---|---|---|
| `Search.amplitudes`, `Search.success` | the two numbers are what $k$ steps make of a state with one amplitude for each place | `Search.run_eq`, `Search.amplitudes_eq`, `Search.success_eq` |
| `Search` (`best`) | no whole number of steps comes nearer to the first top | `Search.best_nearest`, `Search.best_success` |
| `Search.classical` | the share of all ways to open so many places | `Search.classical_eq` |

## hubbard

| Function | What is proved | Theorem |
|---|---|---|
| `chain`, `Chain.numbers`, `Chain.variance` | every way to put the atoms is there once, in order, and hops go to the right places | `Chain.occupations_once`, `Chain.occupations_order`, `Chain.hop_is`, `Chain.numbers_sum`, `Chain.variance_eq` |
| `Chain.ground` | the matrix is the Hamiltonian, it has one ground state, of one sign, and the search ends in it. Its stop rule says how far off it is | `Chain.act_is`, `Chain.one_ground`, `Chain.even_start`, `Lanczos.basis_normal`, `Lanczos.stop_rule`, `Lanczos.ground_found` |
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

## packets

| Function | What is proved | Theorem |
|---|---|---|
| `free_gaussian`, `FreeGaussian.psi` | it solves the free equation: *physlib* | [`packet_solves`](../docs/proofs.md#the-free-packet) |
| `FreeGaussian.phi`, `FreeGaussian.density`, `FreeGaussian.sigma`, `FreeGaussian.mean_x` | the transform at every time and for every start, and the Gaussian that the density is | `Closed.packet_transform`, `Closed.packet_density` |

## phase_space

| Function | What is proved | Theorem |
|---|---|---|
| `wigner` | the sum is real, and adds up to $\lvert\psi\rvert^2$ over the momenta, exactly | `PhaseSpace.row_real`, `PhaseSpace.wigner_density`, `PhaseSpace.wigner_norm` |
| `cat`, `Cat.amplitude`, `Cat.coherence` | the closed form solves the master equation with loss | `PhaseSpace.cat_damps` |
| `Cat.wigner`, `Cat.density`, `Cat.mean_n`, `Cat.purity` | they are the Wigner function, density, mean and purity of that state | `PhaseSpace.cat_wigner`, `PhaseSpace.cat_density`, `PhaseSpace.mean_n_eq`, `PhaseSpace.purity_eq` |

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
