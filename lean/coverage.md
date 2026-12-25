# What is proved about each function

One section for each module of the library that is done. `Records.local_eq` is the theorem `local_eq` in [`QMKitChecks/Records.lean`](QMKitChecks/Records.lean), and what a theorem says
exactly stands above it there. *Physlib* means a theorem of the two physics libraries that [`docs/proofs.md`](../docs/proofs.md) links to. Everything is in exact arithmetic, but for the search for levels.

A row says what a mistake in the code would run into. **Open** under a table is what has no proof, and why. [`bridge/compare.py`](bridge/compare.py) holds the code against the definitions that the theorems are about.

Not listed yet: `bell`, `bragg`, `cavity`, `condensate`, `conventions`, `density`, `eraser`, `evolve1d`, `evolve2d`, `fluid`, `frames`, `ghost`, `grid`, `grid2d`, `grover`, `hbt`, `hom`, `hubbard`, `ions`, `lattice`, `levels`, `lindblad`, `matrix`, `paths`, `phase_space`, `qubit`, `solve1d`, `solve2d`, `spin`, `teleport`, `uncertainty`, `units`, `zeno`, and the code of the labs. What [the README](README.md#what-is-proved) says about them is proved.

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

## hydrogen

| Function | What is proved | Theorem |
|---|---|---|
| `Hydrogen.energy`, `Hydrogen.radial`, `hydrogen` | the recurrence gives solutions of the radial equation with this energy, normalised and orthogonal | `HydrogenWaves.solves`, `HydrogenWaves.overlap`, `HydrogenWaves.continuous` |
| `Hydrogen.polar`, `Hydrogen.psi` | the same for Legendre's equation | `Harmonics.solves`, `Harmonics.overlap`, `Harmonics.continuous` |
| `Hydrogen.mean_r` | *physlib* | [`mean_radius`](../docs/proofs.md#hydrogen) |
| `Hydrogen.position_matrix`, `Hydrogen.r_matrix` | the parts that come from the angles are the integrals over the sphere, for all states | `Harmonics.position`, `Harmonics.along`, `Harmonics.across` |

**Open:** that hydrogen has no other levels, and what the sum in `r_matrix` leaves out of the integral over $r$.

## packets

| Function | What is proved | Theorem |
|---|---|---|
| `free_gaussian`, `FreeGaussian.psi` | it solves the free equation: *physlib* | [`packet_solves`](../docs/proofs.md#the-free-packet) |
| `FreeGaussian.phi`, `FreeGaussian.density`, `FreeGaussian.sigma`, `FreeGaussian.mean_x` | the transform at every time and for every start, and the Gaussian that the density is | `Closed.packet_transform`, `Closed.packet_density` |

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

## wells

| Function | What is proved | Theorem |
|---|---|---|
| `infinite`, `InfiniteWell.k`, `InfiniteWell.energy`, `InfiniteWell.psi`, `InfiniteWell.mean_x`, `InfiniteWell.sigma_x`, `InfiniteWell.sigma_p`, `InfiniteWell.x_matrix` | *physlib* | [`eigenfunction_tise`, `quantisation`, `variance_x_mul_p`, `positionElement_self`](../docs/proofs.md#the-infinite-well) |
| `finite`, `FiniteWell.bound_states` | as many brackets as there are states, one root in each, and the halving comes to it | `FiniteWell.count_eq`, `FiniteWell.found`, `FiniteWell.halving` |
| `FiniteWell.energy`, `FiniteWell.psi` | the wave solves the equation, walls included, and has norm 1 | `FiniteWell.solves`, `FiniteWell.norm_one` |
| `harmonic`, `Harmonic.energy`, `Harmonic.psi` | the recurrence solves the equation for every $n$, normalised and orthogonal | `Oscillator.solves`, `Oscillator.overlap` |
| `Harmonic.x_matrix`, `Harmonic.mean_x`, `Harmonic.sigma_x`, `Harmonic.sigma_p` | the matrix elements here, the spreads in *physlib* | `Oscillator.position` |

The recurrences of `wells`, `hydrogen` and `fock` move the size of their numbers into an exponent on the way, which changes nothing: `Recurrence.run_whole`, `Recurrence.tame_same`, `Recurrence.tame_small`.
