# Proofs in Lean

Many of the formulas QMKit computes are theorems in three other libraries checked by [Lean](https://lean-lang.org). They are [physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics), [physlib_QuantumOptics](https://github.com/TonyXTYan/physlib_QuantumOptics) and [physlib_ColdAtoms](https://github.com/TonyXTYan/physlib_ColdAtoms). This page links each formula to its theorem, and says where the theorem uses other letters or assumes more than QMKit does.

A proof covers the formula, in exact arithmetic and under its own assumptions. It does not cover QMKit's code or rounding: that the code gives the formula's numbers is [tested](accuracy.md). What is proved about QMKit's own algorithms is in [`lean/`](../lean/README.md), and [a list of all functions](../lean/coverage.md) says what is proved about each.

The links lead to one fixed version of each library, the one these pages were compared with. Lean accepts every proof in it without `sorry` and without axioms beyond its three standard ones.

## The infinite well

For [the levels and their sums](states.md#the-infinite-well), and `wells.infinite` in the [API](../spec/api.md#wells).

- **Levels:** $\psi_n$ solves the equation with the energy $E_n$ ([`eigenfunction_tise`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/InfiniteSquareWell.lean#L76)) and vanishes at both walls. There are no other levels ([`quantisation`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/InfiniteSquareWell.lean#L148)), among real waves whose slope is continuous between the walls.
- **Spread:** $\sigma_x\sigma_p = \hbar\sqrt{n^2\pi^2/12 - 1/2}$ ([`variance_x_mul_p`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellMatrixElements.lean#L441), for the squares), which is never below $\hbar/2$ ([`uncertainty`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellMatrixElements.lean#L450)).
- **Matrix elements of $x$:** [`positionElement_self`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellMatrixElements.lean#L200), [`positionElement_of_odd`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellMatrixElements.lean#L278) and [`positionElement_of_even`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellMatrixElements.lean#L272).
- **Return:** everything in the well comes back after $2\pi\hbar/E_1$ ([`evolve_revival`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellDynamics.lean#L288)), for sums of finitely many levels.

## The finite well

For [its bound states](states.md#the-finite-well). The theorems put the zero of energy at the floor of the well, so $E$ there is $E + V_0$ here. $D$ there is $\gamma_0$, and $k$, $b$ are $l$, $a$.

- **Conditions:** $(la)^2 + (\kappa a)^2 = \gamma_0^2$ ([`circle_condition`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/FiniteWell.lean#L47)), $\kappa = l\tan la$ for even states ([`even_matching`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/FiniteWell.lean#L55)) and $\kappa = -l\cot la$ for odd ones ([`odd_matching`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/FiniteWell.lean#L73)).
- **Number of states:** one on each quarter wave that starts below $\gamma_0$ ([`exists_unique_level`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/FiniteWell.lean#L183)), $\lceil 2\gamma_0/\pi\rceil$ in all ([`ncard_levels`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/FiniteWell.lean#L264)), and never fewer than one ([`one_le_ncard_levels`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/FiniteWell.lean#L294)).

What `wells.finite` does itself is in [`FiniteWell.lean`](../lean/QMKitChecks/FiniteWell.lean): it goes through just as many brackets as there are states (`count_eq`), each holds one root, and the halving ends within the last bracket's width of it (`found`, `halving`). The wave that comes out solves the equation, walls included, with $\int\psi^2dx = 1$ (`solves`, `norm_one`).

## Steps, barriers and wells

For [the barrier](start.md#a-barrier-in-closed-form), [scattering](states.md#scattering) and `scatter` in the [API](../spec/api.md#scatter). The theorems are about steady waves of one energy that come from the left.

- **Barrier:** $T$ below the top ([`barrier_below`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Scattering.lean#L271)), at it ([`barrier_top`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Scattering.lean#L310)) and above it ([`barrier_above`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Scattering.lean#L290)), with $y = E/V_0$ and $`\gamma = \sqrt{2mV_0}\,a/\hbar`$.
- **Wide barrier:** the exact $T$ divided by `T_wide` tends to 1 as the barrier gets wider ([`barrier_thick`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Scattering.lean#L383)).
- **Well:** $T$ from [`slab_transmission`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Scattering.lean#L188), with $q^2 = (E + V_0)/E$ and $\theta$ the phase across the whole width $2a$.
- **Step:** $r$ and $t$ ([`step_iff`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Scattering.lean#L80)), and $R + T = 1$ with the factor $k_\text{out}/k_\text{in}$ in $T$ ([`step_flux`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Scattering.lean#L93)).

- **Several in a row:** for `scatter.piecewise` the proofs are in the repository, in [`Transfer.lean`](../lean/QMKitChecks/Transfer.lean). For any number of regions, `r` and `t` are the only amplitudes with which neither the wave nor its slope jumps at any edge (`matching`, `matching_unique`), $R + T = 1$ (`flux`), and all comes back if the last region is too high (`all_back`).

## The oscillator

For `wells.harmonic` in the [API](../spec/api.md#wells). $\xi$ there is $x_0$.

- **Levels:** $E = (n + \tfrac12)\hbar\omega$ and no others ([`energies_are_levels`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/OscillatorPackets.lean#L127)), for waves that are square integrable together with their slope.
- **Spreads:** $\sigma_x^2 = x_0^2(n + \tfrac12)$ ([`integral_x_sq`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/OscillatorLevels.lean#L296)) and $\sigma_p^2 = (\hbar/x_0)^2(n + \tfrac12)$ ([`integral_deriv_sq`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/OscillatorLevels.lean#L315)).
- **Matrix elements of $x$:** $x_0\sqrt{(n+1)/2}$ between neighbours ([`integral_x_succ`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/OscillatorLevels.lean#L235)) and 0 for all other pairs ([`integral_x_eq_zero`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/OscillatorLevels.lean#L241)).

QMKit works out $\psi_n$ by a recurrence. For every $n$ it gives a solution of the equation with $E = (n + \tfrac12)\hbar\omega$, normalised and orthogonal to all others (`solves`, `overlap` in [`Oscillator.lean`](../lean/QMKitChecks/Oscillator.lean)).

## Hydrogen

For [the atom](states.md#hydrogen), in Bohr radii.

- **Mean radius:** $\langle r\rangle = (3n^2 - l(l+1))/2$ ([`mean_radius`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/ThreeDimensions/HydrogenRadial.lean#L217)). The theorem starts from a wave that solves the radial equation with the energy $E_n$. It does not derive the levels.
- **From 2p to 1s:** the matrix element of $z$ is $`4!\,(2/3)^5/\sqrt{18} = 0.7449`$ ([`dipole_one_two`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/ThreeDimensions/HydrogenRadial.lean#L378)). The theorem does the integral over $r$ and takes the factor $1/\sqrt3$ from the angles as given. For all states that factor is in the repository, in [`Harmonics.lean`](../lean/QMKitChecks/Harmonics.lean): the closed forms in `position_matrix` are the integrals of $x/r$, $y/r$ and $z/r$ over the sphere (`position`).
- **The waves:** the two recurrences of QMKit solve the radial equation and Legendre's, for all $n$, $l$ and $m$, normalised and orthogonal (`solves`, `overlap` in [`HydrogenWaves.lean`](../lean/QMKitChecks/HydrogenWaves.lean) and [`Harmonics.lean`](../lean/QMKitChecks/Harmonics.lean)). That there are no other levels is not proved.

## The free packet

For `packets.free_gaussian`, as [Conventions](../spec/conventions.md#5-time-dependence-and-packets) writes it. The theorems have $x_0 = 0$ and call $\sigma_0$ $s$.

- **Motion:** the closed form solves the free equation ([`packet_solves`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/GaussianPacket.lean#L244)). Its density is a Gaussian round $\hbar k_0t/m$ with the width `sigma(t)` ([`norm_sq_packet`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/GaussianPacket.lean#L323)).
- **In $k$:** the transform is the one Conventions gives ([`spectrum_packet`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/GaussianPacket.lean#L160)), so the weight is a Gaussian round $k_0$ with the width $1/2\sigma_0$ ([`norm_sq_spectrum`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/GaussianPacket.lean#L197)).
- **Least spread:** no wave has $\sigma_x\sigma_k$ below $\tfrac12$ ([`position_momentum`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Uncertainty.lean#L183)), and only Gaussians reach it ([`eq_gaussian_of_minimum`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/Uncertainty.lean#L193)). Both ask for a wave with a slope everywhere, and that the averages exist.

In [`Closed.lean`](../lean/QMKitChecks/Closed.lean) the transform and the density are proved for every start $x_0$ and every time (`packet_transform`, `packet_density`), and so are the transform and the series of a [box](../spec/api.md#fourier) (`box_phi`, `box_series`).

## Evolution in time

For [the exponential](evolution.md) that the time step stands in for, and [the phase of an energy state](states.md#adding-states-up).

- **The exponential:** every solution of $`i\hbar\,\partial_t\psi = H\psi`$ is $e^{-iHt/\hbar}\psi(0)$ ([`eq_evol_of_hasDerivAt`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/TimeEvolution.lean#L123)), and it keeps the norm where $H$ is self-adjoint ([`norm_evol_apply`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/TimeEvolution.lean#L174)). $H$ has to be bounded, as it is on a grid. On the whole line $p^2/2m$ is not, and that case is not covered.
- **Energy states:** the factor in time is $e^{-iEt/\hbar}$ ([`separated_time`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/OneDimension/ProbabilityFlow.lean#L483)), on a line too.

- **Sums of them:** `mean_energy`, `delta_energy` and `mean_x` of a normalised superposition are the means of $`i\hbar\,\partial_t`$ and $x$ at any time, and two levels beat with the period $2\pi\hbar/|E_m - E_n|$ (`mean_energy`, `delta_energy`, `mean_x`, `beat` in [`Closed.lean`](../lean/QMKitChecks/Closed.lean)).

How far QMKit's own loop is from that is proved in the repository, in [`StepError.lean`](../lean/QMKitChecks/StepError.lean), [`StepBounds.lean`](../lean/QMKitChecks/StepBounds.lean) and [`Continuum.lean`](../lean/QMKitChecks/Continuum.lean). With $A = -iV/\hbar$, $B = -iT/\hbar$ and $[A, B] = AB - BA$:

- **The step:** $N$ steps of `evolve1d` or `evolve2d` differ from the exact motion of the grid by at most (`evolve1d_error`, `evolve2d_error`), as a share of the wave,

```math
N\,dt^3\left(\frac{\lVert[A,[A,B]]\rVert}{24} + \frac{\lVert[B,[A,B]]\rVert}{12}\right)
```

- **A vector potential, an absorbing edge:** in a vector potential $B$ is split once more, into $x$ and $y$, and the two errors add up (`evolve2d_error_field`). A mask that multiplies by $e^{-\gamma dt}$ in every step is the potential $-i\hbar\gamma$, with the same bound (`masked_error`).
- **The Schrödinger equation itself:** a grid keeps $n$ waves $e^{ikx}$, and their kinetic energy is exact (`grid_kinetic`). What it adds to the error of `evolve1d` comes from the waves that it does not keep (`evolve1d_continuum`), and for a smooth $\psi$ that falls faster than any power of $dx$. The wave lives on a ring there, as it does on the grid.

What a grid adds up is exact too, where one expects an approximation: `integrate` is the integral for all waves that turn less than $n$ times over a periodic grid, and `overlap` and `norm` are for all that the grid keeps (`integrate_exact`, `overlap_exact` in [`Sums.lean`](../lean/QMKitChecks/Sums.lean)).

## A driven two-level atom

For [`qubit`](atoms.md#a-driven-two-level-atom). The [Hamiltonian](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggPulse.lean#L69) is the same, signs and phase included, for a drive that stays constant.

- **Any start:** every solution is one matrix times the first state ([`eq_pulse_of_hasDerivAt`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggPulse.lean#L200)).
- **Rabi's formula:** from state 0 the chance is $(\Omega^2/W^2)\sin^2(Wt/2)$ at any phase ([`normSq_pulse_reflect`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggPulse.lean#L249)).
- **The arrow:** it turns about $(\Omega\cos\varphi, \Omega\sin\varphi, \Delta)$ at the rate $W$ ([`hasDerivAt_arrow`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/SpinPrecession.lean#L191)).
- **The frame:** a field that turns gives this Hamiltonian exactly ([`rotating_frame`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/SpinPrecession.lean#L370)). For one that swings along a line it is an approximation, which is not covered.

`ramsey` is what `rotate` gives for a pulse, a free turn and a pulse (`ramsey_eq` in [`Frames.lean`](../lean/QMKitChecks/Frames.lean)).

## Bragg pulses

For [`bragg`](atoms.md#kicked-by-a-lattice) at order 1, with a square pulse and one tone. $K$ there is $2k$.

- **The lattice:** it joins each plane wave to its two neighbours only, with half the depth ([`latticeHam_planeWave`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggLadder.lean#L96)). Two states $K$ apart have the same energy only at $-K/2$ and $K/2$ ([`kinetic_eq_iff`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggLadder.lean#L109)).
- **Two states alone:** the pulse is the matrix of the driven atom. The area $\pi$ makes a mirror ([`pulse_pi`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggPulse.lean#L309)), and $\pi/2$ an equal splitter ([`pulse_half`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggPulse.lean#L298)).
- **All the others:** leaving them out changes the state by at most the bound below ([`norm_sub_pulse_le_bragg`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggLadder.lean#L603)), and no more than its square ends up in them ([`leakage_le`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Dynamics/BraggLadder.lean#L561)).

With momenta in $\hbar k$, rates in $\omega_r$ and $|q| < \tfrac43$, the bound is

```math
\frac{\Omega}{8 - 6|q|}\left(1 + \frac t4\sqrt{3\Omega^2 + 16q^2}\right)
```

The theorems assume a lattice at rest with a constant depth, and atoms that do not meet. They are about every solution of the equations, and that there is one is not proved. `bragg.pulse` also takes other shapes, higher orders and several tones, and always keeps the other states. For all of these its steps are unitary to $10^{-16}$, meet the conditions of the fourth order, and are exact without light (`carry_error`, `fourth_order`, `no_light` in [`Bragg.lean`](../lean/QMKitChecks/Bragg.lean)). How far a step is from the Schrödinger equation has no number there. The lattice there is $\cos(Kx + \varphi)$, so $\varphi$ is minus the phase of a tone here.

## Bell's inequality

For [`bell`](interference.md#correlations-no-list-can-hold), and for [the test with atoms](atoms.md#kicked-by-a-lattice).

- **Pairs that carry their answers:** the sum of four products lies between $-2$ and $2$ for each pair ([`abs_chsh_le_two`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Nonlocality/CHSH.lean#L79)), and so does the average, whatever the pairs carry ([`abs_chsh_correlations_le_two`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Nonlocality/CHSH.lean#L97)). The minus sign stands at another product there. Swap $A$ and $A'$ to get the one here.
- **With atoms:** two atoms in $(|00\rangle + e^{i\alpha}|11\rangle)/\sqrt2$, their two momenta counted as 0 and 1, get a pulse of area $\pi/2$ each. Then $E = -\cos(\varphi_A + \varphi_B - \alpha)$ ([`corr_pulses`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Nonlocality/BellPulses.lean#L164)). That gives $2\sqrt2$ at the right settings ([`chsh_pulses`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Nonlocality/BellPulses.lean#L177)) and no more at any ([`abs_bellS_cos_le`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Nonlocality/BellPulses.lean#L192)). This is not the singlet, but with $\varphi_A = a$, $\varphi_B = -b$ and $\alpha = 0$ it is the same $-\cos(a - b)$.
- **Visibility:** such a curve times $V$ passes 2 at some settings exactly when $V > 1/\sqrt2$ ([`exists_violation_iff`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/Nonlocality/BellPulses.lean#L250)).

The proof for atoms assumes one pair at a time and ideal pulses on resonance.

`bell.correlation` follows from the singlet itself (`singlet_correlation` in [`Plain.lean`](../lean/QMKitChecks/Plain.lean)), and no four settings take it past $2\sqrt2$ times the visibility (`chsh_most`). `bell.local_correlation` is the mean over an arrow that points anywhere and that each pair carries (`local_eq` in [`Records.lean`](../lean/QMKitChecks/Records.lean)), so no four settings take it past 2 (`local_chsh`).

## A record of the path

For [`eraser`](interference.md#a-record-of-the-path).

- **Why the fringes go:** the cross term carries the overlap of the two records ([`prob_with_records`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/States/SpinHalf.lean#L357), with $\theta = \pi/2$ and $\varphi = 0$).
- **Each half:** $P_\pm$ is the chance to find a spin one half up or down along the axis $(\theta, \varphi)$ ([`prob_up_eq_cross_term`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/States/SpinHalf.lean#L218)), if its two amplitudes are $\psi_A(x)/\sqrt2$ and $\psi_B(x)/\sqrt2$, which are equally large at each $x$.
- **From the slits:** `joint` follows from the waves of the two slits, as Fourier transforms (`slit_wave`, `joint_eq` in [`Records.lean`](../lean/QMKitChecks/Records.lean)), they add up to 1 over the screen (`total_adds` in [`Zener.lean`](../lean/QMKitChecks/Zener.lean)), and $V^2 + D^2 \le 1$ (`budget`).
- **Both halves:** they add up to $P(x)$ whatever the axis is ([`prob_up_add_down`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/States/SpinHalf.lean#L213)).

## Shor's algorithm

For [finding a period](computing.md#finding-a-period) and [`shor`](../spec/api.md#shor), in [`Shor.lean`](../lean/QMKitChecks/Shor.lean) and [`ShorRegister.lean`](../lean/QMKitChecks/ShorRegister.lean). $Q$ is the size of the register, $r$ the period.

- **The register:** `amplitude` is the Fourier transform of the comb $s, s + r, s + 2r, \dots$ (`amplitude_eq`), and `probability` its square, averaged over $s$ with the chance that each $s$ has (`probability_eq`).
- **From a reading to the period:** if the reading is the whole number next to $kQ/r$ and $k$ has no factor in common with $r$, `period` gives $r$ (`period_found`). `qubits` makes $Q \ge N^2$ for that. From any other reading comes 0 or a multiple of $r$ (`period_multiple`).
- **From the period to a factor:** if $r$ is even and $a^{r/2} + 1$ is no multiple of $N$, $a^{r/2} - 1$ and $N$ have a common factor between 1 and $N$ (`factor_found`).

How often a run succeeds is what `chance` adds up, and has no theorem.

## Two photons at a mirror

For [`hom`](interference.md#two-photons-one-mirror).

- **Coincidences:** $`R^2 + T^2 - 2RT\,𝒪`$, with $𝒪 = |\langle\phi_1|\phi_2\rangle|^2$ for pure photons ([`coincProb_product`](https://github.com/TonyXTYan/physlib_QuantumOptics/blob/6ef50b42aed5826a087e0f3103d61974ba6e6799/PhyslibQuantumOptics/LinearOptics/HongOuMandel.lean#L182)) and $\operatorname{Tr}\rho_1\rho_2$ for mixed ones ([`mixedCoincProb_product`](https://github.com/TonyXTYan/physlib_QuantumOptics/blob/6ef50b42aed5826a087e0f3103d61974ba6e6799/PhyslibQuantumOptics/LinearOptics/MixedInputs.lean#L116)).

These theorems are about bosons, whose colour, time and polarisation take finitely many values. In [`Meeting.lean`](../lean/QMKitChecks/Meeting.lean) the same is proved for bosons and fermions in any two states (`coincidence_eq`), with the overlap of two Gaussian packets (`overlap_pure`), and as a mean over jitter where the purity is below 1 (`overlap_jitter`). So is [how often two atoms are found close together](interference.md), blur included (`pairs_eq`, `blur_eq`).

## A spin one half

For [`spin.rotation`](atoms.md#a-big-spin) with $j = \tfrac12$: a spin that is up stays up along an axis tilted by $\theta$ with the chance $\cos^2(\theta/2)$ ([`prob_up_of_z_up`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/States/SpinHalf.lean#L291)), and one that is down is found up with the chance $\sin^2(\theta/2)$ ([`prob_up_of_z_down`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/States/SpinHalf.lean#L295)).

## Larger spins and number states

For [`spin`](atoms.md#a-big-spin) and `fock` in the [API](../spec/api.md#fock). The first four proofs below are in this repository.

- **Turning:** the matrices of `spin.matrices` have the right commutators and $J^2 = j(j + 1)$ (`x_y`, `whole_spin` in [`SpinTurn.lean`](../lean/QMKitChecks/SpinTurn.lean)). `spin.rotation`, which adds one spin of a half after the other, is $e^{-i\theta J_y}$ (`rotation_eq`).
- **Squeezing:** the closed forms of `spin.twist` for the mean, the least and the most spread, for any number of spins and any angle (`twist_eq` in [`SpinTwist.lean`](../lean/QMKitChecks/SpinTwist.lean)), and `spin.squeezing` for any state (`squeezing_eq`).
- **The picture on the sphere:** the multipoles of `spin.kernel` solve their difference equation up to the last place and are orthonormal, and the kernel adds up to 1 (`solves`, `orthonormal`, `kernel_sum` in [`SpinKernel.lean`](../lean/QMKitChecks/SpinKernel.lean)).
- **Number states:** the matrices of `fock` commute or anticommute as they must, for any number of modes. The loops for coherent states give the closed forms, and `lost` is the weight that was cut off. The beam splitter is exact for as many quanta as fit (`modes_commute`, `anticommute`, `coherent_eq`, `lost_tail`, `split_exact` in [`Fock.lean`](../lean/QMKitChecks/Fock.lean)).
- **Two distinct boson modes.** The transfer operator and its adjoint give the symmetrised beat weight from the two mean occupations and their joint number moment.
  In the Wigner convention the product of the two intensities adds a quarter. The proofs use the boson commutation rules on their common domain
  ([`beat_product`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/ManyParticles/Beat.lean#L41), [`beat_weight`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/ManyParticles/Beat.lean#L61) and [`intensity_offset`](https://github.com/TonyXTYan/physlib_QuantumMechanics/blob/5a0ef7f32aa2651338cc023a599c4bf9103a6a1f/PhyslibQuantumMechanics/ManyParticles/Beat.lean#L70)).

## Searching, teleporting, and two ions

For [Grover's search](computing.md), [teleportation](computing.md) and [the gate for two ions](atoms.md), all in the repository.

- **The search:** the code follows two numbers. They are what each step makes of a state with one amplitude for each place (`run_eq`, `amplitudes_eq` in [`Search.lean`](../lean/QMKitChecks/Search.lean)), and no whole number of steps comes nearer to the first top than `best` (`best_nearest`).
- **Teleportation:** worked out on three qubits, with noise in the shared pair. Each answer has the chance ¼, Bob's qubit has the arrow of `arrows`, and `fix` puts it right (`protocol`, `fixed` in [`Teleport.lean`](../lean/QMKitChecks/Teleport.lean)). Without the answer it tells nothing (`nothing_early`).
- **A register, and swapping:** qubits that go one by one, each with a pair of its own, arrive in the state that they were in together, with whatever they are entangled with, up to the half turns that `register` works out (`register_goes`, `register_eq` in [`TeleportRegister.lean`](../lean/QMKitChecks/TeleportRegister.lean)). Every list of answers is as likely as any other, and without it Bob's qubits are an even mixture, for any number of them (`register_chance`, `register_early`). If the middle two of two worn pairs are measured together, the outer two are left in the entangled state that the answer names, as `swap` has it (`swapped`, `swap_eq`), and over all answers they are two separate coins (`swap_unsorted`). Without entanglement the three numbers of `swap` could come to 1 at most (`separate_le`).
- **Two ions:** each state of the spins pushes the shared motion round a loop. That solves the Schrödinger equation from any coherent state (`moves` in [`Gate.lean`](../lean/QMKitChecks/Gate.lean)), the phase is the area of the loop (`phase_area`), and the plan of `design` ends in the entangled state with certainty if nothing heats (`design_works`).
- **An atom in a cavity:** `excited` is the chance for light with any amplitudes, and `levels` are all the energies there are (`excited_eq`, `levels_eq` in [`Cavity.lean`](../lean/QMKitChecks/Cavity.lean)).

## Watching an atom, and a slow decay

For `zeno` in the [API](../spec/api.md#zeno).

- **Looks:** `driven` is the chance that every look finds the first state, `population` the chance at the last one. Both go to 1 as the looks get more (`driven_eq`, `population_eq`, `driven_to_one` in [`Watching.lean`](../lean/QMKitChecks/Watching.lean)).
- **A decay:** `amplitude` is the only solution for an atom that leaks into a band with a Lorentz curve (`amplitude_unique`, `band_shape` in [`Decay.lean`](../lean/QMKitChecks/Decay.lean)). It starts as $1 - (t/t_Z)^2$ and becomes Fermi's exponential for a wide band (`zeno_time_eq`, `golden_limit`).
- **Watched:** `watched` is the chance over all looks (`watched_eq` in [`WatchedDecay.lean`](../lean/QMKitChecks/WatchedDecay.lean)).

## Phase space, lattices and clouds

- **Wigner's function:** the values of `wigner` add up to $|\psi|^2$ over the momenta, exactly, on the grid (`wigner_density` in [`PhaseSpace.lean`](../lean/QMKitChecks/PhaseSpace.lean)). The closed form of `cat` solves the master equation with loss (`cat_damps`), and its Wigner function, mean and purity are those of that state (`cat_wigner`, `purity_eq`).
- **Bands of a lattice:** the matrix of `lattice` is the Schrödinger equation on the plane waves that it keeps (`on_waves` in [`Lattice.lean`](../lean/QMKitChecks/Lattice.lean)). Leaving out the others costs the lowest band less than $10^{-18}$ recoil energies at a depth of ten (`cut_off` in [`LatticeBands.lean`](../lean/QMKitChecks/LatticeBands.lean)). `velocity` is the slope of the band (`band_velocity`). `zener` is Landau and Zener's formula with the right gap and pace, and the Schrödinger equation gives its exponent for a weak coupling (`zener_eq`, `weak_coupling` in [`Zener.lean`](../lean/QMKitChecks/Zener.lean)). The formula for any coupling is not proved.
- **A condensate in a trap:** `polylog` is right to $2\cdot10^{-15}$ (`li_two_near`, `li_three_near`, `li_four_near` in [`Polylog.lean`](../lean/QMKitChecks/Polylog.lean)). Each equation that `condensate` solves by halving has one root (`fraction_root`, `fugacity_root` in [`Trap.lean`](../lean/QMKitChecks/Trap.lean)), and its pictures add up to the atoms (`core_adds`, `thermal_adds`).
- **Ghost images:** `joint`, `beam`, `click` and `image` belong to one distribution, and entangled pairs have the least product of widths that there is (`beam_marginal`, `image_eq`, `entangled_pure` in [`Ghost.lean`](../lean/QMKitChecks/Ghost.lean)).

## Bosons, fermions and mixtures

For [the Fermi sea](fermi-sea.md) and `fermi` in the [API](../spec/api.md#fermi). All of these proofs are in the repository.

- **How full a level is:** $1/(e^x + 1)$ and $1/(e^x - 1)$ follow from the weights of the numbers that a level can hold (`fermi_mean`, `bose_mean` in [`Statistics.lean`](../lean/QMKitChecks/Statistics.lean)), for fermions also with any number of other levels beside it (`fermi_level`). The one is always below $e^{-x}$ and the other above it (`fermi_lt_classical`, `classical_lt_bose`), and both come to it when $x$ gets large (`alike`).
- **The lowest filling:** for levels in rising order, one fermion in each of the lowest $N$ has the least energy (`lowest_filling`), and no other filling has it if all levels differ (`lowest_unique`). At a temperature, Fermi's mean number has the least free energy, and no other (`free_energy_least`, `free_energy_unique`).
- **A few atoms on a line:** taking the staircase away turns every filling of fermions into one of bosons, and each comes up once (`staircase`, `staircase_energy` in [`TrapLine.lean`](../lean/QMKitChecks/TrapLine.lean)). The sums over all fillings are the products on that page (`sum_bosons`, `sum_fermions`). The lab's draw has the right chances (`draw_iff`, `draw_length`, `chance_product`), and no atom rises on cooling (`draw_mono`).
- **Fermi's integrals:** what `integral` returns is the integral, on both sides of $u = 0$ and at it (`f2_deriv` to `f4_deriv`, `f1_is` to `f4_is` in [`FermiTrap.lean`](../lean/QMKitChecks/FermiTrap.lean)).
- **A trapped gas:** there is one chemical potential for each temperature, between those of a classical gas and of absolute zero (`level_root`). An atom has more energy than $3kT$ and than $\tfrac34E_F$ (`energy_gt_classical`, `energy_gt_floor`). The pictures add up to the atoms (`column_adds`, `column_cold_adds`).
- **Mixtures:** fermions and a condensate are stable exactly below $k^*$ (`bent_iff`, `limit_si` in [`Mixture.lean`](../lean/QMKitChecks/Mixture.lean)), and can lie side by side exactly from $\tfrac{15}8k^*$ on (`apart_iff`). Two spin states of one density are stable exactly below $k_F\lvert a\rvert = \pi/2$ (`spins_iff`, `stoner`). The lab's formula for the cubic gives its one root (`climb_solves`, `climb_only`).

## Parts, frames and units

- **One part of a system:** `density.reduce` and `partial_trace` count every state of the whole once, for any number of parts, and make a state of a state (`covers`, `stays_state` in [`Density.lean`](../lean/QMKitChecks/Density.lean)). The bounds of `purity` and `entropy` hold (`purity_ge`, `entropy_le`).
- **Seen from a particle:** three changes of [frame](interference.md) give the state back, and no distance between two of the three bodies becomes more or less likely (`change_three`, `distances_kept` in [`Frames.lean`](../lean/QMKitChecks/Frames.lean)).
- **Walls between points:** sums with `coverage` give integrals exactly for straight lines and to $dx^3$ for $x^2$, wherever the edges fall, if they are two points or more from the ends of the grid (`cover_exact`, `cover_square` in [`Edges.lean`](../lean/QMKitChecks/Edges.lean)).
- **Units and conventions:** there and back, and through any others, gives the same (`convert_through`, `turn_through`).
- **Waves that are coupled:** `evolve1d.coupled` keeps the norm and has the same bound on its error as `evolve1d` (`coupled_keeps`, `coupled_error` in [`Coupled.lean`](../lean/QMKitChecks/Coupled.lean)).

## Watching and steering

For [`lindblad.monitor`](small-systems.md#watched-all-the-time) and [`feedback`](small-systems.md#steering-an-oscillator). These proofs are about QMKit's own formulas, so they are in the repository, in [`Monitor.lean`](../lean/QMKitChecks/Monitor.lean), [`Feedback.lean`](../lean/QMKitChecks/Feedback.lean) and [`Settle.lean`](../lean/QMKitChecks/Settle.lean).

- **A step gives a state:** whatever the record says and however long the step is, a density matrix comes out positive and with a trace that is not 0 (`step_state`). Where nothing is missed a pure state stays pure (`step_pure`).
- **The mean of a step:** if nobody reads the record, the states of a step, each with the chance of its record, add up to what the master equation gives, to within a constant times $dt^3$, and the chances to 1, to the same order (`mean_step`, `mean_step_error`, `chances_whole` in [`MeanStep.lean`](../lean/QMKitChecks/MeanStep.lean)). That is for one jump that is watched, and with the chances that the step itself gives. The code draws its records from a normal law close to them.
- **Without a watcher:** `evolve` gives $e^{tℒ}\rho$ to about $10^{-12}$ for each part of the way and each entry of the matrix, that is a density matrix again, and an error once made does not grow (`exp_state`, `never_apart`, `flowCode_error` in [`Master.lean`](../lean/QMKitChecks/Master.lean)). `steady` converges to a state that stands still (`steady_found` in [`Steady.lean`](../lean/QMKitChecks/Steady.lean)), and `count` is how many there are (`count_steady` in [`SteadyCount.lean`](../lean/QMKitChecks/SteadyCount.lean)).
- **Runs with clicks:** the mean over all runs of `trajectory` is the master equation (`runs_mean` in [`Runs.lean`](../lean/QMKitChecks/Runs.lean)).
- **The filter settles:** at `variances`, from every start (`settles`), and nowhere else (`settled_unique`).
- **The force:** the loop is stable (`loop_stable`), no force at all gets below `floor` (`floor_le`), and none does better than `control` at its price (`control_is_best`).
- **An exact step:** the closed forms in `stepper` are the integrals they stand for (`push_eq`, `stir_eq`), and no step leaves a state that uncertainty forbids (`after_physical`).

They start from the equations for the means and the variances. That those follow from the master equation is [derived with SymPy](../tests/symbolic/feedback.py), not proved, and so is [the order of a step](../tests/symbolic/monitor.py).

## Hofstadter butterfly

For [the lab](hofstadter.md). These proofs are in the repository, in [`Hofstadter.lean`](../lean/QMKitChecks/Hofstadter.lean). $J$ and the distance between sites are 1.

- **The hop:** the hop back has the conjugate phase, and so has a hop in the opposite field (`hop_conj`).
- **No field:** the energies lie in $[-4, 4]$ (`square_bound`).
- **Half a quantum in each square:** the determinant for a cell of two rows gives $E^2 = 4(\cos^2 k_x + \cos^2 k_y)$ (`half_flux_char`), so $|E| \le 2\sqrt2$ (`half_flux_bound`).
- **The number of the large gap:** at $p/q$ in lowest terms with $q > 2$, $p = qs + pt$ with $|t| < q/2$ has only $t = 1$ (`main_gap`). That this $t$ is the Chern number is taken from Thouless and others.
- **The speed of an edge state:** it is at most 2 (`speed_bound`).

## A laser made of parts

For [the lab](laser.md). These proofs are in the repository, in [`Laser.lean`](../lean/QMKitChecks/Laser.lean). They start from the rate equations and from ray matrices.

- **A chip with a mirror outside:** together they reflect less than 1 (`front_lt_one`) and at most $(r_2 + r_x)/(1 + r_2r_x)$ (`front_best`). The chip's modes move the light by only $1/F$ of their own way (`phase_slope`, `follows`), and the light divides between the two ends as the lab says (`share_front`).
- **Lining up:** a Gaussian beam of the radius $w$ that is turned by $\alpha$ has $e^{-(\pi w\alpha/\lambda)^2}$ of itself in the old beam (`tilted_right`). A grating at Littrow's angle turns the light by $N/\cos\theta$ with the wavelength, for $N$ lines to the metre (`grating_turns`).
- **A pumped crystal:** more light leaves less gain, also in one that takes some of its own light, such as ytterbium (`net_falls`). So above threshold the light settles at exactly one strength (`settles_once`), and the threshold is where the lab puts it (`threshold_right`).
- **Two mirrors:** a beam stays if $0 < g_1g_2 < 1$ (`round_trip`, `stable_iff`), and the one that is drawn comes back as it was (`beam_returns`). Once the mirrors are turned, exactly one line hits both straight on (`axis_right`, `axis_only`).
- **Switching on:** the light comes to rest at $r - 1$ and nowhere else (`rests`), and small swings about that have $\omega^2 = (r - 1)k/\tau\tau_c - \gamma^2$ and fade at $\gamma = (1 + k(r - 1))/2\tau$ (`rings`).
- **A giant pulse:** it leaves exactly one share of the gain, the less the more it finds (`left_once`, `left_less` in [`LaserPulses.lean`](../lean/QMKitChecks/LaserPulses.lean)), and is highest where the gain is that of threshold (`burst_top`). From pulse to pulse at most one excitation comes back to itself (`one_rhythm`).
- **Modes in step:** what a round trip does to $\mathrm{sech}(t/T)^{1+i\beta}$ is to multiply it by one number, if Haus's condition holds (`haus`). Without a filter that is the soliton (`soliton`).
- **The comb:** twice line $n$ lies above line $2n$ by the offset (`doubled`).
- **A fibre:** its gain depends only on the mean share of excited ions (`gain_by_mean`), and exactly one share balances the photons that go in and out (`fibre_once`).

## An amplifier photon by photon

For [the lab](laser-amplifier.md), in [`LaserAmplifier.lean`](../lean/QMKitChecks/LaserAmplifier.lean). The proofs start from the chances of one atom.

- **Weak light:** from $n \to n + 1$ at the rate $a(n + 1)$ and $n \to n - 1$ at $bn$ follow the equations for the mean and the mean square (`turns_mean`, `turns_square`), and the guide's $Gn_0 + S$ and its spread solve them (`mean_right`, `spread_right`).
- **Noise:** $(1 + 2S)/G \ge 2 - 1/G$ (`figure_least`), and it is equal where only lifted atoms count (`figure_plain`).
- **Strong light:** by Frantz and Nodvik's formula each stretch adds as many photons as atoms fall in it (`frantz`). Weak light grows by $G$ (`frantz_weak`), and none gains more than there was (`frantz_most`).

## Levels that change, chains and errors

- **A power series that knows when to stop:** `levels`, `hubbard`, `spin`, `lindblad` and `bragg` add up an exponential and stop when two terms are small. What is left out is then below the last term times a known factor, for any matrix (`left_out` in [`Series.lean`](../lean/QMKitChecks/Series.lean)).
- **Levels in time:** every step of `levels.evolve` is unitary. For a short step it is off by the seventh power of its length, and the rougher one beside it by the fifth (`go_unitary`, `fine_order`, `rough_order` in [`Magnus.lean`](../lean/QMKitChecks/Magnus.lean) and [`MagnusError.lean`](../lean/QMKitChecks/MagnusError.lean)). `follow` never loses a level or gives one twice (`rearranged` in [`Lines.lean`](../lean/QMKitChecks/Lines.lean)).
- **Atoms on a chain:** `hubbard.chain` lists every way to put the atoms on the sites once, its matrix is the Hamiltonian, and for $J > 0$ that has one ground state (`occupations_once`, `act_is`, `one_ground` in [`Chain.lean`](../lean/QMKitChecks/Chain.lean)). The search for it ends there, and says at every turn how far off it can be (`ground_found`, `stop_rule` in [`Lanczos.lean`](../lean/QMKitChecks/Lanczos.lean)).
- **Errors:** `uncertainty.propagate` is exact for straight lines, and its five points are for every polynomial up to the ninth power (`propagate_linear`, `five_exact` in [`Errors.lean`](../lean/QMKitChecks/Errors.lean)).

## Perturbation theory

For [perturbation theory](perturbation.md) and `perturb`, in [`Perturbation.lean`](../lean/QMKitChecks/Perturbation.lean).

- **Any order:** the recursion solves $`(H_0 + \lambda V)\,\Omega = \Omega\,a`$ in every power of $\lambda$, for one level or a group (`solves`). What `expand` gives in the end has states at right angles and of length 1, and a Hermitian matrix $h$ with $`(H_0 + \lambda V)\,U = U\,h`$, again in every power (`orthonormal`, `hermitian`, `solves_hermitian`).
- **How near a finite sum is:** each energy of the sum up to the order $N$ is within $C|\lambda|^{N+1}$ of a true level, for every strength up to some $\delta$ (`close`). The proof gives no numbers that are of use for $C$ and $\delta$.
- **The first two orders** are the sums of the textbooks (`first_order`, `first_state`, `second_order`). The second never raises the lowest level (`second_lowers`), and $H_0 + \lambda V$ always has a level that is not above the first order (`first_above`).
- **Two levels:** the formula for them, and that they never meet at a real strength but do at $-1/(b \pm 2iv)$, which is $1/\sqrt{b^2 + 4v^2}$ from 0 (`two_levels`, `two_apart`, `two_meet`, `two_reach`).

That the series of a level works up to the nearest such point and no further is a theorem of Kato's, which is not proved here. `radius` is an estimate, and tested.

## A quantum fluid

For [the fluid](quantum-fluid.md) that is stirred and cooled. These proofs are in the repository too, in [`Fluid.lean`](../lean/QMKitChecks/Fluid.lean), [`FluidLoop.lean`](../lean/QMKitChecks/FluidLoop.lean), [`Camera.lean`](../lean/QMKitChecks/Camera.lean) and the files named below. $\hbar$, $m$ and $gn_0$ are 1 here, as in the guide.

- **A step:** it keeps the atoms and can be undone, whatever the beams and the loop do and however high the waves are (`fluidStep_keeps`, `fluidStep_back`).
- **How long a step may be:** the fluid at rest stays calm as long as $\pi^2 dt/dx^2 + 2\arctan dt < \pi$ (`ripple_calm`, `calm_on_grid`). That is `longestStep`. If a wave of the grid is past the limit, every step makes it higher (`ripple_boils`).
- **The loop never heats:** if it answers at once and feeds no wave, the energy of the fluid never rises, with sound of any height, vortices and walls, as long as no beam moves (`loop_cools`). The loop's own potential is not counted in it.
- **Light that only switches:** if it goes by the sign of $\partial n/\partial t$ at each place itself and answers at once, it takes energy out too, however strong it is (`switch_cools`). With a filter in between that is not so.
- **Sound fades as asked:** $\dot n^2 + 2\Gamma n\dot n + \omega^2 n^2$ goes exactly as $e^{-2\Gamma t}$ (`fades`). An answer that is $T$ late damps at $\Gamma\cos\omega T$, to first order in $\Gamma$ (`late_rate`).
- **One damped wave.** For `fluid.damped_mode`, every step removes exactly the energy counted as lost. For duration $T$ in $N>0$ steps, let $R$ be the initial length of $(q,p)$.
  The distance from the exact solution is at most $`R\,T^3(\omega+2\Gamma)^3/N^2`$. For the loss, multiply that bound by $R$.
  This holds at every non-negative damping, including critical damping. The calculation uses $7+10N$ scalar additions, subtractions, multiplications and divisions in all, counting each once and leaving out loop control and input checks.
  If the two midpoint equations have residuals of at most $r_j$ in step $j$, the final state from the same start is within $2\sum_j r_j$ of the exact loop. This takes the residuals as given.
  See `balance`, `trace_error`, `fixed_time`, `loss_error` and `work` in [`DampedMode.lean`](../lean/QMKitChecks/DampedMode.lean). The bounds use exact arithmetic.
- **Looking now and then:** a loop that looks every $\tau$, takes the change since the last look and holds its answer until the next makes a wave fade exactly if

```math
\Gamma < \frac{\omega^2\tau\cos\omega\tau}{2(1 - \cos\omega\tau)}
```

(`look_limit`), so at no $\Gamma$ from $\omega\tau = \pi/2$ on (`look_never`). If it knows the rate of the density at the look, the limit is $\frac\omega2\cot\frac{\omega\tau}2$ (`followed_fades`). Both are for $\omega\tau < \pi$, and `fastestFading` gives both.

- **With a camera:** the gains of `steadyGains` are those at which the filter for a wave that is looked at every $\tau$ stands still, in light of any strength, as long as there is some light and some noise and $\omega\tau$ is no multiple of $\pi$ (`steadyGains_rest`). But for new noise, what the filter has wrong dies out as $\rho^j$ over $j$ looks with a $\rho < 1$: both eigenvalues of what a look does to it have the size $\rho$ (`error_shrinks`). That is so in the long run, and from one look to the next it may grow. So the loop with a camera cools a wave up to the same $\Gamma$ as one that knows the rate (`camera_loop`). For a camera that looks all the time each wave is the watched oscillator of [`feedback`](small-systems.md#steering-an-oscillator) (`camera_gains`).

- **The best gains:** with other gains, whatever they are at each look, a filter of this kind has no less wrong in the long run, in the density or in its rate (`best_le`, `steady_best` in [`BestGains.lean`](../lean/QMKitChecks/BestGains.lean)).
- **Where the wave comes from:** for a small wave the Gross–Pitaevskii equation gives $\ddot n = -\omega^2 n - k^2 V$ with Bogoliubov's $\omega$ (`sound` in [`SmallWaves.lean`](../lean/QMKitChecks/SmallWaves.lean)), and a step of the code turns it as `ripple` says (`ripple_is_step`).
- **The spectra:** what the rings hold and what they miss is known exactly (`rings_miss` in [`Rings.lean`](../lean/QMKitChecks/Rings.lean)), and the vortices of a grid that closes on itself add up to 0 (`turns_cancel`).

The camera's blur is not in it, nor how long a wave stays small. The budget between large and small scales follows from the balance of momentum (`scales_balance` in [`FluidParts.lean`](../lean/QMKitChecks/FluidParts.lean)). That balance, the spectra at any wave number, the heat of the camera's light and the spectrum of a vortex are [derived with SymPy](../tests/symbolic/fluid.py), not proved. The [Wolfram Language](../tests/symbolic/fluid.wls) finds most of these again by other routes. The proofs take it for granted that the equations have a solution, and leave out the greatest depth that the loop's potential may have. What the guide says about vortices that stay and energy that climbs comes from simulations alone.

### Modes, motion and vortices

The cold-atom results use the same mass $m$ and Planck constant $\hbar$ as the [fluid guide](quantum-fluid.md). In the Bogoliubov formulas $G$ is $gn_0$, and $q$ is the guide's wave number $k$.

- **Density response.** For $m>0$, $G\geq 0$ and $k\ne 0$, the mode amplitudes satisfy $u^2-v^2=1$ ([`amp_sq_sub`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Condensate/Bogoliubov.lean#L328)).
  For a uniform gas in the Bogoliubov approximation, $(u-v)^2=\varepsilon/E$ ([`structureFactor_eq`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Condensate/StaticStructureFactor.lean#L41)).
  This is the structure factor in `bogoliubov`. Repulsion makes it strictly between zero and one ([`structureFactor_bounds`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Condensate/StaticStructureFactor.lean#L53)).
- **Motion.** For a finite collection of mass weights of positive total mass, the centre-of-mass frame uniquely minimises the kinetic energy
  ([`energy_about_centre`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Simulation/MovingFrame.lean#L59), [`frameEnergy_min_iff`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Simulation/MovingFrame.lean#L68)). A prescribed uniform kick changes the energy by the work of the kick
  ([`work_of_kick`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Simulation/MovingFrame.lean#L112)) and leaves the internal energy unchanged ([`internal_energy_after_kick`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Simulation/MovingFrame.lean#L128)).
  These identities apply to prescribed velocities. A kick on a sampled wave can move a Fourier mode across the grid cut-off.
- **Point vortices.** In the unbounded plane, two distinct point vortices with opposite circulations keep their separation and translate
  ([`IsDipole.separation`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Condensate/VortexDipole.lean#L82), [`IsDipole.translation`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Condensate/VortexDipole.lean#L97)). The point vortex law is assumed, with no walls, background flow or dissipation.

For equal circulations, [`rotating_pair`](https://github.com/TonyXTYan/physlib_ColdAtoms/blob/81b622c6db837235aaf5abfa2cb17b575c58b345/PhyslibColdAtoms/Condensate/VortexRotation.lean#L98) checks the
orbit used by `fluid.vortex_pair` under the same assumptions. For full separation $d>0$ the signed angular
velocity is $\Gamma/(\pi d^2)$. The midpoint and the distance stay fixed. This says nothing about radiation
from finite cores or the phase error after many turns.

### From pictures to paths

[`FluidLink.lean`](../lean/QMKitChecks/FluidLink.lean) proves the matching rule of `fluid.link`. For a supplied displacement and nonnegative reach, `candidate_iff` gives the sign and distance test.
Given the resulting candidate matrix, `mem_links_iff` keeps exactly the pairs with no alternative at either end. Each index occurs at most once (`matching`), in first-picture order (`links_ordered`).
[The periodic step](../lean/QMKitChecks/FluidPeriodic.lean) takes the shortest displacement along each axis. At exactly half a period it keeps the sign of the original difference. Changing periodic images preserves the pairs. It also preserves their signed steps when the reach is less than half each period.

[The scan](../lean/QMKitChecks/FluidScan.lean) counts candidates by row and column. A row with two candidates still contributes to both column counts. Waiting for all rows before accepting pairs gives exactly the list above. For $m$ and $n$ detections the model counts $mn$ candidate tests, $m+n$ counters and at most $m$ provisional pairs. These are counts of mathematical operations and slots. Rounding near a tie or the reach limit can affect a decision. Even a unique candidate need not be the same physical vortex in both pictures.

[The reciprocal scan](../lean/QMKitChecks/FluidNearest.lean) used for `fluid.nearest` keeps the minimum cost even when a tie erases the winning index.
Only a strictly closer candidate can then win. Checking both scans gives exactly the pairs that minimise distance strictly in their row and column.
Every pair accepted by `link` is among them for the same candidate matrix. The file ends with two points making a half turn. Four short steps follow both correctly,
a quarter turn gives a tie and matching just the start and finish exchanges their identities.

[The sampling theorem](../lean/QMKitChecks/FluidSampling.lean) gives a sufficient condition for a particular vortex. Write $R=v\Delta t+2\varepsilon$.
A speed bound $v$ and position errors at most $\varepsilon$ keep the two detections within $R$.
If all true same-sign rivals start more than $2R$ away, a rival pair within reach would contradict the triangle inequality.
This requires one detection of each persistent vortex in both pictures, with the right signs. The order may differ.
Both rules recover the pair (`recover`). Following reciprocal nearest links gives the same final index on two schedules if the condition holds at every gap on both (`thinning`).

[Choosing the gaps](../lean/QMKitChecks/FluidSchedule.lean) starts with $m$ short intervals and $n$ long ones.
Each call of `fluid.next_gap` with a non-empty budget uses up one interval and deducts its length from the time left (`spend`).
This gives exactly $m+n$ new pictures over $m+2n$ time units (`budget`).
Any two histories of preferences agreeing at the first $k$ decision times of the first history give the same first $k$ intervals (`causal`).
Changes to preferences at skipped times have no effect. If the camera asks for a long interval $r$ times at the actual decision points,
it has to take exactly $\max(0,n-r)$ long intervals against its preference (`forced_long`).
Under the geometric hypotheses above at each chosen gap, `endpoint` gives the correct vortex index at the planned end time.

[The streaming matcher](../lean/QMKitChecks/FluidStream.lean) computes one squared distance per pair and updates the minimum on both sides.
Ties must survive both updates. With $m$ and $n$ entries the scan reads $mn$ pairs and keeps $m+n$ summaries.
For $k$ steps of $n$ entries each, following one index uses at most $k(n^2+3n)$ pair queries, row visits, reciprocal checks and output probes in total.
The summaries and current output occupy at most $3n$ logical records. The count excludes the pictures, the representation of numbers and detection.
[The lower bound](../lean/QMKitChecks/FluidQuery.lean) assumes a deterministic algorithm with access only to arbitrary pair costs.
On an empty input any unread pair could be the only link. An algorithm with access to spatial coordinates can exploit more information.

[Allocating a frame budget](../lean/QMKitChecks/FluidAllocation.lean) takes a score for each of the gap sequences 22, 211, 121, 112 and 1111 in each four-unit window.
The scores must add independently across windows. Given $W$ windows, first keep the best order at cost three.
The dynamic programme then finds the best score at every exact cost from $2W$ to $4W$, with $3W^2$ updates and $2W(W-1)$ comparisons.
Two successive rows take at most $\max(1,4W)$ score slots. Retaining the plans needs additional storage.
An extra picture may reduce the score, so the search for the least sufficient cost scans the final row.
If every supplied score is within $\delta$ of its true value, the loss against the best plan at that cost is at most $2W\delta$.
This is an offline choice given scores. The online rule above only needs the current preference.

[Choosing a spacing](../lean/QMKitChecks/FluidResolution.lean) answers a different question.
On one nine-pixel patch with per-pixel error at most $\eta$ and horizontal fourth derivative bounded by $M$,
the smallest uniform worst-case error for the horizontal second derivative is $Mh^2/12+4\eta/h^2$.
Two nonnegative fields can give the same readings at this error. For positive $M,\eta$ the best spacing is $(48\eta/M)^{1/4}$.
When two available spacings a factor of two apart bracket it, the better one loses at most a factor of $5/4$.
Bisection over $d+1$ such spacings costs at most $\lceil\log_2(d+1)\rceil$ comparisons.
The response estimate also requires a positive determinant margin. Inferring motion from that response needs a physical model.

There is also a check for incomplete pictures (`local_link`). Take a proposed same-sign pair within reach. If each end is more than $2R$ from every other detection
of that sign in its own picture, the pair passes both rules. This proves a statement about the supplied detections. The true partner could be missing.

For [`worldlines`](quantum-fluid.md#can-a-pair-vanish-between-pictures), the following results concern the geometry of the samples. They are in the local vortex modules of `physlib_ColdAtoms`, added after the version linked above. Turn a phase in radians into turns by dividing by $2\pi$.

- **Balance.** `VortexCell.outward_sum` cancels the twelve edges of a regular cell. Pair the shared faces in reverse order from the same corner, with phases agreeing modulo whole turns.
  The two copies then have opposite winding (`VortexGrid.Glued.opposite`). On any finite selection, the total outward winding on the boundary is zero (`VortexGrid.Glued.region_sum`).
  For a slab with zero net side flux, `VortexGrid.Glued.time_slices` equates the initial and final signed windings. With a mask, the sums include every exposed time face beside a missing cell.
- **Connections.** On the retained cells with two crossings each, `VortexPaths` proves a `decomposition` into disjoint open paths and loops. A cell represents one directed segment.
  `region_decomposition` puts the open ends on the boundary of the selection. `Worldline.order` fixes the order, up to a rotation of a loop. No pairing is asserted in a cell with several entrances.
- **Sampling.** Given continuous phase lifts of a field that stays nonzero along the edges, `VortexSampling` proves `winding_of_rate` under the [spacing and error bound](quantum-fluid.md#can-a-pair-vanish-between-pictures).
  For a continuous filling of a convex face, combine that result with `exists_zero_of_winding`. A nonzero winding, even with the allowed vertex errors, forces a zero off the four edge paths.
  For exact vertex phases, `exists_zero_in_convex_face` only needs the true phase change on each edge to be below half a turn in magnitude. The paths must trace the full boundary to conclude that the zero is interior.

[The cell test](../lean/QMKitChecks/FluidFaces.lean) checks for missing vertices before looking for half turns. Face centres in half grid steps have one even coordinate. The two cells on either side of a face use the same key and see opposite windings. Consequently no two retained segments can start at the same key or end at the same key.

[The traversal](../lean/QMKitChecks/FluidWalk.lean) removes the segments of each open path, then each remaining loop. For $E$ segments and $P$ paths there are exactly $E$ successful removals and $E+P$ output points. The [combined proof](../lean/QMKitChecks/FluidTracks.lean) identifies all consecutive pairs in the output with the retained segments, including the last step of each loop. The cost model counts probes of the remaining keys. It gives no bound on hashing or allocation.

[The comparisons](../lean/bridge/check_tracks.py) include a periodic crossing, an omitted frame, a loop and a hole in the data. The [stability test](../lean/QMKitChecks/FluidStability.lean) takes a circular phase error per sample and error bounds for the two subtractions. Each edge in an unmasked cell must clear the half-turn tolerance by more than twice the phase error plus both arithmetic errors. With unchanged masks and valid bounds, even a wrap across the phase cut preserves the ordered paths and both lists of omitted cells. [The tests](../lean/bridge/check_stability.py) check the arithmetic bounds on the examples. A general guarantee for the hardware remains open.

[The event check](../lean/QMKitChecks/FluidEvents.lean) distinguishes a turn in a path from a contact between zeros. For the fold $(x^2-f(t), y)$, independent counts of zero and two zeros at opposite ends imply contact in between when $f$ is continuous. A missing segment alone provides no such evidence.

The [four-corner locator](../lean/QMKitChecks/FluidCentre.lean) fits a plane to each field component. Clipping the result to the cell cannot increase either coordinate error against a point inside it. To bound the error we need a zero in that cell, independent slopes and a bound on the residuals there. A singular fit returns the cell centre without an accuracy guarantee.

A [separate test](../lean/QMKitChecks/FluidInclusion.lean) asks whether a square about the clipped estimate can enclose a unique zero. It uses the inverse fitted slopes to correct the field residual. In the maximum norm, if the derivative of this iteration is bounded by $q<1$, the first step may be at most $(1-q)r$ for a square of radius $r$. Lean checks these bounds and containment in the cell. This needs a bound on the field error at the estimate and a uniform bound on the derivative error throughout the square. Four corner readings alone cannot supply either.

[Two frames](../lean/QMKitChecks/FluidInterval.lean) can support a stronger test. Measure the four corners at both times and require the fitted slopes to agree. Move the square along the straight line between the clipped estimates. A bound on the second time derivative of each corner reading controls the interpolation error. Over a unit interval this costs at most one eighth of the bound. [Spatial curvature bounds](../lean/QMKitChecks/FluidSampleBounds.lean) must cover mixed variation too. With valid bounds, [acceptance](../lean/QMKitChecks/FluidIntervalCheck.lean) controls the correction throughout the interval. The zero itself can follow a curved path.

When the slopes differ, [take their mean](../lean/QMKitChecks/FluidSlope.lean) and add the largest adjustment of a corner component to the measurement allowance. For each component the charge is one quarter of the sum of the absolute changes in the two fitted slopes. Use the larger of the two charges. This minimises the worst adjustment among all corner changes that match the slopes. The [least acceptable radius](../lean/QMKitChecks/FluidRadius.lean) for the adjusted test is the larger of the two endpoint estimates, provided it passes all the other checks.

The [grid experiment](../lean/bridge/check_discovery.py) starts without positions. It [excludes tiles](../lean/QMKitChecks/FluidExclusion.lean) using a strict margin on one component and [searches overlapping windows](../lean/QMKitChecks/FluidSearch.lean) around the remaining tiles. With valid bounds, every unmasked window containing a zero is tested. Some windows can still fail certification. The experiment leaves missing and unresolved tiles visible, including the intervals on either side of a missing half frame.

In [a periodic field](../lean/bridge/check_periodic.py), a path can cross the boundary several times. The [translation test](../lean/QMKitChecks/FluidLift.lean) identifies the only copy of the next square that contains the endpoint error box, if one exists. The square must be narrower than each period. Separation can also be checked on a single copy per axis by comparing the nearest midpoints of the swept intervals.

A [population experiment](../lean/bridge/check_population.py) follows three zeros moving right by one eighth. Removing the rightmost one from view makes the observed mean fall by one quarter. The [summary](../lean/QMKitChecks/FluidPopulation.lean) reports the motion of the matched entries and the contribution of the remaining entries separately. Incomplete tracks do not by themselves establish a physical event. A [measured scalar level](../lean/QMKitChecks/FluidContact.lean) with opposite endpoint signs beyond the error margin and a known temporal curvature bound gives a separate timing test for a crossing.

An [endpoint error square](../lean/QMKitChecks/FluidIntervalJoin.lean) entirely inside the next uniqueness square identifies the same zero at a shared time. Both squares must refer to the same field and coordinates. In [one example](../lean/bridge/check_interval.py) two vortices can stay fixed or exchange places between identical first and last pictures. The checks use intermediate measurements and candidate cells centred on known positions. These are separate tests of proposed paths. Calling `worldlines` alone gives no such guarantee.

## Photon pairs from a crystal

For [the lab](spdc.md) and `js/crystals.js`, in [`Crystals.lean`](../lean/QMKitChecks/Crystals.lean).

- **The waves:** a plane wave exists in a crystal if a determinant vanishes. With one optic axis it falls apart into an ordinary and an extraordinary wave (`one_axis`), with three indices it is Fresnel's equation (`three_indices`), and the $k_z$ that the code works out solves either (`extra_root`, `fresnel_root`). Straight ahead, that gives the textbook's index and walk-off (`straight_index`, `walk_off`). How far $k_z$ falls to the sides is worked out in a form without large numbers that cancel, which a graphics card needs, and it is the same number (`extra_fall`, `third_fall`).
- **The crystal's length:** slices that are alike add up to $\sin x/x$ with $`x = \Delta k\,L/2`$ (`slices`), and flipping the sign every half period leaves $2/\pi$ of the strength (`poled`).
- **The pair:** no purity and no overlap of the two orders is above 1 (`purity_most`, `shared_most`), and they are 1 for a product, and for two photons that can be exchanged (`purity_product`, `shared_all`).
- **The Bell test:** for polarisations of which the share $V$ is still entangled, four settings give $`2\sqrt{1 + V^2}`$ at most, and that much is reached (`bell_most`, `bell_reached`).
- **Doubling:** the coupled equations keep the power for any mismatch (`power_kept`), and $\tanh$ and $1/\cosh$ solve them without one (`doubled`, `doubled_first`). With a focus, Boyd and Kleinman's integral is real (`focus_real`) and never above what a wide beam would give (`focus_most`). A round beam that is used up gives $`1 - 2\tanh(s)/s + 2\ln\cosh(s)/s^2`$ (`round_beam`), and a pulse of $\mathrm{sech}^2$ two thirds of what its top would (`pulse_share`).

What is assumed: Maxwell's equations for a lossless crystal, and that pairs come from every slice alike. The indices are measured numbers.

## Quantum pool

For [the lab](quantum-pool.md), in [`Pool.lean`](../lean/QMKitChecks/Pool.lean), [`PoolOdds.lean`](../lean/QMKitChecks/PoolOdds.lean) and [`PoolWaves.lean`](../lean/QMKitChecks/PoolWaves.lean).

- **Hits:** two balls touch at the first time that `meets` gives, and never if it gives none (`meets_first`, `meets_never`). A hit keeps momentum, energy and angular momentum (`knock_keeps`), and what each ball has along the line of the middles changes hands (`knock_along`).
- **Waves in flight:** the table of spreads goes over into $`F c F^\mathsf{T}`$ (`spreads_eq`), and the wave is $\sqrt{a^2 + (\hbar t/2a)^2}$ wide along its way (`wave_along`). Of all waves at rest, one with $\sigma^2 = \hbar T/2$ is the narrowest after $T$ (`resting_least`).
- **Beams:** those drawn from a wave are spread as it is, and a flight takes one such spread into the next, so it does not matter when a wave is cut (`beam_law`, `flight_law`). Beams that have met nothing land where $|\psi|^2$ says (`beams_land`).
- **Thinning:** each branch keeps its weight on average, exactly as many are kept as there is room for, and their weights add up as before (`kept_mean`, `kept_whole`).
- **The collapse:** on average over what is read, no branch gains or loses (`weigh_mean`). That is before the code drops the branches below a millionth, which moves no chance by more than their weights add up to (`drop_small`). What a reading does to a wave is what it does to its wave function, the kick included, and the wave stays as sharp as Heisenberg allows (`read_wave`, `read_pure`). Two places a ball apart lose their coherence at the rate $\lambda$ (`read_fades`, `read_rate`).
- **What is left out at a cushion:** the fringe between a wave and its image. It moves no chance by more than $e^{-d^2/2\sigma^2}$, for a wave whose middle is $d$ from the cushion (`mirror_error`).
- **What is left out between branches:** interference. For any question about one ball it moves the odds by no more than the sum of $|a_j||a_k|$ times the overlap of what all the other balls do in the branches $j$ and $k$ (`records`). For a ball whose wave is $s$ wide and whose middle lies $d$ apart in the two, that overlap is at most $e^{-d^2/8s^2}$ (`recoil`).

The readings are proved for a table without edges. After one, the lab sets a middle that lies beyond a cushion on the cushion. That is a rule of the lab and in no proof, as are those that move apart balls which lie in each other. [The guide](quantum-pool.md#what-is-left-out) has their size.

The proof about the wave function has one axis. For two linked axes the kick is [derived with SymPy](../tests/symbolic/pool.py), and the rest is Bayes' rule (`read_bayes`, `read_square`). That balls hit as hard discs do is the lab's assumption. How far the exact waves are from it is worked out in numbers there, and most formulas once more [in the Wolfram Language](../tests/symbolic/pool.wls).

## Laser cooling

For [`cooling` and its lab](laser-cooling.md), in [`Cooling.lean`](../lean/QMKitChecks/Cooling.lean).

- **How a beam is divided:** the shares of the three lines are the squares of the overlaps of circular light with the polarisations about the field at the atom (`share_light`). They add up to 1 (`share_whole`), and six beams together drive the three lines alike, whatever the field's direction (`share_alike`).
- **How fast light is taken:** at rest as in the steady state of the optical Bloch equations (`at_rest`). No part of the light is taken faster than $\gamma/2$, however strong it is (`taken_most`).
- **Slow atoms:** the push of the code's own sum over 18 parts, divided by $t$, tends to $-\alpha v - \kappa z$ for an atom at $t\cdot z$ with the speed $t\cdot v$, in every direction, with half of $\kappa$ across the axis of the coils and for beams of any width (`slow_push`). $\alpha$ is above 0 exactly for light below the line (`damping_pos`).
- **Temperature:** kicks and friction balance at $kT$ (`balance`, with `out_third` for the photons that go out), and every mean energy goes there (`warms`). `coldest` is the lowest one for its light, no other detuning has it, and nothing is below $\hbar\gamma/2$ (`coldest_least`, `coldest_only`, `doppler_limit`).
- **Only in the lab:** its shorter sum for slow atoms leaves out less than 0.16% of the light that counts (`quick_right`), the photons of a step have Poisson's chances (`drawn`), friction takes at most a fifteenth of a speed in a step (`step_short`), and helium atoms vanish in pairs as $-\beta n^2$ says (`pairs_right`).

The rule for which light counts for a *moving* atom is not proved, because it is no theorem: it goes between two limits that are right. How far it is from the optical Bloch equations is [worked out in numbers](laser-cooling.md#which-light-saturates-an-atom).

## Energy levels on a grid

For [`solve1d.eigen`](states.md#any-potential), which finds the levels of a matrix, not those of the Schrödinger equation. How far apart the two can be is proved in [`GridError.lean`](../lean/QMKitChecks/GridError.lean), and in the files named below.

- **Which level is which:** for every $i$ there is a true state with $i$ zeros between the walls, one and no more, and the more zeros it has the more energy (`exists_state`, `one_state`, `more_zeros_lt` in [`Sturm.lean`](../lean/QMKitChecks/Sturm.lean)). It belongs to the level of the grid that has $i$ levels below it. $V$ may jump finitely many times.
- **How far off it is:** let $V$ be continuous, nowhere below $V_\text{min}$, and $V''$ nowhere above $`V''_\text{max} \ge 0`$ between the walls. Then (`grid_error`)

```math
-dx^2\left(\frac{m(E - V_\text{min})^2}{3\hbar^2} + \frac{V''_\text{max}}{12}\right) \le E_\text{grid} - E \le \frac{dx^2}{1 - \kappa}\left(\frac{m(E - V_\text{min})^2}{3\hbar^2} + \frac{V''_\text{max}}{8}\right)
```

with $`\kappa = m(E - V_\text{min})\,dx^2/3\hbar^2`$. The left side holds on every grid, the right side on every grid with $\kappa < 1$.

- **An empty box, exactly:** with $n$ points between the walls the levels of the grid are $`(2\hbar^2/m\,dx^2)\sin^2\theta_k`$, $\theta_k = k\pi/2(n + 1)$ (`box_level`). The true ones have $\theta_k^2$ in place of $\sin^2\theta_k$. So each level is too low, by a share between $\frac13\theta_k^2(1 - \frac{2}{15}\theta_k^2)$ and $\frac13\theta_k^2$ (`box_error`).

On fine grids the levels are too low, by half of what the left side allows in the empty box, a fifth of it for the lowest levels of an oscillator, and a fortieth for the lowest pair of the [double well](states.md#any-potential).

- **Where $V$ jumps,** as in a finite well, there is no largest $V''$, and the grid does not know where between two points the jump is. Each jump of the height $J$ adds to both sides at most (`grid_levels` in [`GridJump.lean`](../lean/QMKitChecks/GridJump.lean))

```math
|J|\,\min\left(\frac q2,\ |\delta|\,q + q^{3/2}\right), \qquad q = \frac{dx}{\hbar}\sqrt{2m(E - V_\text{min})}
```

$`\delta\,dx`$ is how far the jump is from the middle between two points. If a point is right at the jump, $\delta = 0$ means that $V$ there is the mean of both sides. So a jump costs $dx$, but only $dx^{3/2}$ where $\delta = 0$, and simulations show $dx^2$ there.

- **The states:** let $D$ be the largest $|\psi''''|$, $L$ the distance of the walls and $g$ how far all other levels of the grid are from $E$. Then the state $\varphi$ of the grid is the true one up to a factor $a$ and an error (`grid_state` in [`GridState.lean`](../lean/QMKitChecks/GridState.lean))

```math
\sqrt{\sum_j\,\big|\psi(x_j) - a\,\varphi_j\big|^2\,dx}\ \le\ \sqrt L\,\frac{\hbar^2 D\,dx^2}{24\,m\,g}
```

- **Shooting:** the energies at which `mismatch` is 0 are the levels of a symmetric matrix too (`mismatch_zero` in [`Numerov.lean`](../lean/QMKitChecks/Numerov.lean)). That leaves out an $E$ that is exactly $`6\hbar^2/m\,dx^2`$ below $V$ at some point, where the rule divides by 0. No level is that low on a grid with $`m\,dx^2(V_\text{max} - V_\text{min}) < 6\hbar^2`$. If the sixth derivative of $\psi$ is nowhere larger than $K$, one of them is this close to $E$ (`numerov_near`), for a $\psi$ whose squares add up to $1/dx$ on the grid:

```math
|E_\text{shoot} - E| \le \frac{7\,\hbar^2 K \sqrt L}{960\,m}\,dx^4
```

With a jump in $V$ neither of the last two applies.

- **Walls of any shape:** `solve2d.eigen` finds the rooms that the walls leave, and the levels of the whole are those of the rooms (`pieces_right`, `whole_levels` in [`Shapes.lean`](../lean/QMKitChecks/Shapes.lean)). Its elimination is the inverse of the matrix (`piece_inverse`), each energy that passes its test is within about $10^{-9}$ of a level, and none is below the level of its place (`energies_of_blocks`, `blocks_never_below` in [`Lanczos.lean`](../lean/QMKitChecks/Lanczos.lean)). How far the levels of that grid are from those of the walls has no bound here.
- **With $g|\psi|^2$:** where the search of `solve1d.condensate` stops, the Gross–Pitaevskii equation holds as nearly as its `gain` says (`residual_small` in [`Minimise.lean`](../lean/QMKitChecks/Minimise.lean)). For $g \ge 0$ a solution that is the lowest state in its own density has the least energy of all (`least_energy`). That the search always arrives is not proved.

## A pilot wave

For [four stories of one double slit](interpretations.md#pilot-wave), in [`SlitPaths.lean`](../lean/QMKitChecks/SlitPaths.lean). $\hbar$ and $m$ are 1. The wave is one free Gaussian behind each open slit, and it solves the Schrödinger equation (`wave_moves`).

- **The dots agree:** along a path, the share of $|\psi|^2$ below the particle never changes (`share_kept`). The other three stories put a dot where that share is a random number $u$, and the pilot wave starts its particle where it is $u$ at the slits. So both land on the same place.
- **Paths never meet** (`never_meet`), and with two slits placed like mirror images none crosses the middle (`middle_kept`).

- **The paths are there:** $\psi$ is 0 nowhere behind the slits, so the dark fringes are never quite dark (`two_never_dark` in [`SlitExist.lean`](../lean/QMKitChecks/SlitExist.lean)). From every start there is one path, and only one, for all times (`path_exists`, `path_unique`). It ends where the lab's table of chance says (`end_of_path`).

The proofs say nothing about the steps in which the lab follows a path. Those are tested.

## A universe with dark matter and gravity

For [the lab of universes](universe.md), in [`Gravitons.lean`](../lean/QMKitChecks/Gravitons.lean), [`PlanckLine.lean`](../lean/QMKitChecks/PlanckLine.lean), [`DarkMatter.lean`](../lean/QMKitChecks/DarkMatter.lean) and [`Clumping.lean`](../lean/QMKitChecks/Clumping.lean).

- **Gravitons:** from the Lagrangian of a faint wave, which SymPy and Wolfram get from Einstein's action: a graviton has two states, and five with a mass (`two_states`, `five_states`). Whatever coordinates are used, it makes two bodies at rest pull at each other by Newton's law (`newton`). With a mass $m$ and the same $G$ in the action the pull is 4/3 as hard close by, however small $m$ is, and falls off as $e^{-mr}$ beyond the distance $1/m$ (`heavy_newton`, `yukawa_wave`). What has no trace, like light, is pulled alike by both, but for that fall (`fast_same`). All of this is for faint waves.
- **A scalar field besides** makes the pull at rest $`1 + 1/(2\omega + 3)`$ times as strong, for the same $G$ in the action, and does nothing to light (`scalar_rest`, `scalar_fast`).
- **Extra dimensions:** up to the energy $E$ the graviton has $V_n(ER)^n$ heavier copies, the more exactly the more there are (`copies`). $\alpha$ of gravity is 1 at one energy only, between $M_D$ and $2M_D$ for 2 to 6 of them (`own_scale`).
- **MOND's Lagrangian** gives $`\nabla\cdot(\mu\nabla\Phi) = 4\pi G\rho`$, by the slope that is proved (`mond_slope`). Around a round mass that is $\mu g = g_N$ by Gauss's theorem, which is taken for granted here, and from there $g^2 = a_0 g_N$ follows where gravity is weak (`mond_deep`). For masses of any other shape the two pulls differ by more than a factor.
- **Dark matter** of every kind in the lab leaves the scales as they were, beside any matter (`kinds_free`). A particle with $T$ and $Y$ has a state without electric charge exactly if $\lvert Y\rvert \le T$ and $T + Y$ is whole, and that one feels the Z boson exactly if $Y \ne 0$ (`neutral_iff`, `neutral_z`).
- **The axion's mass** to lowest order, from the energy that it shares with pions (`pions_settle`, `axion_mass`).
- **Ripples:** Newton's law in a growing universe is the equation that the lab solves (`in_log`). Beside light, dark matter grows as $1 + 3a/2a_\text{eq}$ (`beside_light`). Sheets of matter follow the same law exactly until they cross, so a flat box will do (`sheets_push`, `sheets_move`).
- **The mesh:** spreading a particle over the points around it blurs a wave by $(\sin q/q)^2$ (`hat_wave`), and nothing pushes itself (`none_pushed`).

[The guide](universe.md#dark-matter-and-gravity-three-ways) lists what is proved, what is only calculated, and what is taken from experiments and papers.

## A galaxy that turns

For [the galaxy of the universe lab](galaxy.md), in [`Galaxy.lean`](../lean/QMKitChecks/Galaxy.lean).

- **Orbits:** a star on a circle obeys Newton's law exactly if $v^2 = rg$ (`orbit`). A thin shell pulls outside as if all its mass were in the middle, and not at all inside (`mean_newton`). The curve is level exactly if the density is $`v^2/4\pi Gr^2`$ (`flat_iff`).
- **Halos:** the mass of the usual one, whose curve falls in the end (`cusp_mass`, `halo_falls`), that of a wave's core (`lump_mass`), and one with a single warmth that rests (`warm_rests`, `warm_flat`).
- **A graviton with a mass:** the pull of a shell, outside and inside it (`mean_yukawa`, `shell_out`, `shell_in`). Whatever the masses, no orbit gets faster (`faded_le`).
- **A scalar field** makes orbits faster by $\sqrt{1+\alpha}$ at most (`scalar_speed`), and **a rolled-up dimension** changes the pull by less than $(4 + 6x)e^{-x}$ of it, with $x = r/R \ge 1$ (`tower`, `rolled_near`).
- **MOND:** never below Newton's pull nor below $`\sqrt{g_Na_0}`$, never above the two together, and $v^4 = GMa_0$ far out (`mond_ge`, `mond_le`, `deep`).

That a disc may count as shells and that a halo which scatters is solved right is tested. The shapes of halos come from simulations, and their masses from a fit.

## A collapse

For [quantum mechanics or collapse](collapse.md), in [`Collapse.lean`](../lean/QMKitChecks/Collapse.lean).

- **The rate:** the double commutator of the master equation, with its integral over space, gives a body that is moved by $\Delta$ the rate $\Gamma(\Delta)$ of the page, for any set of masses and with the right factors of $\pi$ and 2 (`double_commutator`, `loss_shifted`). For a single point that is $`\lambda m^2(1 - e^{-\Delta^2/4r_C^2})`$ (`loss_point`).
- **Never more than for a point:** no body loses its fringes faster than a point of the same mass, and none gets them back (`loss_le_point`, `loss_nonneg`).
- **Over a flight:** the mean for a point is $1 - \frac{\sqrt\pi}2\frac{\operatorname{erf}x}x$ (`flight_mean`).

- **A solid ball:** two points of a ball of radius $R$ lie $s$ apart as often as the page says, so the loss is $\lambda m^2$ times the integral that the lab works out (`mean_apart`, `loss_ball` in [`BallPairs.lean`](../lean/QMKitChecks/BallPairs.lean)).

That the lab's sum for that integral has points enough is tested. The limits set by experiments are no matter for a proof.

## A spin that light reads

For [quantum measurement](measurement.md), in [`Meter.lean`](../lean/QMKitChecks/Meter.lean).

- **What a pulse leaves of a coherence:** $`e^{-(a-b)^2/8v}`$ after a push that moved the light to $a$ for one value and to $b$ for the other, if its wave has the variance $v$ there (`push_overlap`). A phase shift by $\theta$ leaves $`\exp[\alpha^2(e^{i\theta} - 1)]`$ for coherent light, as a sum over all numbers of photons (`turn_overlap`).
- **A pulse too strong:** two values with $\varphi(m + n) = \pi$ give the same reading (`folds`).
- **The continuous limit:** the closed form that the lab uses solves $`d\psi = -\tfrac12|L|^2\psi\,dt + L\psi\,dY`$, with Itô's rule put in by hand as $(dY)^2 = dt$ (`limit_jump`, `limit_drift`). Many steps of it are one (`limit_run`).
- **Kalman's filter:** each step is Bayes' rule for a Gaussian guess (`kalman_bayes`), and after $n$ steps the variance is $`1/(1/V + ng^2)`$ whatever was read (`kalman_variance`).
- **How far a reading pulls the state:** with $V$ for the variance of the atoms and $S$ for that of the light's noise, by the share $V/(V + S)$ of the way to the estimate, and the variance loses the same share (`pull`). The spread of the estimates falls towards the light's noise and never below it (`estimates_narrow`).
- **Repulsion in two wells** is $`\chi J_z^2`$ and a constant (`two_mode`). Runs with tunnelling are not covered by these proofs. They are tested against dense matrices.
- **How far the limit is off:** over a run of coherent pulses the bend away from the straight line comes to at most $`(\kappa T)^{3/2}m^3/3K\alpha^2`$ of the noise of the whole record (`bend_le`), and to nothing with ever more photons (`bend_gone`).

That many exact pulses go over into that equation is in [`MeterLimit.lean`](../lean/QMKitChecks/MeterLimit.lean), with $P = K\alpha^2$ for the photons in a run of $K$ pulses, $`s = \kappa T m^2`$ and $\theta = \varphi m$.

- **The light with all of its phase:** the wave that the lab uses is the coherent state of $\alpha e^{i\theta}$ (`turned_state`), and it turns as $e^{i\theta n}$ does (`turned_turns`).
- **From pulses to the limit:** for coherent light and a phase shift, $K$ exact pulses are the closed form of the limit times $e^{\text{error}}$, for **every** record of readings and with nothing left out (`turned_run`). If the readings add up to no more than $R\sqrt K$, the error in the size is at most $`(\sqrt2Rs^{3/2}/6 + s^2/3)/P`$ and in the phase at most $`(2s^{3/2}/3 + Rs/\sqrt2)/\sqrt P`$ (`error_re`, `error_im`). So it goes to nothing with ever more photons, evenly for all such records (`turned_tends`).
- **A push:** read with a Gaussian wave it is the limit at any strength (`push_run`).
- **The records themselves:** the chances of all records of $K$ readings, exact and in the limit, differ by no more than the bend from above, added up over everything that could be read (`record_near`, `record_bend`). So no test on the photocurrent tells the two apart once the bend is small.
- **The master equation:** the closed form, once normalised and with lost light on top, has the right $dW$ (`master_jump`) and the right $dt$ (`master`), for any spin state, any angle of the detector and any efficiency.
- **Light that is lost** fades a coherence between $m$ and $n$ as the limit says, up to $`(1 - \eta)(\kappa T)^2(m - n)^4/24P`$ in the exponent (`lost_fades`).
- **What a pulse can tell:** a weak pulse of any light never tells more than it disturbs (`tells_le`).

And in [`MeterSwap.lean`](../lean/QMKitChecks/MeterSwap.lean):

- **An exchange** keeps $`J_z + b^\dagger b`$ on the lab's cut list of levels, at any time (`swap_keeps`), and no eigenvalue is beyond the bound by which the lab divides (`swap_bound`).
- **The grid:** a sum in steps of $h$ over a Gaussian $`e^{-(q - c)^2/w}`$ is its integral, up to a share of $2r/(1 - r)$ with $`r = e^{-\pi^2w/h^2}`$ (`grid_gauss`). For the vacuum and the lab's steps of 0.05 that is less than $10^{-1700}$.

**What is not proved.** Itô's rule is put in by hand. For the phase shift the limit is proved for coherent light that is read along $y$. For other light and other angles, tests hold the pulses against the limit. That Chebyshev's sum for the exchange is long enough and that the grid is wide enough is tested too.

## Two masses and gravity

For [entangled by gravity](gravity-entanglement.md#four-ways-four-phases), in [`Gravity.lean`](../lean/QMKitChecks/Gravity.lean).

- **How much:** with four phases of any size and a share $g$ of the coherence left to each mass, the lowest eigenvalue of the partial transpose gives $`g|\sin(\Phi/2)| - (1 - g^2)/2`$, wherever that is above 0 (`turned_ge`, `turned_least`).
- **It is entanglement:** no mixture of states in which each mass has a state of its own gets there (`entangled`).
- **A race:** if $\gamma$ is at least half the rate of $\Phi$, the pair never gets there, however long it is held (`never`). If it is less, it does so from the very start (`soon`).

- **It is all of it:** the number is the pair's concurrence, and a pair that does not get above 0 is a mixture of states in which each mass has its own, so it is not entangled (`conc_ge`, `conc_reached`, `not_entangled` in [`Concurrence.lean`](../lean/QMKitChecks/Concurrence.lean)).

## One clock, several times

For [the clock lab](interference.md#a-clock-at-two-heights), in [`Clock.lean`](../lean/QMKitChecks/Clock.lean).

- **Two levels:** $V = |\cos(\pi f\Delta\tau)|$ (`half_part`), first gone after half a turn and not before (`gone_at_half`, `not_before`). With a chance $u$ of the upper level it never gets below $|1 - 2u|$ (`part_ge`).
- **Many parts:** the fringe is whole again only when all hands have made whole turns (`overlap_whole`). With the lab's rates, two parts are enough for that never to happen (`never_whole`).
- **The squeezed ion:** the formula of the page is the size of the paper's $`(\cosh^2 r - e^{2ix}\sinh^2 r)^{-1/2}`$ (`squeezed`). It never gets below $1/\sqrt{\cosh 2r}$ (`squeezed_least`), and it is 1 again at $x = \pi$ and not before (`squeezed_again`, `squeezed_between`).
- **Three places:** the chance $P$ as one beat for each pair (`three_places`), the swelling $`|\cos(\pi\Delta f\,t)|`$ (`beats`), and $\Delta f$ from the potential of a round Earth (`bend`).

- **The clouds themselves:** two squeezed clouds that have turned by angles $x$ apart overlap by that formula, from the wave of the ion in its trap (`cloud_moves`, `clouds_overlap` in [`Clouds.lean`](../lean/QMKitChecks/Clouds.lean)).
- **A late pulse:** two pulses of light $\delta$ apart overlap by $e^{-\delta^2/w^2}$, with $w$ the full width of the intensity at $1/e$ (`late_pulse`, `pulse_width` in [`ClockSchemes.lean`](../lean/QMKitChecks/ClockSchemes.lean)).
- **A clock that falls:** what stays is $`g\,\Delta z/c^2`$ times the time from the start of the clock to the top of the flight, so nothing if it is started at the top (`falling_total`, `falling_zero`).
- **Twins:** the clock's lead follows from the proper times of both paths, and is gone when both have travelled in turn (`twin_lead`, `twin_home`).

The proofs start from redshifts to first order in $1/c^2$.

## Three ways to decohere

For [the lab](decoherence.md), in [`Noise.lean`](../lean/QMKitChecks/Noise.lean), [`NoiseRuns.lean`](../lean/QMKitChecks/NoiseRuns.lean) and [`NoiseCloud.lean`](../lean/QMKitChecks/NoiseCloud.lean).

- **The balls:** the master equation moves the Bloch vector as the table says, for dephasing, depolarising and damping, in warm surroundings too, and nothing else solves it (`dephased`, `depolarised`, `damped`, `fades_only`). Damping keeps every state in the ball (`inside`), and a map that draws the ball up to state 0 can do so only if $T_2 \le 2T_1$ (`times_iff`).
- **Single qubits stay pure:** a turn about any axis keeps the length of the arrow, and so does a leak that gives nothing off (`turn_keeps`, `leak_pure`, `leak_pure_warm`).
- **Random turns about one axis:** by a normal angle of the variance $v$ they leave $e^{-v/2}$ of the average across the axis (`dephased_mean`), and $e^{-kv/2}$ after $k$ steps (`dephased_steps`).
- **Random turns about all three:** by a vector of three normal numbers of the variance $v$ they multiply the average by $\tfrac13(1 + 2(1 - v)e^{-v/2})$, whichever way it points (`shaken_mean`, `shaken_steps`). For every share up to $1 - e^{-1/10}$ there is a $v$ that takes just that, and four steps of Newton's rule, as the lab takes them, find it to $10^{-30}$ (`four_steps`). In the lab no step takes more.
- **Leaks:** the chances of a step add up to 1, and its average is the channel's (`leak_whole`, `leak_across`, `leak_height`). In cold surroundings, after $k$ steps that each take the share $l > 0$, $`|c_1|^2\big(1 - (1 - l)^k\big)`$ of the qubits have jumped (`quiet_chance`). In the limit of a long run that is $`|c_1|^2`$, with $c_1$ as at the start (`quiet_end`).
- **The soft cloud:** let a qubit and $K \ge 2$ more levels be in a pure state picked at random. Its $2K$ amplitudes are complex, and their real and imaginary parts are $4K$ independent normal numbers of one variance, divided by the length of the whole, so that all directions are alike. Then the Bloch vector has the density $(1 - r^2)^{K-2}$ in the ball (`cloud_law`, with `arrow_state` for what the Bloch vector is). The mean of $r^2$ is $3/(2K + 1)$ (`cloud_size`).
- **Its picture:** seen through, it is $(1 - s)^{K - 3/2}$ as thick at the share $\sqrt s$ of the way out as in the middle (`column_thickness`), and any linear map that doesn't flatten it keeps that form, on an ellipse (`seen_through`).

Where kinds of noise that disturb each other take turns within a step, the size of the error is worked out in numbers for the lab's settings, not proved. That the hue is the phase of the mean state along the line of sight follows from symmetry, and is in no proof either. The formulas are also [derived with SymPy](../tests/symbolic/decoherence.py) and [once more in the Wolfram Language](../tests/symbolic/decoherence.wls).

## Gauge theories

For [gauge theories by the list](gauge.md), in [`Anomalies.lean`](../lean/QMKitChecks/Anomalies.lean), [`GaugeReps.lean`](../lean/QMKitChecks/GaugeReps.lean), [`GaugeRunning.lean`](../lean/QMKitChecks/GaugeRunning.lean) and [`GaugeTheories.lean`](../lean/QMKitChecks/GaugeTheories.lean).

- **No condition is missing:** for any number of fields, simple factors and U(1)s, every triangle vanishes exactly if the sums called `cubic`, `mixed` and `charges` are 0 (`free_iff`, with `triangle_iff_cube` and `cube_field`), and every trace exactly if those called `gravity` are (`gravity_iff`). What gives a representation its $T$ and $A$ may be any matrices.
- **Nothing from pairs:** a conjugate has the opposite cube (`conj_cube`), and a representation equivalent to its conjugate has none (`real_cube`). So only SU($n$) with $n > 2$, SO($4k + 2$) and E₆ could have a cubic condition, and for the 16 of SO(10) and the 27 of E₆ it is 0 (`spinor_cube`, `e6_cube`).
- **Representations:** for every $n$, two indices of SU($n$) have $T = (n \mp 2)/2$ and $A = n \mp 4$ (`pairs`), and the adjoint has $T = n$ and $A = 0$ (`adjoint`). Every representation of SU(3) has the number of states, $T$ and $A$ that the code works out (`su3_states`, `su3_square`, `su3_cube`), and every one of SU(2) its $T$ (`doublet_index`).
- **Witten's condition:** $2T$ for $m$ states of SU(2) is a whole number, and odd exactly for $m = 2, 6, 10, \dots$ (`doublets`).
- **The Standard Model** has no anomaly for any number of generations (`sm_free`), and its hypercharges are the only ones for which that is so, up to a common factor and which antiquark is called $u$ (`sm_only`).
- **One loop:** the terms with $B^2$ (`share`) and from them $-\tfrac{11}{3}$, $\tfrac23$ and $\tfrac13$ (`boson`, `weyl`, `scalar`).
- **Running:** every solution of the equation for $g$ has a straight $1/\alpha$ (`straight`), there is one as long as that is above 0 (`solves`), and none gets as far as the pole (`pole`). For several U(1)s the matrix $1/\alpha$ is straight exactly if the couplings obey their equation (`mixed_iff`), and it is positive up to one place, their common pole (`mixed_pole`).
- **Unification:** when three lines meet (`meet_iff`), that whole multiplets don't change it (`whole_multiplets`), and $\sin^2\theta = \tfrac38$ there (`weak_angle`).

What is assumed: that triangles are all there is to an anomaly, besides Witten's, and that a wrong one is fatal. That the energy of empty space in a magnetic field gives $b$, with the energies for a particle of helicity $h$ as they are in [the guide](gauge.md#how-strong-are-its-forces). That the states of a representation of SU(2) and SU(3), of the 16 and of the 27 are those of the books. For larger representations of other groups Weyl's formula and the one for $A$ are tested, not proved. Physlib has [much more](https://github.com/leanprover-community/physlib/tree/d577e9393539346decbdec8d38553ed9aa9fdd24/Physlib/Particles/StandardModel/AnomalyCancellation) on which charges the Standard Model and its extensions by a U(1) can have.

## The Standard Model lab

For [the Feynman diagrams](standard-model.md#what-a-vertex-keeps), in [`StandardModel.lean`](../lean/QMKitChecks/StandardModel.lean).

- **Vertices:** at each of the 74 fillings of the lab's nineteen vertices, electric charge, quark number and the lepton number of each generation add up to 0 (`vertices_balance`). Only the mixing of quarks crosses from one generation to another.
- **Diagrams:** what every vertex keeps, every diagram keeps from end to end, however its vertices hang together and with any number of loops (`diagram_balance`). The joins are a pairing of ends, each end used once. Colour tensors are not part of this proof.
- **Two loops:** from the formulas for the seven diagrams of the electron's magnetism, their sum is the number of Petermann and Sommerfield in every gauge and for any mass lent to the photon (`sum_seven`, in [`TwoLoops.lean`](../lean/QMKitChecks/TwoLoops.lean)). The crossed one and the ladder make a set by themselves, and so do the corners and those on the line (`crossed_ladder`, `corner_self`). In the gauge of Fried and Yennie no diagram feels that mass (`yennie`). The formulas themselves come from [`two-loops.py`](../tests/symbolic/two-loops.py), not from Lean.
- **The mirror:** the spinor of a particle with energy $E$ and momentum $p$ has the share $(1 + p/E)/2$ in the half that the $W$ meets (`left_part` in [`Handedness.lean`](../lean/QMKitChecks/Handedness.lean)). A mirror image is what nature does exactly if the particle is at rest or the force likes both halves alike (`same_iff`), and with matter and antimatter swapped it has the right hand again (`both_swapped`). The angles that the lab draws have the right shares (`cosine_solves`).
- **From the Lagrangian up:** the field equations of the Standard Model, with fields that anticommute, are solved by the sum of the lab's diagrams, each with its sign (`standard_model` in [`StandardTheory.lean`](../lean/QMKitChecks/StandardTheory.lean)). [The chain](../lean/standard-model.md) starts from the Lagrangian and has every rule, spinor, polarisation and colour in it. A program that solves those equations without diagrams gets the lab's numbers.
- **Some of the diagrams:** the entries of the lab's table that belong to a choice of diagrams add up to $`|\sumℳ_i|^2`$ over that choice (`subset_sum`).
- **Two particles about their middle:** with the momentum that the lab gives them, their energies add up to $E$ (`momentum_energy`).
- **The strong coupling:** the equation that the lab solves by Newton's method is the running with two loops (`running_solves`), and it has one solution at each scale (`running_one`).

The amplitudes are also checked by [other means](standard-model.md#how-it-was-checked).

## The other labs

What a lab works out itself, apart from the library, has its proofs too.

- **Paths:** many slices of time, put together, give the exact kernel in a trap (`slices_join`, `slices_tend` in [`LabPaths.lean`](../lean/QMKitChecks/LabPaths.lean)). A steady force only moves the picture (`force_shift`).
- **Bets and branches:** an agent's bets are predictive chances, and learning from a dot is Bayes's rule (`chances_eq`, `bayes` in [`Bets.lean`](../lean/QMKitChecks/Bets.lean)). Of all branches after $N$ dots, those whose share of bright dots is within $b$ of Born's rule $p$ hold all of the weight but $p(1 - p)/Nb^2$ (`born_rule` in [`Branches.lean`](../lean/QMKitChecks/Branches.lean)).
- **Dots and clicks:** each outcome is drawn with its chance (`pick_chance` in [`Clicks.lean`](../lean/QMKitChecks/Clicks.lean)). A perfect pair passes 2 in the Bell test as long as each side misses less than $1 - 2/(1 + \sqrt2)$, about 17% (`missed_limit`).
- **Atoms:** the count of zeros finds the level, and the push of the other electrons is that of shells (`level_right`, `field_right` in [`Atoms.lean`](../lean/QMKitChecks/Atoms.lean)).
- **Boxes:** whether a place is inside, how far the wall is, and the rule by which a billiard's wall is added up (`turns_right`, `depth_reached` in [`Nucleus.lean`](../lean/QMKitChecks/Nucleus.lean), `gauss_exact` in [`Billiard.lean`](../lean/QMKitChecks/Billiard.lean)).
- **Decay:** one small matrix for each diagonal of $\rho$ is the whole master equation (`bands_eq`, `after_eq` in [`DecayLab.lean`](../lean/QMKitChecks/DecayLab.lean)).
- **The ladder of pulses:** three pulses give a falling atom the phase $2kgT^2$, whenever the clock starts (`fall_three` in [`Ladder.lean`](../lean/QMKitChecks/Ladder.lean)).
- **Games:** in quantum noughts and crosses a loop is found exactly when there is one, and settles in exactly two ways (`path_iff`, `outcomes_two` in [`Game.lean`](../lean/QMKitChecks/Game.lean)). The computer plays by the worth of the game (`search_plays` in [`GameWorth.lean`](../lean/QMKitChecks/GameWorth.lean)). The pins are counted by the rules of ten pin bowling (`score_game` in [`Pins.lean`](../lean/QMKitChecks/Pins.lean)).
- **Free flight:** one stroke is exact on the grid (`at_solves` in [`FreeFlight.lean`](../lean/QMKitChecks/FreeFlight.lean)), and the [far field](fourier-flight.md) tends to the momentum wave (`detector_limit`).
- **The Rice–Mele pump:** a slow cycle carries one whole particle, if its loop goes round the point where the gap closes, and none if it does not (`pump_carries` in [`PumpIndex.lean`](../lean/QMKitChecks/PumpIndex.lean)).
- **STIRAP:** the slower the transfer, the nearer it stays to the dark state, and with the Stokes pulse first it arrives (`stays_dark`, `delivery` in [`StirapRun.lean`](../lean/QMKitChecks/StirapRun.lean)).
- **Three polarisers:** the four numbers that [the lab](polarisers.md) keeps follow the light's field through every filter and wave plate (`filter_right`, `plate_right` in [`Polarisers.lean`](../lean/QMKitChecks/Polarisers.lean)). A third filter lets at most an eighth through two that are crossed (`eighth`, `eighth_most`), many small steps lose nothing in the limit (`ladder_limit`), and the photons' chances multiply to the share of the bright beam (`photons`).
- **Magnets, pegs and fermions:** the shares behind a chain of magnets are those of its projectors (`chain_right` in [`SternGerlach.lean`](../lean/QMKitChecks/SternGerlach.lean)). A Galton board gives the bell curve exactly if it is watched and the first peg does not interfere (`bell_only` in [`Galton.lean`](../lean/QMKitChecks/Galton.lean)). Atoms that keep apart are drawn with the chance of their determinant (`slater` in [`Fermions.lean`](../lean/QMKitChecks/Fermions.lean)).

[The list of all functions](../lean/coverage.md#the-labs) has the rest, and what is still open.
