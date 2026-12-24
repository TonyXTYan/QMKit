# Proofs about QMKit's algorithms

Lean 4 proofs of what the time stepper, the momentum grid and the path-integral demo claim. Nothing else in QMKit
needs Lean: not the library, not the site, not `tools/check_all.sh`. Lean and Mathlib are v4.36.0.

## What is proved

Everything is about the formulas, in exact arithmetic, with no `sorry` and no axioms beyond Lean's three standard ones.

| Statement | Lean | Used by |
|---|---|---|
| The transform inverts, and `Σ\|X\|² = n Σ\|x\|²`; the inverse by conjugation is the inverse | `idft_dft`, `dft_idft`, `sumSq_dft`, `idft_eq_conj_dft_conj` | every grid |
| The index arithmetic in `toK` and the one in `splitStep` give each FFT bin the same momentum, `n` even or odd; every bin is read once | `freq_src`, `srcJS_eq_src`, `srcEquiv`, `freq_of_even`, `freq_mem` | every grid |
| `toK` is `φ(k_m) = (dx/√2π) Σ ψ_j e^{-ik_m x_j}`; `fromK` undoes it; `Σ\|φ\|²dk = Σ\|ψ\|²dx` | `Grid.toK_eq`, `Grid.fromK_toK`, `Grid.toK_parseval` | every grid |
| With `V = 0` the time step is exact for every plane wave on the grid | `Grid.kinetic_planeWave` | `evolve1d`, `evolve2d` |
| A `linspace(-π/dx, π/dx, n)` axis is too wide by `n/(n-1)` | `Grid.linspace_spacing` | nothing here; the slip that section 8 of [`docs/design.md`](../docs/design.md) warns of |
| The step conserves the norm for every real `V` and every `dt`, in 1D, in 2D and with a vector potential | `step_keeps`, `turnBins_keeps`, `kinetic2D_keeps`, `kineticA_keeps`, `gauge_keeps` | `evolve1d`, `evolve2d` |
| A step by `-dt` undoes a step by `dt`, vector potential or not, if there is no mask | `step_back`, `turnBins_neg`, `kinetic2D_neg`, `kineticA_neg` | `evolve1d`, `evolve2d` |
| Merging the half steps, and changing gauge only at the ends, give the plain steps | `merged_eq`, `merged_gauge` | `evolve2d` |
| What is left plus what `absorbed` holds is constant, for any real mask | `books_close`, `absorbed_density` | `evolve2d` |
| One Strang step is within `dt³(‖[A,[A,B]]‖/24 + ‖[B,[A,B]]‖/12)` of `e^{dt(A+B)}`, and `N` steps within `N` times that | `Strang.strang_error`, `Strang.strang_global_error` | any split step |
| The same for the 1D loop itself against `e^{-iHt/ħ}`, `H` the grid's Hamiltonian | `strang_mulVec`, `Grid.evolve1d_error` | `evolve1d` |
| No two momenta on a 2D grid can be coupled by a resonance of the step when `dt · E_max/ħ < 2π`, `E_max` taken over both axes | `no_step_resonance` | the choice of `dt` in the demos |
| Kinks up to `R` either side of the straight path miss the propagator by at most `(2/π) zone/R` of its size | `Paths.fresnel`, `Paths.kinks_error` | the path-integral demo |

## What is not

- **The code.** The theorems are about the definitions in these files. `bridge/compare.py` holds the Python, JavaScript and Rust
  code against those definitions on random inputs, and `tools/check_all.sh` runs it. That is sampling, not proof: change a
  formula in the code and it fails, but only the Lean file says what the new formula conserves.
- **Rounding.** Real and complex numbers here are exact.
- **The fast transforms.** `dft` is the sum. That radix 2, radix 4 and Bluestein compute it is only tested.
- **The continuum.** `evolve1d_error` compares with the exact evolution of the grid, not with the Schrödinger equation on a line.
- **2D and masked error bounds.** `strang_error` covers any two bounded generators whose exponentials, and that of their sum, never lengthen a vector, but only the 1D loop without a mask is tied
  to it, and the vector potential's inner splitting has no bound yet.

The error bound shows the order for certain, and is a useful number only for smooth potentials or coarse grids: it is about
7 to 16 times the worst case on small 1D examples, and says nothing for the tunnelling demo's wall (bound 23, true error 0.002).

## What turned up

No mistake in the algorithms read here. One note: the comment on `TUNNEL` in `demos/sim.js` sets the limit on `dt` from `k_x`
alone. That is right for a straight wall, which does not touch `k_y`. A pillar couples both, and `no_step_resonance` then asks
for `dt` below 0.01357, just under the 0.014 in use. Running the demo's own code at 0.014, with the default pillar and with a high
wide one, less than one part in ten million of the wave ends up at the spurious energies, so nothing on the page is wrong.

## Ranking

By what a proof buys: easy to get wrong, hard to see in a picture, shared by many demos.

| | Algorithm | Shared by | Why there |
|---|---|---|---|
| 1 | Split step, 1D and 2D: merged loop, mask, gauge | tunnelling, both slit demos, sandbox, bowling, golf, catch, Bloch oscillations | a wrong half step or gauge still looks like a wave. **Done**, but for the last item above |
| 2 | Momentum axis and bin order | the same, and every momentum picture | off by one bin or by 1% is invisible. **Done** |
| 3 | Time-step choice | the same | a resonance is faint and passes for diffraction. **Criterion done** |
| 4 | Path-integral cut-off | one demo | the error falls so slowly that it is easy to quote too small. **Done** |
| 5 | Lowest states of a tridiagonal matrix: Sturm count, bisection | `solve1d`, the lattice | a skipped level looks like a correct list |
| 6 | Finite-well brackets hold exactly one root each | `wells` | the same |
| 7 | Three-point stencil and Numerov error | `solve1d` | the error has a closed form for the infinite well |
| 8 | Transfer matrix: `R + T = 1`, `t` from `det M = 1` | the scattering curves | `R` is computed on its own, so tests would see it |
| 9 | Shor: the first good convergent is the order | one demo | exact integers, checked against brute force |
| 10 | Fast transforms | every grid | widely shared, but a mistake breaks every picture and test at once |
| 11 | Closed forms: hydrogen, spin, Bell, eraser, ghost, ions, Zeno, condensate | one or two each | held against high-precision values or a second route in the tests; the general ones are proved in `physlib_*`, see below |

[`physlib_QuantumMechanics`](https://github.com/TonyXTYan/physlib_QuantumMechanics) and
[`physlib_QuantumOptics`](https://github.com/TonyXTYan/physlib_QuantumOptics) prove many of the closed forms, among them the wells, barriers, Rabi
oscillations, Bragg pulses, Bell's inequality and two photons at a mirror. [`docs/proofs.md`](../docs/proofs.md) links each to the formula it
covers, and none is repeated here. They have no grids, transforms or time steppers.

## Checking

With [elan](https://github.com/leanprover/elan), which fetches the pinned Lean by itself, in this folder:

```sh
lake exe cache get                        # Mathlib, already built; without it the build takes most of an hour
lake build
lake env lean scripts/CheckAxioms.lean    # fails on `sorry` or any axiom beyond Lean's three standard ones
```

[`lean.yml`](../.github/workflows/lean.yml) runs these on GitHub when something in this folder changes.

Without Lean, from the top of the repository:

```sh
python3 lean/bridge/compare.py            # the code against the formulas; needs NumPy and Node
python3 lean/bridge/leading_term.py       # the error's first term is -[A,[A,B]]/24 - [B,[A,B]]/12; needs SymPy
```

`bridge/model.py` is the Lean definitions written out in NumPy by hand. If a definition changes in one, change it in the other.
