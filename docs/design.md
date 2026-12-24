# QMKit design (v0)

Status: the design of 17 December 2026, brought up to date as parts are built. Section 10 says what exists. The API as built is in
[`spec/api.md`](../spec/api.md), which wins wherever the two differ.

QMKit is a shared quantum mechanics core: wavefunctions on grids, their evolution, and the closed forms an introductory course needs. Two uses shaped it: matter-wave simulations such as [`halo_simulations`](https://github.com/TonyXTYan/halo_simulations), and interactive teaching pages. Anything inferred rather than read or measured is marked *(inferred)*.

**Runtime decision:** build two tracks side by side, a Python track and a Rust track, behind one API and one set of tests, and pick which to continue once enough content exists to compare them (section 3).

## 1. What the two uses need

### Halo simulations

- **State:** one particle on a 2D $(x, z)$ grid up to $1501^2$, or two particles (He-3, He-4) on a 4D grid $\psi(x_3, z_3, x_4, z_4)$ at $121^4 \approx 2.1\times10^8$ points, which is 3.4 GB in complex128 per array.
- **Evolution:** Strang split-step Fourier. Half step in position (a Bragg lattice $\cos(2\mathbf k\cdot\mathbf r)$ per particle with a Gaussian time envelope, plus a smoothed contact pair potential of radius $a_{34}$), full kinetic step in momentum, half step in position. FFTs through pyFFTW with threads, phase loops through Numba `prange`.
- **Units:** µm, ms and atomic mass units, so $\hbar = 63.5078$ u·µm²/ms. The Bragg depth comes from beam intensity, saturation intensity, linewidth and detuning through the two-photon Rabi frequency.
- **Analysis:** single-particle marginals, momentum-space pair correlations $g^{(2)}$ in halo regions, the correlator $E = (N_{++} + N_{--} - N_{+-} - N_{-+})/\sum N$, CHSH-style sums over four settings, and scans to find the $\pi$-pulse duration.
- **What a shared core would improve:** grids and constants passed in rather than global, one implementation in place of a copy per notebook, transforms that carry their own measure, and fewer copies of the 4D arrays in memory.

### Teaching pages

A teaching page is static, with no server, and draws its own widgets. The first ones need these computations, all 1D and small:

- infinite well eigenstates and energies on $0 < x < L$, with a shooting-method view
- finite well bound states (even and odd roots against $\gamma_0$), barrier and well $T(E)$ and $R(E)$ with $R + T = 1$
- free Gaussian packet: closed form, spreading $\sigma(t)$, $`\Delta x\,\Delta k`$
- Fourier series becoming the transform, for a box and a Gaussian
- moments of a $|\Psi|^2$: norm, $\langle x\rangle$, $\sigma$; overlap integrals for orthogonality
- superpositions $c_n e^{-iE_nt/\hbar}$: $\langle x\rangle(t)$, $\langle E\rangle$, $\Delta E$, beating
- a packet hitting a well or barrier, which needs a 1D time-dependent solver

### What they share

Teaching needs closed forms and 1D numerics in a browser; the simulations need large N-D arrays, threaded FFTs and room to grow onto a GPU. What they share is the physics definitions: grids and their momentum axes, transform conventions, units, split-step, wells and packets. The core earns its keep by making those definitions identical and tested.

## 2. Repository layout

```
QMKit/
  docs/design.md          this file
  docs/*.md               the documentation, published with spec/ at tonyxtyan.github.io/QMKit/docs/
  spec/                   the API and conventions: names, arguments, units
  oracle/                 reference values, shared by every implementation
    generate.py           mpmath, high precision; writes oracle.csv
    oracle.csv
  python/                 Python track: package `qmkit`
  js/                     Python track's browser half: qmkit.js, zero dependencies
  rust/                   Rust track
    qmkit-core/           the physics
    qmkit-wasm/           browser binding, same JS API as js/qmkit.js
    qmkit-stepper/        one 2D stepper that keeps its wave, for the demos and the benchmark page
    qmkit-rows/           the passes of js/fluid.js, for the quantum fluid
    qmkit-py/             PyO3 binding, module `qmkit_rs`
  julia/                  the same API as a Julia package, held to the same oracle
  wolfram/                the same API as a Wolfram Language paclet, held to the same oracle
  demos/                  the demo gallery, on js/qmkit.js
  dist/                   the library and the demos as plain scripts
  examples/texcast/       demos on TeXCast slides
  tests/                  one Python suite and one JS suite, each run against both tracks
  tools/check_all.sh      runs every check, or the parts named
  notation/               planned: symbol sets for the notation switcher (section 6)
```

## 3. Two tracks, one contract

**Python track.** `qmkit` holds everything in Python on NumPy (later pyFFTW and Numba, where they help). Its browser half, `js/qmkit.js`, is one hand-written ES module with the same API.

**Rust track.** `qmkit-core` implements the same API in Rust (rustfft, and later rayon where it helps), following the SRKit pattern: one source compiled to WebAssembly for the browser and bound to Python through PyO3.

**What keeps them comparable:**

- One API spec in `spec/`, with the same names in Python, JavaScript and Rust.
- One oracle: every implementation must reproduce `oracle/oracle.csv`.
- One Python test suite, parametrised over `qmkit` and `qmkit_rs`, and one JS suite, parametrised over `qmkit.js` and the wasm build.
- One rule: a feature counts as done only when both tracks pass its tests.

**How to compare** once the vertical slice in section 10 exists on both tracks:

| Question | Measure |
|---|---|
| Halo speed | steps per second and peak memory for a $1501^2$ one-particle Bragg run and a $64^4$ two-particle run, on the same Mac |
| Writing new physics | time and lines to add a new potential, from Python |
| Browser cost | bundle size, time to first frame and frame time for the packet-on-a-barrier widget on a phone |
| Upkeep | lines of code per track, and how often a change in one track forces work in the other |
| GPU room | whether the track can reach a GPU array backend (JAX, CuPy or MLX) |

**Expected trade-offs**, to be confirmed or overturned by those measurements:

- The Python track keeps custom potentials as plain Python, and through an `xp` array namespace it can try JAX, CuPy or MLX later. MLX has FFTs on Apple GPUs, and a $121^4$ complex64 state (1.7 GB) fits in unified memory *(inferred, not tested)*. JAX would also make pulse parameters differentiable, which could replace $\pi$-pulse scans with optimisation. The cost is two implementations of the 1D kernel.
- The Rust track gives one source and bit-identical native and wasm results. The cost is that potentials have to be written in Rust or passed in as arrays (a 4D pair potential is another 1.7 to 3.4 GB), and there is no GPU route.
- Pyodide is ruled out for the browser on either track: a 10 MB-plus download and a slow start on a phone.

## 4. Scope of v0

This is the plan. What is built so far, and what was added for the demos ahead of it, is in section 10.

**In:**

- `units`: unit systems as objects. Lab atoms (µm, ms, u), SI, eV-nm for electrons ($\hbar c = 197.327$ eV·nm) and dimensionless ($\hbar = m = 1$).
- `Grid`: uniform periodic N-D grids built correctly once (see section 8), with matching momentum axes, cell measures and unitary, measure-aware transforms, so $`\int|\phi(p)|^2\,dp = 1`$ holds with no correction factor.
- `System` and `State`: particles with masses, each on its own spatial grid. The state is the tensor-product grid with axes labelled by particle. Norm, marginals, moments and overlaps.
- `potentials`: per-particle external terms (Bragg lattice with a pulse envelope and the Rabi-to-depth conversion, wells, barriers, harmonic) and pair terms (smoothed contact).
- `propagate`: Strang split-step, in place, with separable kinetic phases built from 1D factors, so no N-D exponential is ever formed for the kinetic step.
- `analysis`: region masks in momentum space, pair counts, the correlator $E$ and CHSH sums.
- `analytic` (1D, in every implementation): infinite and finite wells, harmonic oscillator, step and barrier scattering, free Gaussian packets, Fourier pairs, superpositions with $\langle E\rangle$ and $\Delta E$, a shooting or Numerov solver, and a finite-difference eigen-solver.
- `io`: checkpoints as compressed `.npz` or HDF5, with the grid and parameters stored alongside the array.

**Out, with a note on where each would go:**

- Spin, angular momentum and hydrogen: planned for v1. The demos have since brought in hydrogen, a driven qubit and large spins.
- Mean-field GPE: v1. The propagator accepts a potential that depends on $\psi$, so a nonlinear term is a new potential, not a redesign. In one dimension it is in since 2026-12-24, with its ground state; in two and three it is still to come.
- Large finite-dimensional and open systems: QuTiP covers these, so QMKit doesn't rebuild them. Small ones are in since 2026-12-23, because a page has to work them out while someone watches, without Python: up to about 60 states for density matrices and about 200 for pure states. Couplings of a pure state may change in time; loss has fixed couplings and rates.
- Plotting, movies and widgets: these stay in the consumers. The core returns arrays.
- Helium-experiment specifics (He-3/He-4 parameters, pulse sequences, CHSH setting choices, figures) stay in `halo_simulations`, which could become a thin layer of notebooks and scripts on QMKit.
- QFTKit: out. To avoid blocking it, keep `Grid`, `units` and the transform conventions free of single-particle assumptions, so a field on a lattice can reuse them.

## 5. API sketch

A sketch from before anything was built, kept for the N-D part, which is still to come. For what can be called today see [`spec/api.md`](../spec/api.md).

Python (identical for `qmkit` and `qmkit_rs`):

```python
import qmkit as qm

u = qm.units.LAB_ATOM                       # µm, ms, u; u.hbar == 63.5078
g = qm.Grid.periodic(n=(121, 121), length=(60.0, 60.0))   # one particle's (x, z)
he3 = qm.Particle("He3", mass=3.016, grid=g)
he4 = qm.Particle("He4", mass=4.003, grid=g)
sys = qm.System([he3, he4], units=u)        # state lives on g ⊗ g, 4D

psi = qm.states.pair_shell(sys, radius=20, width=1.7, momentum=p0)   # or a product of packets

H = qm.Hamiltonian(sys,
    external=[qm.pot.Bragg(k=(0, kz), depth=VR,
                           envelope=qm.pulse.Gaussian(mid=t0, width=tau), on=he4)],
    pair=[qm.pot.SmoothContact(he3, he4, radius=a34, strength=s34)])

step = qm.SplitStep(H, dt=1e-4, dtype="complex64")
for t, psi in step.run(psi, t0=0.0, t1=0.5, every=40):
    ...

phi = psi.momentum()                        # unitary, measure-aware
N = qm.analysis.pair_counts(phi, regions=qm.analysis.halves(axis="x"))
E = qm.analysis.correlator(N)
```

JavaScript (identical for `qmkit.js` and the wasm build), as built:

```js
import * as qm from "./qmkit.js";
const well = qm.wells.infinite({ L: 1, m: 1 });         // 0 < x < L
well.energy(3); well.psi(3, x);
qm.wells.finite({ V0, a, m }).boundStates();           // [{E, parity}]
qm.scatter.barrier({ V0, a, m }).T(E);
qm.packets.freeGaussian({ sigma0, k0, m }).sigma(t);
qm.superpose({ basis: well, coeffs: [c1, c2] }).meanEnergy;
qm.solve1d.eigen({ V, grid, m, count: 5 });
qm.evolve1d.splitStep({ grid, V, dt, m }).step(psi, 100);
```

Geometry is always explicit: a well is built from its left edge and width, never from a textbook convention. That is what lets the notation layer stay outside the physics.

## 6. Notation switcher

The switcher has two different jobs, and they belong in two places.

- **Symbol swaps** ($x$ or $z$, $L$ or $a$, $\sigma$ or $\Delta$, $\phi(k)$ or $`\tilde\psi(p)`$) are presentation. QMKit will ship them as data in `notation/`: one file of canonical macro names (`\pos`, `\wid` and so on) and one file per textbook set, compiled to a KaTeX macro map and to plain strings for plot axes and readouts. Widgets then label axes with the same names the equations use.
- **Convention changes** (a well on $-L/2$ to $L/2$ instead of 0 to $L$, $h$ against $\hbar$, where the $2\pi$ sits in the transform) change the functions themselves. Each set maps its convention to explicit core parameters, such as a shifted origin, and the core never knows which book is active.

The switching mechanism lives with the pages (TeXCast or a teaching site), because it is generic; QMKit holds only the QM symbol data.

## 7. Testing

- **Oracle:** high-precision golden values covering well energies, finite-well roots for a set of $\gamma_0$, $T(E)$ and $R(E)$, Gaussian $\sigma(t)$, oscillator levels and Fourier pairs.
- **Properties** (Hypothesis in Python, run against both tracks):
  - norm conserved to round-off for real potentials
  - forward then backward evolution returns the start state
  - Parseval and transform round trips
  - a moving Gaussian matches its closed form
  - energy conserved for time-independent $H$
  - Strang second order: halving $dt$ cuts the error by 4
- **Physics checks**, planned with the lattice pulses: in the deep Bragg regime, a $\pi$ pulse transfers nearly all population at the predicted two-photon Rabi frequency, and a scattering run conserves total momentum.
- **Regression:** a $32^4$ two-particle run kept as a golden result, compared against the existing notebook code. Planned, with step 3.
- **Cross-track:** the Python and Rust tracks agree with each other to a stated tolerance on every oracle row and on the regression run.
- **CI:** GitHub Actions runs `tools/check_all.sh` on every pull request and on `main`, all but the Wolfram paclet's own tests, which need a licence. The Lean proofs are checked when they change. The site is built and published by a workflow of its own, which does not wait for the tests.

## 8. Grids, built once

A periodic grid of $n$ points has spacing $dx = \text{length}/n$, and the FFT's momenta are spaced $2\pi\hbar/(n\cdot dx)$, with zero among them. Writing the momentum axis as `linspace(−πħ/dx, πħ/dx, n)` is an easy slip: it stretches the axis by $n/(n-1)$, and with it the kinetic phase by twice that share. It is also easy to leave the measure $dp$ out of the transform and make up for it with a factor of one's own. `Grid` builds both axes and both measures together, so neither can happen.

## 9. Licence

MIT ([`LICENSE`](../LICENSE)), for the code, the text and the figures, as in SRKit.

## 10. Order of work

1. `spec/`, units, Grid and transforms, the 1D analytic toolkit and the oracle, in both tracks, with the shared tests.
2. System, Hamiltonian and split-step in both tracks. Reproduce a one-particle Bragg $\pi$-pulse scan on a small grid.
3. The $32^4$ two-particle regression, then move one real halo notebook onto QMKit, once per track.
4. One teaching widget (a packet hitting a barrier) on `qmkit.js` and on the wasm build.
5. Run the comparison in section 3 and decide which track continues.
6. The notation data files.

Status, 2026-12-17: step 1 is built, narrowed to the teaching toolkit (section 1, plus the harmonic oscillator). It has the NATURAL, SI and eV–nm–fs units, the 1D Grid, wells, scattering,
packets, superpositions, `solve1d` and a 1D split-step, on both tracks, against one oracle. The lab-atom units, the
N-D grid, `System`, `Hamiltonian` and the simulation side are left for step 2.

Status, 2026-12-22: one particle on a periodic 2D grid (`Grid2D`, `evolve2d`) is built ahead of step 2, on both tracks,
for the demo gallery in `demos/`. It keeps the array layout of the planned N-D grid, $x$ first. Five more demos followed the
same day, and with them, on both tracks: a vector potential in `evolve2d`, and `phase_space`, `hydrogen`, `qubit` and `bell`. The
quantum eraser and ghost imaging followed, with `eraser` and `ghost`, then `paths`, `hom`, `frames`, `lattice` and `zeno`, then `grover`,
`shor` and `ions`, and `hbt`, `spin`, `condensate` and `teleport`: twenty-nine demos in all, six of them to play with.
Still step 2: `System`, `Hamiltonian` and more than two dimensions.

Status, 2026-12-23: `bragg`, pulses of an optical lattice in momentum space with every order kept, is built on both tracks for the first
tool among the demos, a Bragg pulse calculator. It is new code, not the N-D split-step of step 2. The second tool puts two resonances in one
pulse, for which `bragg.pulse` took `tones` and two more shapes.

The same day `solve2d` joined for the eigenstate sandbox: eigenstates in any potential between walls of any shape on a `Grid2D`, in every implementation.

And small systems held in a matrix, in every implementation: `matrix` (eigenvalues of a Hermitian matrix, evolution), `density` (partial trace, purity, entropy),
`lindblad` (loss, steady states, single runs), `fock` (number states, coherent light, beam splitters, fermion modes) and `cavity` (Jaynes–Cummings). 

On 2026-12-24 three more followed, in every implementation: the one-dimensional Gross–Pitaevskii equation (`solve1d.condensate` for the state of least energy, `g` in
`evolve1d.split_step`), several coupled levels (`levels.evolve` under a matrix that changes in time, `levels.follow` along a parameter, `spin.matrices`, and
`evolve1d.coupled` for levels that move) and bosons on a few lattice sites (`hubbard`). The condensate is found by conjugate gradients on the unit sphere and not in
imaginary time, whose last digits are slow to come and depend on the step.

The same day, what goes around a formula, in every implementation: `units` got atomic, cold-atom, recoil and $\hbar = c = 1$ units and a converter, `uncertainty` carries errors through any
calculation, and `conventions` translates what textbooks choose differently (section 6's second job; the symbol sets are still to come). No formula and no default changed. The Rust core cannot call
back to its host, so there `uncertainty` says where to ask the function and what the answers mean, and the host asks. `units` knows no particles, so a field theory can use it: charges and fields are left
out, since there units differ by where the $4\pi$ goes.

Measurement and feedback came last that day: `lindblad.monitor`, one step of any small system whose jumps are watched, with its record and with drives that can answer it, and `feedback.oscillator`,
the formulas for a watched oscillator with its filter, its best force and the energy that is left. The step is made of three maps that each keep a density matrix positive, because Euler's rule and
its relatives do not. It takes the noise from the caller, so every implementation gives the same run. Left out: photon counting with a strong reference beam and `trajectory` with a control, delays, a filter
with many modes, and a watched field on a grid. A condensate in one classical wave with noise added is a model with choices in it, so it stays in a demo (`demos/calm-condensate.js`), which says what it leaves out.

## 11. Open decisions

1. GPU: NumPy, FFTW and Numba only for v0, or try JAX or MLX early on the Python track.
2. Where the notation-switching mechanism lives: TeXCast or the teaching pages.
3. What, if anything, of the helium-experiment code moves from `halo_simulations` into QMKit.
4. Package names on PyPI, npm and crates.io (not checked; nothing is published yet).
