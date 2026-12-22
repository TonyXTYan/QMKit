# QMKit design (v0)

Status: design of record as of 17 December 2026. No code yet.

QMKit is a shared quantum mechanics core: wavefunctions on grids, their evolution, and the closed forms an introductory course needs. It has two consumers today, the helium halo simulations ([`halo_simulations`](https://github.com/TonyXTYan/halo_simulations)) and an interactive QM course, and this design is built from what each one actually does. Anything inferred rather than read in those codebases is marked *(inferred)*.

**Runtime decision:** build two tracks side by side, a Python track and a Rust track, behind one API and one set of tests, and pick which to continue once enough content exists to compare them (section 3).

## 1. What the two consumers need

### Halo simulations

- **State:** one particle on a 2D (x, z) grid up to 1501², or two particles (He-3, He-4) on a 4D grid ψ(x₃, z₃, x₄, z₄) at 121⁴ ≈ 2.1×10⁸ points, which is 3.4 GB in complex128 per array.
- **Evolution:** Strang split-step Fourier. Half step in position (a Bragg lattice cos(2k·r) per particle with a Gaussian time envelope, plus a smoothed contact pair potential of radius a₃₄), full kinetic step in momentum, half step in position. FFTs through pyFFTW with threads, phase loops through Numba `prange`.
- **Units:** µm, ms and atomic mass units, so ħ = 63.5078 u·µm²/ms. The Bragg depth comes from beam intensity, saturation intensity, linewidth and detuning through the two-photon Rabi frequency.
- **Analysis:** single-particle marginals, momentum-space pair correlations g⁽²⁾ in halo regions, the correlator E = (N₊₊ + N₋₋ − N₊₋ − N₋₊)/ΣN, CHSH-style sums over four settings, and scans to find the π-pulse duration.
- **What hurts now:** grid constants live as globals and default arguments, every change is a new copy of a notebook, the momentum transform needs an ad hoc normalisation factor (`swnf`), and memory multiplies with threads because each step holds several 4D copies.

### Interactive course

The course is a static page with no server, KaTeX for maths and widgets drawn in SVG. Its first six weeks ask for these computations, all 1D and small:

- infinite well eigenstates and energies on 0 < x < L, with a shooting-method view
- finite well bound states (even and odd roots against γ₀), barrier and well T(E) and R(E) with R + T = 1
- free Gaussian packet: closed form, spreading σ(t), ΔxΔk
- Fourier series becoming the transform, for a box and a Gaussian
- moments of a drawn |Ψ|²: norm, ⟨x⟩, σ; overlap integrals for orthogonality
- superpositions cₙ e^(−iEₙt/ħ): ⟨x⟩(t), ⟨E⟩, ΔE, beating
- a packet hitting a well or barrier, which needs a 1D time-dependent solver

Photoelectric and statistics widgets are page-level arithmetic and stay out of the core.

### What they share

The course needs closed forms and 1D numerics in a browser; the halo work needs large N-D arrays, threaded FFTs and room to grow onto a GPU. What they share is the physics definitions: grids and their momentum axes, transform conventions, units, split-step, wells and packets. The core earns its keep by making those definitions identical and tested.

## 2. Repository layout

```
QMKit/
  docs/design.md          this file
  oracle/                 golden values, shared by every implementation
    generate.py           mpmath, high precision; writes oracle.csv
    oracle.csv
  spec/                   the API: names, arguments, units, conventions (prose + type stubs)
  python/                 Python track: package `qmkit`
  js/                     Python track's browser half: qmkit.js, zero dependencies
  rust/                   Rust track: Cargo workspace
    qmkit-core/           no_std where practical
    qmkit-wasm/           browser binding, same JS API as js/qmkit.js
    qmkit-py/             PyO3 binding, module `qmkit_rs`
  notation/               symbol sets for the notation switcher (section 6)
  tests/                  one Python suite and one JS suite, each run against both tracks
  tools/check_all.sh      runs everything locally
```

## 3. Two tracks, one contract

**Python track.** `qmkit` holds everything in Python on NumPy (pyFFTW and Numba where they help): N-D grids, N-particle systems, split-step, potentials, analysis and the 1D analytic toolkit. Its browser half, `js/qmkit.js`, is one small hand-written ES module with the 1D analytic toolkit, a 1D grid, a 1D split-step and a 1D eigen-solver.

**Rust track.** `qmkit-core` implements the same API in Rust (ndarray, rustfft, rayon), following the SRKit pattern: one source compiled to WebAssembly for the browser and bound to Python through PyO3.

**What keeps them comparable:**

- One API spec in `spec/`, with the same names in Python, JavaScript and Rust.
- One oracle: every implementation must reproduce `oracle/oracle.csv`.
- One Python test suite, parametrised over `qmkit` and `qmkit_rs`, and one JS suite, parametrised over `qmkit.js` and the wasm build.
- One rule: a feature counts as done only when both tracks pass its tests.

**How to compare** once the vertical slice in section 10 exists on both tracks:

| Question | Measure |
|---|---|
| Halo speed | steps per second and peak memory for a 1501² one-particle Bragg run and a 64⁴ two-particle run, on the same Mac |
| Writing new physics | time and lines to add a new potential, from Python |
| Browser cost | bundle size, time to first frame and frame time for the packet-on-a-barrier widget on a phone |
| Upkeep | lines of code per track, and how often a change in one track forces work in the other |
| GPU room | whether the track can reach a GPU array backend (JAX, CuPy or MLX) |

**Expected trade-offs**, to be confirmed or overturned by those measurements:

- The Python track keeps custom potentials as plain Python, and through an `xp` array namespace it can try JAX, CuPy or MLX later. MLX has FFTs on Apple GPUs, and a 121⁴ complex64 state (1.7 GB) fits in unified memory *(inferred, not tested)*. JAX would also make pulse parameters differentiable, which could replace π-pulse scans with optimisation. The cost is two implementations of the 1D kernel.
- The Rust track gives one source and bit-identical native and wasm results. The cost is that potentials have to be written in Rust or passed in as arrays (a 4D pair potential is another 1.7 to 3.4 GB), and there is no GPU route.
- Pyodide is ruled out for the browser on either track: a 10 MB-plus download and a slow start on a phone.

## 4. Scope of v0

**In:**

- `units`: unit systems as objects. Lab atoms (µm, ms, u), SI, eV-nm for electrons (ħc = 197.327 eV·nm) and dimensionless (ħ = m = 1).
- `Grid`: uniform periodic N-D grids built correctly once (see section 8), with matching momentum axes, cell measures and unitary, measure-aware transforms, so ∫|φ(p)|²dp = 1 holds with no correction factor.
- `System` and `State`: particles with masses, each on its own spatial grid. The state is the tensor-product grid with axes labelled by particle. Norm, marginals, moments and overlaps.
- `potentials`: per-particle external terms (Bragg lattice with a pulse envelope and the Rabi-to-depth conversion, wells, barriers, harmonic) and pair terms (smoothed contact).
- `propagate`: Strang split-step, in place, with separable kinetic phases built from 1D factors, so no N-D exponential is ever formed for the kinetic step.
- `analysis`: region masks in momentum space, pair counts, the correlator E and CHSH sums.
- `analytic` (1D, in every implementation): infinite and finite wells, harmonic oscillator, step and barrier scattering, free Gaussian packets, Fourier pairs, superpositions with ⟨E⟩ and ΔE, a shooting or Numerov solver, and a finite-difference eigen-solver.
- `io`: checkpoints as compressed `.npz` or HDF5, with the grid and parameters stored alongside the array.

**Out, with a note on where each would go:**

- Spin, angular momentum and hydrogen: v1, alongside the course's later weeks.
- Mean-field GPE: v1. The propagator accepts a potential that depends on ψ, so a nonlinear term is a new potential, not a redesign.
- Finite-dimensional and open systems: QuTiP covers these, so QMKit doesn't rebuild them.
- Plotting, movies and widgets: these stay in the consumers. The core returns arrays.
- Helium-experiment specifics (He-3/He-4 parameters, pulse sequences, CHSH setting choices, figures) stay in `halo_simulations`, which becomes a thin layer of notebooks and scripts on QMKit.
- QFTKit: out. To avoid blocking it, keep `Grid`, `units` and the transform conventions free of single-particle assumptions, so a field on a lattice can reuse them.

## 5. API sketch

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

phi = psi.momentum()                        # unitary, measure-aware; no swnf
N = qm.analysis.pair_counts(phi, regions=qm.analysis.halves(axis="x"))
E = qm.analysis.correlator(N)
```

JavaScript (identical for `qmkit.js` and the wasm build):

```js
import * as qm from "./qmkit.js";
const well = qm.wells.infinite({ L: 1, m: 1 });         // 0 < x < L
well.energy(3); well.psi(3, x);
qm.wells.finite({ V0, a, m }).boundStates();           // [{E, parity}]
qm.scatter.barrier({ V0, a, m }).T(E);
qm.packets.freeGaussian({ sigma0, k0, m }).sigma(t);
qm.superpose(well, [c1, c2]).meanEnergy();
qm.solve1d.eigen({ V, grid, m, count: 5 });
qm.evolve1d.splitStep({ psi, V, grid, m, dt });
```

Geometry is always explicit: a well is built from its left edge and width, never from a textbook convention. That is what lets the notation layer stay outside the physics.

## 6. Notation switcher

The switcher has two different jobs, and they belong in two places.

- **Symbol swaps** (x or z, L or a, σ or Δ, φ(k) or ψ̃(p)) are presentation. QMKit ships them as data in `notation/`: one file of canonical macro names (`\pos`, `\wid` and so on) and one file per textbook set, compiled to a KaTeX macro map and to plain strings for plot axes and readouts. Widgets then label axes with the same names the equations use.
- **Convention changes** (a well on −L/2 to L/2 instead of 0 to L, h against ħ, where the 2π sits in the transform) change the functions themselves. Each set maps its convention to explicit core parameters, such as a shifted origin, and the core never knows which book is active.

The switching mechanism lives with the pages (TeXCast or the course), because it is generic; QMKit holds only the QM symbol data.

## 7. Testing

- **Oracle:** high-precision golden values covering well energies, finite-well roots for a set of γ₀, T(E) and R(E), Gaussian σ(t), oscillator levels and Fourier pairs.
- **Properties** (Hypothesis in Python, proptest in Rust):
  - norm conserved to round-off for real potentials
  - forward then backward evolution returns the start state
  - Parseval and transform round trips
  - a moving Gaussian matches its closed form
  - energy conserved for time-independent H
  - Strang second order: halving dt cuts the error by 4
- **Physics checks:** in the deep Bragg regime, a π pulse transfers nearly all population at the predicted two-photon Rabi frequency, and a scattering run conserves total momentum.
- **Regression:** a 32⁴ two-particle run kept as a golden result, compared against the current notebook code once the grid fix in section 8 is accounted for.
- **Cross-track:** the Python and Rust tracks agree with each other to a stated tolerance on every oracle row and on the regression run.
- **CI:** none while the repository is private. `tools/check_all.sh` runs everything locally, as in SRKit.

## 8. Notes from the current halo code

- **The momentum axis is slightly too wide** *(found by reading the code; the axis values were checked in NumPy, the simulations were not run)*. The grid is `linspace(−xmax, xmax, nx)` with dx = 2·xmax/(nx−1), but the momentum axis is `linspace(−πħ/dx, πħ/dx, nx)`. The FFT's true momenta are spaced 2πħ/(nx·dx), so the labels are too large by nx/(nx−1): 0.83% on the 121-point two-particle grid and 0.07% on the 1501-point grid. The kinetic step uses those labels, so the free phase runs about 1.7% fast on the 121 grid. That shifts the Bragg resonance and the π-pulse time, and stretches momentum-space plots by 0.8%. The `swnf` factor exists because the transform doesn't carry the dp measure. A measure-aware `Grid` removes both.
- **Integer masses:** the code uses m₃ = 3 and m₄ = 4 rather than 3.016 and 4.003, which is 0.5% on He-3. This is probably a deliberate simplification.

## 9. Licence

Undecided while the repository is private. Options: MIT (matches SRKit), BSD-3-Clause (the scientific Python norm) or dual MIT/Apache-2.0 (the Rust norm, adds a patent grant). Course text and figures would take a content licence such as CC BY, separately from the code.

## 10. Order of work

1. `spec/`, units, Grid and transforms, the 1D analytic toolkit and the oracle, in both tracks, with the shared tests.
2. System, Hamiltonian and split-step in both tracks. Reproduce a one-particle Bragg π-pulse scan on a small grid.
3. The 32⁴ two-particle regression, then move one real halo notebook onto QMKit, once per track.
4. One course widget (a packet hitting a barrier) on `qmkit.js` and on the wasm build.
5. Run the comparison in section 3 and decide which track continues.
6. The notation data files.

Status, 2026-12-17: step 1 is built on branch `step1-teaching`, narrowed to what the course needs (weeks 1–6, plus the
harmonic oscillator from section 9). It has the NATURAL, SI and eV–nm–fs units, the 1D Grid, wells, scattering,
packets, superpositions, `solve1d` and a 1D split-step, on both tracks, against one oracle. The lab-atom units, the
N-D grid, `System`, `Hamiltonian` and anything from `halo_simulations` are left for step 2.

Status, 2026-12-22: one particle on a periodic 2D grid (`Grid2D`, `evolve2d`) is built ahead of step 2, on both tracks,
for the demo gallery in `demos/`. It keeps the array layout of the planned N-D grid, x first. Five more demos followed the
same day, and with them, on both tracks: a vector potential in `evolve2d`, and `phase_space`, `hydrogen`, `qubit` and `bell`. The
quantum eraser and ghost imaging followed on 2026-12-22, with `eraser` and `ghost` on both tracks.
Still step 2: `System`, `Hamiltonian`, more than two dimensions, and the lab-atom units.

## 11. Open decisions

1. GPU: NumPy, FFTW and Numba only for v0, or try JAX or MLX early on the Python track.
2. Where the notation-switching mechanism lives: TeXCast or the course repository.
3. What, if anything, of the helium-experiment code moves from `halo_simulations` into QMKit.
4. Licence, and when, if ever, to make QMKit public.
5. Package names on PyPI, npm and crates.io (not checked; nothing is published yet).
