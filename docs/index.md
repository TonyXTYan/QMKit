# QMKit documentation

QMKit computes the quantum mechanics of an introductory course and a good way past it: wavefunctions on grids, their evolution in one and two dimensions, the textbook systems in closed form, and the physics behind a gallery of labs that run live in the browser. The same names work in Python, JavaScript, Rust, Julia and the Wolfram Language.

```python
import qmkit as qm

well = qm.wells.infinite(L=1)
state = qm.superpose(well, [1, 1])        # equal parts of the two lowest states

state.mean_energy                         # 12.337
state.mean_x(0)                           # 0.3199
state.mean_x(state.beat_period(1, 2) / 2) # 0.6801  half a beat later, on the other side
```

```js
import * as qm from "./qmkit.js";

const well = qm.wells.infinite({ L: 1 });
const state = qm.superpose({ basis: well, coeffs: [1, 1] });   // equal parts of the two lowest states

state.meanEnergy;                         // 12.337
state.meanX(0);                           // 0.3199
state.meanX(state.beatPeriod(1, 2) / 2);  // 0.6801  half a beat later, on the other side
```

```julia
import QMKit as qm

well = qm.Wells.infinite(L = 1)
state = qm.superpose(well, [1, 1])                  # equal parts of the two lowest states

state.mean_energy                                   # 12.337
qm.mean_x(state, 0)                                 # 0.3199
qm.mean_x(state, qm.beat_period(state, 1, 2) / 2)   # 0.6801  half a beat later, on the other side
```

```wl
Needs["QMKit`"]

well = WellsInfinite[1];
state = Superpose[well, {1, 1}];                    (* equal parts of the two lowest states *)

state["mean_energy"]                                    (* (5 Pi^2)/4 *)
Expand[state["mean_x", 0]]                              (* 1/2 - 16/(9 Pi^2) *)
Expand[state["mean_x", state["beat_period", 1, 2]/2]]   (* 1/2 + 16/(9 Pi^2)  half a beat later, on the other side *)
```

## Where to go

- **To use it for the first time:** [Getting started](start.md) installs it and solves one problem in two ways.
- **To simulate something:** [Grids and transforms](grids.md), then [Evolving a wave](evolution.md). They say what a grid can hold, how large a time step may be, and how to check a result.
- **To find a level or a transmission:** [States and scattering](states.md).
- **To let a system lose energy, be watched, or be part of a larger one:** [Small systems](small-systems.md) holds it in a matrix, and [Counting quanta](quanta.md) does so for light in a cavity and atoms in a lattice.
- **To see why something without a mass goes at the speed of light:** [A quantum field](quantum-field.md) has a ripple, a particle and empty space, in the library and as a lab.
- **To put in measured numbers, or compare with a book:** [Units, errors and conventions](units.md) converts units, carries errors through a calculation, and translates textbook conventions.
- **To see why a formula holds:** the pages on [interference and entanglement](interference.md), [atoms and spins](atoms.md), [quantum information](computing.md) and [measurement and feedback](feedback.md) derive what each module computes, from as little as it takes. [Proofs in Lean](proofs.md) lists the formulas that are proved, and what each proof assumes.
- **To make up a universe:** [Build your own universe](universe.md) goes with the lab, [How a galaxy turns](galaxy.md) with its spinning galaxy, and [Gauge theories by the list](gauge.md) says whether a choice of symmetries and particles can exist, and how its forces change with energy. It is a module of its own, beside the library.
- **To put a lab in your own page, notebook or slides:** [the guide](embed.md) has each way ready to copy, and [Every lab's settings](settings.md) says what each can be told. [Using and writing labs](demos.md) is for changing one or making a new one.
- **To see how one lab works inside:** [a quantum fluid](quantum-fluid.md), [sound in a flat condensate](slab-sound.md), [a quantum field](quantum-field.md), [Fourier flight](fourier-flight.md), [Quantum Courier](stirap-courier.md), the [topological conveyor](topological-conveyor.md), [three ways to decohere](decoherence.md), [three polarisers](polarisers.md), [the EPR argument](epr.md), [photon pairs from a crystal](spdc.md), [laser cooling](laser-cooling.md), [quantum pool](quantum-pool.md) and the [Hofstadter butterfly](hofstadter.md) have a page each. The others say it under their picture, and link to the part of these pages that is closest to them.
- **To look up a name:** the [API](../spec/api.md) lists everything, and [Conventions](../spec/conventions.md) fixes signs, factors and geometry.

## Three habits of the library

**It takes plain numbers.** Every constructor has `m` and `hbar`, both 1 unless you say otherwise, and nothing reads a global setting. Results come out in the units that went in. [Getting started](start.md#units) has an electron in electronvolts and nanometres.

**Geometry is explicit.** The infinite well is $0 < x < L$, the finite well $-a < x < a$, the barrier $0 < x < a$. If your book puts them elsewhere, [`conventions`](units.md#where-the-well-is) translates.

**A grid carries its own measure.** Sums over `x` have `dx` in them and sums over `k` have `dk`, so $\int|\psi|^2dx$ and $\int|\phi|^2dk$ are both 1 and no factor is left for you to remember. [Grids and transforms](grids.md) says where the factors come from.

## What is here, and what is not yet

This is version 0.1.0. What these pages describe is built and tested, but names may still change, and nothing is on PyPI, npm, crates.io or the registries of Julia and Wolfram yet.

| | |
|---|---|
| Built | One particle on a 1D or 2D periodic grid, with a static potential, absorbing edges and, in 2D, a vector potential. Eigenstates in 1D and 2D, and scattering in 1D. In 1D also a [condensate](evolution.md#atoms-that-push-each-other) whose atoms push each other, and a wave on each of [several levels](evolution.md#several-levels-at-once). [Small systems](small-systems.md) held in a matrix, with loss, with fields that change, or [watched and steered](feedback.md): up to about 60 states for a density matrix and 200 for a pure state, and [bosons on a few sites](quanta.md#atoms-on-a-few-sites). A [free field](quantum-field.md) on a line, without interactions. Closed forms for the rest |
| Planned | More than two dimensions, several particles on one grid, time-dependent and pair potentials as objects, and lattice pulses on a grid ([`bragg`](atoms.md) has them between momentum states) |
| Not planned | Larger or more general open systems, which [QuTiP](https://qutip.org) does well, and plotting: functions return arrays |

[Implementations](tracks.md) says how the languages differ.

## For an AI agent

Every page here is also plain Markdown with its LaTeX, at its own address with `.md` in place of the last slash. [`llms.txt`](https://tonyxtyan.github.io/QMKit/llms.txt) lists them all with a line on each. For changing the code, start with [`AGENTS.md`](../AGENTS.md).
