# Accuracy and tests

How each result is checked, how close it comes, and what limits it. You can run all of it yourself.

## Three independent checks

**Against numbers worked out another way.** [`oracle/generate.py`](../oracle/generate.py) computes well over a thousand reference values with 18 to 40 digits, using nothing from QMKit: closed forms in high precision, and series, integrals and differential equations where there is none. `qmkit`, `qmkit.js`, `qmkit_rs`, the WebAssembly build, the Julia package and the Wolfram paclet all have to reproduce them. The tolerance stands beside each value in [`oracle.csv`](../oracle/oracle.csv): a relative $10^{-10}$ or better for nine in ten of them, looser for the rest, many of which are Bragg pulses, and never worse than $10^{-6}$.

**Against the laws.** Property tests draw random settings and check what must hold for any: the norm is kept, a step back undoes a step, the transform and its inverse cancel, $T + R = 1$, eigenstates are orthogonal and solve their equation, an eraser's two halves add up to the whole. Where a simulation and a closed form describe the same thing, they are compared: a free packet, transmission through a wall, cyclotron motion, the Aharonov–Bohm phase.

**Against each other.** The Python and the Rust track share no code, so the tests give both the same input and compare the output directly. They agree to ten digits or better, and the states of `solve1d.eigen` and `solve2d.eigen`, which the two find in different ways, to seven.

## What limits a result

| | Limited by |
|---|---|
| Closed forms | round-off, a few parts in $10^{15}$ for most |
| `evolve1d`, `evolve2d` | the time step, as $dt^2$, and the grid. Smooth potentials converge exponentially in $dx$, walls made with `coverage` faster than $dx^2$. See [Choosing the step](evolution.md#choosing-the-step) |
| `solve1d.eigen` | the stencil, as $dx^2$. Where $V$ jumps it is $dx$, unless the jump is halfway between two points or the point at it has the mean of both sides. How far off a level and its state can be is [proved in Lean](proofs.md#energy-levels-on-a-grid), in every implementation. The search for the stencil's levels adds only rounding, about $10^{-16}$ of the range that they can lie in, or of the level itself where that is larger, and leaves none out: [proved in Lean](../lean/README.md) for JavaScript and Rust |
| `solve2d.eigen` | the stencil and the place of the walls, both as $dx^2$; more slowly at a corner that points inwards. See [Walls of any shape](states.md#walls-of-any-shape) |
| `solve1d.shoot` | Numerov's rule. The energies at which `mismatch` is 0 come as $dx^4$ for a smooth potential ([proved in Lean](proofs.md#energy-levels-on-a-grid)), `mismatch` and `psi` themselves as $dx^2$ |
| `lattice` | 25 plane waves for each $k$. Enough for the lowest bands, and less so the higher the band and the deeper the lattice |
| `bragg` | the time step, as $dt^4$. With the default step shares are good to about $10^{-7}$ at order 1 and $10^{-5}$ at order 5 |
| `solve1d.condensate` | the grid, whose error falls faster than any power of $dx$ for a smooth $V$ once $dx$ is well below the healing length. Energies and $\mu$ then to about $10^{-11}$, the state to $10^{-8}$, because the energy is flat at its least |
| `evolve1d` with `g`, `evolve1d.coupled` | the time step, as $dt^2$, like the split step without them |
| `levels.evolve` | each step to $10^{-10}$ of the state. A change that is over before the function is next asked is missed, unless `step` is shorter. The function is asked with the time itself, so let time start near 0 if it changes fast |
| `perturb` | round-off, times how much larger than the energies the numbers in the recursion get. `radius` is [an estimate](perturbation.md#how-far-it-reaches) with an error of its own |
| `levels.follow`, `hubbard` | round-off. Two levels closer than $10^{-9}$ of the largest count as meeting |
| `matrix`, `density`, `lindblad`, `cavity` | round-off. `lindblad.steady` goes on until two different starts agree, and loses digits as the slowest rate falls behind the fastest |
| `lindblad.monitor` | the time step. One step is off by about $dt^3$ on average over the noise if the watched jumps commute, and by $dt^2$ if not; a single run comes nearer to the true one with the same record as $dt$ gets shorter |
| `feedback` | round-off, and for `stepper` too, whatever `dt` is |
| [`js/fluid.js`](quantum-fluid.md) | the grid, which has to resolve a healing length, and the time step, as $dt^2$. With points $dx$ apart a step has to stay below $\pi^2dt/dx^2 + 2\arctan dt = \pi$, or a fluid at rest boils |
| `units`, `conventions` | round-off, and the constants: CODATA 2022 gives $m_e$ and the atomic mass unit to three parts in $10^{10}$, the Bohr radius to two |
| `uncertainty` | the tangent, by as much as `sigma_error` says, or the number of samples. See [When the tangent is not enough](units.md#when-the-tangent-is-not-enough) |
| `fock` | round-off, and the room you give it: `coherent` and `beam_splitter` say what did not fit |
| `condensate` | the model: many atoms, Thomas–Fermi shape, interactions to first order |
| `fermi` | the model: many atoms that do not interact, each place taken as a gas of its own |
| `cooling` | the model: one ground state, and a rule for which light saturates a moving atom. [Against the optical Bloch equations](laser-cooling.md#which-light-saturates-an-atom) the push is off by 1% to 10% of the largest one |
| `shor` | memory and patience: moduli up to 8192 and registers up to 26 qubits |

An agreement with a closed form says that the equation was solved well. Many of the closed forms are also [proved in Lean](proofs.md), which says that the formula is right and not that the code is. Those of `feedback` are derived from the master equation with [SymPy](../tests/symbolic/feedback.py) as well, and there the code itself runs on symbols. Those of the [quantum fluid](quantum-fluid.md) are derived from the Gross–Pitaevskii equation [in the same way](../tests/symbolic/fluid.py), and the code is compared with them in numbers. Whether the equation describes your experiment is another question. Each lab's page says what its model leaves out, and so does the [API](../spec/api.md) for each function.

## How long it takes

[`benchmarks/solver/`](../benchmarks/solver/README.md) times 29 cases in Python, JavaScript, Rust and WebAssembly beside their errors, and has the [results](../benchmarks/solver/RESULTS.md) of two machines. The errors come out the same everywhere, and the times do not.

[`tools/bench.py`](../benchmarks/cross/README.md) times one list of cases in every implementation that your machine has, Julia, Wolfram and Rust by itself among them, and tells what became slower from one run to the next.

The browser has a page of its own. The [CPU and GPU benchmark](https://tonyxtyan.github.io/QMKit/demo/gpu/) times JavaScript, WebAssembly, WebGL 2 and WebGPU on your own device, both in a long run and picture by picture as a lab does. The order can differ between the two, because there handing the wave over can cost more than the steps.

## Errors

A setting outside a function's range is refused with a message that names it: `ValueError` in Python, `RangeError` in JavaScript, `Err` in Rust, `ArgumentError` in Julia, and a message with a `Failure` in the Wolfram Language.

```python
import qmkit as qm

try:
    qm.wells.finite(V0=-5, a=1)
except ValueError as e:
    message = str(e)
message                       # "V0 must be positive, got -5"
```

```julia
import QMKit as qm

message = try
    qm.Wells.finite(V0 = -5, a = 1)
catch e
    e.msg
end
message                       # "V0 must be positive, got -5"
```

```wl
Needs["QMKit`"]

refused = WellsFinite[-5, 1];                 (* a Failure, after a message *)
refused["Message"]                            (* "V0 must be positive, got -5" *)
```

What cannot be refused is a grid that is too coarse or a step that is too long. For those, halve and compare.

## Run the checks

```sh
git clone https://github.com/TonyXTYan/QMKit && cd QMKit
pip install numpy pytest hypothesis maturin sympy
tools/check_all.sh
```

It also needs [rustup](https://rustup.rs) and Node 20.19 or later. `tools/check_all.sh --oracle` works the reference values out again as well, with `mpmath`.

The examples in these pages are part of the checks. Each value in a comment is compared with what the line gives, in Python on both tracks, in JavaScript on both, and in Julia and the Wolfram Language where those are installed. If you find one that is wrong, or a test that ought to exist, [open an issue](https://github.com/TonyXTYan/QMKit/issues).
