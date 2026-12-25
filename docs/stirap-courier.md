# Quantum Courier: a game of STIRAP

[Quantum Courier](https://tonyxtyan.github.io/QMKit/demo/stirap-courier/) is a lab, and `js/stirap.js` the module under it. The game solves the
equation below and is not an animation of it.
`stirap.evolve()` integrates a three-level Lambda system with real
Gaussian pump and Stokes couplings. Use it without the UI:

```js
import { stirap } from "./js/stirap.js";
const r = stirap.evolve({duration:90, amplitude:1, delay:.2, width:.12});
console.log(r.fidelity, r.maximumIntermediate, r.normError);
```

Positive `delay` puts Stokes before pump; `width` and `delay` are fractions
of the simulation duration. The basis is $|1\rangle, |e\rangle, |3\rangle$, time is $\tau$, all
frequencies are angular per $\tau$, $\hbar = 1$. The Hamiltonian in frequency units is

```math
\begin{pmatrix} 0 & P/2 & 0 \\ P/2 & \Delta & S/2 \\ 0 & S/2 & \delta \end{pmatrix}
```

The real dark eigenvector $(S, 0, -P)/\sqrt{S^2 + P^2}$ applies on two-photon
resonance $\delta = 0$. The numerical state is not assumed dark: RK4 integrates the
complex amplitudes directly, without forced renormalization. The API returns
the sampled states (real and imaginary amplitudes and populations), final
target fidelity, maximum intermediate population over every integration
step, integrated intermediate population, and max norm drift. The peak is
an estimate at finite time steps, not an analytic upper bound. The default
steps conservatively scale with duration, coupling and detuning; refine
`steps` and compare for research. Gaussian tails are truncated at the
finite interval, and the initial state is exactly $|1\rangle$. With `loss`, a rate
$\Gamma$, the relay decays out of the three states: its entry in the Hamiltonian becomes
$\Delta - i\Gamma/2$, `lost` is $`\Gamma\int P_e\,dt`$, and the fidelity counts what is lost
as not delivered. It is 0 unless you set it. No spatial
movement, pulse noise, or laboratory hardware is modelled.

## Playing
Launch a contract, adjust the duration, coupling strength, order and overlap
of pulses, then press Dispatch courier. Each of the three contracts has
simultaneous target fidelity, peak relay population, time and peak coupling
limits. Cleared contracts and best scores remain while the player changes
settings. Inspection/seek cannot award credit. Adjusting settings aborts
the current attempted delivery; dispatch starts another. The three
contracts include an off-resonance relay. The score rewards successful shorter
transfers, not an experimental probability.

## Verification and scope
`node --test tests/js/demos/stirap-courier.test.mjs` checks dark-state algebra, zero field,
argument validation, DOP853 reference values, step convergence, actual
success/failure and replay through the registered lab.
The independent script `python tests/reference/stirap.py` uses SciPy's adaptive
complex integrator, not the JS code. Example: Stokes-first at $`90\,\tau`$ gives
99.9997939% final fidelity and about 2.64016% peak intermediate population;
with the same pulses reversed, 38.6732271% reaches the target and about
99.9491074% populates the intermediate state at some point. Neither is a
measurement of a real atom.

The module is in JavaScript only and stands beside the library: Python,
Rust, WebAssembly, Julia and Wolfram do not have it.
