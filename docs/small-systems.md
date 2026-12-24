# Small systems

Two levels, a few spins, a mode of light with some tens of photons, a handful of atoms in a lattice: systems whose states make a short list, so that a matrix holds everything. Here they are allowed to lose energy, to be watched, and to be one part of something larger.

```python
import math
import numpy as np
import qmkit as qm
```

```js
import { matrix, levels, density, feedback, lindblad, fock, cavity, hubbard, qubit, spin } from "./qmkit.js";
```

```julia
import QMKit as qm
```

```wl
Needs["QMKit`"]
```

In Python and Julia a matrix is an array. In JavaScript it is a list of numbers, row by row, as `{ re, im }` or as a plain list where it is real. Of several systems side by side the last one's index runs fastest, as `kron` has it.

## Levels

`matrix`

A light wave drives an atom with two levels. In a frame that turns with the light, and with the atom at rest as state 0,

$$
H = \frac{\hbar}{2}\begin{pmatrix}\Delta & \Omega\\ \Omega & -\Delta\end{pmatrix}
$$

where $\Omega$ is the strength of the drive and $\Delta$ the light's frequency less the atom's. This is the turn that [`qubit`](atoms.md) describes with arrows.

```python
def drive(omega, delta):
    return np.array([[delta, omega], [omega, -delta]]) / 2

qm.matrix.eigh(drive(1, 0))["values"]                       # [-0.5, 0.5]
abs(qm.matrix.evolve(drive(1, 0), [1, 0], t=1)[1]) ** 2     # 0.2298
qm.qubit.rabi(1, 0, 1)                                      # 0.2298  the same as a formula
```

```js
const drive = (omega, delta) => [delta / 2, omega / 2, omega / 2, -delta / 2];

matrix.eigh(drive(1, 0)).values;                            // [-0.5, 0.5]
matrix.evolve({ H: drive(1, 0), psi: [1, 0], t: 1 }).im[1] ** 2; // 0.2298
qubit.rabi({ omega: 1, delta: 0, t: 1 });                // 0.2298  the same as a formula
```

```julia
drive(omega, delta) = [delta omega; omega -delta] / 2

qm.Matrix.eigh(drive(1, 0)).values                          # [-0.5, 0.5]
abs2(qm.Matrix.evolve(drive(1, 0), [1, 0], 1)[2])           # 0.2298
qm.Qubit.rabi(omega = 1, delta = 0, t = 1)                  # 0.2298  the same as a formula
```

```wl
drive[omega_, delta_] := {{delta, omega}, {omega, -delta}}/2

MatrixEigh[drive[1, 0]]["values"]                           (* {-1/2, 1/2} *)
Abs[MatrixEvolve[drive[1., 0], {1, 0}, 1][[2]]]^2           (* 0.2298 *)
QubitRabi[1., 0, 1]                                         (* 0.2298  the same as a formula *)
```

An eigenvector may be multiplied by any phase and stays one. `eigh` makes the first of its largest entries real and positive, so that a picture of it does not flicker while a parameter changes.

## Levels that change

`levels`

A field that is swept, a laser that is switched on, a magnet that turns: then the matrix is a function of time. `levels.evolve` takes that function, and chooses its steps so that each is off by $10^{-10}$ at most. Every step is one exponential, so the norm stays what it was.

Sweep two levels through each other, $\pm t$ apart from their middle and joined by a coupling of ½. If the sweep never ended, the share $e^{-\pi/4}$ would stay on its line (Landau and Zener):

```python
def sweep(t):
    return [[t, 0.5], [0.5, -t]]

end = qm.levels.evolve(sweep, [1, 0], times=[60], start=-60)[0]
abs(end[0]) ** 2                                            # 0.4548
math.exp(-math.pi / 4)                                      # 0.4559  for a sweep without end
```

```js
const sweep = (t) => [t, 0.5, 0.5, -t];
const [end] = levels.evolve({ H: sweep, psi: [1, 0], times: [60], start: -60 });
end.re[0] ** 2 + end.im[0] ** 2;                            // 0.4548
Math.exp(-Math.PI / 4);                                     // 0.4559  for a sweep without end
```

```julia
sweep(t) = [t 0.5; 0.5 -t]

last_state = only(qm.Levels.evolve(sweep, [1, 0], [60]; start = -60))
abs2(last_state[1])                                         # 0.4548
exp(-π / 4)                                                 # 0.4559  for a sweep without end
```

```wl
sweep[t_] := {{t, 1/2}, {1/2, -t}}

end = First[LevelsEvolve[sweep, {1, 0}, {60}, "start" -> -60]];
Abs[end[[1]]]^2                                             (* 0.4548 *)
Exp[-Pi/4.]                                                 (* 0.4559  for a sweep without end *)
```

The function is asked at a few times only. If it is still for long and then does something short, say with `step` how long a step may be.

To draw levels against a field or a place, you need to know which is which. `eigh` puts them in order of energy, so where two lines cross they trade names. `levels.follow` keeps each line together, and turns each state's phase so that it goes on smoothly from one value to the next. Two lines cross only if the levels really meet. The smallest coupling keeps them apart:

```python
qm.levels.follow(lambda x: [[x, 0], [0, -x]], [-1, 1])["values"]          # [[-1, 1], [1, -1]]
qm.levels.follow(lambda x: [[x, 0.01], [0.01, -x]], [-1, 1])["values"]    # [[-1.00005, 1.00005], [-1.00005, 1.00005]]
```

```js
levels.follow({ H: (x) => [x, 0, 0, -x], values: [-1, 1] }).values;       // [[-1, 1], [1, -1]]
levels.follow({ H: (x) => [x, 0.01, 0.01, -x], values: [-1, 1] }).values; // [[-1.00005, 1.00005], [-1.00005, 1.00005]]
```

```julia
qm.Levels.follow(x -> [x 0; 0 -x], [-1, 1]).values                        # [[-1, 1], [1, -1]]
qm.Levels.follow(x -> [x 0.01; 0.01 -x], [-1, 1]).values                  # [[-1.00005, 1.00005], [-1.00005, 1.00005]]
```

```wl
LevelsFollow[{{#, 0}, {0, -#}} &, {-1, 1}]["values"]                      (* {{-1.0, 1.0}, {1.0, -1.0}} *)
LevelsFollow[{{#, 0.01}, {0.01, -#}} &, {-1, 1}]["values"]                (* {{-1.00005, 1.00005}, {-1.00005, 1.00005}} *)
```

With the place as the value, the lines are the potentials that an atom feels while a radio wave mixes its levels. Take a spin of 2, whose five levels a magnetic trap shifts by $m\,(x^2/2 - 2)$, and a wave of strength ½ across it, with the matrices of [`spin`](atoms.md#a-big-spin). All five would meet at $x = \pm2$. Instead they turn away from each other, and the highest gets two hollows in place of one:

```python
J = qm.spin.matrices(2)
mixed = qm.levels.follow(lambda x: (x**2 / 2 - 2) * J["z"] + 0.5 * J["x"], np.linspace(-4, 4, 81))
mixed["values"][40]                                         # [-4.123, -2.062, 0.0, 2.062, 4.123]  in the middle, x = 0
mixed["values"][20]                                         # [-1, -0.5, 0.0, 0.5, 1]  at x = -2, where nothing is lower
```

```js
const J = spin.matrices(2);
const places = Array.from({ length: 81 }, (_, i) => -4 + i / 10);
const mixed = levels.follow({ H: (x) => matrix.sum([[(x * x) / 2 - 2, J.z], [0.5, J.x]]), values: places });
mixed.values[40];                                           // [-4.123, -2.062, 0.0, 2.062, 4.123]  in the middle, x = 0
mixed.values[20];                                           // [-1, -0.5, 0.0, 0.5, 1]  at x = -2, where nothing is lower
```

```julia
J = qm.Spin.matrices(2)
mixed = qm.Levels.follow(x -> (x^2 / 2 - 2) * J.z + 0.5J.x, -4:0.1:4)
mixed.values[41]                                            # [-4.123, -2.062, 0.0, 2.062, 4.123]  in the middle, x = 0
mixed.values[21]                                            # [-1, -0.5, 0.0, 0.5, 1]  at x = -2, where nothing is lower
```

```wl
j = SpinMatrices[2];
mixed = LevelsFollow[(#^2/2 - 2) j["z"] + j["x"]/2 &, Range[-4, 4, 1/10]];
mixed["values"][[41]]                                       (* {-4.123, -2.062, 0.0, 2.062, 4.123}  in the middle, x = 0 *)
mixed["values"][[21]]                                       (* {-1, -0.5, 0.0, 0.5, 1}  at x = -2, where nothing is lower *)
```

For levels that move as well, each with a wave of its own, see [`evolve1d.coupled`](evolution.md#several-levels-at-once).

## One part of a state

`density`

Two qubits in the state $(2|00\rangle + |01\rangle + |10\rangle + 2|11\rangle)/\sqrt{10}$. Whoever holds only the first cannot describe it by a state of its own. Every chance it has comes from summing over what the other may be, which leaves a matrix:

$$
\rho_{aa'} = \sum_b \psi_{ab}\,\psi^*_{a'b}
$$

Its purity $\mathrm{Tr}\,\rho^2$ is 1 for a state and less the more is shared, and its entropy counts what is shared in bits.

```python
psi = np.array([2, 1, 1, 2]) / math.sqrt(10)
half = qm.density.reduce(psi, dims=[2, 2], keep=0)
half.real                                                   # [[0.5, 0.4], [0.4, 0.5]]
qm.density.purity(half)                                     # 0.82
qm.density.entropy(half)                                    # 0.4690
qm.density.concurrence(psi)                                 # 0.6
```

```js
const psi = [2, 1, 1, 2].map((v) => v / Math.sqrt(10));
const half = density.reduce(psi, { dims: [2, 2], keep: 0 });
half.re;                                                    // [0.5, 0.4, 0.4, 0.5]
density.purity(half);                                       // 0.82
density.entropy(half);                                      // 0.4690
density.concurrence(psi);                                   // 0.6
```

```julia
psi = [2, 1, 1, 2] / sqrt(10)
half = qm.Density.reduce(psi, [2, 2], 1)                    # parts count from 1 in Julia
vec(half)                                                   # [0.5, 0.4, 0.4, 0.5]
qm.Density.purity(half)                                     # 0.82
qm.Density.entropy(half)                                    # 0.4690
qm.Density.concurrence(psi)                                 # 0.6
```

```wl
psi = {2, 1, 1, 2}/Sqrt[10];
half = DensityReduce[psi, {2, 2}, 1]                        (* {{1/2, 2/5}, {2/5, 1/2}}  parts count from 1 here *)
DensityPurity[half]                                         (* 41/50 *)
N[DensityEntropy[half]]                                     (* 0.4690 *)
DensityConcurrence[psi]                                     (* 3/5 *)
```

`partial_trace` does the same for a system that is itself described by a matrix. In the [density matrix demo](https://tonyxtyan.github.io/QMKit/demo/density-matrix/) you can pull at the entries of one and watch the two parts.

## Loss

`lindblad`

An excited atom sends out a photon that never comes back. If the surroundings forget fast, all that matters about them is a rate for each thing that can happen, and the matrix obeys

$$
\dot\rho = -\frac{i}{\hbar}[H, \rho] + \sum_j\Big(L_j\rho L_j^\dagger - \tfrac12\{L_j^\dagger L_j, \rho\}\Big)
$$

Each jump $L_j$ is what happens, times the root of its rate. For an atom that decays at the rate $\gamma$ it is $\sqrt\gamma\,|0\rangle\langle1|$, which `fock.lower(2)` is for $\gamma = 1$. Here the drive works against it, until the two come to rest:

```python
fall = qm.fock.lower(2)
rho = qm.lindblad.evolve(drive(1, 0), [fall], [1, 0], times=[2, 40])
rho[0][1, 1].real, rho[1][1, 1].real                        # (0.3061, 0.3333)
qm.lindblad.steady(drive(1, 0), [fall])[1, 1].real          # 0.3333
qm.lindblad.steady(drive(30, 0), [fall])[1, 1].real         # 0.4997  no drive gets past a half
```

```js
const fall = fock.lower(2);
const rho = lindblad.evolve({ H: drive(1, 0), jumps: [fall], rho: [1, 0], times: [2, 40] });
rho.map((r) => r.re[3]);                                    // [0.3061, 0.3333]
lindblad.steady({ H: drive(1, 0), jumps: [fall] }).re[3];   // 0.3333
lindblad.steady({ H: drive(30, 0), jumps: [fall] }).re[3];  // 0.4997  no drive gets past a half
```

```julia
fall = qm.Fock.lower(2)
rho = qm.Lindblad.evolve(drive(1, 0), [fall], [1, 0], [2, 40])
[real(r[2, 2]) for r in rho]                                # [0.3061, 0.3333]
real(qm.Lindblad.steady(drive(1, 0), [fall])[2, 2])         # 0.3333
real(qm.Lindblad.steady(drive(30, 0), [fall])[2, 2])        # 0.4997  no drive gets past a half
```

```wl
fall = FockLower[2];
rho = LindbladEvolve[N[drive[1, 0]], {fall}, {1, 0}, {2, 40}];
Re[rho[[All, 2, 2]]]                                        (* {0.3061, 0.3333} *)
LindbladSteady[drive[1, 0], {fall}][[2, 2]]                 (* 1/3 *)
N[LindbladSteady[drive[30, 0], {fall}][[2, 2]]]             (* 0.4997  no drive gets past a half *)
```

`steady` refuses a system that remembers how it began, because then there is more than one answer. For an animation, `lindblad.stepper` goes on from one picture to the next in steps of a fixed length.

## Single runs

The matrix is what an experiment averages to. One atom, with a detector around it, clicks at some moments and is quiet between them. The quiet counts too: the longer an atom that is half excited sends nothing, the likelier it is to be the atom that has nothing to send.

`trajectory` makes such a run. It asks the function `random` when the next click comes, and which jump it is, so the same numbers give the same run. With no click up to $t = 1/\gamma$, the chance to find an atom from $(|0\rangle + |1\rangle)/\sqrt2$ excited has fallen from ½ to $1/(1 + e)$:

```python
quiet = qm.lindblad.trajectory(np.zeros((2, 2)), [fall], [1, 1], times=[1], random=lambda: 0.1)
abs(quiet["states"][0][1]) ** 2                             # 0.2689
rng = np.random.default_rng(1)
run = qm.lindblad.trajectory(drive(1, 0), [fall], [1, 0], times=[1000], random=rng.random)
round(len(run["clicks"]) / 1000, 1)                         # 0.3  clicks per unit of time, the rate times the third that is excited
```

```js
const quiet = lindblad.trajectory({ H: [0, 0, 0, 0], jumps: [fall], psi: [1, 1], times: [1], random: () => 0.1 });
quiet.states[0].re[1] ** 2;                                 // 0.2689
let seed = 1;
const random = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const run = lindblad.trajectory({ H: drive(1, 0), jumps: [fall], psi: [1, 0], times: [1000], random });
Math.round(run.clicks.length / 100) / 10;                   // 0.3  clicks per unit of time, the rate times the third that is excited
```

```julia
quiet = qm.Lindblad.trajectory(zeros(2, 2), [fall], [1, 1], [1], () -> 0.1)
abs2(quiet.states[1][2])                                    # 0.2689
import Random
rng = Random.Xoshiro(1)
run = qm.Lindblad.trajectory(drive(1, 0), [fall], [1, 0], [10000], () -> rand(rng))
round(length(run.clicks) / 10000; digits = 1)               # 0.3  clicks per unit of time, the rate times the third that is excited
```

```wl
quiet = LindbladTrajectory[{{0, 0}, {0, 0}}, {fall}, {1, 1}, {1}, 0.1 &];
Abs[quiet["states"][[1, 2]]]^2                              (* 0.2689 *)
SeedRandom[1]; run = LindbladTrajectory[drive[1, 0], {fall}, {1, 0}, {500}, RandomReal];
Round[Length[run["clicks"]]/500, 0.1]                       (* 0.3  clicks per unit of time, the rate times the third that is excited *)
```

## Watched all the time

A detector that clicks says nothing, then all at once a lot. One that looks through many photons says a little at every moment: its record is a noisy line, whose mean is $\sqrt\eta\,\langle L + L^\dagger\rangle$ for the jump $L$ and a share $\eta$ of the light. The state goes along with the record:

$$
d\rho = \Big(\!-\frac{i}{\hbar}[H, \rho] + \mathcal D[L]\rho\Big)dt + \sqrt\eta\,\big(L\rho + \rho L^\dagger - \langle L + L^\dagger\rangle\rho\big)\,dW
$$

where $\mathcal D[L]$ is the loss from above. `lindblad.monitor` takes steps of it. Each step asks for one number from a normal distribution for each jump, and gives the state and the record. Here the light tells whether an atom is up or down. One step with an upward swing of the noise makes up more likely, and the state stays a pure one, because nothing is missed:

```python
look = qm.lindblad.monitor(np.zeros((2, 2)), [np.diag([1, -1])], dt=0.1)
seen = look.step([1, 1], noise=[1])
seen["record"][0]                                           # 3.795
abs(seen["state"][0]) ** 2                                  # 0.8202
look.follow([1, 1], record=seen["record"])[0].real          # 0.9057  the same state, from the record alone
```

```js
const look = lindblad.monitor({ H: [0, 0, 0, 0], jumps: [[1, 0, 0, -1]], dt: 0.1 });
const seen = look.step([1, 1], { noise: [1] });
seen.record[0];                                             // 3.795
seen.state.re[0] ** 2 + seen.state.im[0] ** 2;              // 0.8202
look.follow([1, 1], { record: seen.record }).re[0];         // 0.9057  the same state, from the record alone
```

```julia
look = qm.Lindblad.monitor(zeros(2, 2), [[1 0; 0 -1]], 0.1)
seen = qm.step(look, [1, 1], [1])
seen.record[1]                                              # 3.795
abs2(seen.state[1])                                         # 0.8202
real(qm.follow(look, [1, 1], seen.record)[1])               # 0.9057  the same state, from the record alone
```

```wl
look = LindbladMonitor[{{0, 0}, {0, 0}}, {{{1, 0}, {0, -1}}}, 0.1];
seen = look["step", {1, 1}, {1}];
seen["record"]                                              (* {3.795} *)
Abs[seen["state"][[1]]]^2                                   (* 0.8202 *)
Re[look["follow", {1, 1}, seen["record"]][[1]]]             (* 0.9057  the same state, from the record alone *)
```

`efficiency` is the share of the light that is seen, one number for all jumps or one for each, and 0 for a jump that nobody watches. `drives` are Hermitian matrices whose strengths can be new at each step, which is where feedback comes in: work out the strength from the state or the record so far, and give it to the next step as `drive`. `follow` is what an experiment does, which has a record and wants the state. The mean over many runs is what `evolve` gives, to second order in `dt`, or to first if jumps that do not commute are watched at once.

## Steering an oscillator

`feedback`

A trapped atom, ion or glass bead whose place is watched is the case where all of this has a formula. The state stays Gaussian, so two means and three (co)variances say it all, and `feedback.oscillator` knows where they settle. The jump is $\sqrt k\,\hat x$ with the `strength` $k$. Looking kicks the momentum, $\langle p^2\rangle$ growing by $\hbar^2k$ a unit of time, and the record is $x$ with white noise of density $1/(4\eta k)$. `heating` is what kicks it besides and tells nobody, in the units of $k$.

`control` is the force $-g\,p - m s\,x$ at the estimated place, and says at which energy that holds the oscillator. With the usual stiffness $s$ it is the best force there is for one that costs as its square. `floor` is what the hardest force could reach:

```python
bead = qm.feedback.oscillator(strength=0.1, efficiency=0.6, heating=0.1)
bead.purity                                                 # 0.5477
bead.floor                                                  # 1.0171  in ħω, where ½ is the ground state
loop = bead.control(gain=0.3)
loop.energy                                                 # 1.2803

steps = bead.stepper(dt=0.1)
hot = bead.thermal(7)                                       # seven quanta, and no idea where
seen = steps.step(hot, noise=1, force=loop.force(hot))
seen["record"], seen["state"]["x"]                          # (7.0114, 1.0679)
steps.follow(hot, record=seen["record"])["xx"]              # 6.3597  it was 7.5
```

```js
const bead = feedback.oscillator({ strength: 0.1, efficiency: 0.6, heating: 0.1 });
bead.purity;                                                // 0.5477
bead.floor;                                                 // 1.0171  in ħω, where ½ is the ground state
const loop = bead.control({ gain: 0.3 });
loop.energy;                                                // 1.2803

const steps = bead.stepper({ dt: 0.1 });
const hot = bead.thermal(7);                                // seven quanta, and no idea where
const next = steps.step(hot, { noise: 1, force: loop.force(hot) });
[next.record, next.state.x];                                // [7.0114, 1.0679]
steps.follow(hot, { record: next.record }).xx;              // 6.3597  it was 7.5
```

```julia
bead = qm.Feedback.oscillator(strength = 0.1, efficiency = 0.6, heating = 0.1)
bead.purity                                                 # 0.5477
bead.floor                                                  # 1.0171  in ħω, where ½ is the ground state
loop = qm.control(bead, 0.3)
loop.energy                                                 # 1.2803

steps = qm.stepper(bead, 0.1)
hot = qm.thermal(bead, 7)                                   # seven quanta, and no idea where
next = qm.step(steps, hot, 1; force = qm.force(loop, hot))
(next.record, next.state.x)                                 # (7.0114, 1.0679)
qm.follow(steps, hot, next.record).xx                       # 6.3597  it was 7.5
```

```wl
bead = FeedbackOscillator[1/10, 3/5, 1/10];
N[bead["purity"]]                                           (* 0.5477 *)
N[bead["floor"]]                                            (* 1.0171  in hbar omega, where 1/2 is the ground state *)
loop = bead["control", 3/10];
N[loop["energy"]]                                           (* 1.2803 *)

steps = bead["stepper", 0.1];
hot = bead["thermal", 7];                                   (* seven quanta, and no idea where *)
next = steps["step", hot, 1, loop["force", hot]];
{next["record"], next["state"]["x"]}                        (* {7.0114, 1.0679} *)
steps["follow", hot, next["record"]]["xx"]                  (* 6.3597  it was 7.5 *)
```

Looking harder says more and heats more. Without other heating the gentlest look ends lowest, at $\hbar\omega/2\sqrt\eta$, but takes the longest to get there. With some, there is a best strength, which [Feedback cooling](https://tonyxtyan.github.io/QMKit/demo/feedback-cooling/) lets you find. [Calming a condensate](https://tonyxtyan.github.io/QMKit/demo/calm-condensate/) uses the same formulas for the slosh of a whole cloud.

Papers write the strength of a measurement in at least four ways, a factor of 2, 4 or 8 apart. `conventions.convert` with the quantity [`measurement`](units.md#one-number-for-another) goes between them. The force here acts at once: a delay is not in these formulas.

## Counting quanta

`fock`

One mode of light, or one trap level full of bosons, has the states $|0\rangle, |1\rangle, |2\rangle, \dots$ and the operator $\hat a$ that takes one quantum away. A computer has to stop somewhere. `fock.lower(size)` keeps the first `size` states, and `fock.coherent` says how much of the light was cut off instead of hiding it:

```python
light = qm.fock.coherent(2, size=10)
abs(light["psi"][4]) ** 2                                   # 0.1954  the chance to count four
light["lost"]                                               # 0.00813  too small a room for a mean of four
qm.fock.coherent(2, size=30)["lost"] < 1e-15                # True
```

```js
const light = fock.coherent(2, 10);
light.re[4] ** 2;                                           // 0.1954  the chance to count four
light.lost;                                                 // 0.00813  too small a room for a mean of four
fock.coherent(2, 30).lost < 1e-15;                          // true
```

```julia
light = qm.Fock.coherent(2, 10)
abs2(light.psi[5])                                          # 0.1954  the chance to count four
light.lost                                                  # 0.00813  too small a room for a mean of four
qm.Fock.coherent(2, 30).lost < 1e-15                        # true
```

```wl
light = FockCoherent[2., 10];
Abs[light["psi"][[5]]]^2                                    (* 0.1954  the chance to count four *)
light["lost"]                                               (* 0.00813  too small a room for a mean of four *)
FockCoherent[2., 30]["lost"] < 10^-15                       (* True *)
```

A beam splitter turns two modes into each other and keeps the number of quanta. So `beam_splitter` works within one number at a time, and what fits `sizes` is exact. Two photons that arrive together leave together:

```python
both = np.zeros((3, 3))
both[1, 1] = 1
out = qm.fock.beam_splitter(both.ravel(), sizes=[3, 3], theta=math.pi / 4)
chance = abs(out["psi"].reshape(3, 3)) ** 2
chance[2, 0], chance[1, 1], chance[0, 2]                    # (0.5, 0.0, 0.5)
```

```js
const both = [0, 0, 0, 0, 1, 0, 0, 0, 0]; // one in each: place 1 · 3 + 1
const out = fock.beamSplitter(both, { sizes: [3, 3], theta: Math.PI / 4 });
[6, 4, 2].map((q) => out.re[q] ** 2 + out.im[q] ** 2);      // [0.5, 0.0, 0.5]
```

```julia
both = [0, 0, 0, 0, 1, 0, 0, 0, 0]                          # one in each
out = qm.Fock.beam_splitter(both, [3, 3]; theta = π / 4)
abs2.(out.psi[[7, 5, 3]])                                   # [0.5, 0.0, 0.5]
```

```wl
both = {0, 0, 0, 0, 1, 0, 0, 0, 0};                         (* one in each *)
out = FockBeamSplitter[both, {3, 3}, Pi/4];
Simplify[Abs[out["psi"][[{7, 5, 3}]]]^2]                    (* {1/2, 0, 1/2} *)
```

In the [photon counting demo](https://tonyxtyan.github.io/QMKit/demo/number-states/) atoms ask light in a box how many quanta it has, until one number is left.

`fock.modes` gives $\hat a$ for each of several modes, and `fock.fermions` the same for fermions, with the signs that make them different.

## An atom in a cavity

`cavity`

An excited atom shares a mirror box with light. They pass one quantum back and forth, at a rate $2g\sqrt{n+1}$ that depends on how many photons $n$ are there already. Laser light holds many numbers at once, so the swings get out of step and die, and since the numbers are whole they come back into step later:

```python
atom = qm.cavity.jaynes_cummings(g=1)
light = qm.fock.coherent(4, size=60)["psi"]                 # 16 photons on average
atom.excited(light, np.array([0.2, 8, 26]))                 # [0.467, 0.500, 0.778]  a swing, silence, and the swing again
```

```js
const atom = cavity.jaynesCummings({ g: 1 });
const bright = fock.coherent(4, 60); // 16 photons on average
atom.excited(bright, [0.2, 8, 26]);                         // [0.467, 0.500, 0.778]  a swing, silence, and the swing again
```

```julia
atom = qm.Cavity.jaynes_cummings(g = 1)
light = qm.Fock.coherent(4, 60).psi                         # 16 photons on average
qm.excited.(atom, Ref(light), [0.2, 8, 26])                 # [0.467, 0.500, 0.778]  a swing, silence, and the swing again
```

```wl
atom = CavityJaynesCummings[1];
light = FockCoherent[4., 60]["psi"];                        (* 16 photons on average *)
atom["excited", light, {0.2, 8, 26}]                        (* {0.467, 0.500, 0.778}  a swing, silence, and the swing again *)
```

With mirrors that leak there is no such formula, and the pieces above put the system together. The atom comes first, then the light with up to three photons:

```python
s, a = qm.fock.modes([2, 4])
swap = s.T @ a + a.T @ s
start = np.kron([0, 1], [1, 0, 0, 0])                       # an excited atom in the dark
rho = qm.lindblad.evolve(swap, [0.5 * a], start, times=[3])[0]
qm.density.partial_trace(rho, [2, 4], keep=0)[1, 1].real    # 0.6600  the atom alone
```

```js
const [s, a] = fock.modes([2, 4]);
const pass = matrix.multiply(matrix.dagger(s), a);
const swap = matrix.sum([[1, pass], [1, matrix.dagger(pass)]]);
const start = [0, 0, 0, 0, 1, 0, 0, 0]; // an excited atom in the dark
const later = lindblad.evolve({ H: swap, jumps: [matrix.sum([[0.5, a]])], rho: start, times: [3] })[0];
density.partialTrace(later, { dims: [2, 4], keep: 0 }).re[3]; // 0.6600  the atom alone
```

```julia
s, a = qm.Fock.modes([2, 4])
swap = s' * a + a' * s
start = kron([0, 1], [1, 0, 0, 0])                          # an excited atom in the dark
rho = qm.Lindblad.evolve(swap, [0.5a], start, [3])[1]
real(qm.Density.partial_trace(rho, [2, 4], 1)[2, 2])        # 0.6600  the atom alone
```

```wl
{s, a} = N[FockModes[{2, 4}]];
swap = Transpose[s] . a + Transpose[a] . s;
start = Flatten[KroneckerProduct[{0, 1}, {1, 0, 0, 0}]];    (* an excited atom in the dark *)
rho = First[LindbladEvolve[swap, {0.5 a}, start, {3}]];
Re[DensityPartialTrace[rho, {2, 4}, 1][[2, 2]]]             (* 0.6600  the atom alone *)
```

The [demo of the two](https://tonyxtyan.github.io/QMKit/demo/jaynes-cummings/) shows this for other light too, with a picture of the atom and one of the light.

## Atoms on a few sites

`hubbard`

Atoms in a lattice of light sit in its valleys. They hop to the next one with a strength $J$, and each pair in one valley costs an energy $U$. For bosons that is the Bose–Hubbard model:

$$
H = -J\sum_{\langle ij\rangle}\big(\hat a_i^\dagger\hat a_j + \hat a_j^\dagger\hat a_i\big) + \frac U2\sum_i\hat n_i(\hat n_i - 1)
$$

`hubbard.chain` lists every way to put the atoms on a row of sites, or on a ring, and works in that list. Its ground state shows a quantum phase transition in small. Without $U$ each atom is spread over the whole ring, so the number on a site is uncertain, and if the lattice is switched off they all fly on with the same momentum. With a large $U$ there is one atom on each site, and nothing special about any momentum:

```python
def ground(U):
    ring = qm.hubbard.chain(atoms=5, sites=5, J=1, U=U, ring=True)
    psi = ring.ground()["psi"]
    return [ring.variance(psi)[0], ring.momentum(psi, 0)]   # of the number on a site; how many atoms are at rest

ground(0)                                                   # [0.8, 5.0]
ground(4)                                                   # [0.3438, 4.147]
ground(40)                                                  # [0.0050, 1.225]
```

```js
function ground(U) {
  const ring = hubbard.chain({ atoms: 5, sites: 5, J: 1, U, ring: true });
  const { psi } = ring.ground();
  return [ring.variance(psi)[0], ring.momentum(psi, 0)]; // of the number on a site; how many atoms are at rest
}

ground(0);                                                  // [0.8, 5.0]
ground(4);                                                  // [0.3438, 4.147]
ground(40);                                                 // [0.0050, 1.225]
```

```julia
function lowest(U)
    ring = qm.Hubbard.chain(atoms = 5, sites = 5, J = 1, U = U, ring = true)
    psi = qm.ground(ring).psi
    return [qm.variance(ring, psi)[1], qm.momentum(ring, psi, 0)]    # of the number on a site; how many atoms are at rest
end

lowest(0)                                                   # [0.8, 5.0]
lowest(4)                                                   # [0.3438, 4.147]
lowest(40)                                                  # [0.0050, 1.225]
```

```wl
ground[u_] := Module[{ring = HubbardChain[5, 5, 1, u, True], psi},
  psi = ring["ground"]["psi"];
  {First[ring["variance", psi]], ring["momentum", psi, 0]}]  (* of the number on a site; how many atoms are at rest *)

ground[0]                                                   (* {0.8, 5.0} *)
ground[4]                                                   (* {0.3438, 4.147} *)
ground[40]                                                  (* {0.0050, 1.225} *)
```

`evolve` moves any state on. Two atoms start in the left one of two wells. If they ignore each other at one moment both are in the other. If they repel each other strongly they stay, because a pair that broke up would have an energy that it cannot get rid of:

```python
pair = [qm.hubbard.chain(atoms=2, sites=2, U=U) for U in (0, 40)]
pair[0].states.tolist()                                     # [[2, 0], [1, 1], [0, 2]]
abs(pair[0].evolve([1, 0, 0], math.pi / 2)) ** 2            # [0.0, 0.0, 1.0]
abs(pair[1].evolve([1, 0, 0], math.pi / 2)) ** 2            # [0.9938, 0.0001, 0.0061]
```

```js
const pair = [0, 40].map((U) => hubbard.chain({ atoms: 2, sites: 2, U }));
const chances = ({ re, im }) => Array.from(re, (v, i) => v * v + im[i] ** 2);
pair[0].states.map((s) => Array.from(s));                   // [[2, 0], [1, 1], [0, 2]]
chances(pair[0].evolve([1, 0, 0], Math.PI / 2));            // [0.0, 0.0, 1.0]
chances(pair[1].evolve([1, 0, 0], Math.PI / 2));            // [0.9938, 0.0001, 0.0061]
```

```julia
pair = [qm.Hubbard.chain(atoms = 2, sites = 2, U = U) for U in (0, 40)]
pair[1].states                                              # [[2, 0], [1, 1], [0, 2]]
abs2.(qm.evolve(pair[1], [1, 0, 0], π / 2))                 # [0.0, 0.0, 1.0]
abs2.(qm.evolve(pair[2], [1, 0, 0], π / 2))                 # [0.9938, 0.0001, 0.0061]
```

```wl
pair = HubbardChain[2, 2, 1, #] & /@ {0, 40};
First[pair]["states"]                                       (* {{2, 0}, {1, 1}, {0, 2}} *)
Abs[First[pair]["evolve", {1, 0, 0}, Pi/2]]^2               (* {0.0, 0.0, 1.0} *)
Abs[Last[pair]["evolve", {1, 0, 0}, Pi/2]]^2                (* {0.9938, 0.0001, 0.0061} *)
```

In a large lattice the change is sudden. With $z$ neighbours to each site and in mean field, there is one atom on each site for as long as $zJ/U$ stays below `hubbard.lobe`, which depends on the chemical potential. It reaches furthest, to $3 - 2\sqrt2$, at $\mu/U = \sqrt2 - 1$:

```python
qm.hubbard.lobe(math.sqrt(2) - 1)                           # 0.1716
```

```js
hubbard.lobe(Math.SQRT2 - 1);                               // 0.1716
```

```julia
qm.Hubbard.lobe(sqrt(2) - 1)                                # 0.1716
```

```wl
Simplify[HubbardLobe[Sqrt[2] - 1]]                          (* 3 - 2 Sqrt[2] *)
```

## How large

A density matrix of $n$ states has $n^2$ entries, and the equation for its steady state $n^4$. These functions are made for up to about 60 states with loss and 200 without, which a web page works out while you watch. `hubbard` keeps only the few neighbours of each state, and goes up to 10 000 of them, though an evolution over so many takes a second rather than a moment: five atoms on five sites have 126, and eight on eight 6435. For more, for loss under a field that changes in time, or for noise that remembers, use [QuTiP](https://qutip.org).

Evolution is a power series in time, summed until its terms no longer count, in steps short enough that nothing cancels. Its error is round-off. The cost grows with the time and with the largest energy or rate, so take out of $H$ what is the same for all states that are ever reached. `steady` tells one steady state from several by a rate: what settles more than ten thousand million times more slowly than the fastest thing in the system counts as never settling.
