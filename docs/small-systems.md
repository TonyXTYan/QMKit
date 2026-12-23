# Small systems

Two levels, a few spins, a mode of light with some tens of photons: systems whose states make a short list, so that a matrix holds everything. Here they are allowed to lose energy, to be watched, and to be one part of something larger.

```python
import math
import numpy as np
import qmkit as qm
```

```js
import { matrix, density, lindblad, fock, cavity, qubit } from "./qmkit.js";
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
run = qm.Lindblad.trajectory(drive(1, 0), [fall], [1, 0], [2000], rand)
round(length(run.clicks) / 2000; digits = 1)                # 0.3  clicks per unit of time, the rate times the third that is excited
```

```wl
quiet = LindbladTrajectory[{{0, 0}, {0, 0}}, {fall}, {1, 1}, {1}, 0.1 &];
Abs[quiet["states"][[1, 2]]]^2                              (* 0.2689 *)
SeedRandom[1]; run = LindbladTrajectory[drive[1, 0], {fall}, {1, 0}, {500}, RandomReal];
Round[Length[run["clicks"]]/500, 0.1]                       (* 0.3  clicks per unit of time, the rate times the third that is excited *)
```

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

## How large

A density matrix of $n$ states has $n^2$ entries, and the equation for its steady state $n^4$. These functions are made for up to about 60 states with loss and 200 without, which a web page works out while you watch. For more, or for driving fields that change in time and noise that remembers, use [QuTiP](https://qutip.org).

Evolution is a power series in time, summed until its terms no longer count, in steps short enough that nothing cancels. Its error is round-off. The cost grows with the time and with the largest energy or rate, so take out of $H$ what is the same for all states that are ever reached. `steady` tells one steady state from several by a rate: what settles more than ten thousand million times more slowly than the fastest thing in the system counts as never settling.
