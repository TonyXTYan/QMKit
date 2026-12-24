# Counting quanta

Photons in a mirror box, atoms in the valleys of a lattice: systems whose states are told apart by how many quanta sit where. They are [small systems](small-systems.md) like a spin or an atom with a few levels, held in a matrix, and everything there works on them too. What is new is the list of states, and that the computer has to end it somewhere.

```python
import math
import numpy as np
import qmkit as qm
```

```js
import { matrix, density, lindblad, fock, cavity, hubbard } from "./qmkit.js";
```

```julia
import QMKit as qm
```

```wl
Needs["QMKit`"]
```

## Light in a mode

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

With mirrors that leak there is no such formula, and the functions for [loss](small-systems.md#loss) put the system together. The atom comes first, then the light with up to three photons:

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

```math
H = -J\sum_{\langle ij\rangle}\big(\hat a_i^\dagger\hat a_j + \hat a_j^\dagger\hat a_i\big) + \frac U2\sum_i\hat n_i(\hat n_i - 1)
```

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

How many states each of these can have before it gets slow is on the page about [small systems](small-systems.md#how-large).
