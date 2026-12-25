# States and scattering

Bound states are standing waves: only certain energies let the wave fit. Scattering states are travelling waves: every energy is allowed, and the question is how much gets through. This page derives both, and shows which function to use.

## The infinite well

Between walls at 0 and $L$ the wave must vanish at both ends, so a whole number of half waves fits: $k_n = n\pi/L$, and with $E = \hbar^2k^2/2m$

```math
E_n = \frac{n^2\pi^2\hbar^2}{2mL^2}, \qquad \psi_n(x) = \sqrt{\tfrac{2}{L}}\,\sin\frac{n\pi x}{L}
```

```python
import numpy as np
import qmkit as qm

box = qm.wells.infinite(L=1)
box.energy(1), box.energy(2)          # (4.9348, 19.7392)
box.sigma_x(1) * box.sigma_p(1)       # 0.5679  above the least possible, 1/2
```

```js
import * as qm from "./qmkit.js";

const box = qm.wells.infinite({ L: 1 });
[box.energy(1), box.energy(2)];       // [4.9348, 19.7392]
box.sigmaX(1) * box.sigmaP(1);        // 0.5679  above the least possible, 1/2
```

```julia
import QMKit as qm

box = qm.Wells.infinite(L = 1)
(qm.energy(box, 1), qm.energy(box, 2))          # (4.9348, 19.7392)
qm.sigma_x(box, 1) * qm.sigma_p(box, 1)         # 0.5679  above the least possible, 1/2
```

```wl
Needs["QMKit`"]

box = WellsInfinite[1];
{box["energy", 1], box["energy", 2]}            (* {Pi^2/2, 2 Pi^2} *)
N[box["sigma_x", 1] box["sigma_p", 1]]          (* 0.5679  above the least possible, 1/2 *)
WellsInfinite[L, m, hbar]["energy", n]          (* (hbar^2 n^2 Pi^2)/(2 L^2 m) *)
```

That these are all the levels is [proved in Lean](proofs.md#the-infinite-well), and so is the product of the spreads.

## The finite well

With $V = -V_0$ on $-a < x < a$ the wave leaks out: $\cos lx$ or $\sin lx$ inside, $e^{-\kappa|x|}$ outside, with

```math
l = \frac{\sqrt{2m(E + V_0)}}{\hbar}, \qquad \kappa = \frac{\sqrt{-2mE}}{\hbar}, \qquad (la)^2 + (\kappa a)^2 = \gamma_0^2 \equiv \frac{2mV_0a^2}{\hbar^2}
```

Matching value and slope at $a$ gives $\kappa = l\tan la$ for even states and $\kappa = -l\cot la$ for odd ones. Each quarter wave more in the well brings one more state, so there are $\lceil 2\gamma_0/\pi\rceil$ of them, and never fewer than one. The library finds each root by bisection between the poles, where there is exactly one. The conditions and the count are [proved in Lean](proofs.md#the-finite-well).

```python
well = qm.wells.finite(V0=10, a=1)
well.count                                      # 3
[s["E"] for s in well.bound_states()]           # [-9.1803, -6.7791, -3.0542]
[s["parity"] for s in well.bound_states()]      # ['even', 'odd', 'even']
```

```js
const well = qm.wells.finite({ V0: 10, a: 1 });
well.count;                                     // 3
well.boundStates().map((s) => s.E);             // [-9.1803, -6.7791, -3.0542]
well.boundStates().map((s) => s.parity);        // ["even", "odd", "even"]
```

```julia
well = qm.Wells.finite(V0 = 10, a = 1)
well.count                                      # 3
[s.E for s in qm.bound_states(well)]            # [-9.1803, -6.7791, -3.0542]
[s.parity for s in qm.bound_states(well)]       # [:even, :odd, :even]
```

```wl
well = WellsFinite[10., 1.];
well["count"]                                   (* 3 *)
Lookup[well["bound_states"], "E"]               (* {-9.1803, -6.7791, -3.0542} *)
Lookup[well["bound_states"], "parity"]          (* {"even", "odd", "even"} *)
```

`wells.harmonic(omega)` is the third well in closed form ([proofs](proofs.md#the-oscillator)). Its levels count from 0, those of the square wells from 1, and `n_min` says which.

## Adding states up

Each energy state only turns its phase, $e^{-iE_nt/\hbar}$, so a sum of them is known at any time without solving anything:

```math
\Psi(x, t) = \sum_n c_n \psi_n(x)\,e^{-iE_nt/\hbar}
```

Probabilities move only through differences of energy. Two states beat with the period $2\pi\hbar/|E_m - E_n|$, and everything that moves in the infinite well comes back after $2\pi\hbar/E_1$, because every $E_n/E_1$ is a whole number ([proof](proofs.md#the-infinite-well)).

```python
state = qm.superpose(box, [1, 1])
state.mean_energy, state.delta_energy           # (12.337, 7.402)
state.beat_period(1, 2)                         # 0.4244
x = np.linspace(0, 1, 201)
again = state.density(x, 2 * np.pi / box.energy(1))
np.max(abs(again - state.density(x))) < 1e-12   # True
```

```js
const state = qm.superpose({ basis: box, coeffs: [1, 1] });
[state.meanEnergy, state.deltaEnergy];          // [12.337, 7.402]
state.beatPeriod(1, 2);                         // 0.4244
```

```julia
state = qm.superpose(box, [1, 1])
(state.mean_energy, state.delta_energy)         # (12.337, 7.402)
qm.beat_period(state, 1, 2)                     # 0.4244
x = range(0, 1, 201)
again = qm.density.(state, x, 2π / qm.energy(box, 1))
maximum(abs.(again .- qm.density.(state, x))) < 1e-12   # true
```

```wl
state = Superpose[box, {1, 1}];
{state["mean_energy"], state["delta_energy"]}   (* {(5 Pi^2)/4, (3 Pi^2)/4} *)
state["beat_period", 1, 2]                      (* 4/(3 Pi) *)
x = Range[0., 1, 1/200];
again = state["density", x, 2 Pi/box["energy", 1]];
Max[Abs[again - state["density", x]]] < 10^-12  (* True *)
```

`psi_map(x, t)` fills a whole space-time picture at once, which is how the [quantum carpet](https://tonyxtyan.github.io/QMKit/demo/carpet/) is made.

## Any potential

On a grid with walls, replace the second derivative by $(\psi_{j+1} - 2\psi_j + \psi_{j-1})/dx^2$. The Hamiltonian is then a matrix with three diagonals, and `solve1d.eigen` finds its lowest states. A double well shows what a closed form cannot:

```python
grid = qm.Grid.dirichlet(n=799, x_min=-6, x_max=6)
V = 0.5 * (grid.x**2 - 4)**2
low = qm.solve1d.eigen(V, grid, count=4)
low["energies"]                                 # [1.9317, 1.9325, 5.4363, 5.4941]
```

```js
const grid = qm.Grid.dirichlet({ n: 799, xMin: -6, xMax: 6 });
const V = grid.x.map((x) => 0.5 * (x * x - 4) ** 2);
const low = qm.solve1d.eigen({ V, grid, count: 4 });
low.energies;                                   // [1.9317, 1.9325, 5.4363, 5.4941]
```

```julia
grid = qm.DirichletGrid(n = 799, x_min = -6, x_max = 6)
V = 0.5 .* (grid.x .^ 2 .- 4) .^ 2
low = qm.Solve1D.eigen(V, grid, count = 4)
low.energies                                    # [1.9317, 1.9325, 5.4363, 5.4941]
```

```wl
grid = GridDirichlet[799, -6, 6];
v = (grid["x"]^2 - 4)^2/2;
low = Solve1DEigen[v, grid, "count" -> 4];
low["energies"]                                 (* {1.9317, 1.9325, 5.4363, 5.4941} *)
```

The levels come in pairs. A particle in one hollow is an equal mix of the two states of a pair, so it tunnels across in half a beat, $\pi\hbar/(E_2 - E_1)$. The upper pair lies higher, sees a thinner barrier and is split 76 times as far.

The stencil errs by $\frac{1}{12}dx^2\psi''''$, so the energies are second order in $dx$, and too low on a fine grid, because a wave on a lattice has less kinetic energy than $\hbar^2k^2/2m$:

```python
def ground(n):
    g = qm.Grid.dirichlet(n, -6, 6)
    return qm.solve1d.eigen(0.5 * g.x**2, g, count=1)["energies"][0]

ground(199)                                     # 0.49989  exact is 0.5
(0.5 - ground(199)) / (0.5 - ground(399))       # 4.00
```

```julia
function ground(n)
    g = qm.DirichletGrid(n = n, x_min = -6, x_max = 6)
    return qm.Solve1D.eigen(0.5 .* g.x .^ 2, g, count = 1).energies[1]
end

ground(199)                                     # 0.49989  exact is 0.5
(0.5 - ground(199)) / (0.5 - ground(399))       # 4.00
```

```wl
ground[n_] := With[{g = GridDirichlet[n, -6, 6]}, First[Solve1DEigen[g["x"]^2/2, g, "count" -> 1]["energies"]]]

ground[199]                                     (* 0.49989  exact is 0.5 *)
(0.5 - ground[199])/(0.5 - ground[399])         (* 4.00 *)
```

In a potential without jumps, a level is [never too low by more than](proofs.md#energy-levels-on-a-grid)

```math
dx^2\left(\frac{m\,(E - V_\text{min})^2}{3\hbar^2} + \frac{V''_\text{max}}{12}\right)
```

with the lowest $V$ and the largest $V''$ between the walls, or 0 if $V''$ is negative everywhere. For `ground(199)` that is 0.0006, and the energy is 0.0001 off. In an empty box the true error comes to half the bound. For the lowest pair of the double well above it is 40 times smaller, because $V''$ is largest at the walls, where the wave hardly is. On a grid of a few points a level can also come out too high, which has a bound of the same kind.

Where $V$ jumps, a level is only as good as the place of the jump, which the grid does not know better than to $dx$. Take a well of depth 10 between $-1$ and $1$, with walls at $\pm4$ and points 0.05 apart. The points at $\pm1$ lie right on its edges. If they get the depth of the well, the lowest level is 0.034 too low. If they get the mean of both sides, $-5$, it is 0.0015 off, and that error falls as $dx^2$. Edges halfway between two points do as well. For a jump there is [a bound](proofs.md#energy-levels-on-a-grid) too.

**Shooting** shows why energies are discrete. `solve1d.shoot` starts at the left wall with $\psi = 0$, integrates across at an energy of your choice, and returns by how much it misses the right wall. The miss changes sign at each level:

```python
g = qm.Grid.dirichlet(399, 0, 1)
[qm.solve1d.shoot(0 * g.x, g, E)["mismatch"] > 0 for E in (4.93, 4.94)]    # [True, False]
```

```julia
g = qm.DirichletGrid(n = 399, x_min = 0, x_max = 1)
[qm.Solve1D.shoot(0 .* g.x, g, E).mismatch > 0 for E in (4.93, 4.94)]    # [true, false]
```

```wl
g = GridDirichlet[399, 0, 1];
Table[Solve1DShoot[0 g["x"], g, e]["mismatch"] > 0, {e, {4.93, 4.94}}]    (* {True, False} *)
```

## Walls of any shape

On a plane there is a closed form for a rectangle, a disc, a few triangles, and little else. `solve2d.eigen` takes any potential on a `Grid2D` and walls of any shape. The walls come as a second array, `region`: positive inside, negative outside, and zero on the wall, such as the distance to it. The wall then stands between two points, where the values on either side of it say, and not on the nearest point. A round box:

```python
disc = qm.Grid2D.periodic(n=90, length=2.2)
r = np.hypot(disc.x[:, None], disc.y[None, :])
drum = qm.solve2d.eigen(0 * r, disc, region=1 - r, count=4)
np.sqrt(2 * drum["energies"])                   # [2.4047, 3.8308, 3.8308, 5.1328]
```

```js
const disc = qm.Grid2D.periodic({ n: 90, length: 2.2 });
const inside = Float64Array.from({ length: disc.size }, (_, q) => 1 - Math.hypot(disc.x[Math.floor(q / disc.ny)], disc.y[q % disc.ny]));
const drum = qm.solve2d.eigen({ V: new Float64Array(disc.size), grid: disc, region: inside, count: 4 });
drum.energies.map((E) => Math.sqrt(2 * E));     // [2.4047, 3.8308, 3.8308, 5.1328]
```

```julia
disc = qm.Grid2D(n = 90, length = 2.2)
r = hypot.(disc.x, disc.y')
drum = qm.Solve2D.eigen(0 .* r, disc, 1 .- r, count = 4)
sqrt.(2 .* drum.energies)                       # [2.4047, 3.8308, 3.8308, 5.1328]
```

```wl
disc = Grid2DPeriodic[90, 2.2];
r = Outer[Sqrt[#1^2 + #2^2] &, disc["x"], disc["y"]];
drum = Solve2DEigen[0 r, disc, 1 - r, "count" -> 4];
Sqrt[2 drum["energies"]]                        (* {2.4047, 3.8308, 3.8308, 5.1328} *)
```

These are the wavenumbers, and the exact ones are the zeros of the Bessel functions, 2.4048, 3.8317 twice, and 5.1356. They are also the frequencies of a round drum in units of the wave speed on its skin over its radius: an ideal skin obeys the same equation, $\nabla^2\psi = -k^2\psi$. Its pitch goes with $k$, though, and the quantum energy with $k^2$.

Two states of one energy are both found, and where the walls make separate rooms, each state lives in one of them. Halving $dx$ cuts the error by about four. A corner that points inwards bends the wave sharply, and there the error falls more slowly.

In the [eigenstate sandbox](https://tonyxtyan.github.io/QMKit/demo/eigenstates/) you draw the walls with a finger.

## Scattering

`scatter.barrier`, `scatter.well` and `scatter.step` are the closed forms, with the geometry in [Conventions](../spec/conventions.md#4-wells-barriers-steps). $T$ and $R$ are shares of the current and not of $|\psi|^2$, so they add up to 1 at a step too, where the speed changes:

```math
T = \frac{k_\text{out}}{k_\text{in}}\,|t|^2
```

The closed forms, and the sum for a step, are [proved in Lean](proofs.md#steps-barriers-and-wells).

For anything made of flat pieces there is `scatter.piecewise`. Inside a piece with wavenumber $q$ the solution at one end follows from that at the other,

```math
\begin{pmatrix}\psi\\ \psi'\end{pmatrix}_{\!x+d} =
\begin{pmatrix}\cos qd & \sin(qd)/q\\ -q\sin qd & \cos qd\end{pmatrix}
\begin{pmatrix}\psi\\ \psi'\end{pmatrix}_{\!x}
```

and $\psi$ and $\psi'$ are continuous, so the pieces multiply. Below a barrier $q$ is imaginary and the same matrix holds.

Two barriers do not simply multiply their chances. Between them the wave runs to and fro, and where a round trip adds up in step, two poor barriers become transparent:

```python
one = qm.scatter.barrier(V0=6, a=0.5)
two = qm.scatter.piecewise(edges=[0, 0.5, 2.5, 3], V=[0, 6, 0, 6, 0])

one.T(0.718)**2                                 # 0.0044
two.solve(0.718).T                              # 1.0000
two.solve(1.0).T                                # 0.0081
```

```js
const one = qm.scatter.barrier({ V0: 6, a: 0.5 });
const two = qm.scatter.piecewise({ edges: [0, 0.5, 2.5, 3], V: [0, 6, 0, 6, 0] });

one.T(0.718) ** 2;                              // 0.0044
two.solve(0.718).T;                             // 1.0000
two.solve(1.0).T;                               // 0.0081
```

```julia
one = qm.Scatter.barrier(V0 = 6, a = 0.5)
two = qm.Scatter.piecewise(edges = [0, 0.5, 2.5, 3], V = [0, 6, 0, 6, 0])

qm.T(one, 0.718)^2                              # 0.0044
qm.solve(two, 0.718).T                          # 1.0000
qm.solve(two, 1.0).T                            # 0.0081
```

```wl
one = ScatterBarrier[6, 0.5];
two = ScatterPiecewise[{0, 0.5, 2.5, 3}, {0, 6, 0, 6, 0}];

one["T", 0.718]^2                               (* 0.0044 *)
two["solve", 0.718]["T"]                        (* 1.0000 *)
two["solve", 1.0]["T"]                          (* 0.0081 *)
```

![Transmission through two barriers against energy, on a logarithmic scale: narrow peaks that reach 1 at energies of about 0.72 and 2.8, far above the product of the two barriers taken alone.](figures/resonance.svg)

`solve(E).psi(x)` gives the wave everywhere, so you can see how high it stands between the barriers on a peak.

## Hydrogen

An electron at a distance $a$ has the potential energy $-ke^2/a$, and pays about $\hbar^2/2ma^2$ for being held there. The sum is least at the Bohr radius $a = \hbar^2/mke^2$, and the exact levels are

```math
E_n = -\frac{\hbar^2}{2ma^2}\,\frac{1}{n^2}
```

`qm.hydrogen()` works in atomic units. States are `[n, l, m]`, and `psi` takes Cartesian points.

```python
atom = qm.hydrogen()
atom.energy(1), atom.energy(2)                  # (-0.5, -0.125)
atom.mean_r(1, 0), atom.mean_r(2, 1)            # (1.5, 5.0)
abs(atom.psi([1, 0, 0], 0, 0, 0))**2            # 0.3183  1/pi, at the nucleus
atom.position_matrix([2, 1, 0], [1, 0, 0])[2].real    # 0.7449  <2p0|z|1s>
```

```js
const atom = qm.hydrogen();
[atom.energy(1), atom.energy(2)];               // [-0.5, -0.125]
[atom.meanR(1, 0), atom.meanR(2, 1)];           // [1.5, 5.0]
atom.positionMatrix([2, 1, 0], [1, 0, 0])[2].re;    // 0.7449  <2p0|z|1s>
```

```julia
atom = qm.hydrogen()
(qm.energy(atom, 1), qm.energy(atom, 2))        # (-0.5, -0.125)
(qm.mean_r(atom, 1, 0), qm.mean_r(atom, 2, 1))  # (1.5, 5.0)
abs2(qm.psi(atom, (1, 0, 0), 0, 0, 0))          # 0.3183  1/pi, at the nucleus
real(qm.position_matrix(atom, (2, 1, 0), (1, 0, 0))[3])    # 0.7449  <2p0|z|1s>
```

```wl
atom = Hydrogen[];
{atom["energy", 1], atom["energy", 2]}          (* {-1/2, -1/8} *)
{atom["mean_r", 1, 0], atom["mean_r", 2, 1]}    (* {3/2, 5} *)
Abs[atom["psi", {1, 0, 0}, 0, 0, 0]]^2          (* 1/Pi  at the nucleus *)
atom["position_matrix", {2, 1, 0}, {1, 0, 0}]   (* {0, 0, (128 Sqrt[2])/243}  <2p0|z|1s> is the last, 0.7449 *)
```

The last number is what makes the atom shine: a mix of 1s and 2p has a charge that swings, and `position_matrix` is how far. It and the mean radius are [proved in Lean](proofs.md#hydrogen). The [hydrogen lab](https://tonyxtyan.github.io/QMKit/demo/hydrogen/) shows the swing.
