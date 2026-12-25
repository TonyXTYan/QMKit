# Evolving a wave

The Schrödinger equation in time, $`i\hbar\,\partial_t\psi = (T + V)\psi`$, is solved by $\psi(t + dt) = e^{-i(T + V)dt/\hbar}\psi(t)$. For a wave on a grid that is [proved in Lean](proofs.md#evolution-in-time). This page derives the method that `evolve1d` and `evolve2d` use for that exponential, and says how to choose the step, let waves leave, and count what left.

## The split step

Each half of the Hamiltonian is easy by itself. $V$ is diagonal in $x$, so $e^{-iV dt/\hbar}$ is a phase at each point. $T = p^2/2m$ is diagonal in $k$, so $e^{-iT dt/\hbar}$ is a phase at each wavenumber, with a transform either side. The two do not commute, and applying one after the other is wrong at order $dt^2$ in each step. Putting half of $V$ on either side makes the step symmetric in time, which removes every even order of the error:

```math
e^{-i(T+V)dt/\hbar} = e^{-iV dt/2\hbar}\; e^{-iT dt/\hbar}\; e^{-iV dt/2\hbar} + O(dt^3)
```

After a fixed time $t$ there are $t/dt$ steps, so the error is of order $dt^2$. Two properties hold exactly, whatever the step:

- Every factor is a phase, so the norm stays 1 to round-off. A norm that holds is therefore no sign of a good step.
- A step by $-dt$ undoes a step by $dt$, so you can run a wave backwards.

Take an oscillator, where the exact state is known, and halve the step:

```python
import numpy as np
import qmkit as qm

grid = qm.Grid.periodic(n=256, length=40)
well = qm.wells.harmonic(omega=1)
state = qm.superpose(well, [1, 1, 1j])

def error(dt):
    evolve = qm.evolve1d.split_step(grid, 0.5 * grid.x**2, dt)
    psi = evolve.step(state.psi(grid.x), round(1 / dt))
    return grid.norm(psi - state.psi(grid.x, 1))

error(0.1)                 # 1.42e-3
error(0.05)                # 3.55e-4
error(0.1) / error(0.05)   # 4.00
```

```js
import * as qm from "./qmkit.js";

const grid = qm.Grid.periodic({ n: 256, length: 40 });
const well = qm.wells.harmonic({ omega: 1 });
const state = qm.superpose({ basis: well, coeffs: [1, 1, { re: 0, im: 1 }] });

function error(dt) {
  const V = grid.x.map((x) => 0.5 * x * x);
  const psi = qm.evolve1d.splitStep({ grid, V, dt }).step(state.psi(grid.x), Math.round(1 / dt));
  const exact = state.psi(grid.x, 1);
  return grid.norm({ re: psi.re.map((v, i) => v - exact.re[i]), im: psi.im.map((v, i) => v - exact.im[i]) });
}

error(0.1);                // 1.42e-3
error(0.05);               // 3.55e-4
error(0.1) / error(0.05);  // 4.00
```

```julia
import QMKit as qm

grid = qm.PeriodicGrid(n = 256, length = 40)
well = qm.Wells.harmonic(omega = 1)
state = qm.superpose(well, [1, 1, im])

function miss(dt)
    stepper = qm.Evolve1D.split_step(grid, 0.5 .* grid.x .^ 2, dt)
    psi = qm.step(stepper, qm.psi.(state, grid.x), round(Int, 1 / dt))
    return qm.norm(grid, psi .- qm.psi.(state, grid.x, 1))
end

miss(0.1)                 # 1.42e-3
miss(0.05)                # 3.55e-4
miss(0.1) / miss(0.05)    # 4.00
```

```wl
Needs["QMKit`"]

grid = GridPeriodic[256, 40];
well = WellsHarmonic[1];
state = Superpose[well, {1, 1, I}];

miss[dt_] := Module[{stepper = Evolve1DSplitStep[grid, grid["x"]^2/2, dt], psi},
  psi = stepper["step", state["psi", grid["x"]], Round[1/dt]];
  grid["norm", psi - state["psi", grid["x"], 1]]]

miss[0.1]                  (* 1.42*^-3 *)
miss[0.05]                 (* 3.55*^-4 *)
miss[0.1]/miss[0.05]       (* 4.00 *)
```

## Choosing the step

The error comes from the commutator of $T$ and $V$, so it grows with how steep the potential is and how fast the wave crosses it. A step is a fair first guess when the phases it applies are well below 1 for the energies that take part:

```math
\frac{V dt}{\hbar} \ll 1, \qquad \frac{\hbar k^2 dt}{2m} \ll 1
```

Then halve it and see whether the number you want moves. Do the same with the spacing. The two errors are independent, so a finer grid does not repair a long step.

With $V = 0$ the step is exact and any $dt$ will do.

## Edges that absorb

The grid is a ring: what leaves on the right comes back on the left. If the wave would reach an edge, give it a layer to die in. `absorbing_mask(grid, width)` is 1 inside and falls smoothly to 0 across that width at each end, and the stepper multiplies it in after every step.

```python
grid = qm.Grid.periodic(n=512, length=80)
packet = qm.packets.free_gaussian(sigma0=2, k0=3)
free = np.zeros(grid.n)

def left_over(width):
    mask = qm.evolve1d.absorbing_mask(grid, width)
    psi = qm.evolve1d.split_step(grid, free, dt=0.01, mask=mask).step(packet.psi(grid.x), 3000)
    return grid.norm(psi)**2

left_over(2)               # 2.7e-3
left_over(5)               # 4.4e-6
```

```julia
grid = qm.PeriodicGrid(n = 512, length = 80)
packet = qm.Packets.free_gaussian(sigma0 = 2, k0 = 3)

function left_over(width)
    mask = qm.Evolve1D.absorbing_mask(grid, width)
    stepper = qm.Evolve1D.split_step(grid, zeros(grid.n), 0.01; mask)
    return qm.norm(grid, qm.step(stepper, qm.psi.(packet, grid.x), 3000))^2
end

left_over(2)              # 2.7e-3
left_over(5)              # 4.4e-6
```

```wl
grid = GridPeriodic[512, 80];
packet = PacketsFreeGaussian[2, "k0" -> 3];

leftOver[width_] := Module[{mask = Evolve1DAbsorbingMask[grid, width], stepper},
  stepper = Evolve1DSplitStep[grid, 0 grid["x"], 0.01, "mask" -> mask];
  grid["norm", stepper["step", packet["psi", grid["x"]], 3000]]^2]

leftOver[2]                (* 2.7*^-3 *)
leftOver[5]                (* 4.4*^-6 *)
```

By $t = 30$ the packet has travelled 90 units, past the edge at 40. A layer much wider than the wavelength, here $2\pi/3$, takes nearly all of it. A thin one is itself an obstacle, and sends some back.

A mask acts once for each step, so what it does in a given time depends on $dt$. Settle on the step first and then on the width.

## Two dimensions

`evolve2d` is the same on a `Grid2D`. Both axes need a power of two of points. Here is a double slit: a wall with two openings, a packet, and a layer round the edge that plays the detector.

```python
grid = qm.Grid2D.periodic(n=(256, 256), length=(40, 40))
openings = grid.gy.coverage(-2.5, -1.5) + grid.gy.coverage(1.5, 2.5)
wall = grid.product(grid.gx.coverage(-0.5, 0.5), 1 - openings)

psi = grid.product(qm.packets.free_gaussian(2, x0=-8, k0=5).psi(grid.x),
                   qm.packets.free_gaussian(3).psi(grid.y))
mask = qm.evolve2d.absorbing_mask(grid, width=(5, 3))
evolve = qm.evolve2d.split_step(grid, 60 * wall, dt=0.005, mask=mask)

hits = np.zeros(grid.shape)
psi = evolve.step(psi, 1200, absorbed=hits)

grid.norm(psi)**2 + grid.integrate(hits)          # 1.000000
beyond = hits * (grid.x[:, None] > 0)
grid.integrate(beyond)                            # 0.205  got through
```

```js
{
  const grid = qm.Grid2D.periodic({ n: [256, 256], length: [40, 40] });
  const [low, high] = [grid.gy.coverage(-2.5, -1.5), grid.gy.coverage(1.5, 2.5)];
  const wall = grid.product(grid.gx.coverage(-0.5, 0.5), low.map((v, j) => 1 - v - high[j]));

  let psi = grid.product(qm.packets.freeGaussian({ sigma0: 2, x0: -8, k0: 5 }).psi(grid.x),
                         qm.packets.freeGaussian({ sigma0: 3 }).psi(grid.y));
  const mask = qm.evolve2d.absorbingMask({ grid, width: [5, 3] });
  const evolve = qm.evolve2d.splitStep({ grid, V: wall.map((v) => 60 * v), dt: 0.005, mask });

  const hits = new Float64Array(grid.size);
  psi = evolve.step(psi, 1200, hits);

  grid.norm(psi) ** 2 + grid.integrate(hits);     // 1.000000
  const beyond = hits.map((v, at) => (grid.x[Math.floor(at / grid.ny)] > 0 ? v : 0));
  grid.integrate(beyond);                         // 0.205  got through
}
```

```julia
grid = qm.Grid2D(n = 256, length = 40)
openings = qm.coverage(grid.gy, -2.5, -1.5) .+ qm.coverage(grid.gy, 1.5, 2.5)
wall = qm.product(grid, qm.coverage(grid.gx, -0.5, 0.5), 1 .- openings)

psi = qm.product(grid, qm.psi.(qm.Packets.free_gaussian(sigma0 = 2, x0 = -8, k0 = 5), grid.x),
                 qm.psi.(qm.Packets.free_gaussian(sigma0 = 3), grid.y))
mask = qm.Evolve2D.absorbing_mask(grid, (5, 3))
stepper = qm.Evolve2D.split_step(grid, 60 .* wall, 0.005; mask)

hits = zeros(size(grid))
psi = qm.step(stepper, psi, 1200; absorbed = hits)

qm.norm(grid, psi)^2 + qm.integrate(grid, hits)   # 1.000000
beyond = hits .* (grid.x .> 0)
qm.integrate(grid, beyond)                        # 0.205  got through
```

```wl
grid = Grid2DPeriodic[256, 40];
openings = grid["gy"]["coverage", -2.5, -1.5] + grid["gy"]["coverage", 1.5, 2.5];
wall = grid["product", grid["gx"]["coverage", -0.5, 0.5], 1 - openings];

start = grid["product", PacketsFreeGaussian[2, -8, 5]["psi", grid["x"]], PacketsFreeGaussian[3]["psi", grid["y"]]];
mask = Evolve2DAbsorbingMask[grid, {5, 3}];
stepper = Evolve2DSplitStep[grid, 60 wall, 0.005, "mask" -> mask];

{psi, hits} = stepper["step", start, 1200, 0 wall];     (* what the mask takes is added to the array given last *)

grid["norm", psi]^2 + grid["integrate", hits]           (* 1.000000 *)
beyond = hits UnitStep[grid["x"]];
grid["integrate", beyond]                               (* 0.205  got through *)
```

`absorbed` collects $|\psi|^2(1 - \text{mask}^2)$ at every step, where it was lost. So the books close, and `hits * grid.dA` is the chance of a click in each cell. Added up along the way to the screen, it shows the fringes:

![Clicks along the screen behind the double slit: a central peak at y = 0, peaks at about -5 and 5 with two thirds of its height, and smaller ones further out.](figures/fringes.svg)

The fringes stand where they should. Two slits a distance $s = 4$ apart are in step where $s\sin\theta = \lambda = 2\pi/5$, so $\sin\theta = 0.31$, and some 16 units behind the wall, where most of the wave is absorbed, that is 5 units off the axis. The [double slit lab](https://tonyxtyan.github.io/QMKit/demo/double-slit/) runs the same calculation.

## A magnetic field

A vector potential changes $T$ to $(p - A)^2/2m$. Pass `A` as a pair of arrays on the grid, the potential times the charge. The two parts of the kinetic energy no longer commute, so a step has five factors, $V/2,\ x/2,\ y,\ x/2,\ V/2$, and is still second order.

Along one axis a vector potential is only a change of phase: with $`\Lambda(x) = \int^x A\,dx'`$,

```math
(p - A)\,e^{i\Lambda/\hbar}f = e^{i\Lambda/\hbar}\,p f
```

So each factor undoes the phase, turns each $k$ as before, and puts the phase back. It is exact in itself, which keeps the step unitary and independent of the gauge.

That is all it takes for the Aharonov–Bohm effect. `flux_tube` is the potential of a thin coil. Outside the coil the field is zero, yet $\oint A\cdot dl = \Phi$ round it, so two ways past the coil differ in phase by $q\Phi/\hbar$:

```python
grid = qm.Grid2D.periodic(n=128, length=32)
A = qm.evolve2d.flux_tube(grid, flux=0.5, radius=1)          # half a flux quantum
start = grid.product(qm.packets.free_gaussian(1, x0=6).psi(grid.x),
                     qm.packets.free_gaussian(1, k0=3).psi(grid.y))
nothing = np.zeros(grid.shape)
angle = np.arctan2(grid.y[None, :], grid.x[:, None])

with_coil = qm.evolve2d.split_step(grid, nothing, 0.01, A=A).step(start * np.exp(0.5j * angle), 50)
without = qm.evolve2d.split_step(grid, nothing, 0.01).step(start, 50)
np.max(abs(abs(with_coil)**2 - abs(without)**2)) < 1e-6      # True  a wave on one side feels nothing
grid.norm(with_coil - without * np.exp(0.5j * angle)) < 1e-4   # True  but it has the phase
```

```julia
grid = qm.Grid2D(n = 128, length = 32)
A = qm.Evolve2D.flux_tube(grid, 0.5, 1)                      # half a flux quantum, in a coil of radius 1
start = qm.product(grid, qm.psi.(qm.Packets.free_gaussian(sigma0 = 1, x0 = 6), grid.x),
                   qm.psi.(qm.Packets.free_gaussian(sigma0 = 1, k0 = 3), grid.y))
nothing_there = zeros(size(grid))
turn = cis.(atan.(transpose(grid.y), grid.x) ./ 2)           # half the angle round the coil

with_coil = qm.step(qm.Evolve2D.split_step(grid, nothing_there, 0.01; A), start .* turn, 50)
without = qm.step(qm.Evolve2D.split_step(grid, nothing_there, 0.01), start, 50)
maximum(abs.(abs2.(with_coil) .- abs2.(without))) < 1e-6     # true  a wave on one side feels nothing
qm.norm(grid, with_coil .- without .* turn) < 1e-4           # true  but it has the phase
```

```wl
grid = Grid2DPeriodic[128, 32];
a = Evolve2DFluxTube[grid, 1/2, 1];                              (* half a flux quantum, in a coil of radius 1 *)
start = grid["product", PacketsFreeGaussian[1, 6]["psi", grid["x"]], PacketsFreeGaussian[1, 0, 3]["psi", grid["y"]]];
nothing = ConstantArray[0, grid["shape"]];
turn = Exp[I/2 Outer[Arg[#1 + I #2] &, grid["x"], grid["y"]]];   (* half the angle round the coil *)

withCoil = Evolve2DSplitStep[grid, nothing, 0.01, "A" -> a]["step", start turn, 50];
without = Evolve2DSplitStep[grid, nothing, 0.01]["step", start, 50];
Max[Abs[Abs[withCoil]^2 - Abs[without]^2]] < 10^-6               (* True  a wave on one side feels nothing *)
grid["norm", withCoil - without turn] < 10^-4                    (* True  but it has the phase *)
```

Let a wave pass on both sides, and the phase becomes a shift of the fringes. The [Aharonov–Bohm lab](https://tonyxtyan.github.io/QMKit/demo/aharonov-bohm/) does that.

## A potential that changes in time

A stepper is built for one potential. For one that changes, build a stepper for each step, with the potential in the middle of it. That keeps the second order. An oscillator pushed by a force $F\sin\omega t$ follows its classical path exactly, so this can be checked:

```python
grid = qm.Grid.periodic(n=256, length=30)
F, omega, dt = 0.5, 2.0, 0.01

psi = qm.wells.harmonic(omega=1).psi(0, grid.x)
for j in range(300):
    t = (j + 0.5) * dt
    V = 0.5 * grid.x**2 - F * np.sin(omega * t) * grid.x
    psi = qm.evolve1d.split_step(grid, V, dt).step(psi)

grid.moments(psi)["mean"]                             # 0.0936
F * (omega * np.sin(3) - np.sin(omega * 3)) / (omega**2 - 1)    # 0.0936
```

```julia
grid = qm.PeriodicGrid(n = 256, length = 30)
F, omega, dt = 0.5, 2.0, 0.01

function pushed(psi, steps)
    for j in 1:steps
        t = (j - 0.5) * dt
        V = 0.5 .* grid.x .^ 2 .- F * sin(omega * t) .* grid.x
        psi = qm.step(qm.Evolve1D.split_step(grid, V, dt), psi)
    end
    return psi
end

psi = pushed(qm.psi.(qm.Wells.harmonic(omega = 1), 0, grid.x), 300)
qm.moments(grid, psi).mean                                   # 0.0936
F * (omega * sin(3) - sin(omega * 3)) / (omega^2 - 1)        # 0.0936
```

```wl
grid = GridPeriodic[256, 30];
{f, omega, dt} = {0.5, 2, 0.01};

psi = WellsHarmonic[1]["psi", 0, grid["x"]];
Do[v = grid["x"]^2/2 - f Sin[omega (j - 1/2) dt] grid["x"];
  psi = Evolve1DSplitStep[grid, v, dt]["step", psi], {j, 300}]

grid["moments", psi]["mean"]                                     (* 0.0936 *)
f (omega Sin[3] - Sin[omega 3])/(omega^2 - 1)                    (* 0.0936 *)
```

Building a stepper costs about as much as a step. Potentials that know their own time are planned.

## Atoms that push each other

A condensate is many atoms in one wave, and each of them feels all the others. On average that is one more potential, in proportion to how dense the atoms are, and the wave obeys the Gross–Pitaevskii equation:

```math
i\hbar\,\partial_t\psi = \Big(-\frac{\hbar^2}{2m}\partial_x^2 + V + g|\psi|^2\Big)\psi
```

The wave keeps $\int|\psi|^2dx = 1$, so $g$ holds the number of atoms as well. Atoms with $g > 0$ push each other away, and with $g < 0$ they pull.

`solve1d.condensate` finds the state of least energy, on a periodic grid. Its $\mu$ is the energy that one more atom would bring. In a trap a strong push makes the cloud wide and flat, until its density is the trap turned upside down, for which $\mu = (3g/4\sqrt2)^{2/3}$:

```python
grid = qm.Grid.periodic(n=256, length=24)
trap = 0.5 * grid.x**2
cloud = qm.solve1d.condensate(trap, grid, g=100)

cloud["mu"]                                           # 14.134
(3 * 100 / (4 * 2**0.5)) ** (2 / 3)                   # 14.116  the trap turned upside down
grid.moments(cloud["psi"])["sigma"]                   # 2.387  against 0.707 for atoms that do not push
```

```js
const ring = qm.Grid.periodic({ n: 256, length: 24 });
const trap = ring.x.map((x) => 0.5 * x * x);
const cloud = qm.solve1d.condensate({ V: trap, grid: ring, g: 100 });

cloud.mu;                                             // 14.134
((3 * 100) / (4 * Math.SQRT2)) ** (2 / 3);            // 14.116  the trap turned upside down
ring.moments(cloud.psi).sigma;                        // 2.387  against 0.707 for atoms that do not push
```

```julia
grid = qm.PeriodicGrid(n = 256, length = 24)
trap = 0.5 .* grid.x .^ 2
cloud = qm.Solve1D.condensate(trap, grid, 100)

cloud.mu                                              # 14.134
(3 * 100 / (4 * sqrt(2)))^(2 / 3)                     # 14.116  the trap turned upside down
qm.moments(grid, cloud.psi).sigma                     # 2.387  against 0.707 for atoms that do not push
```

```wl
grid = GridPeriodic[256, 24];
trap = grid["x"]^2/2;
cloud = Solve1DCondensate[trap, grid, 100];

cloud["mu"]                                           (* 14.134 *)
N[(3 100/(4 Sqrt[2]))^(2/3)]                          (* 14.116  the trap turned upside down *)
grid["moments", cloud["psi"]]["sigma"]                (* 2.387  against 0.707 for atoms that do not push *)
```

In time the same term goes into the step beside $V$, as `g`. A phase does not change $|\psi|^2$, so the density stays the same all through that factor, and the step is still of second order. Set the cloud aside by 1.5 and let go. However hard its atoms push each other, it swings as one particle would, at $1.5\cos t$:

```python
evolve = qm.evolve1d.split_step(grid, trap, dt=0.002, g=100)
later = evolve.step(np.roll(cloud["psi"], 16), 1000)  # 16 points are a distance of 1.5
grid.moments(later)["mean"]                           # -0.6242
1.5 * np.cos(2)                                       # -0.6242
```

```js
const aside = cloud.psi.map((_, i) => cloud.psi[(i + 240) % 256]); // 16 points are a distance of 1.5
const later = qm.evolve1d.splitStep({ grid: ring, V: trap, dt: 0.002, g: 100 }).step(aside, 1000);
ring.moments(later).mean;                             // -0.6242
1.5 * Math.cos(2);                                    // -0.6242
```

```julia
stepper = qm.Evolve1D.split_step(grid, trap, 0.002; g = 100)
later = qm.step(stepper, circshift(cloud.psi, 16), 1000)    # 16 points are a distance of 1.5
qm.moments(grid, later).mean                          # -0.6242
1.5cos(2)                                             # -0.6242
```

```wl
stepper = Evolve1DSplitStep[grid, trap, 0.002, "g" -> 100];
later = stepper["step", RotateRight[cloud["psi"], 16], 1000];    (* 16 points are a distance of 1.5 *)
grid["moments", later]["mean"]                        (* -0.6242 *)
1.5 Cos[2]                                            (* -0.6242 *)
```

Two lengths decide whether to believe a result. The spacing must be well below $\hbar/\sqrt{2mg|\psi|^2}$, the shortest distance over which such a cloud changes, and the box well above the size of the cloud. Refine the one, widen the other, and see whether $\mu$ stays. Atoms that pull each other gather in one place. If two places are equally good, as in an even double well, `condensate` picks one of them.

## Several levels at once

An atom can also change its inner state while it moves, and each state may feel another force. Then there is one wave for each level, and $V$ is a small matrix at every place. `evolve1d.coupled` takes it as rows, whose entries are numbers or arrays over the grid. It uses the same split step, with a small matrix in place of the phase of $V$. A `g` weighs the density of all levels together.

Two levels are pulled apart by opposite forces, $\pm x/2$, and joined by a coupling of 1. A packet in the first runs over the place where the two would cross. Fast atoms stay in their level there, and slow ones change over. Landau and Zener gave the share that stays, with $v = \sqrt{85}$ the speed at the crossing:

```python
line = qm.Grid.periodic(n=1024, length=80)
x = line.x
start = qm.packets.free_gaussian(sigma0=2, x0=-15, k0=10).psi(x)
two = qm.evolve1d.coupled(line, [[x / 2, 1], [1, -x / 2]], dt=0.005)
stays, changes = two.step([start, 0 * x], 600)

line.norm(stays)**2, line.norm(changes)**2            # (0.5060, 0.4940)
np.exp(-2 * np.pi / 85**0.5)                          # 0.5059
```

```js
const line = qm.Grid.periodic({ n: 1024, length: 80 });
const start = qm.packets.freeGaussian({ sigma0: 2, x0: -15, k0: 10 }).psi(line.x);
const two = qm.evolve1d.coupled({ grid: line, V: [[line.x.map((x) => x / 2), 1], [1, line.x.map((x) => -x / 2)]], dt: 0.005 });
const [stays, changes] = two.step([start, new Float64Array(1024)], 600);

[line.norm(stays) ** 2, line.norm(changes) ** 2];     // [0.5060, 0.4940]
Math.exp((-2 * Math.PI) / Math.sqrt(85));             // 0.5059
```

```julia
line = qm.PeriodicGrid(n = 1024, length = 80)
start = qm.psi.(qm.Packets.free_gaussian(sigma0 = 2, x0 = -15, k0 = 10), line.x)
two = qm.Evolve1D.coupled(line, [[line.x ./ 2, 1], [1, -line.x ./ 2]], 0.005)
stays, changes = qm.step(two, [start, zero(start)], 600)

[qm.norm(line, stays)^2, qm.norm(line, changes)^2]    # [0.5060, 0.4940]
exp(-2π / sqrt(85))                                   # 0.5059
```

```wl
line = GridPeriodic[1024, 80];
start = PacketsFreeGaussian[2, -15, 10]["psi", line["x"]];
two = Evolve1DCoupled[line, {{line["x"]/2, 1}, {1, -line["x"]/2}}, 0.005];
{stays, changes} = two["step", {start, 0 start}, 600];

{line["norm", stays]^2, line["norm", changes]^2}      (* {0.5060, 0.4940} *)
Exp[-2. Pi/Sqrt[85]]                                  (* 0.5059 *)
```

For levels without a place, see [Small systems](small-systems.md#levels-that-change).

## On the graphics card

A step costs a time that grows a little faster than the number of points, and past about $512 \times 512$ JavaScript no longer keeps up with a moving picture. [`qmkit-webgpu.js`](../js/qmkit-webgpu.js), beside `qmkit.js`, takes the same steps on the GPU, through WebGPU. Here a wave swings in a bowl, and after half a period it is on the other side:

```js
import * as webgpu from "./qmkit-webgpu.js";

const plane = qm.Grid2D.periodic({ n: 128, length: 24 });
const bowl = Float64Array.from({ length: plane.size }, (_, at) => (plane.x[at >> 7] ** 2 + plane.y[at & 127] ** 2) / 2);
const side = (x0) => qm.wells.harmonic({ omega: 1 }).psi(0, plane.x.map((x) => x - x0));

const stepper = await webgpu.splitStep({ grid: plane, V: bowl, dt: 0.01 });
stepper.on;                                     // "cpu"  or "gpu", where there is one
const there = await stepper.step(plane.product(side(3), side(0)), 314);
plane.moments(there).meanX;                     // -3.000
```

Everything is as with `evolve2d`, mask and vector potential included, except that you wait for the result. Without WebGPU the steps are JavaScript's own, so a page needs no second version.

On one Mac a step was 100 times as fast as JavaScript in Chrome at $256 \times 256$, and 260 times at $2048 \times 2048$. In Safari it was 63 and 200 times. Much of that is lost if you copy the wave back for every picture: in Chrome it is then 9 and 68 times. To keep it, let the steps run on with `load` and `run`, and draw from the buffer they leave the wave in, `stepper.wave`. The [CPU and GPU benchmark](https://tonyxtyan.github.io/QMKit/demo/gpu/) times all this on your own device, with WebAssembly and WebGL 2 beside it.

What it costs is precision. Shaders have 32-bit floats only. That is not where the error is: over a whole run of the double slit lab the wave ends within $10^{-5}$ of its peak of the one in double precision, while halving the time step moves it by $5 \times 10^{-3}$. But where you need the norm to ten digits, or to run a wave back to its start, stay with `evolve2d`.

In Julia the stepper works on whatever kind of array the potential is, so an array on the card should evolve there, in double precision too. [Its page](../julia/README.md#what-julia-adds) says how far that has been tried.

## What it does not do

One particle or one condensate, one or two dimensions, uniform periodic grids. No imaginary time and no adaptive step, and in two dimensions no $g$ and no levels. For the lowest states of one particle use [`solve1d.eigen`](states.md#any-potential) or [`solve2d.eigen`](states.md#walls-of-any-shape).
