# A quantum fluid under control

[A quantum fluid under control](https://tonyxtyan.github.io/QMKit/demo/quantum-fluid/) is a demo, and `js/fluid.js` the module under it: a flat box
of rubidium that can be stirred with beams of light, cooled or fed at length scales of your choice by a loop that watches its density, and taken apart
into vortices and sound while it runs. This page says how each part works, how it was tested, and what came of it.

```js
import { Fluid, rubidium } from "./js/fluid.js";
const gas = new Fluid({ n: 128, box: 108 });                     // 128 × 128 points, a box 108 healing lengths wide
gas.imprint([{ x: 0, y: -8, sign: 1 }, { x: 0, y: 8, sign: -1 }]); // two vortices that turn opposite ways
gas.cool({ rate: (k) => (k < 0.75 ? 0.05 : 0) });                // sound longer than 2π/0.75 fades as e^(−0.05 t)
gas.run(400);                                                    // to t = 100, in steps of 0.25
gas.vortices().length;                                           // 2
rubidium({ density: 60, squeeze: 4 }).length;                    // 0.327, the healing length in µm
```

## The demo

`demos/quantum-fluid.js` has the settings and the words, `demos/parts/fluid-run.js` the run and `demos/parts/fluid-view.js` the picture. The settings are in five groups:

| | |
|---|---|
| Fluid | eight ways to start, a square box, a round one or a ring, walls and pins, the healing length, the squeeze and the size of the box |
| Stir | beams in a circle, a comb or many paddles; a lattice of any wavelength whose depth swings, light that is random in space, or a box that is shaken; the width, the strength and the greatest speed of the beam in your hand; and a loop that feeds waves of one length |
| Loop | what takes sound out, how its potential damps, the band of lengths that it acts on, how strong it may be and how late it answers |
| Camera | the light, how hard it kicks the atoms, the share that is caught, the blur, how far the Kalman filter trusts a picture, how long it averages, and what it takes for a hole |
| View | which picture is large: the fluid, its waves in k-space, or the loop's potential in space or in k-space. The others can stand beside it as small ones. The colours of a density, which energies are drawn, how the spectrum is worked out, and over how long the spectrum and the number of vortices are averaged |

The spectrum goes from k = π/L, half a wave across the box, to nearly the shortest wave that the grid can hold. No axis shrinks while a run goes on, so that a curve that moves means a number that changes. A press on the name of a curve shows or hides it, and the
ends of the band in which the loop acts can be dragged in the spectrum. The energies are measured every 8 steps, vortices every 4, and spectra every 48, or 144 with the phase of the atoms.

A beam under a pointer follows it no faster than the speed that is set, 1.3 c at first, and time goes on as it does. So a fast stir and a slow one do different things to the fluid.

The colours Lipari are by Fabio Crameri, *Scientific colour maps*, [doi.org/10.5281/zenodo.1243862](https://doi.org/10.5281/zenodo.1243862), and Heat is that of Plots in Julia.

## The fluid

Atoms that are squeezed flat move in a plane, and at low temperature all of them share one wave, which follows the Gross–Pitaevskii equation

iħ ∂ψ/∂t = (−ħ²∇²/2m + V + g|ψ|²) ψ, g = g̃ħ²/m, g̃ = √(8π)·a/ℓ,

with the scattering length `a` and the thickness ℓ = √(ħ/mω) of the squeeze. The module counts in the fluid's own units: lengths in healing lengths ξ = 1/√(g̃n₀), times in ξ/c,
energies in μ = gn₀, and |ψ|² = 1 where nothing is in the way. Then only the size of the box in ξ is left. `rubidium` gives the units:

| Rubidium-87, squeezed by 4 kHz | 10 atoms/µm² | 60 atoms/µm² | 100 atoms/µm² |
|---|---|---|---|
| healing length ξ | 0.80 µm | 0.33 µm | 0.25 µm |
| speed of sound c | 0.91 mm/s | 2.24 mm/s | 2.89 mm/s |
| ξ/c | 0.88 ms | 0.15 ms | 0.09 ms |
| a box of 74 µm | 92 ξ | 227 ξ | 292 ξ |

Turbulence needs room between the box and ξ, so the demo starts at 60 atoms/µm². It has a slider for ξ, and the density follows from that. The model is one classical field. It has no atoms outside the condensate and no
correlations between atoms.

A step is a Strang splitting, as in [`evolve2d`](evolution.md), with the push of the atoms and everything that changes in time added to the potential. With points one
ξ apart a vortex keeps its speed to within what the tests can tell, and the energy drifts by less than a part in a million over 400 steps. A step of
dt turns the shortest wave on the grid by the phase π²dt/dx², and the push of the atoms on each other turns it by up to 2 arctan(dt) more. The two together have to stay below π, which
with points one ξ apart means dt < 0.266. Longer steps make a fluid at rest boil, so `Fluid` refuses them. `longestStep(dx)` is the limit.

## Other walls, starts and light

| | |
|---|---|
| `enclose(V)` | walls of another shape, such as a disc or a ring |
| `wind(times)` | the phase runs so many times round the middle: a flow that lasts, in a ring |
| `imprintRound(list, R)` | vortices between round walls, each with its image beyond the wall |
| `quench(length)` | phases drawn by lot that are alike over `length`, filled up with atoms: vortices of both signs, about 1/(4π·length²) to an area at first, and much sound |
| `stir(t => beams)`, `sway(t => waves)` | light that moves: beams, and plane waves `{ kx, ky, height, phase }` or a potential that leans, `{ tilt: [a, b] }` |

A lattice whose depth swings at the frequency of sound of its own length shakes that sound up. In step, its density grows as hk²t/2ω for a depth h.

## The loop

Let the loop make a potential V. The energy E of the fluid, without V, changes at the rate

dE/dt = −∫ V ∂n/∂t d²r.

So a potential that follows the change of the density, wave by wave, V_k = γ_k ∂n_k/∂t, takes out γ_k|∂n_k/∂t|² from each. For small waves the density obeys
∂²n_k/∂t² = −ω_k² n_k − (n₀k²/m)V_k, an oscillator with friction, and its amplitude fades as e^(−Γt) with Γ = n₀k²γ_k/2m. In the fluid's units

V_k = (2Γ(k)/k²) ∂n_k/∂t.

`cool({ rate })` takes Γ as a function of k. Where it is above zero the loop is a sink, and where it is below zero it feeds, up to the depth `most` that its potential may have.
That a potential in proportion to a velocity must cool is an old idea: Haine, Ferris, Close and Hope, *Physical Review A* 69, 013605 (2004), use it for a condensate as a whole.

**What it does to vortices.** A potential acts on the density, and the flow around a vortex does not change the density. What does is the core, a small hole that moves along.
How much closer a pair of vortices d apart comes while sound fades by a factor of e, as a share of d, by the tests' program:

| | d = 12 ξ | 16 ξ | 24 ξ |
|---|---|---|---|
| the loop, at every k | 0.8% | 0.4% | 0.1% |
| the loop, below k = 0.75/ξ | 0.4% | 0.2% | 0.06% |
| a warm cloud | 5.4% | 2.7% | 1.1% |

The warm cloud is the damped equation (i − γ)ħ ∂ψ/∂t = (H − μ)ψ with the γ that damps long waves as fast. So the loop is a sink for sound and leaves vortices nearly alone, and the more so
the farther apart they are. It is also the reason why it cannot be a sink for the flow of vortices at large scales.

**Delay.** An answer that comes a time T late damps a wave at the rate Γ cos(ω_k T), as long as Γ is small beside ω_k. Up to a quarter of a period, ω_k T < π/2, it still cools, though less. From there to three
quarters of a period it feeds the wave, about a whole period late it cools again, and so on in turns. Only the first of these bands is of use where waves of many lengths are there at once, so the rule is to keep
ω_k T < π/2 for every wave that the loop acts on. 

**Looking now and then.** Even with no delay the loop looks only every τ = 0.5 ξ/c, takes the change since the look before and holds its answer until the next. A wave then fades only as long as

2Γ(1 − cos ω_kτ)/(ω_k²τ) < cos ω_kτ,

and at larger Γ the loop feeds it. From ω_kτ = π/2 on, which is k = 2.14/ξ here, no Γ is small enough. `cool` gives each wave at most half of what this allows, and none beyond, whatever `rate` asks for:
`fastestFading` is the limit. The demo also looks more often, up to every step, when it is to act on waves so short that they need it. A loop with a camera knows how fast each wave changes at the
moment of the look, and its limit is wider: Γ < (ω_k/2) cot(ω_kτ/2), up to ω_kτ = π.

**Which waves, and how.** `rate(k, kx, ky)` can be any function, so the loop can act on a band of lengths, on a lattice of one length, or on waves along one direction. How it goes with k is what tells one way of damping from another:

| Γ goes as | the potential | |
|---|---|---|
| a constant | V_k ∝ (1/k²) ∂n_k/∂t | sound of every length in the band fades alike |
| k | V_k ∝ (1/k) ∂n_k/∂t | what thermal atoms do in three dimensions that scatter off the fluid without joining it, the energy damping of S. J. Rooney, P. B. Blakie and A. S. Bradley, *Physical Review A* 86, 053634 (2012) |
| k² | V ∝ ∂n/∂t | each place answers to its own density and needs to know of no other |

With `switched` the light at each place is on, off or the other way round and nothing between, as from an array of small mirrors. That cools as long as the light is weak. In a box of 50 ξ with sound of 0.3 radians, 8% of the sound's energy is left after 150 ξ/c with light of 0.01 μ,
18% with 0.03 μ, 90% with 0.12 μ, and with 0.2 μ there is 29% more than at the start. The light by itself is not to blame: if it had the sign of ∂n/∂t at every place and answered at once, it would take out V₀∫|∂n/∂t| d²r, however strong its depth V₀. What heats is
what stands between. The sign of the change within a band of lengths is not that of the change itself, and the answer is held until the next look. Without a band and with a look every 0.1 ξ/c, 21% is left at 0.2 μ.

## A loop that has to look

With `camera` the loop goes by pictures. Light of strength κ shows the density with a white noise of density 1/(4ηκ), blurred over `blur`, with η the share of the light that is caught. It must
also turn the phase of the atoms at random, with a density κ and blurred alike, as in [Calming a condensate](https://tonyxtyan.github.io/QMKit/demo/calm-condensate/). Each atom gains κħ²/(8π·blur⁴·m) of energy in a unit of time.

The loop takes every wave for an oscillator with Bogoliubov's frequency ω_k = ck√(1 + (kξ)²/4) and follows it by the steady Kalman filter for these kicks and this noise. Between two looks,
a time τ apart, the filter lets the wave swing on by itself, with the push of the loop's potential, which stands still meanwhile. The filter that looks all the time would put the place and the speed right by √(2b)·τ and b·τ, with b = √(ω⁴ + g²) − ω² and
g = 2√η·κ·n·k²·e^(−k²·blur²) for n atoms to ξ². That fails in strong light: from about bτ² = 2 on it makes the waves grow. `steadyGains` has the gains for looks at intervals. With c = cos ωτ, s = sin ωτ and m = (gτs/2ω)²,

h² − 1 = (m − s² + √(s⁴ + 2m(1 + c²) + m²))/2, ρ = h − √(h² − 1),

and the place is put right by 1 − ρ² of what a picture shows it to be off, the speed by 2ρcω(h² − 1)/(sh). An error dies out as ρʲ over j looks, with ρ < 1 however strong the light, though from one look to the next it can grow. What stays put for 40 ξ/c, such as the holes of
vortices, is left out (`still`). `trust` makes the filter go more by its pictures than is best, or less, `memory` is the longest time that it averages over, and `kick` is how many times as hard as it must
the light kicks the atoms. A filter that is told to believe noise, by a large `trust` or a short
`memory`, makes a loop that shakes the fluid with that noise. As it should be, the loop leaves less energy in the fluid than the light puts in at any strength of the light. The tests check that, compare the gains with the filter's equation, solved step by step, and compare the warmth of the waves with the solution for a single oscillator that is watched and steered.

At 60 atoms/µm² there are only 6 atoms to ξ². Long waves then come down to about one quantum of sound each, while waves shorter than the blur are out of reach and take up the heat of the light.

## What is measured

**Energies.** `spectra()` takes √n·v = Im(ψ*∇ψ)/|ψ| apart by its Fourier parts along k, which is the flow of sound, and across k, which is that of vortices, and adds up |·|²/2 in rings of k (Nore, Abid and Brachet,
*Physical Review Letters* 78, 3896 (1997); for this geometry Bradley and Anderson, *Physical Review X* 2, 041001 (2012)). The quantum pressure |∇√n|²/2 is the third part. A vortex by itself gives πk·G(k)², which is π/k at small k and
falls as k⁻³ inside the core. That tail is there with any vortices, so it says nothing about turbulence.

`spectra()` has as many points as there are rings, one to each 2π/L, and at long waves a ring holds only a few of the grid's waves. **`spectraAt(ways)`** gives the same parts at any wave numbers, as close as one likes, and adds up no rings. It
follows A. S. Bradley, R. Kishor Kumar, S. Pal and X. Yu, "Spectral analysis for compressible quantum fluids", *Physical Review A* 106, 043322 (2022), [arXiv:2112.04012](https://arxiv.org/abs/2112.04012): the integral over the directions of k is done by hand, and what is left is the
correlation C(x) = ∫ u(R)·u(R + x) d²R of a field with itself,

ε(k) = (k/4π) ∫ J₀(kr) C(x) d²x.

The parts of a flow along and across k come from the correlations of its components in the same way, since the mean of k̂ₐk̂_b e^{ik·x} over all directions is ½δₐ_b J₀(kr) − (x̂ₐx̂_b − ½δₐ_b) J₂(kr). They are those of a flow in open space, where `spectra()` counts the images of the box too. The library has the same in every language, [as `spectra_at`](#in-every-language).

```js
import { Directions } from "./js/fluid.js";
const k = Array.from({ length: 100 }, (_, i) => 0.02 * 130 ** (i / 99)); // even steps by ratio, in 1/ξ
const ways = new Directions(gas.n, gas.dx, k);                           // made once for a grid
gas.spectraAt(ways).vortical.length;                                     // 100
```

These are power spectra of √n·v, which know nothing of the phase of the atoms, so the parts do not add up to the spectrum of the kinetic energy at each k. With `{ phase: true }` they do: each part of ∇ψ keeps its phase, and `coupling`, what two parts make together,
completes the sum to `kinetic`. It moves energy between scales and adds up to nothing over all k. For that the flow is taken apart on the points of the grid, as in `spectra()`.

That needs more Fourier transforms and takes about 2.5 times as long. With `{ edges: false }` the steep edges at the walls are left out of the quantum pressure, which they would fill otherwise.

`energies()` gives the four totals alone, at any moment and in a fraction of that time.

**Vortices.** The phase runs once around each. `vortices()` counts how often ψ crosses the negative real axis around every square of four points, and in which sense. The demo follows them from look to look, 1 ξ/c apart.

**The flow of energy between scales.** A slope of −5/3 in a spectrum does not show a cascade. `flux(list)` measures the energy that changes hands. For each K the density and the current are smoothed with e^(−k²/2K²), to n̄ and j̄, and the energy of the smooth motion is
∫ j̄²/2n̄. It changes by four things, and `flux` gives each:

| | |
|---|---|
| `up` | what the smaller scales hand up, through the stresses R that the smoothing hides: ∫ R'·∇(j̄/n̄), with R' the part of R without a trace. Below zero it is handed down |
| `pressure` | the trace of R against the divergence of the smooth flow |
| `beams` | the force of the beams and walls, smoothed, times the smooth flow |
| `loop` | the same for the loop |

The four add up to the rate of change, which the tests check to 2%, as long as no warm cloud rubs on the fluid: its part is not among them. This is the usual way for classical turbulence (Eyink, *Physica D* 207, 91 (2005)). It has the advantage here that all fields are smooth, although the velocity is infinite in every core.

## What came of it

**Sound can be cleaned out.** With 48 vortices and sound in a box of 74 µm, the flow of sound starts with 0.19 nK an atom, soon shares that
with the squeezing of the gas, and stays near 0.095 nK as long as nothing acts on it. How much the loop leaves depends on the shortest wave that it acts on (means over 2 ms, three seeds):

| Sound, nK an atom | no loop | waves longer than 2.8 µm, as the demo starts | waves longer than 1.5 µm |
|---|---|---|---|
| 20 ms after the loop starts | 0.094 to 0.097 | 0.011 to 0.013 | 0.004 |
| 46 ms after | 0.093 to 0.096 | 0.008 to 0.009 | 0.002 |

So the loop of the opening settings takes out about 88% in 20 ms and 91% in the end. What it leaves is nearly all shorter than 2.8 µm: 86% of it after 20 ms and 97% after 46 ms. At the start only 2% of the
sound was that short, but long sound turns into short as time goes on: without a loop half of it has after 20 ms. All 48 vortices are still there in every one of these runs, with 97 to 98% of their energy, and it is about
as much without a loop.

**Vortices in groups of one sign hand energy up.** In a box of 74 µm with a chessboard of 6 × 6 groups, `up` reaches 1 to 2 nK a second for each atom at 20 to 50 µm after some 50 ms, while the energy of all vortices together only falls. Neighbouring groups merge.

**Under stirring a little energy climbs, but that is no steady inverse cascade.** Averages of three runs each, stirred by paddles about 19 µm apart that turn opposite ways at half the speed of sound, in nK a second for
each atom, with the standard error of `up`:

| 74 µm, 16 paddles, 100 to 180 ms: motion longer than | 74 µm | 53 µm | 38 µm | 27 µm | 19 µm | 14 µm |
|---|---|---|---|---|---|---|
| `up`, from smaller scales | 0.12 ± 0.09 | 0.34 ± 0.16 | 0.00 ± 0.19 | −0.51 ± 0.18 | −0.68 ± 0.16 | −1.36 ± 0.13 |
| `beams` | 0.39 | 1.08 | 4.11 | 9.22 | 15.01 | 22.18 |
| `pressure` | 0.32 | 0.70 | 1.34 | 2.31 | 3.79 | 5.71 |
| `loop` | −0.72 | −1.87 | −4.90 | −10.05 | −16.71 | −24.77 |
| `growth` | 0.08 | 0.22 | 0.52 | 0.97 | 1.43 | 1.80 |

| 150 µm, 64 paddles, 120 to 200 ms: motion longer than | 97 µm | 63 µm | 40 µm | 26 µm | 17 µm |
|---|---|---|---|---|---|
| `up`, from smaller scales | 0.09 ± 0.02 | 0.48 ± 0.05 | 0.45 ± 0.06 | −0.40 ± 0.08 | −0.84 ± 0.27 |
| `beams` | 0.23 | 0.53 | 3.07 | 9.34 | 17.05 |
| `pressure` | 0.07 | 0.19 | 0.61 | 1.72 | 3.71 |
| `loop` | −0.35 | −1.00 | −3.62 | −9.75 | −18.63 |
| `growth` | 0.05 | 0.20 | 0.51 | 0.89 | 1.27 |

`growth` is how fast the smooth motion gains energy.

- In the wide box, motion at 40 to 63 µm is fed from below, in each of the three runs. That is two to three times the distance between the paddles. Below that distance energy goes down to the cores.
- It is little: the beams put in some 40 nK a second at 7 µm, most of which the loop takes out again at once as sound.
- For a steady cascade `up` would have to be the same over a wide range of scales while nothing grows. Here it is the same over less than a factor of two, and the large scales still gain slowly after 200 ms.
- In the box of 74 µm there is hardly any room above the paddles' scale, and the runs differ.
- The beams feed the large scales directly too, about as strongly as the smaller whirls do. Growth at large scales alone would have looked like a cascade.

`tests/reference/stirring.mjs` does one of these runs. The wide box takes some minutes.

**Nor is there one in boxes up to 300 µm with these paddles.** An inverse cascade would hand the same energy from each scale to the next, over a range that widens with the box, while something takes it out at the largest scales and nothing grows. So these runs have two sinks, the loop on sound and a warm cloud with γ = 0.002, which rubs on vortices too, the
same paddles 19 µm apart in every box, and are looked at late, from 0.22 to 0.44 s. `up` in nK a second for each atom, with the standard error over four runs, or from one run where none is given:

| motion longer than | 300 µm | 212 µm | 150 µm | 106 µm | 75 µm | 53 µm | 38 µm | 27 µm | 19 µm |
|---|---|---|---|---|---|---|---|---|---|
| box of 75 µm | | | | | 0.22 ± 0.05 | 0.44 ± 0.12 | 0.23 ± 0.18 | −0.02 ± 0.19 | −0.06 ± 0.31 |
| box of 150 µm | | | 0.03 | 0.09 ± 0.01 | 0.28 ± 0.01 | 0.52 ± 0.02 | 0.30 ± 0.06 | −0.17 ± 0.15 | −0.35 ± 0.22 |
| box of 300 µm, one run | 0.00 | 0.01 | 0.03 | 0.09 | 0.30 | 0.64 | 0.51 | 0.09 | −0.05 |

The same with points 0.7 ξ apart in place of 1 ξ:

| motion longer than | 220 µm | 155 µm | 110 µm | 78 µm | 55 µm | 39 µm | 27 µm | 19 µm |
|---|---|---|---|---|---|---|---|---|
| box of 110 µm | | | 0.08 ± 0.02 | 0.25 ± 0.04 | 0.51 ± 0.06 | 0.21 ± 0.10 | −0.56 ± 0.13 | −1.10 ± 0.16 |
| box of 220 µm, one run | 0.00 | 0.02 | 0.08 | 0.24 | 0.50 | 0.21 | −0.70 | −1.49 |
| box of 110 µm, warm cloud four times weaker, two runs | | | 0.07 ± 0.01 | 0.24 ± 0.02 | 0.57 ± 0.01 | 0.39 ± 0.02 | −0.25 | −0.62 ± 0.01 |
| warm cloud five times as strong, one run | | | 0.04 | 0.14 | 0.29 | 0.02 | −0.66 | −1.29 |
| loop alone, one run | | | 0.08 | 0.35 | 0.87 | 0.93 | 0.55 | 0.25 |
| loop alone, 0.66 to 1.17 s, two runs | | | 0.08 ± 0.05 | 0.32 ± 0.11 | 0.77 ± 0.16 | 0.61 ± 0.21 | 0.02 ± 0.19 | −0.03 ± 0.17 |

- Energy does climb, in every run: about 1% of what the beams put in. Some 70% of it goes into the flow of vortices, the rest into long sound.
- It is most at about 55 µm, three times the distance between the paddles, and halves or more with every further step of √2 in scale. A box four times as wide moves neither. With paddles half as far apart the peak is at half the length, at 27 µm (one run).
- The large scales no longer grow, as far as the runs can tell: the slope of their energy over the looks is 0.009 ± 0.019 nK a second at 55 µm and 0.000 ± 0.006 at 110 µm in the box of 110 µm, −0.025 ± 0.024 at 53 µm in that of 150 µm.
- So the box does not end the climb. What seems to be missing is a flow of vortices that would carry it on: the paddles shed vortices of both signs next to each other, 43 to 50% of nearest neighbours turn the same way, about as if drawn by lot, and without groups of one sign there are no larger whirls to feed.
- Less friction lets more climb. A strong cloud halves it. With the loop alone it is up by half and reaches down to shorter lengths, but it falls off towards the box just the same.
- Paddles that push wider and slower, 2.6 µm wide at 0.35 c, give a peak at the same place and half as high, in one run whose flow was still fading. Groups of one sign put in by hand do hand energy up, see above, for as long as they last.

All this is for these paddles, up to 300 µm and 1.2 s, in a mean field, with few runs of each kind. It is not a proof that no way of stirring could do it.

**What these numbers are.** `up` here is the work of the stresses, as in the table of `flux` further up. `flux` itself works out its four parts from how ψ would change at that moment by the beams, the loop and the atoms' own motion. The warm cloud is not among them, so with a cloud the four do not add up to the growth, which is given by itself. Even without one their means match it only roughly, since the parts swing much and a run has 16 looks, 15 ms apart. With points 1 ξ apart, as in the demo, the
`up` of `flux` also comes out lower than the work of the stresses: by 0.07 nK a second at 53 µm, 0.2 at 38 µm, 0.55 at 27 µm and 1 at 19 µm. That is an error of the grid in the numbers, since cores are hardly wider than the distance between two points, and not a force that was measured. For the same ψ worked out between the points as well, `flux` agrees with the stresses, and so
it does in the runs with 0.7 ξ, except late in those without a cloud, which fill with short sound.

The runs are those of `tests/reference/wide_boxes.c`, read by `tests/reference/wide_boxes.mjs`. `tests/reference/wide_boxes.json` has the options of every row and the numbers of every run, slopes too. The flow is chaotic and the program picks its Fourier transforms by speed, so a run done again gives other numbers, within the errors. The widest takes about 12 minutes. In boxes above
170 µm the loop's gain is held at what it is there for the longest waves, since with a warm cloud beside it they would drive it to its limit.

## In every language

The parts that do not belong to the demo alone are in the library, as [`fluid`](../spec/api.md#fluid), in Python, JavaScript, Rust, Julia and the Wolfram Language. There the units are yours: `gas` takes `g`, the usual density, `m` and `hbar`, and
with none of them given it counts in the fluid's own units like `js/fluid.js`. For the atoms of the demo:

```python
import numpy as np
import qmkit as qm

rubidium = {"m": 1.44316e-25, "hbar": 1.054572e-34}                       # in SI units
squeezed = qm.fluid.flat(a=5.31e-9, omega=2 * np.pi * 4000, **rubidium)
squeezed["strength"]                                                      # 0.1561, which is g̃
real = qm.fluid.gas(qm.Grid2D.periodic(n=64, length=20e-6), g=squeezed["g"], density=60e12, **rubidium)
1e6 * real.healing                                                        # 0.327, in µm
1e3 * real.speed                                                          # 2.236, in mm/s
```

```js
import * as qm from "./qmkit.js";

const rb = { m: 1.44316e-25, hbar: 1.054572e-34 };                        // in SI units
const squeezed = qm.fluid.flat({ a: 5.31e-9, omega: 2 * Math.PI * 4000, ...rb });
squeezed.strength;                                                        // 0.1561, which is g̃
const real = qm.fluid.gas({ grid: qm.Grid2D.periodic({ n: 64, length: 20e-6 }), g: squeezed.g, density: 60e12, ...rb });
1e6 * real.healing;                                                       // 0.327, in µm
1e3 * real.speed;                                                         // 2.236, in mm/s
```

```julia
import QMKit as qm

rubidium = (m = 1.44316e-25, hbar = 1.054572e-34)                         # in SI units
squeezed = qm.Fluid.flat(; a = 5.31e-9, omega = 2π * 4000, rubidium...)
squeezed.strength                                                         # 0.1561, which is g̃
real_gas = qm.Fluid.gas(qm.Grid2D(n = 64, length = 20e-6); g = squeezed.g, density = 60e12, rubidium...)
1e6 * real_gas.healing                                                    # 0.327, in µm
1e3 * real_gas.speed                                                      # 2.236, in mm/s
```

```wl
Needs["QMKit`"];

rubidium = Sequence["m" -> 1.44316*^-25, "hbar" -> 1.054572*^-34];        (* in SI units *)
squeezed = FluidFlat[5.31*^-9, 2 Pi 4000, rubidium];
squeezed["strength"]                                                      (* 0.1561, which is g̃ *)
real = FluidGas[Grid2DPeriodic[64, 20*^-6], squeezed["g"], 60*^12, rubidium];
10^6 real["healing"]                                                      (* 0.327, in µm *)
10^3 real["speed"]                                                        (* 2.236, in mm/s *)
```

Now a small box of the fluid with a pair of vortices, and a loop that takes the long sound out. `evolve2d` takes the steps, with `g`, and `potential` gives the same steps in another potential:

```python
grid = qm.Grid2D.periodic(n=64, length=64)
fluid = qm.fluid.gas(grid)                                                # g = density = m = ħ = 1
fluid.longest_step                                                        # 0.2657
walls = qm.fluid.box(grid, side=48, height=5)
inside = walls < 0.05
start = fluid.settle(np.sqrt(np.clip(1 - walls, 0, 1)), walls, time=12)   # at rest between the walls
start = fluid.imprint(start, [{"x": 0, "y": -6, "sign": 1}, {"x": 0, "y": 6, "sign": -1}], side=48)

still = qm.evolve2d.split_step(grid, walls, dt=0.25, g=1)
loop = fluid.loop(rate=lambda k: 0.05 if k < 0.75 else 0, time=0.5)       # a look every two steps
psi, now = start, still
for _ in range(100):
    psi = now.step(psi, 2)
    answer = loop.look(np.abs(psi) ** 2)
    now = still.potential(walls + answer)

[v["sign"] for v in sorted(fluid.vortices(psi, inside), key=lambda v: v["y"])]   # [1, -1]
parts, free = fluid.spectra(psi, inside), fluid.spectra(still.step(start, 200), inside)
sum(parts["sound"]) * parts["k"][1]                                       # 0.0696
sum(free["sound"]) * free["k"][1]                                         # 0.171  without the loop
sum(parts["vortical"]) * parts["k"][1]                                    # 13.96
sum(free["vortical"]) * free["k"][1]                                      # 13.86
fluid.spectra_at(psi, [0.1, 0.5], inside)["vortical"]                     # [5.710, 10.216]  at any k, with no rings
fluid.flux(psi, [0.2], walls, answer)["held"][0]                          # 2.330
```

```js
const grid = qm.Grid2D.periodic({ n: 64, length: 64 });
const fluid = qm.fluid.gas({ grid });                                     // g = density = m = ħ = 1
fluid.longestStep;                                                        // 0.2657
const walls = qm.fluid.box({ grid, side: 48, height: 5 });
const inside = walls.map((v) => (v < 0.05 ? 1 : 0));
let start = fluid.settle(walls.map((v) => Math.sqrt(Math.min(Math.max(1 - v, 0), 1))), { V: walls, time: 12 });  // at rest between the walls
start = fluid.imprint(start, { vortices: [{ x: 0, y: -6, sign: 1 }, { x: 0, y: 6, sign: -1 }], side: 48 });

const still = qm.evolve2d.splitStep({ grid, V: walls, dt: 0.25, g: 1 });
const loop = fluid.loop({ rate: (k) => (k < 0.75 ? 0.05 : 0), time: 0.5 }); // a look every two steps
let [psi, now, answer] = [start, still, null];
for (let i = 0; i < 100; i++) {
  psi = now.step(psi, 2);
  answer = loop.look(psi.re.map((a, q) => a * a + psi.im[q] ** 2));
  now = still.potential(walls.map((v, q) => v + answer[q]));
}

fluid.vortices(psi, { inside }).toSorted((a, b) => a.y - b.y).map((v) => v.sign);   // [1, -1]
const [parts, free] = [fluid.spectra(psi, { inside }), fluid.spectra(still.step(start, 200), { inside })];
const all = (list) => list.reduce((a, b) => a + b);
all(parts.sound) * parts.k[1];                                            // 0.0696
all(free.sound) * free.k[1];                                              // 0.171  without the loop
all(parts.vortical) * parts.k[1];                                         // 13.96
all(free.vortical) * free.k[1];                                           // 13.86
fluid.spectraAt(psi, [0.1, 0.5], { inside }).vortical;                    // [5.710, 10.216]  at any k, with no rings
fluid.flux(psi, [0.2], { V: walls, loop: answer }).held[0];               // 2.330
```

```julia
grid = qm.Grid2D(n = 64, length = 64)
fluid = qm.Fluid.gas(grid)                                                # g = density = m = ħ = 1
fluid.longest_step                                                        # 0.2657
walls = qm.Fluid.box(grid, 48, 5)
inside = walls .< 0.05
start = qm.settle(fluid, sqrt.(clamp.(1 .- walls, 0, 1)), walls, 12)      # at rest between the walls
start = qm.imprint(fluid, start, [(x = 0, y = -6, sign = 1), (x = 0, y = 6, sign = -1)], 48)

still = qm.Evolve2D.split_step(grid, walls, 0.25; g = 1)
function calm(psi)
    watch = qm.Fluid.loop(fluid, k -> k < 0.75 ? 0.05 : 0, 0.5)           # a look every two steps
    now, answer = still, zero(walls)
    for _ in 1:100
        psi = qm.step(now, psi, 2)
        answer = qm.look(watch, abs2.(psi))
        now = qm.potential(still, walls .+ answer)
    end
    psi, answer
end
psi, answer = calm(start);

[v.sign for v in sort(qm.vortices(fluid, psi; inside), by = v -> v.y)]    # [1, -1]
parts, free = qm.spectra(fluid, psi; inside), qm.spectra(fluid, qm.step(still, start, 200); inside)
sum(parts.sound) * parts.k[2]                                             # 0.0696
sum(free.sound) * free.k[2]                                               # 0.171  without the loop
sum(parts.vortical) * parts.k[2]                                          # 13.96
sum(free.vortical) * free.k[2]                                            # 13.86
qm.spectra_at(fluid, psi, [0.1, 0.5]; inside).vortical                    # [5.710, 10.216]  at any k, with no rings
qm.flux(fluid, psi, [0.2]; V = walls, loop = answer).held[1]              # 2.330
```

```wl
grid = Grid2DPeriodic[64, 64];
fluid = FluidGas[grid];                                                   (* g = density = m = ħ = 1 *)
fluid["longest_step"]                                                     (* 0.2657 *)
walls = FluidBox[grid, 48, 5];
inside = UnitStep[0.05 - walls];
start = fluid["settle", Sqrt[Clip[1 - walls, {0, 1}]], walls, 12];        (* at rest between the walls *)
start = fluid["imprint", start, {<|"x" -> 0, "y" -> -6, "sign" -> 1|>, <|"x" -> 0, "y" -> 6, "sign" -> -1|>}, 48];

still = now = Evolve2DSplitStep[grid, walls, 1/4, "g" -> 1];
loop = fluid["loop", If[# < 0.75, 0.05, 0] &, 1/2];                       (* a look every two steps *)
psi = start;
Do[psi = now["step", psi, 2]; {answer, loop} = loop["look", Abs[psi]^2]; now = still["potential", walls + answer], {100}];

SortBy[fluid["vortices", psi, inside], #y &][[All, "sign"]]               (* {1, -1} *)
{parts, free} = {fluid["spectra", psi, inside], fluid["spectra", still["step", start, 200], inside]};
Total[parts["sound"]] parts["k"][[2]]                                     (* 0.0696 *)
Total[free["sound"]] free["k"][[2]]                                       (* 0.171  without the loop *)
Total[parts["vortical"]] parts["k"][[2]]                                  (* 13.96 *)
Total[free["vortical"]] free["k"][[2]]                                    (* 13.86 *)
fluid["spectra_at", psi, {0.1, 0.5}, inside]["vortical"]                  (* {5.710, 10.216}  at any k, with no rings *)
fluid["flux", psi, {0.2}, walls, answer]["held"][[1]]                     (* 2.330 *)
```

```rust
use qmkit_core::fluid::{walls, Gas, Loop, Vortex};
use qmkit_core::{evolve2d::SplitStep, Grid2D, C64};

fn main() -> qmkit_core::Result<()> {
    let grid = Grid2D::periodic([64, 64], [64.0, 64.0], [0.0, 0.0])?;
    let gas = Gas::new(&grid, 1.0, 1.0, 1.0, 1.0)?; // g, density, m, hbar
    let v = walls(&grid, 48.0, 5.0, 1.0)?;
    let inside: Vec<f64> = v.iter().map(|v| f64::from(*v < 0.05)).collect();
    let rest: Vec<C64> = v.iter().map(|v| C64::new((1.0 - v).clamp(0.0, 1.0).sqrt(), 0.0)).collect();
    let pair = [Vortex { x: 0.0, y: -6.0, sign: 1 }, Vortex { x: 0.0, y: 6.0, sign: -1 }];
    let mut psi = gas.imprint(&gas.settle(&rest, &v, 12.0)?, &pair, 48.0)?;

    let mut stepper = SplitStep::new(&grid, &v, 0.25, 1.0, 1.0, None, None)?.with_push(1.0)?;
    let mut watch = Loop::new(&gas, |k| if k < 0.75 { 0.05 } else { 0.0 }, 0.5, f64::INFINITY, 0)?;
    for _ in 0..100 {
        psi = stepper.step(&psi, 2, None)?;
        let density: Vec<f64> = psi.iter().map(C64::norm_sqr).collect();
        let answer = watch.look(&density)?;
        stepper.set_potential(&v.iter().zip(&answer).map(|(v, a)| v + a).collect::<Vec<_>>())?;
    }
    let parts = gas.spectra(&psi, Some(&inside))?;
    let any = gas.spectra_at(&psi, &[0.1, 0.5], Some(&inside))?; // at any k, with no rings
    assert_eq!(any.vortical.len(), 2);
    assert_eq!(gas.vortices(&psi, Some(&inside))?.len(), 2);
    assert_eq!(format!("{:.4}", parts.sound.iter().sum::<f64>() * parts.k[1]), "0.0696");
    Ok(())
}
```

What stays with the demo is the loop with a camera, the warm cloud, the spectra with the phase in them, the beams that move, the scales of rubidium as the demo shows them, and the picture. In a page the steps and the loop can go on the graphics card, with ψ staying there until it is asked for
([API](../spec/api.md#on-the-gpu-jsqmkit-webgpujs)):

```js
import { splitStep } from "./qmkit-webgpu.js";
const card = await splitStep({ grid, V: walls, dt: 0.25, g: 1 });         // or JavaScript, where there is no WebGPU
card.load(start);
card.follow(fluid.loop({ rate: (k) => (k < 0.75 ? 0.05 : 0), time: 0.5 }), 2);
card.run(200);
(await card.interleaved()).length;                                        // 8192, the real and imaginary parts in turn
```

## What works the demo out

`js/fluid.js` spends its time in four passes: the transforms there and back, the turn of each wave and the kick by the potential. `js/fluid-rust.js` has
them in Rust (`rust/qmkit-rows`), which does the same sums in the same order. So a fluid that goes by them has the same numbers to the last bit, but for a warm cloud. With
`const rows = await rowsFrom(bytes)`, where `bytes` are those of `rows-simd.wasm` from `tools/build_wasm.sh`, it is `new Fluid({ n: 256, box: 236, rows: rows(256) })`.

On a graphics card (`fluid.lend(card)`, `await fluid.runOn(steps)`) the steps and the loop stay there, and ψ comes back for every look at the vortices. The card counts in single
precision, and after 44 steps ψ is off by 5·10⁻⁶ with beams, a loop or a late one. A loop that is changed while it runs goes on there as it does here, from the last look and with the same potential until the next. The loop's `work` is not added up there. The loop with a camera and the warm cloud are worked out on the processor even then.
Milliseconds a step on one core of a server, with a loop that looks every two steps, and in brackets with all that the demo measures on the way:

| Points | JavaScript | Rust |
|---|---|---|
| 256 × 256 | 8.3 (11) | 4.0 (8) |
| 512 × 512 | 46 (71) | 18 (30) |

The demo takes a graphics card where there is one, and otherwise tries Rust against JavaScript: [what works a demo out](demos.md#what-works-a-demo-out).

## What is left out

- Any other atom. `scales({ density, squeeze, m, a })` takes the mass and the scattering length of one.
- Loss of atoms, a warm cloud that moves, and the third direction, which is safe to leave out as long as μ is well below ħω of the squeeze: 27% at the start.
- Threads. The site cannot offer the shared memory that they need in a browser.
- C or C++. The same step in C++, timed beside the Rust version, is as fast outside a browser and up to a fifth faster in one, which is not worth a sixth language: see [the benchmark](../demos/gpu/README.md#c-beside-rust).

## Tests

The library's part is held to the same reference values in every language, from sums over waves written out in full in [`oracle/generate.py`](../oracle/generate.py) without a fast transform, and to what has to hold for any fluid: the energies by scale add up to `energy` but for the shortest waves, in the corners of the grid outside the last ring (0.4% of the kinetic energy for two vortices in a box on 64 × 64 points), the flow between scales to its rate of change, and the loop leaves vortices alone.
`node tests/js/demos/quantum-fluid.test.mjs` compares the steps, the spectra and the flow between scales with `tests/reference/fluid.py`, written apart from the module with NumPy, and the physics with what is known: the frequency of sound, its fading and growing in the
loop, the speed of a pair of vortices between walls, the spectrum of a core, the warmth of waves under a camera, and energy, atoms and the budget between scales, which have to add up.

What is [proved in Lean](proofs.md#a-quantum-fluid) of the statements above: that a step keeps the atoms, and how long it may be; that a loop which answers at once never heats, nor does light that only switches by the sign of ∂n/∂t itself; that sound fades as asked, and how hard a loop that looks now and
then may pull; and that the gains of `steadyGains` are those of the filter that has settled, in light of any strength. The equation of sound, the budget between scales, the spectra at any wave number, the heat of the camera's light and the spectrum of a vortex are derived with
[SymPy](../tests/symbolic/fluid.py), and so are the lattice that shakes sound up, the vortices between round walls and the number that a quench leaves. The [Wolfram Language](../tests/symbolic/fluid.wls) finds many of these a second time. What becomes of the energy under stirring, in any box, comes from simulations alone. `tests/js/backends.test.mjs` holds Rust and the graphics card to JavaScript.
