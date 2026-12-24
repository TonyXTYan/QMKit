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

`demos/quantum-fluid.js` has the settings and the words, `demos/fluid-run.js` the run and `demos/fluid-view.js` the picture. The settings are in five groups:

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

and the place is put right by 1 − ρ² of what a picture shows it to be off, the speed by 2ρcω(h² − 1)/(sh). An error shrinks by ρ < 1 from look to look, however strong the light. What stays put for 40 ξ/c, such as the holes of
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

The parts of a flow along and across k come from the correlations of its components in the same way, since the mean of k̂ₐk̂_b e^{ik·x} over all directions is ½δₐ_b J₀(kr) − (x̂ₐx̂_b − ½δₐ_b) J₂(kr). They are those of a flow in open space, where `spectra()` counts the images of the box too.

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

The four add up to the rate of change, which the tests check to 2%. This is the usual way for classical turbulence (Eyink, *Physica D* 207, 91 (2005)). It has the advantage here that all fields are smooth, although the velocity is infinite in every core.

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

## What is left out

- Any other atom. `scales({ density, squeeze, m, a })` takes the mass and the scattering length of one.
- Loss of atoms, a warm cloud that moves, and the third direction, which is safe to leave out as long as μ is well below ħω of the squeeze: 27% at the start.
- Python, Rust, Julia and Wolfram. If the parts prove useful, this is a sensible order for the library: `g` in `evolve2d`, then the spectra and the vortices, then the loop, then the flow between scales.
- A graphics card. JavaScript takes about 3 ms for a step on 256 × 256 points.

## Tests

`node tests/js/quantum-fluid.test.mjs` compares the steps, the spectra and the flow between scales with `tests/reference/fluid.py`, written apart from the module with NumPy, and the physics with what is known: the frequency of sound, its fading and growing in the
loop, the speed of a pair of vortices between walls, the spectrum of a core, the warmth of waves under a camera, and energy, atoms and the budget between scales, which have to add up.
