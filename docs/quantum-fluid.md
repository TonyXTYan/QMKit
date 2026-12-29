# A quantum fluid under control

[A quantum fluid under control](https://tonyxtyan.github.io/QMKit/demo/quantum-fluid/) is a research lab on this site, and `js/fluid.js` the module under it: a flat box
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

## The lab

`demos/quantum-fluid.js` has the settings and the words, `demos/parts/fluid-run.js` the run and `demos/parts/fluid-view.js` the picture. The settings are in five groups:

| | |
|---|---|
| Fluid | eight ways to start, a square box, a round one or a ring, walls and pins, the healing length, the squeeze and the size of the box |
| Stir | beams in a circle, a comb or many paddles; a lattice of any wavelength whose depth swings, light that is random in space, or a box that is shaken; the width, the strength and the greatest speed of the beam in your hand; and a loop that feeds waves of one length |
| Loop | what takes sound out, how its potential damps, the band of lengths that it acts on, how strong it may be and how late it answers |
| Camera | the light, how hard it kicks the atoms, the share that is caught, the blur, how far the Kalman filter trusts a picture, how long it averages, and what it takes for a hole |
| View | which picture is large: the fluid, its waves in $k$-space, or the loop's potential in space or in $k$-space. The others can stand beside it as small ones. The colours of a density, which energies are drawn, how the spectrum is worked out, and over how long the spectrum and the number of vortices are averaged |

The spectrum goes from $k = \pi/L$, half a wave across the box, to nearly the shortest wave that the grid can hold. No axis shrinks while a run goes on, so that a curve that moves means a number that changes. A press on the name of a curve shows or hides it, and the
ends of the band in which the loop acts can be dragged in the spectrum. The energies are measured every 8 steps, vortices every 4, and spectra every 48, or 144 with the phase of the atoms.

A beam under a pointer follows it no faster than the speed that is set, $`1.3\,c`$ at first, and time goes on as it does. So a fast stir and a slow one do different things to the fluid.

The colours Lipari are by Fabio Crameri, *Scientific colour maps*, [doi.org/10.5281/zenodo.1243862](https://doi.org/10.5281/zenodo.1243862), and Heat is that of Plots in Julia.

## The fluid

Atoms that are squeezed flat move in a plane, and at low temperature all of them share one wave, which follows the Gross–Pitaevskii equation

```math
i\hbar\,\frac{\partial\psi}{\partial t} = \left(-\frac{\hbar^2\nabla^2}{2m} + V + g|\psi|^2\right)\psi, \qquad g = \frac{\tilde g\hbar^2}{m}, \qquad \tilde g = \sqrt{8\pi}\,\frac{a}{\ell},
```

with the scattering length $a$ and the thickness $\ell = \sqrt{\hbar/m\omega}$ of the squeeze. The module counts in the fluid's own units: lengths in healing lengths $\xi = 1/\sqrt{\tilde gn_0}$, times in $\xi/c$,
energies in $\mu = gn_0$, and $|\psi|^2 = 1$ where nothing is in the way. Then only the size of the box in $\xi$ is left. `rubidium` gives the units:

| Rubidium-87, squeezed by 4 kHz | 10 atoms/µm² | 60 atoms/µm² | 100 atoms/µm² |
|---|---|---|---|
| healing length $\xi$ | 0.80 µm | 0.33 µm | 0.25 µm |
| speed of sound $c$ | 0.91 mm/s | 2.24 mm/s | 2.89 mm/s |
| $\xi/c$ | 0.88 ms | 0.15 ms | 0.09 ms |
| a box of 74 µm | $`92\,\xi`$ | $`227\,\xi`$ | $`292\,\xi`$ |

Turbulence needs room between the box and $\xi$, so this lab starts at 60 atoms/µm². It has a slider for $\xi$, and the density follows from that. The model is one classical field. It has no atoms outside the condensate and no
correlations between atoms.

A step is a Strang splitting, as in [`evolve2d`](evolution.md), with the push of the atoms and everything that changes in time added to the potential. With points one
$\xi$ apart a vortex keeps its speed to within what the tests can tell, and the energy drifts by less than a part in a million over 400 steps. A step of
$dt$ turns the shortest wave on the grid by the phase $\pi^2dt/dx^2$, and the push of the atoms on each other turns it by up to $2 \arctan(dt)$ more. The two together have to stay below $\pi$, which
with points one $\xi$ apart means $dt < 0.266$. Longer steps make a fluid at rest boil, so `Fluid` refuses them. `longestStep(dx)` is the limit.

## Other walls, starts and light

| | |
|---|---|
| `enclose(V)` | walls of another shape, such as a disc or a ring |
| `wind(times)` | the phase runs so many times round the middle: a flow that lasts, in a ring |
| `imprintRound(list, R)` | vortices between round walls, each with its image beyond the wall |
| `quench(length)` | phases drawn by lot that are alike over `length`, filled up with atoms: vortices of both signs, about $1/(4\pi\cdot\texttt{length}^2)$ to an area at first, and much sound |
| `stir(t => beams)`, `sway(t => waves)` | light that moves: beams, and plane waves `{ kx, ky, height, phase }` or a potential that leans, `{ tilt: [a, b] }` |

A lattice whose depth swings at the frequency of sound of its own length shakes that sound up. In step, its density grows as $hk^2t/2\omega$ for a depth $h$.

## The loop

Let the loop make a potential $V$. The energy $E$ of the fluid, without $V$, changes at the rate

```math
\frac{dE}{dt} = -\int V\,\frac{\partial n}{\partial t}\,d^2r.
```

So a potential that follows the change of the density, wave by wave, $V_k = \gamma_k \partial n_k/\partial t$, takes out $\gamma_k|\partial n_k/\partial t|^2$ from each. For small waves the density obeys
$\partial^2n_k/\partial t^2 = -\omega_k^2 n_k - (n_0k^2/m)V_k$, an oscillator with friction. Below critical damping the envelope falls as $e^{-\Gamma t}$ with $\Gamma = n_0k^2\gamma_k/2m$. In the fluid's units

```math
V_k = \frac{2\Gamma(k)}{k^2}\,\frac{\partial n_k}{\partial t}.
```

`cool({ rate })` takes $\Gamma$ as a function of $k$. Where it is above zero the loop is a sink, and where it is below zero it feeds, up to the depth `most` that its potential may have.
That a potential in proportion to a velocity must cool is an old idea: Haine, Ferris, Close and Hope, *Physical Review A* 69, 013605 (2004), use it for a condensate as a whole.

**What it does to vortices.** A potential acts on the density, and the flow around a vortex does not change the density. What does is the core, a small hole that moves along.
How much closer a pair of vortices $d$ apart comes while sound fades by a factor of $e$, as a share of $d$, by the tests' program:

| | $`d = 12\,\xi`$ | $`16\,\xi`$ | $`24\,\xi`$ |
|---|---|---|---|
| the loop, at every $k$ | 0.8% | 0.4% | 0.1% |
| the loop, below $k = 0.75/\xi$ | 0.4% | 0.2% | 0.06% |
| a warm cloud | 5.4% | 2.7% | 1.1% |

The warm cloud is the damped equation $`(i - \gamma)\hbar\,\partial\psi/\partial t = (H - \mu)\psi`$ with the $\gamma$ that damps long waves as fast. So the loop is a sink for sound and leaves vortices nearly alone, and the more so
the farther apart they are. It is also the reason why it cannot be a sink for the flow of vortices at large scales.

**Delay.** An answer that comes a time $T$ late damps a wave at the rate $\Gamma\cos(\omega_k T)$, as long as $\Gamma$ is small beside $\omega_k$. Up to a quarter of a period, $\omega_k T < \pi/2$, it still cools, though less. From there to three
quarters of a period it feeds the wave, about a whole period late it cools again, and so on in turns. Only the first of these bands is of use where waves of many lengths are there at once, so the rule is to keep
$\omega_k T < \pi/2$ for every wave that the loop acts on. 

**Looking now and then.** Even with no delay the loop looks only every $`\tau = 0.5\,\xi/c`$, takes the change since the look before and holds its answer until the next. A wave then fades only as long as

```math
\frac{2\Gamma(1 - \cos\omega_k\tau)}{\omega_k^2\tau} < \cos\omega_k\tau,
```

and at larger $\Gamma$ the loop feeds it. From $\omega_k\tau = \pi/2$ on, which is $k = 2.14/\xi$ here, no $\Gamma$ is small enough. `cool` gives each wave at most half of what this allows, and none beyond, whatever `rate` asks for:
`fastestFading` is the limit. On its page the loop also looks more often, up to every step, when it is to act on waves so short that they need it. A loop with a camera knows how fast each wave changes at the
moment of the look, and its limit is wider: $\Gamma < (\omega_k/2) \cot(\omega_k\tau/2)$, up to $\omega_k\tau = \pi$.

**Which waves, and how.** `rate(k, kx, ky)` can be any function, so the loop can act on a band of lengths, on a lattice of one length, or on waves along one direction. How it goes with $k$ is what tells one way of damping from another:

| $\Gamma$ goes as | the potential | |
|---|---|---|
| a constant | $`V_k \propto (1/k^2)\, \partial n_k/\partial t`$ | sound of every length in the band fades alike |
| $k$ | $`V_k \propto (1/k)\, \partial n_k/\partial t`$ | what thermal atoms do in three dimensions that scatter off the fluid without joining it, the energy damping of S. J. Rooney, P. B. Blakie and A. S. Bradley, *Physical Review A* 86, 053634 (2012) |
| $k^2$ | $V \propto \partial n/\partial t$ | each place answers to its own density and needs to know of no other |

With `switched` the light at each place is on, off or the other way round and nothing between, as from an array of small mirrors. That cools as long as the light is weak. In a box of $`50\,\xi`$ with sound of 0.3 radians, 8% of the sound's energy is left after $`150\,\xi/c`$ with light of $`0.01\,\mu`$,
18% with $`0.03\,\mu`$, 90% with $`0.12\,\mu`$, and with $`0.2\,\mu`$ there is 29% more than at the start. The light by itself is not to blame: if it had the sign of $\partial n/\partial t$ at every place and answered at once, it would take out $`V_0\int|\partial n/\partial t|\,d^2r`$, however strong its depth $V_0$. What heats is
what stands between. The sign of the change within a band of lengths is not that of the change itself, and the answer is held until the next look. Without a band and with a look every $`0.1\,\xi/c`$, 21% is left at $`0.2\,\mu`$.

## One damped wave

For a single small density wave, `fluid.damped_mode` in the [library](../spec/api.md#fluid) follows the linear equation with continuous damping. It leaves out the camera, delay, other waves and the motion of vortices.
Use the angular frequency $\omega$ from `gas.frequency(k)` and set `rate` to $\Gamma$. For one real component $x$ of the wave, take $q=\omega x$ and $p=\dot x$. Then

```math
\dot q = \omega p,\qquad \dot p = -\omega q - 2\Gamma p,\qquad
E=\frac{q^2+p^2}{2},\qquad \dot E=-2\Gamma p^2.
```

An underdamped wave has an envelope $e^{-\Gamma t}$. At critical damping, $\Gamma=\omega=1$ with $q=1$ and $p=0$ initially, the displacement is $(1+t)e^{-t}$.
After one time unit, $q$ should be close to $2/e$ and $p$ close to $-1/e$. Try halving the step and doubling the count.

```python
import qmkit as qm
wave = qm.fluid.damped_mode(1, 1, 1, 0, 1/64, 64)
wave["q"]  # 0.735766
```

```js
import * as qm from "./qmkit.js";
const wave = qm.fluid.dampedMode({ omega: 1, rate: 1, q: 1, p: 0, dt: 1 / 64, steps: 64 });
wave.q;  // 0.735766
```

```julia
import QMKit as qm
wave = qm.Fluid.damped_mode(omega = 1, rate = 1, q = 1, p = 0, dt = 1/64, steps = 64)
wave.q  # 0.735766
```

```wl
Needs["QMKit`"];
wave = FluidDampedMode[1, 1, 1, 0, 1/64, 64];
wave["q"]  (* 0.735766 *)
```

**Where the energy went.** For a step $h$, take the mean velocity $u$ over the two endpoints. Solving the implicit midpoint equations gives

```math
a = \frac{\omega h}{2},\qquad
u = \frac{p - a q}{1 + \Gamma h + a^2},\qquad
q_{\rm new} = q + \omega h u,\qquad p_{\rm new} = 2u - p .
```

The drop in energy is $2\Gamma h u^2$. `loss` adds up these drops directly. Even if the energy at the two ends rounds to the same number, the sum can still tell how much was lost.
No positive step can add energy in exact arithmetic. A very long step can still give the wrong damping. For example, at $\omega=0$ the multiplier on $p$ is $(1-\Gamma h)/(1+\Gamma h)$, close to $-1$ for large $\Gamma h$ though the true multiplier tends to zero.

**How many steps?** For an absolute error of at most $\varepsilon$ in the pair $(q,p)$ at time $T$, the [proved bound](proofs.md#a-quantum-fluid) in exact arithmetic suffices if

```math
N^2 \varepsilon \ge T^3 (\omega+2\Gamma)^3 \sqrt{q_0^2+p_0^2}.
```

For the example above, $N=520$ gives an upper bound below $10^{-4}$ at a cost of 5,207 scalar arithmetic operations. This is a sufficient count. Comparing a run with twice as many steps can give a closer estimate of the error. Neither test controls rounding.

## A loop that has to look

With `camera` the loop goes by pictures. Light of strength $\kappa$ shows the density with a white noise of density $1/(4\eta\kappa)$, blurred over `blur`, with $\eta$ the share of the light that is caught. It must
also turn the phase of the atoms at random, with a density $\kappa$ and blurred alike, as in [Calming a condensate](https://tonyxtyan.github.io/QMKit/demo/calm-condensate/). Each atom gains $\kappa\hbar^2/(8\pi\cdot\texttt{blur}^4\cdot m)$ of energy in a unit of time.

The loop takes every wave for an oscillator with Bogoliubov's frequency $\omega_k = ck\sqrt{1 + (k\xi)^2/4}$ and follows it by the steady Kalman filter for these kicks and this noise. Between two looks,
a time $\tau$ apart, the filter lets the wave swing on by itself, with the push of the loop's potential, which stands still meanwhile. The filter that looks all the time would put the place and the speed right by $\sqrt{2b}\cdot\tau$ and $b\cdot\tau$, with $b = \sqrt{\omega^4 + g^2} - \omega^2$ and
$g = 2\sqrt\eta\cdot\kappa\cdot n\cdot k^2\cdot e^{-k^2\cdot\texttt{blur}^2}$ for $n$ atoms to $\xi^2$. That fails in strong light: from about $b\tau^2 = 2$ on it makes the waves grow. `steadyGains` has the gains for looks at intervals. With $c = \cos\omega\tau$, $s = \sin\omega\tau$ and $m = (g\tau s/2\omega)^2$,

```math
h^2 - 1 = \frac{m - s^2 + \sqrt{s^4 + 2m(1 + c^2) + m^2}}{2}, \qquad \rho = h - \sqrt{h^2 - 1},
```

and the place is put right by $1 - \rho^2$ of what a picture shows it to be off, the speed by $2\rho c\omega(h^2 - 1)/(sh)$. An error dies out as $\rho^j$ over $j$ looks, with $\rho < 1$ however strong the light, though from one look to the next it can grow. What stays put for $`40\,\xi/c`$, such as the holes of
vortices, is left out (`still`). `trust` makes the filter go more by its pictures than is best, or less, `memory` is the longest time that it averages over, and `kick` is how many times as hard as it must
the light kicks the atoms. A filter that is told to believe noise, by a large `trust` or a short
`memory`, makes a loop that shakes the fluid with that noise. As it should be, the loop leaves less energy in the fluid than the light puts in at any strength of the light. The tests check that, compare the gains with the filter's equation, solved step by step, and compare the warmth of the waves with the solution for a single oscillator that is watched and steered.

At 60 atoms/µm² there are only 6 atoms to $\xi^2$. Long waves then come down to about one quantum of sound each, while waves shorter than the blur are out of reach and take up the heat of the light.

## What is measured

**Energies.** These finite-grid diagnostic spectra are not an exact energy budget for every sampled field. Rings omit modes outside the last ring; the real-field derivative convention also sets the axial Nyquist slopes to zero, and the phase quotient is set to zero at exact nodes of the wave function. Thus even a mode within the rings, or a node with a nonzero gradient, can have kinetic energy counted by `energy()` but not by the decomposition. Windowing with `inside` also changes the diagnostic fields. Use the full `energy()` for the grid Hamiltonian (including a potential when supplied).

`spectra()` takes $\sqrt n\cdot v = \mathrm{Im}(\psi^*\nabla\psi)/|\psi|$ apart by its Fourier parts along $k$, which is the flow of sound, and across $k$, which is that of vortices, and adds up $|\cdot|^2/2$ in rings of $k$ (Nore, Abid and Brachet,
*Physical Review Letters* 78, 3896 (1997); for this geometry Bradley and Anderson, *Physical Review X* 2, 041001 (2012)). The quantum pressure $|\nabla\sqrt n|^2/2$ is the third part. A vortex by itself gives $\pi k\cdot G(k)^2$, which is $\pi/k$ at small $k$ and
falls as $k^{-3}$ inside the core. That tail is there with any vortices, so it says nothing about turbulence.

`spectra()` has as many points as there are rings, one to each $2\pi/L$, and at long waves a ring holds only a few of the grid's waves. **`spectraAt(ways)`** gives the same parts at any wave numbers, as close as one likes, and adds up no rings. The same derivative and node qualifications apply. It
follows A. S. Bradley, R. Kishor Kumar, S. Pal and X. Yu, "Spectral analysis for compressible quantum fluids", *Physical Review A* 106, 043322 (2022), [arXiv:2112.04012](https://arxiv.org/abs/2112.04012): the integral over the directions of $k$ is done by hand, and what is left is the
correlation $`C(x) = \int u(R)\cdot u(R + x)\,d^2R`$ of a field with itself,

```math
\varepsilon(k) = \frac{k}{4\pi}\int J_0(kr)\,C(x)\,d^2x.
```

The parts of a flow along and across $k$ come from the correlations of its components in the same way, since the mean of $`\hat k_a\hat k_b\, e^{ik\cdot x}`$ over all directions is $\tfrac12\delta_{ab} J_0(kr) - (\hat x_a\hat x_b - \tfrac12\delta_{ab}) J_2(kr)$. They are those of a flow in open space, where `spectra()` counts the images of the box too. The library has the same in every language, [as `spectra_at`](#in-every-language).

```js
import { Directions } from "./js/fluid.js";
const k = Array.from({ length: 100 }, (_, i) => 0.02 * 130 ** (i / 99)); // even steps by ratio, in 1/ξ
const ways = new Directions(gas.n, gas.dx, k);                           // made once for a grid
gas.spectraAt(ways).vortical.length;                                     // 100
```

These are power spectra of $\sqrt{n}\cdot v$, which know nothing of the phase of the atoms, so the parts do not add up to the spectrum of the kinetic energy at each $k$. With `{ phase: true }` the represented gradient parts combine at each scale (subject to the finite-grid limitations above): each part of $\nabla\psi$ keeps its phase, and `coupling`, what two parts make together,
completes the sum to `kinetic`. It moves energy between scales and adds up to nothing over all $k$. For that the flow is taken apart on the points of the grid, as in `spectra()`.

That needs more Fourier transforms and takes about 2.5 times as long. With `{ edges: false }` the steep edges at the walls are left out of the quantum pressure, which they would fill otherwise.

`energies()` gives the four totals alone, at any moment and in a fraction of that time.

**Vortices.** The phase runs once around each. `vortices()` counts how often $\psi$ crosses the negative real axis around every square of four points, and in which sense. The page follows them from look to look, $`1\,\xi/c`$ apart.

**The flow of energy between scales.** A slope of $-5/3$ in a spectrum does not show a cascade. `flux(list)` measures the energy that changes hands. For each $K$ the density and the current are smoothed with $e^{-k^2/2K^2}$, to $\bar n$ and $\bar j$, and the energy of the smooth motion is
$\int \bar j^2/2\bar n$. It changes by four things, and `flux` gives each:

| | |
|---|---|
| `up` | what the smaller scales hand up, through the stresses $R$ that the smoothing hides: $\int R'\cdot\nabla(\bar j/\bar n)$, with $R'$ the part of $R$ without a trace. Below zero it is handed down |
| `pressure` | the trace of $R$ against the divergence of the smooth flow |
| `beams` | the force of the beams and walls, smoothed, times the smooth flow |
| `loop` | the same for the loop |

The four add up to the rate of change, which the tests check to 2%, as long as no warm cloud rubs on the fluid: its part is not among them. This is the usual way for classical turbulence (Eyink, *Physica D* 207, 91 (2005)). It has the advantage here that all fields are smooth, although the velocity is infinite in every core.

## What came of it

**Sound can be cleaned out.** With 48 vortices and sound in a box of 74 µm, the flow of sound starts with 0.19 nK an atom, soon shares that
with the squeezing of the gas, and stays near 0.095 nK as long as nothing acts on it. How much the loop leaves depends on the shortest wave that it acts on (means over 2 ms, three seeds):

| Sound, nK an atom | no loop | waves longer than 2.8 µm, as the page starts | waves longer than 1.5 µm |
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

**Nor is there one in boxes up to 300 µm with these paddles.** An inverse cascade would hand the same energy from each scale to the next, over a range that widens with the box, while something takes it out at the largest scales and nothing grows. So these runs have two sinks, the loop on sound and a warm cloud with $\gamma = 0.002$, which rubs on vortices too, the
same paddles 19 µm apart in every box, and are looked at late, from 0.22 to 0.44 s. `up` in nK a second for each atom, with the standard error over four runs, or from one run where none is given:

| motion longer than | 300 µm | 212 µm | 150 µm | 106 µm | 75 µm | 53 µm | 38 µm | 27 µm | 19 µm |
|---|---|---|---|---|---|---|---|---|---|
| box of 75 µm | | | | | 0.22 ± 0.05 | 0.44 ± 0.12 | 0.23 ± 0.18 | −0.02 ± 0.19 | −0.06 ± 0.31 |
| box of 150 µm | | | 0.03 | 0.09 ± 0.01 | 0.28 ± 0.01 | 0.52 ± 0.02 | 0.30 ± 0.06 | −0.17 ± 0.15 | −0.35 ± 0.22 |
| box of 300 µm, one run | 0.00 | 0.01 | 0.03 | 0.09 | 0.30 | 0.64 | 0.51 | 0.09 | −0.05 |

The same with points $`0.7\,\xi`$ apart in place of $`1\,\xi`$:

| motion longer than | 220 µm | 155 µm | 110 µm | 78 µm | 55 µm | 39 µm | 27 µm | 19 µm |
|---|---|---|---|---|---|---|---|---|
| box of 110 µm | | | 0.08 ± 0.02 | 0.25 ± 0.04 | 0.51 ± 0.06 | 0.21 ± 0.10 | −0.56 ± 0.13 | −1.10 ± 0.16 |
| box of 220 µm, one run | 0.00 | 0.02 | 0.08 | 0.24 | 0.50 | 0.21 | −0.70 | −1.49 |
| box of 110 µm, warm cloud four times weaker, two runs | | | 0.07 ± 0.01 | 0.24 ± 0.02 | 0.57 ± 0.01 | 0.39 ± 0.02 | −0.25 | −0.62 ± 0.01 |
| warm cloud five times as strong, one run | | | 0.04 | 0.14 | 0.29 | 0.02 | −0.66 | −1.29 |
| loop alone, one run | | | 0.08 | 0.35 | 0.87 | 0.93 | 0.55 | 0.25 |
| loop alone, 0.66 to 1.17 s, two runs | | | 0.08 ± 0.05 | 0.32 ± 0.11 | 0.77 ± 0.16 | 0.61 ± 0.21 | 0.02 ± 0.19 | −0.03 ± 0.17 |

- Energy does climb, in every run: about 1% of what the beams put in. Some 70% of it goes into the flow of vortices, the rest into long sound.
- It is most at about 55 µm, three times the distance between the paddles, and halves or more with every further step of $\sqrt{2}$ in scale. A box four times as wide moves neither. With paddles half as far apart the peak is at half the length, at 27 µm (one run).
- The large scales no longer grow, as far as the runs can tell: the slope of their energy over the looks is 0.009 ± 0.019 nK a second at 55 µm and 0.000 ± 0.006 at 110 µm in the box of 110 µm, −0.025 ± 0.024 at 53 µm in that of 150 µm.
- So the box does not end the climb. What seems to be missing is a flow of vortices that would carry it on: the paddles shed vortices of both signs next to each other, 43 to 50% of nearest neighbours turn the same way, about as if drawn by lot, and without groups of one sign there are no larger whirls to feed.
- Less friction lets more climb. A strong cloud halves it. With the loop alone it is up by half and reaches down to shorter lengths, but it falls off towards the box just the same.
- Paddles that push wider and slower, 2.6 µm wide at $`0.35\,c`$, give a peak at the same place and half as high, in one run whose flow was still fading. Groups of one sign put in by hand do hand energy up, see above, for as long as they last.

All this is for these paddles, up to 300 µm and 1.2 s, in a mean field, with few runs of each kind. It is not a proof that no way of stirring could do it.

**What these numbers are.** `up` here is the work of the stresses, as in the table of `flux` further up. `flux` itself works out its four parts from how $\psi$ would change at that moment by the beams, the loop and the atoms' own motion. The warm cloud is not among them, so with a cloud the four do not add up to the growth, which is given by itself. Even without one their means match it only roughly, since the parts swing much and a run has 16 looks, 15 ms apart. With points $`1\,\xi`$ apart, as on the page, the
`up` of `flux` also comes out lower than the work of the stresses: by 0.07 nK a second at 53 µm, 0.2 at 38 µm, 0.55 at 27 µm and 1 at 19 µm. That is an error of the grid in the numbers, since cores are hardly wider than the distance between two points, and not a force that was measured. For the same $\psi$ worked out between the points as well, `flux` agrees with the stresses, and so
it does in the runs with $`0.7\,\xi`$, except late in those without a cloud, which fill with short sound.

The runs are those of `tests/reference/wide_boxes.c`, read by `tests/reference/wide_boxes.mjs`. `tests/reference/wide_boxes.json` has the options of every row and the numbers of every run, slopes too. The flow is chaotic and the program picks its Fourier transforms by speed, so a run done again gives other numbers, within the errors. The widest takes about 12 minutes. In boxes above
170 µm the loop's gain is held at what it is there for the longest waves, since with a warm cloud beside it they would drive it to its limit.

## In every language

The parts that do not belong to this lab alone are in the library, as [`fluid`](../spec/api.md#fluid), in Python, JavaScript, Rust, Julia and the Wolfram Language. There the units are yours: `gas` takes `g`, the usual density, `m` and `hbar`, and
with none of them given it counts in the fluid's own units like `js/fluid.js`. For the rubidium above:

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

### How much density a sound wave carries

For the same gas, taken to be uniform and weakly interacting at zero temperature, `frequency(k)` gives the angular frequency of a small wave and `bogoliubov(k)` gives its two amplitudes.
A quantum of sound mixes atoms of opposite momenta. With $a$ for an atom and $b$ for a sound quantum, the convention here is

```math
a_k = u_k b_k - v_k b^\dagger_{-k}, \qquad u_k^2 - v_k^2 = 1, \qquad u_k,v_k > 0.
```

Even with no sound quanta there are $v_k^2$ atoms on average in the momentum state $\hbar k$. For the density the two amplitudes subtract.
The static structure factor per particle, `structure`, measures the variance of that Fourier component of the density relative to independent atoms.

```math
S(k) = (u_k-v_k)^2 = \frac{\hbar^2 k^2}{2m\hbar\omega_k} = \frac{k\xi}{\sqrt{4+(k\xi)^2}}.
```

Long waves have little density noise, $S(k) \simeq k\xi/2$. For short waves $S$ tends to 1. At $k\xi = 2/\sqrt{3}$ the variance is exactly half that of independent atoms.

```python
mode = real.bogoliubov(2 / (np.sqrt(3) * real.healing))
mode["structure"]                  # 0.500
mode["v"]**2                       # 0.125
```

```js
const mode = real.bogoliubov(2 / (Math.sqrt(3) * real.healing));
mode.structure;                    // 0.500
mode.v ** 2;                       // 0.125
```

```julia
mode = qm.bogoliubov(real_gas, 2 / (sqrt(3) * real_gas.healing))
mode.structure                     # 0.500
mode.v^2                           # 0.125
```

```wl
mode = real["bogoliubov", 2/(Sqrt[3] real["healing"])];
mode["structure"]                  (* 0.500 *)
mode["v"]^2                        (* 0.125 *)
```

The wavenumber can lie between those of the grid. The condensate itself, $k = 0$, is left out because its mode cannot be normalised this way.
This calculation leaves the classical field of the lab unchanged. The tests obtain the amplitudes independently from the two coupled equations for waves of opposite momenta.
For the theory see C. J. Pethick and H. Smith, *Bose–Einstein Condensation in Dilute Gases*, 2nd ed. (2008), chapter 8.
For a measurement with light see D. M. Stamper-Kurn and others, [*Physical Review Letters* **83**, 2876 (1999)](https://doi.org/10.1103/PhysRevLett.83.2876).

### How much energy goes into moving the whole cloud?

`motion` takes the mass $M$ from the wave and the momentum $P$ from its current. An observer moving at velocity $u$ measures kinetic energy

```math
T(u) = T(0) - u\cdot P + \tfrac12 M |u|^2.
```

This is least at the centre-of-mass velocity $P/M$. The minimum, `internal`, includes the energy of density gradients. The energy of the drift, `bulk`, is $P^2/(2M)$. Both leave out the potential and the interaction.
The calculation assumes no vector potential. It centres the wavenumbers before squaring them, so a weak ripple can still be measured on a fast flow.
The shortest wave along an axis carries energy but no signed momentum along that axis.

Take two waves running in opposite directions with momenta $+1$ and $-1$, the first twice as large in amplitude. With the total mass set to one, their weights are $4/5$ and $1/5$. Their momentum is $3/5$ and the kinetic energy is $1/2$. The drift contributes $9/50$, leaving $8/25$ in the frame of the cloud.

```python
sheet = qm.Grid2D.periodic(16, 2 * np.pi)
pair = (2 * np.exp(1j * sheet.x) + np.exp(-1j * sheet.x)) / (2 * np.pi * np.sqrt(5))
drift = qm.fluid.gas(sheet).motion(sheet.product(pair, np.ones(16)))
[drift[key] for key in ("vx", "kinetic", "bulk", "internal")]             # [0.6, 0.5, 0.18, 0.32]
```

```js
const sheet = qm.Grid2D.periodic({ n: 16, length: 2 * Math.PI });
const scale = 2 * Math.PI * Math.sqrt(5);
const pair = { re: sheet.x.map(x => 3 * Math.cos(x) / scale), im: sheet.x.map(x => Math.sin(x) / scale) };
const drift = qm.fluid.gas({ grid: sheet }).motion(sheet.product(pair, new Float64Array(16).fill(1)));
[drift.vx, drift.kinetic, drift.bulk, drift.internal];                     // [0.6, 0.5, 0.18, 0.32]
```

```julia
sheet = qm.Grid2D(n = 16, length = 2π)
pair = (2 .* cis.(sheet.x) .+ cis.(.-sheet.x)) ./ (2π * sqrt(5))
drift = qm.motion(qm.Fluid.gas(sheet), qm.product(sheet, pair, ones(16)))
[drift.vx, drift.kinetic, drift.bulk, drift.internal]                      # [0.6, 0.5, 0.18, 0.32]
```

```wl
sheet = Grid2DPeriodic[16, 2 Pi];
pair = (2 Exp[I sheet["x"]] + Exp[-I sheet["x"]])/(2 Pi Sqrt[5]);
drift = FluidGas[sheet]["motion", Outer[Times, pair, ConstantArray[1, 16]]];
Lookup[drift, {"vx", "kinetic", "bulk", "internal"}]                      (* {0.6, 0.5, 0.18, 0.32} *)
```

### Can a kick take energy out?

Keep the observer still and give each atom the same impulse $\hbar q$. An instantaneous kick multiplies the wave by $e^{i q\cdot r}$, adding $w = \hbar q/m$ to the velocity. With $P$ the momentum **before** the kick,

```math
\Delta P = M w, \qquad \Delta T = P\cdot w + \tfrac12 M |w|^2.
```

Reverse the kick and the cross term $P\cdot w$ changes sign. The recoil $M|w|^2/2$ stays the same. Only the drift energy changes, leaving `internal` unchanged.
The density stays the same, so the interaction energy and the energy in a fixed potential also stay the same.

Give the two waves above a kick against the drift, $q_x=-1$ and $q_y=0$. Their momenta shift from $+1,-1$ to $0,-2$. The cross term is $-0.6$ and the recoil is $0.5$, so the kick takes out $0.1$ unit of energy.

```python
q = -sheet.gx.dk
kicked = pair * np.exp(1j * q * sheet.x)
after = qm.fluid.gas(sheet).motion(sheet.product(kicked, np.ones(16)))
[after["px"] - drift["px"], after["kinetic"] - drift["kinetic"], after["internal"]]  # [-1.0, -0.1, 0.32]
```

```js
const q = -sheet.gx.dk;
const kicked = {
  re: sheet.x.map((x, i) => pair.re[i] * Math.cos(q * x) - pair.im[i] * Math.sin(q * x)),
  im: sheet.x.map((x, i) => pair.re[i] * Math.sin(q * x) + pair.im[i] * Math.cos(q * x)),
};
const after = qm.fluid.gas({ grid: sheet }).motion(sheet.product(kicked, new Float64Array(16).fill(1)));
[after.px - drift.px, after.kinetic - drift.kinetic, after.internal];       // [-1.0, -0.1, 0.32]
```

```julia
q = -sheet.gx.dk
kicked = pair .* cis.(q .* sheet.x)
after = qm.motion(qm.Fluid.gas(sheet), qm.product(sheet, kicked, ones(16)))
[after.px - drift.px, after.kinetic - drift.kinetic, after.internal]       # [-1.0, -0.1, 0.32]
```

```wl
q = -sheet["gx"]["dk"];
kicked = pair Exp[I q sheet["x"]];
after = FluidGas[sheet]["motion", Outer[Times, kicked, ConstantArray[1, 16]]];
{after["px"] - drift["px"], after["kinetic"] - drift["kinetic"], after["internal"]}  (* {-1.0, -0.1, 0.32} *)
```

On a periodic grid choose $q_x = 2\pi j_x/L_x$ and $q_y = 2\pi j_y/L_y$ with integer $j_x,j_y$, so the phase fits across each side.
Keep every occupied mode strictly within the Nyquist limits $|k_x| < \pi/dx$ and $|k_y| < \pi/dy$ before and after the shift. Beyond a limit the grid aliases the wave. On 16 points, for instance, shifting mode $+7$ by $+2$ gives the same samples as mode $-7$.

### Following a vortex across an edge

A vortex at $x=4.75$ in a periodic box ten units wide may turn up at $x=-4.75$ in the next picture. It need only have moved half a unit to the right.
Give `link` two lists from `vortices` and an upper bound `reach` on the distance travelled between pictures. For a periodic grid, also give its two lengths. Omit them between walls.

In this example the two vortices turn in opposite directions. Their order in the list changes. The first one crosses both edges.

```python
earlier = [dict(x=4.75, y=-2.75, sign=1), dict(x=0, y=0, sign=-1)]
later = [dict(x=0.25, y=0, sign=-1), dict(x=-4.75, y=2.5, sign=1)]
step = qm.fluid.link(earlier, later, reach=1, period=(10, 6))["links"][0]
[step["i"], step["j"], step["dx"], step["dy"]]   # [0, 1, 0.5, -0.75]
```

```js
const earlier = [{ x: 4.75, y: -2.75, sign: 1 }, { x: 0, y: 0, sign: -1 }];
const later = [{ x: 0.25, y: 0, sign: -1 }, { x: -4.75, y: 2.5, sign: 1 }];
const step = qm.fluid.link(earlier, later, { reach: 1, period: [10, 6] }).links[0];
[step.i, step.j, step.dx, step.dy];              // [0, 1, 0.5, -0.75]
```

```julia
earlier = [(x = 4.75, y = -2.75, sign = 1), (x = 0, y = 0, sign = -1)]
later = [(x = 0.25, y = 0, sign = -1), (x = -4.75, y = 2.5, sign = 1)]
step = qm.Fluid.link(earlier, later, 1; period = (10, 6)).links[1]
[step.i, step.j, step.dx, step.dy]               # [1, 2, 0.5, -0.75]
```

```wl
earlier = {<|"x" -> 4.75, "y" -> -2.75, "sign" -> 1|>, <|"x" -> 0, "y" -> 0, "sign" -> -1|>};
later = {<|"x" -> 0.25, "y" -> 0, "sign" -> -1|>, <|"x" -> -4.75, "y" -> 2.5, "sign" -> 1|>};
step = First[FluidLink[earlier, later, 1, {10, 6}]["links"]];
Values[step]                                     (* {1, 2, 0.5, -0.75} *)
```

To follow a path, take `j` as the next `i` and add each displacement to the previous position. This keeps the path continuous across the edges.
Only vortices of the same sign count as candidates. A link needs exactly one choice in each direction. The counts `before` and `after` show where there were no candidates and where several competed.

When several candidates compete, `nearest` uses the same arguments and counts but accepts a pair if each is the other's unique nearest candidate.
Both rules include the boundary by comparing the computed square root with `reach`. For instance, a reach of $\sqrt{85}$ includes both $(7,6)$ and $(9,2)$ from the origin.
The nearest test ranks the squared distances, so these two tie and neither gets a link. A tie at either end gives no link. Two vortices can exchange places between pictures without changing the set of positions, so a complete list of links can still be wrong.

Stop when a link is missing. A vortex may have crossed a mask or travelled too far. Two frames alone cannot establish that a vortex appeared or disappeared, and a new vortex close to an old one can fool the test.
For a [sufficient spacing check](proofs.md#from-pictures-to-paths), suppose every vortex persists and is detected exactly once with the right sign.
If the speed is at most $v$ and each position error is at most $\varepsilon$, choose `reach` equal to $v\Delta t+2\varepsilon$ for pictures $\Delta t$ apart.
Both rules recover a vortex if every other vortex of its sign starts farther than twice this reach from its true position.
Check the condition again for each longer gap when skipping pictures. A failed spacing check alone does not imply a wrong match.

### Choosing the next observation

Suppose a camera can take four more pictures over six time units. Reserve two short gaps of one unit and two long ones of two units.
If the current picture looks crowded, prefer a short gap. For a quiet picture, prefer a long one. Once one kind runs out, the camera must use the other.

```python
quiet = qm.fluid.next_gap(2, 2, True)
busy = qm.fluid.next_gap(quiet["short"], quiet["long"], False)
[quiet["gap"], busy["gap"], busy["short"], busy["long"]]   # [2, 1, 1, 1]
```

```js
const quiet = qm.fluid.nextGap(2, 2, true);
const busy = qm.fluid.nextGap(quiet.short, quiet.long, false);
[quiet.gap, busy.gap, busy.short, busy.long];              // [2, 1, 1, 1]
```

```julia
quiet = qm.Fluid.next_gap(2, 2, true)
busy = qm.Fluid.next_gap(quiet.short, quiet.long, false)
[quiet.gap, busy.gap, busy.short, busy.long]                # [2, 1, 1, 1]
```

```wl
quiet = FluidNextGap[2, 2, True];
busy = FluidNextGap[quiet["short"], quiet["long"], False];
{quiet["gap"], busy["gap"], busy["short"], busy["long"]}    (* {2, 1, 1, 1} *)
```

Repeat with the new counts until `gap` is zero. The [budget proof](proofs.md#from-pictures-to-paths) fixes the number of pictures and the final time for any choices.
The caller supplies the preference. A quiet picture alone cannot establish that a longer gap will preserve the track.

### Can a pair vanish between pictures?

A field with two identical end pictures makes a useful test. Take $\psi(x,y,t)=x^2-t^2+0.4+i y$. At $t=-1$ and $t=1$ its zeros are at $x=\pm\sqrt{0.6}$, $y=0$.
At $t=0$ there are none. The pair meets at $t=-\sqrt{0.4}$ and a new pair appears at $t=\sqrt{0.4}$. This field is a test of sampling. It need not solve an equation of motion.

Give `worldlines` the phases on three planes. Vary $x$ first, then $y$, then time. The first path starts and ends on the first plane, the second on the last.

```python
import numpy as np
phases = [np.angle(x*x - t*t + 0.4 + 1j*y) for t in (-1, 0, 1) for y in (-0.5, 0.5) for x in (-1, 0, 1)]
paths = qm.fluid.worldlines(phases, (3, 2, 3))["paths"]
[point[2] for point in paths[0]]                  # [0, 0.5, 0]
[point[2] for point in paths[1]]                  # [2, 1.5, 2]
```

```js
const phases = [-1, 0, 1].flatMap(t => [-0.5, 0.5].flatMap(y => [-1, 0, 1].map(x => Math.atan2(y, x*x - t*t + 0.4))));
const paths = qm.fluid.worldlines(phases, [3, 2, 3]).paths;
paths[0].map(p => p[2]);                           // [0, 0.5, 0]
paths[1].map(p => p[2]);                           // [2, 1.5, 2]
```

```julia
phases = [angle(x*x - t*t + 0.4 + im*y) for t in (-1, 0, 1) for y in (-0.5, 0.5) for x in (-1, 0, 1)]
paths = qm.Fluid.worldlines(phases, (3, 2, 3)).paths
[p[3] for p in paths[1]]                          # [0, 0.5, 0]
[p[3] for p in paths[2]]                          # [2, 1.5, 2]
```

```wl
phases = Flatten[Table[Arg[x^2 - t^2 + 0.4 + I y], {t, -1, 1}, {y, {-0.5, 0.5}}, {x, -1, 1}]];
paths = FluidWorldlines[phases, {3, 2, 3}]["paths"];
paths[[1, All, 3]]                                (* {0, 0.5, 0} *)
paths[[2, All, 3]]                                (* {2, 1.5, 2} *)
```

Each point is a face centre in grid steps. Here a time coordinate of 0.5 means halfway between the first two pictures. It locates a time interval, with no claim to the exact instant of contact.
Drop the middle picture and both paths run straight across the gap. The same samples would fit two stationary vortices. Try changing the number of pictures in `examples/worldlines.html`.

The reason a path can turn back in time is that a positive vortex travels along the path and a negative vortex against it. Count windings on all six faces of a cell, including its four sides.
Each edge occurs twice with opposite directions, so the six windings sum to zero when the shorter turn on each edge is well defined. With two crossings there is one way to join them.
With four or six, several pairings fit. Such cells and those with an edge too close to a half turn are listed in `ambiguous`.

Mark a missing phase, including a zero of the field on a sample point, with NaN (`Indeterminate` in Wolfram) before tracing. This interrupts the paths at every cell in `masked`.
For a stack of NumPy fields with axes $(t,x,y)$, swap the last two axes before flattening. Multiply the resulting coordinates by the grid spacings and add the origin to obtain physical positions and times.
Check a finer sample whenever possible. Even a perfectly balanced set of crossings may miss an entire loop.

**How often should the field be sampled?** Measure phase in turns. On each edge let $R$ bound the magnitude of the true phase derivative along that edge,
$h$ be the spacing in space or time, and $\epsilon$ bound the circular error in each vertex phase. For a continuous phase on each nonzero edge, a sufficient condition is

```math
R h + 2\epsilon < \frac12.
```

The two endpoint errors can have opposite signs. A quarter turn with an error of at most a tenth of a turn at each end leaves a margin of 0.05 turns.
A full turn on each edge leaves identical vertex phases and hides four turns. The samples alone cannot give the required bound on $R$.

Under the bound, a nonzero recovered winding around the entire boundary of a filled rectangle guarantees at least one zero of a continuous field inside.
It gives neither its position nor the number of zeros. The [proofs of the sampling and connection rules](proofs.md#from-pictures-to-paths) explain why the paths stop at a mask.

A second test uses an exact solution of the free Schrödinger equation with $m=\hbar=1$. Choose $k=2\pi/L$ on a square of side $L$. A boost translates a pair of standing waves,

```math
\psi=e^{i(kx-k^2t)} \left[\sin(k(x-x_0-kt))+i\sin(k(y-y_0))\right].
```

Its four zeros move at speed $k$. Adjacent zeros have opposite signs. The [test](../tests/python/test_fluid.py) checks the occupied square and sign at every sample, including across a periodic edge.

### Vortices and the loop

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
    let drift = gas.motion(&psi)?;
    assert!((drift.kinetic - drift.bulk - drift.internal).abs() < 1e-10);
    let parts = gas.spectra(&psi, Some(&inside))?;
    let any = gas.spectra_at(&psi, &[0.1, 0.5], Some(&inside))?; // at any k, with no rings
    assert_eq!(any.vortical.len(), 2);
    assert_eq!(gas.vortices(&psi, Some(&inside))?.len(), 2);
    assert_eq!(format!("{:.4}", parts.sound.iter().sum::<f64>() * parts.k[1]), "0.0696");
    Ok(())
}
```

What stays with the page is the loop with a camera, the warm cloud, the spectra with the phase in them, the beams that move, the scales of rubidium as it shows them, and the picture. In a page the steps and the loop can go on the graphics card, with $\psi$ staying there until it is asked for
([API](../spec/api.md#on-the-gpu-jsqmkit-webgpujs)):

```js
import { splitStep } from "./qmkit-webgpu.js";
const card = await splitStep({ grid, V: walls, dt: 0.25, g: 1 });         // or JavaScript, where there is no WebGPU
card.load(start);
card.follow(fluid.loop({ rate: (k) => (k < 0.75 ? 0.05 : 0), time: 0.5 }), 2);
card.run(200);
(await card.interleaved()).length;                                        // 8192, the real and imaginary parts in turn
```

## What works this lab out

`js/fluid.js` spends its time in four passes: the transforms there and back, the turn of each wave and the kick by the potential. `js/fluid-rust.js` has
them in Rust (`rust/qmkit-rows`), which does the same sums in the same order. So a fluid that goes by them has the same numbers to the last bit, but for a warm cloud. With
`const rows = await rowsFrom(bytes)`, where `bytes` are those of `rows-simd.wasm` from `tools/build_wasm.sh`, it is `new Fluid({ n: 256, box: 236, rows: rows(256) })`.

On a graphics card (`fluid.lend(card)`, `await fluid.runOn(steps)`) the steps and the loop stay there, and $\psi$ comes back for every look at the vortices. The card counts in single
precision, and after 44 steps $\psi$ is off by $5\cdot10^{-6}$ with beams, a loop or a late one. A loop that is changed while it runs goes on there as it does here, from the last look and with the same potential until the next. The loop's `work` is not added up there. The loop with a camera and the warm cloud are worked out on the processor even then.
Milliseconds a step on one core of a server, with a loop that looks every two steps, and in brackets with all that the page measures on the way:

| Points | JavaScript | Rust |
|---|---|---|
| 256 × 256 | 8.3 (11) | 4.0 (8) |
| 512 × 512 | 46 (71) | 18 (30) |

The page takes a graphics card where there is one, and otherwise tries Rust against JavaScript: [what works a lab out](demos.md#what-works-a-lab-out).

## What is left out

- Any other atom. `scales({ density, squeeze, m, a })` takes the mass and the scattering length of one.
- Loss of atoms, a warm cloud that moves, and the third direction, which is safe to leave out as long as $\mu$ is well below $\hbar\omega$ of the squeeze: 27% at the start.
- Threads. The site cannot offer the shared memory that they need in a browser.
- C or C++. The same step in C++, timed beside the Rust version, is as fast outside a browser and up to a fifth faster in one, which is not worth a sixth language: see [the benchmark](../demos/gpu/README.md#c-beside-rust).

## Tests

The library's part is held to the same reference values in every language, from sums over waves written out in full in [`oracle/generate.py`](../oracle/generate.py) without a fast transform, and to what has to hold for any fluid: for resolved, non-nodal fields without a potential or spatial mask the energies by scale approximately add up to `energy` (the omitted corner modes account for 0.4% of the kinetic energy for two vortices in a box on 64 × 64 points). Tests also document the closure deficit for an axial Nyquist wave and a standing wave with exact nodes in the JavaScript implementation; this is a diagnostic limitation, not a change to the evolution. The tests check that the flow between scales adds up to its rate of change and the loop leaves vortices alone.
`node tests/js/demos/quantum-fluid.test.mjs` compares the steps, the spectra and the flow between scales with `tests/reference/fluid.py`, written apart from the module with NumPy, and the physics with what is known: the frequency of sound, its fading and growing in the
loop, the speed of a pair of vortices between walls, the spectrum of a core, the warmth of waves under a camera, and energy, atoms and the budget between scales, which have to add up.

What is [proved in Lean](proofs.md#a-quantum-fluid) of the statements above: that a step keeps the atoms, and how long it may be; that a loop which answers at once never heats, nor does light that only switches by the sign of $\partial n/\partial t$ itself; that sound fades as asked, and how hard a loop that looks now and
then may pull; and that the gains of `steadyGains` are those of the filter that has settled, in light of any strength. The change of kinetic energy between frames, the equation of sound, the budget between scales, the spectra at any wave number, the heat of the camera's light and the spectrum of a vortex are derived with
[SymPy](../tests/symbolic/fluid.py), and so are the lattice that shakes sound up, the vortices between round walls and the number that a quench leaves. The [Wolfram Language](../tests/symbolic/fluid.wls) finds many of these a second time. What becomes of the energy under stirring, in any box, comes from simulations alone. `tests/js/backends.test.mjs` holds Rust and the graphics card to JavaScript.
