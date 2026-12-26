# A quantum field

[A quantum field](https://tonyxtyan.github.io/QMKit/demo/quantum-field/) shows the simplest field there is: one number at every place, and no interactions. A ripple in it races a flash of light, and a slider takes its mass away. This page says why it then keeps up, what a particle has to do with a ripple, and why empty space isn't still. The physics is in the library as [`field.scalar`](../spec/api.md#field), and what only the lab needs is in [`demos/parts/quantum-field.js`](../demos/parts/quantum-field.js).

```python
import numpy as np
import qmkit as qm
```

```js
import * as qm from "./qmkit.js";
```

```julia
import QMKit as qm
```

```wl
Needs["QMKit`"]
```

## Balls on springs

Picture a ball at every place of a line, which can move up and down. $\varphi(x)$ is how far up the ball at $x$ is. Two kinds of springs pull at it. One joins it to its neighbours, and wants the line straight. The other ties it to its own place, and wants $\varphi = 0$. With the balls close together that is

```math
\frac{\partial^2\varphi}{\partial t^2} = c^2\,\frac{\partial^2\varphi}{\partial x^2} - \omega_0^2\,\varphi, \qquad \omega_0 = \frac{mc^2}{\hbar}.
```

The second spring is the mass. With $m = 0$ there are only neighbours. A wave $e^{i(kx - \omega t)}$ solves the equation if

```math
\omega^2 = c^2k^2 + \Big(\frac{mc^2}{\hbar}\Big)^2.
```

That is all the physics of the race. Multiplied by $\hbar^2$ it is Einstein's $E^2 = p^2c^2 + m^2c^4$, with $E = \hbar\omega$ and $p = \hbar k$. Even where nothing moves along, at $k = 0$, the whole line swings at $\omega_0$. That is the energy at rest, $mc^2$.

The balls are only a picture. The lab takes the smooth field and turns every wave at its true $\omega$.

## Why no mass means the speed of light

A packet of waves travels at the slope of $\omega$ against $k$:

```math
v = \frac{d\omega}{dk} = \frac{c^2k}{\omega} = \frac{pc^2}{E}.
```

With a mass $\omega$ is always more than $c\lvert k\rvert$, so $v$ is always below $c$. Without a mass $\omega$ is $c\lvert k\rvert$ and $v$ is $c$, for every wave, short or long. In between, at a given momentum, the packet falls behind by a share of at most

```math
1 - \frac vc \le \frac12\Big(\frac{mc}{p}\Big)^2,
```

so half the mass costs only a quarter of the delay. This is what the slider shows. There is no jump at the end: a particle with a tiny mass is nearly as fast as light, and only one with none is as fast.

With 250 MeV/c of momentum and masses in MeV/c², in units of fm and fm/c:

```python
hbarc = 197.327                                             # MeV fm
speed = lambda mass: qm.field.scalar(mass=mass / hbarc).velocity(250 / hbarc)
[round(speed(m), 4) for m in (600, 250, 135, 10, 0)]        # [0.3846, 0.7071, 0.8799, 0.9992, 1.0]
```

```js
const hbarc = 197.327;                                      // MeV fm
const speed = (mass) => +qm.field.scalar({ mass: mass / hbarc }).velocity(250 / hbarc).toFixed(4);
[600, 250, 135, 10, 0].map(speed);                          // [0.3846, 0.7071, 0.8799, 0.9992, 1]
```

```julia
hbarc = 197.327                                             # MeV fm
speed(mass) = round(qm.velocity(qm.Field.scalar(mass / hbarc), 250 / hbarc), digits=4)
speed.([600, 250, 135, 10, 0])                              # [0.3846, 0.7071, 0.8799, 0.9992, 1.0]
```

```wl
hbarc = 197.327;                                            (* MeV fm *)
Table[FieldScalar[m/hbarc]["velocity", 250/hbarc], {m, {600, 250, 135, 10, 0}}]
                                                            (* {0.3846, 0.7071, 0.8799, 0.9992, 1} *)
```

Two more things change as the mass goes.

- **The packet keeps its shape.** With a mass long waves are slower than short ones, so the packet spreads on its way. Without one they all go together.
- **The crests come back to light.** The stripes inside the trail run at $\omega/k = c^2/v$, which is above $c$ while there is a mass. No news travels with them. They run through the packet and die out at its front.

## A ripple, or a particle

The same trail is drawn for two different states, and the choice "The field holds" switches between them.

**A ripple** is a field in which the balls really move, on average: a coherent state, as a laser makes of light. If all its particles have the wavefunction $\psi$,

```math
\varphi(x, t) = 2\,\mathrm{Re}\,u(x, t), \qquad u(k, t) = \sqrt{\frac{\hbar}{2\omega}}\;\psi(k)\,e^{-i\omega t}.
```

It has no exact number of particles. Counting them gives $\int\lvert\psi\rvert^2dx$ on average, with a Poisson spread.

**Exactly one particle** is another state of the same field. Its mean field is zero at every place and all the time, so no ball moves on average. What travels is energy, and the lab draws that as bars:

```math
\text{energy density above empty space} = \lvert\partial_tu\rvert^2 + c^2\lvert\partial_xu\rvert^2 + \omega_0^2\lvert u\rvert^2 .
```

Its sum is $\hbar\omega$, averaged over the waves in $\psi$. Both states have the same $\psi$, and so the same speed.

The trail is $\lvert\psi\rvert^2$, with the phase as colour. One caution goes with it. "Where a particle is" has no perfectly sharp meaning for a field. The $\psi$ here is the wavefunction whose Fourier transform is the amplitude of each momentum, as Newton and Wigner chose it, and the energy lies within about $\hbar/mc$ of it. Its packet is made of waves that all go to the right, and it has faint tails everywhere from the start. So the race shows how fast the packet goes, and the poke below is what shows that nothing outruns light.

```python
grid = qm.Grid.periodic(n=400, length=20)
one = qm.field.scalar(mass=1)
psi = np.sqrt(0.6) * np.exp(-grid.x**2 / 2 + 2j * grid.x) / np.pi**0.25   # 0.6 particles on average
wave = one.ripple(psi, grid)
round(one.quanta(wave["phi"], wave["pi"], grid).sum(), 6)   # 0.6     found again in the field
round(one.energy(wave["phi"], wave["pi"], grid).sum() * grid.dx, 6)        # 1.358774
round(one.particle(psi, grid)["energy"].sum() * grid.dx, 6) # 1.358774  the same for the particle
```

```js
const grid = qm.Grid.periodic({ n: 400, length: 20 });
const one = qm.field.scalar({ mass: 1 });
const size = (x) => Math.sqrt(0.6) * Math.exp(-x * x / 2) / Math.PI ** 0.25;   // 0.6 particles on average
const psi = { re: grid.x.map((x) => size(x) * Math.cos(2 * x)), im: grid.x.map((x) => size(x) * Math.sin(2 * x)) };
const sum = (list) => list.reduce((a, b) => a + b, 0);
const wave = one.ripple(psi, grid);
+sum(one.quanta(wave.phi, wave.pi, grid)).toFixed(6);       // 0.6     found again in the field
+(sum(one.energy(wave.phi, wave.pi, grid)) * grid.dx).toFixed(6);              // 1.358774
+(sum(one.particle(psi, grid).energy) * grid.dx).toFixed(6);                   // 1.358774  the same for the particle
```

```julia
grid = qm.PeriodicGrid(n = 400, length = 20)
one = qm.Field.scalar(1)
psi = @. sqrt(0.6) * exp(-grid.x^2 / 2 + 2im * grid.x) / pi^0.25              # 0.6 particles on average
wave = qm.ripple(one, psi, grid)
round(sum(qm.quanta(one, wave.phi, wave.pi, grid)), digits=6)                 # 0.6     found again in the field
round(sum(qm.energy(one, wave.phi, wave.pi, grid)) * grid.dx, digits=6)       # 1.358774
round(sum(qm.particle(one, psi, grid).energy) * grid.dx, digits=6)            # 1.358774  the same for the particle
```

```wl
grid = GridPeriodic[400, 20]; one = FieldScalar[1];
psi = Sqrt[0.6] Exp[-grid["x"]^2/2 + 2 I grid["x"]]/Pi^(1/4);                 (* 0.6 particles on average *)
wave = one["ripple", psi, grid];
Total[one["quanta", wave["phi"], wave["pi"], grid]]                           (* 0.6     found again in the field *)
Total[one["energy", wave["phi"], wave["pi"], grid]] grid["dx"]                (* 1.358774 *)
Total[one["particle", psi, grid]["energy"]] grid["dx"]                        (* 1.358774  the same for the particle *)
```

## A poke

"Poke it" pushes a round patch of a sheet up and lets go. The ring on the sheet is light that starts at the edge of the patch in the same moment. Nothing moves outside it, whatever the mass. With a mass the front still runs with the ring, but it is faint. A front is made of very short waves, for which the mass hardly counts. Most of what a poke makes is longer waves, and they come later.

The patch is $(1 - r^2/a^2)^3$ within the radius $a$, and zero outside, not only small. Its waves are circular, and each swings at its own $\omega$:

```math
\varphi(r, t) = \int_0^\infty f(k)\,J_0(kr)\cos\!\big(\omega(k)\,t\big)\,k\,dk, \qquad f(k) = 48\,a^2\,\frac{J_4(ka)}{(ka)^4}.
```

The lab adds up a few hundred of them. Several pokes just add, because the field is linear.

On a sheet a poke leaves something behind even without a mass. In a flat world a clap would have an echo that dies away slowly, while in one or three dimensions it can end sharply.

## Every wave is an oscillator

On a line that closes to a ring of length $L$ the waves that fit have $k = 2\pi j/L$. The energy of the field splits into one part for each of them, and each part is that of a ball on a spring with the frequency $\omega(k)$. So quantum mechanics gives each wave the ladder of the [oscillator](states.md):

```math
E_N = \hbar\omega\,\big(N + \tfrac12\big), \qquad N = 0, 1, 2, \dots
```

**A particle is one rung.** It has the energy $\hbar\omega$ and the momentum $\hbar k$, and those two are tied together by Einstein's formula, because $\omega$ and $k$ are. "Particles" shows one such wave beside its ladder. With no particle in it the wave still has $\tfrac12\hbar\omega$, and its balls are spread over a small range. For light the rungs are photons. [Count the photons](https://tonyxtyan.github.io/QMKit/demo/number-states/) watches them one at a time.

## Empty space

Without any particle every wave is on its lowest rung. Its amplitude then has a Gaussian spread with the variance $\hbar/2\omega$. All waves together give

```math
\langle\varphi(x)\,\varphi(y)\rangle = \frac1L\sum_k\frac{\hbar}{2\omega(k)}\,e^{ik(x - y)}.
```

What the sheet shows is one draw from exactly that distribution: what you might find if you measured the field at every ball at once. "Measure again" draws another. It is not a film, because the lowest state does not change in time.

- **The mass sets how far places know of each other.** Beyond $\hbar/mc$ the correlation falls as $e^{-mc\lvert x-y\rvert/\hbar}$, up to a slowly changing factor. For the pion that is 1.46 fm, about the reach of the force that holds a nucleus together, and for the same reason.
- **The balls set how strong the jitter is.** Closer balls let in shorter waves. The spread at one place and the energy at rest, $\sum\tfrac12\hbar\omega$, grow without end.

```python
line = lambda n: qm.Grid.periodic(n=n, length=10)
[round(one.zero_point(line(n)), 1) for n in (100, 200, 400)]   # [789.1, 3145.9, 12571.2]  four times for each halving
near = one.correlation(grid)                                # grid.dx is 0.05
[round(float(near[j]), 4) for j in (20, 40, 60)]            # [0.067, 0.0181, 0.0055]  1, 2 and 3 apart, with hbar/mc = 1
```

```js
const line = (n) => qm.Grid.periodic({ n, length: 10 });
[100, 200, 400].map((n) => +one.zeroPoint(line(n)).toFixed(1));   // [789.1, 3145.9, 12571.2]  four times for each halving
const near = one.correlation(grid);                         // grid.dx is 0.05
[20, 40, 60].map((j) => +near[j].toFixed(4));               // [0.067, 0.0181, 0.0055]  1, 2 and 3 apart, with hbar/mc = 1
```

```julia
line(n) = qm.PeriodicGrid(n = n, length = 10)
[round(qm.zero_point(one, line(n)), digits=1) for n in (100, 200, 400)]       # [789.1, 3145.9, 12571.2]  four times for each halving
near = qm.correlation(one, grid)                            # grid.dx is 0.05
round.(near[[21, 41, 61]], digits=4)                        # [0.067, 0.0181, 0.0055]  1, 2 and 3 apart, with hbar/mc = 1
```

```wl
Table[one["zero_point", GridPeriodic[n, 10]], {n, {100, 200, 400}}]           (* {789.1, 3145.9, 12571.2}  four times for each halving *)
near = one["correlation", grid];                            (* grid["dx"] is 0.05 *)
near[[{21, 41, 61}]]                                        (* {0.067, 0.0181, 0.0055}  1, 2 and 3 apart, with hbar/mc = 1 *)
```

On a line the energy at rest goes up fourfold for balls half as far apart, and in a square fm of the sheet eightfold. Only differences of energy show in this model, so the endless sum does no harm here. With gravity it should matter, and why it doesn't is not known.

The whole sheet standing higher or lower is one more wave, with $k = 0$. The lab leaves it out, because without a mass nothing would hold it. For the same reason a field without a mass has no particle at rest: that wave has no rungs, and what a wavefunction has at $k = 0$ is left out of `particle` and `ripple`.

## No grid slows anything down

A chain of real balls, $d$ apart, has waves too, but with

```math
\omega_{\rm chain}^2 = \frac{4c^2}{d^2}\sin^2\frac{kd}2 + \omega_0^2.
```

Without a mass its packets travel at $c\cos(kd/2)$, which is slower than light. Solving the field equation with neighbouring points has the same fault. In a race that is about $v = c$ that would be a lie, small or not. So the library transforms the field to its waves, turns each by its true $\omega(k)$, and transforms back. Any time is reached in one go, to the rounding of the computer. The grid only decides which waves there are: those shorter than two of its steps are missing.

## What does the work

Physics takes a millisecond or two for a picture, and most of the time went into drawing. So with WebGL 2 the graphics card draws the two sheets, whatever does the physics. Without it they are drawn stroke by stroke, with 47 balls a side at most.

The setting `backend` picks what does the physics:

| | |
|---|---|
| JavaScript | everything |
| Rust | the waves of the race and its trail, and the poked sheet, two numbers at a time as WebAssembly. The numbers are the same to rounding |
| Graphics card | the height of every ball of a poked sheet, by WebGPU in single precision, good to about $10^{-6}$ of the poke. The rest goes to Rust |

"Balls along each side of the sheet", among the advanced settings, gives them more to do. With twelve pokes at once, one picture took on one processor core:

| Balls a side | JavaScript | Rust |
|---|---|---|
| 73 | 2.9 ms | 1.1 ms |
| 145 | 5.8 ms | 1.9 ms |
| 289 | 19 ms | 5.4 ms |

A card adds up far more balls than that in the time, but the heights have to come back from it before they can be drawn, which takes a few milliseconds by itself. So "Automatic" goes by JavaScript, and by Rust once that has turned out faster, and the card is there to be picked. No real card has been timed for this page.

## What is left out

- **Interactions.** Nothing meets, scatters or decays here. How particles of several fields do is in the [Standard Model lab](standard-model.md).
- **Spin.** The field has one number at each place, as for a neutral pion. Light has a direction at each place as well, and electrons more than that. Their packets go at the same $c^2k/\omega$.
- **The parts of a pion.** Seen closely it is two quarks and gluons, and no simple field.
- **Measuring.** That a measurement of the whole sheet could be made at once is an idealisation.

## How it was checked

- The library in five languages against the same reference values with 25 digits: [the tests](accuracy.md).
- The lab against the closed forms on this page, a poke against what stays inside the ring, and many draws of empty space against its correlations: `tests/js/demos/quantum-field.test.mjs`. Rust and WebGPU against JavaScript: `tests/js/backends.test.mjs`.
- The formulas, derived from the field equation with SymPy: [`tests/symbolic/quantum-field.py`](../tests/symbolic/quantum-field.py). The Wolfram Language does the same by its own route in [`quantum-field.wls`](../tests/symbolic/quantum-field.wls), and nothing rests on it alone.
- In Lean: a mass means slower than light and no mass means $c$, the waves solve the equation, particles cost $\hbar\omega$, and `sample` has the right correlations. See [`Field.lean`](../lean/QMKitChecks/Field.lean) and [what is proved](../lean/coverage.md#field). That a poke stays inside the ring is not among the proofs. The tests check it by numbers.
