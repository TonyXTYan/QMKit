# Three polarisers

Two polarising filters at right angles stop all light. Put a third one between them, at 45°, and light comes through again. In [the lab](https://tonyxtyan.github.io/QMKit/demo/polarisers/) you turn each filter by hand, add wave plates, and switch between a bright beam and single photons.

The experiment is often told as a proof of quantum mechanics. This page says what each of the two pictures explains, and how the lab works its numbers out. The code is [`demos/parts/polarisers.js`](../demos/parts/polarisers.js).

## The bright beam

Light is an electric field $\vec E$ across the direction in which it travels. A filter lets the part of the field along its axis $\hat u$ through and absorbs the part across it:

```math
\vec E \;\to\; \hat u\,(\hat u\cdot\vec E).
```

If the field makes an angle $\theta$ with the axis, $\cos\theta$ of it is left. Power goes as the square of the field, so the share that gets through is $\cos^2\theta$. This is Malus's law. Unpolarised light has all directions equally, and the mean of $\cos^2\theta$ over them is $\tfrac12$.

| In the row | Share that gets through |
|---|---|
| one filter | $\tfrac12$ |
| two, at 0° and 90° | $`\tfrac12\cos^2 90° = 0`$ |
| three, at 0°, $\theta$ and 90° | $`\tfrac12\cos^2\theta\,\sin^2\theta = \tfrac18\sin^2 2\theta`$, at most $\tfrac18$ |
| $N$ equal steps from 0° to 90° | $`\tfrac12\cos^{2N}(\pi/2N)`$, which tends to $\tfrac12$ |

The middle filter does not let through something that the last one had been stopping. It makes light of a new direction, and that light has a part along the last filter. The loss in $N$ steps is at most $\pi^2/4N$ of what the first filter leaves.

So Maxwell's equations explain every share in the lab. There is nothing here for quantum mechanics to add, as long as the beam is bright.

## One photon at a time

Send single photons and nothing about the shares changes. What changes is what they are shares of. A photon is found behind a filter whole or not at all, and $\cos^2\theta$ is its chance. After a yes it is polarised along the filter. With $\lvert u\rangle$ for the state along the axis,

```math
P(\text{yes}) = \lvert\langle u|\psi\rangle\rvert^2, \qquad \lvert\psi\rangle \;\to\; \lvert u\rangle .
```

That is a measurement in the textbook sense. The chances of one filter after the other multiply to the share of the bright beam, whatever stands in the row.

What this does and does not show:

- **Filters are no sieves.** This much the experiment shows by itself, in either picture. If each photon came with its answers to all filters and no filter changed any, a third filter could never let through what two had stopped.
- **It takes photons to explain a click.** A wave of an eighth of the power would be there every time, and an eighth as strong. A photon is there one time in eight.
- **Clicks alone prove no photons.** A detector is made of atoms, and would click now and then in a classical wave as well. The proof is that one photon never clicks in two places. [Grangier, Roger and Aspect](https://doi.org/10.1209/0295-5075/1/4/004) showed that in 1986 with a half-silvered mirror and a detector behind each side.
- **Three filters rule out no hidden answers in general.** They rule out answers that filters leave alone. A model in which each filter changes what a photon carries can give all these numbers. For answers fixed in advance to fail in any version that keeps to what is near, it takes two photons that share a state, as in the [Bell test](https://tonyxtyan.github.io/QMKit/demo/bell/).

The same experiment with spins is in the lab [Stern–Gerlach](https://tonyxtyan.github.io/QMKit/demo/stern-gerlach/). There $\cos^2(\theta/2)$ stands in place of $\cos^2\theta$, because a spin ½ is turned over by 180° and a polarisation by 90°. What happens when a state is asked over and over in small steps is the subject of [Watched atoms](atoms.md#watched-atoms).

## Four numbers for any light

The lab keeps the light as its Stokes vector $(S_0, S_1, S_2, S_3)$: its power, and three differences that a laboratory can measure with filters.

| | Difference in power between |
|---|---|
| $S_1$ | 0° and 90° |
| $S_2$ | 45° and 135° |
| $S_3$ | circular ↺ and circular ↻ |

For a field with the complex parts $E_x$ and $E_y$, $S_2 + iS_3 = 2E_x^*E_y$ and $S_1 = \lvert E_x\rvert^2 - \lvert E_y\rvert^2$. The point $(S_1, S_2, S_3)/S_0$ lies on the Poincaré sphere if the light is polarised, and inside it if only partly. For one photon it is the Bloch vector of its state, with the two circular states at the poles.

**Angles double.** Light at $\varphi$ has $`S_1 + iS_2 = S_0\,e^{2i\varphi}`$, so 45° on the bench is 90° on the sphere, and two directions that exclude each other are at opposite ends of it. That is why a filter turned by 180° is the same filter again.

**A filter** with its axis at $\theta$ lets the shares $p$ along it and $q$ across it through. Let $`\hat n = (\cos 2\theta, \sin 2\theta, 0)`$ be its point on the sphere, and write $\vec S$ for the last three numbers, with a part along $\hat n$ and one across it. Then

```math
S_0 \to \frac{(p + q)S_0 + (p - q)\,\hat n\cdot\vec S}{2}, \qquad
\hat n\cdot\vec S \to \frac{(p - q)S_0 + (p + q)\,\hat n\cdot\vec S}{2}, \qquad
\vec S_\perp \to \sqrt{pq}\;\vec S_\perp .
```

With $p = 1$ and $q = 0$ the light goes to the point $\hat n$, wherever it was before: a dashed line in the lab. Under "Advanced" a filter can be as imperfect as real ones are. With a leak two crossed filters are never quite dark, and unpolarised light comes out of one only partly polarised. Light that went in fully polarised stays so, but not quite along the axis.

**A wave plate** with its fast axis at $\theta$ holds the part of the field across that axis back by a phase $\delta$. On the sphere this is a turn by $\delta$ about $\hat n$, a full line in the lab.

- **Half-wave plate,** $\delta = 180°$: light at $\varphi$ comes out at $2\theta - \varphi$. At 45° between crossed filters it lets all of the first filter's light through, where a filter in its place lets through a quarter of it.
- **Quarter-wave plate,** $\delta = 90°$, at 45° to the light: the field goes round in a circle, and a filter behind it lets half through at any angle.
- **Undone:** a plate absorbs nothing and asks nothing, so a second one like it at 90° to the first brings the light back to what it was. No filter can do that for another.

**A polarising beam splitter** at the end sorts the light and absorbs none. What is polarised along $\theta$ goes ahead and what is polarised across that goes aside, each to a bucket that counts anything that comes:

```math
P_\text{ahead} = \frac{S_0 + \hat n\cdot\vec S}{2}, \qquad P_\text{aside} = \frac{S_0 - \hat n\cdot\vec S}{2}, \qquad P_\text{ahead} + P_\text{aside} = S_0 .
```

A filter loses the photons that it says no to. Here each answer has its own bucket, and a photon clicks in one or in the other. On the sphere the two states are the ends of a line through the middle. Turning the splitter from $\chi$ to $2\theta - \chi$ and putting a half-wave plate at $\theta$ before it do the same, so laboratories leave the splitter alone and turn the plate.

A plate is right for one colour. For another its delay is off by about the ratio of the wavelengths, which is a setting under "Advanced".

## Signs

- Angles go anticlockwise from the horizontal for someone who faces the light.
- The field is $`\mathrm{Re}\,\vec J\,e^{i(kx - \omega t)}`$, so a plate multiplies the part along its slow axis by $e^{+i\delta}$.
- ↺ is light whose field goes anticlockwise for someone who faces it. It has $S_3 > 0$, its parts are $`(1, i)/\sqrt2`$, and its photons carry the spin $+\hbar$ along their flight. Particle physics calls it right-handed, as [the Standard Model lab](standard-model.md) does. Most books on optics call it left-handed.
- Hue is $2\varphi$, the phase between the two circular states that light at $\varphi$ is a sum of. So it means here what it means in every lab.

## In code

```js
import { chance, ladder, light, share, split, stages } from "./demos/parts/polarisers.js";

share(light("plain"), [{ angle: 0 }, { angle: 45 }, { angle: 90 }]);               // 0.125
share(light("plain"), ladder(20));                                                 // 0.4445, twenty filters between the two
share(light("plain"), [{ angle: 0 }, { angle: 45, delay: 180 }, { angle: 90 }]);   // 0.5
stages(light("linear", 0), [{ angle: 45, delay: 90 }]).at(-1);                     // [1, 0, 0, -1], circular ↻
split(light("linear", 30), 0).map(([power]) => power);                             // [0.75, 0.25], ahead and aside
```

A piece with a `delay`, in degrees, is a wave plate. Any other is a filter, with `passes` and `leaks` if it is not a perfect one. In a frame or on a slide the lab has the settings `piece1` to `piece5` and `angle1` to `angle5`, and `detector=two` with `split` for the beam splitter and the angle that goes ahead:

```html
<iframe src="https://tonyxtyan.github.io/QMKit/embed/polarisers/?light=photons&rate=100&angle2=30"></iframe>
```

## Checked against

- **Another way to the same numbers:** the tests multiply the field by 2 × 2 matrices, for 200 rows of random pieces and mixtures of up to three fields, and measure the four numbers with six filters.
- **Chance:** 200,000 photons in three rows stop at each piece as often as they should, within the scatter. At the beam splitter 80,000 go each way as often as they should, and none is lost.
- **Symbols:** [SymPy](../tests/symbolic/polarisers.py) derives every formula on this page from the field alone. [The Wolfram Language](../tests/symbolic/polarisers.wls) does it once more by other means, and nothing needs it.
- **Proof:** [`Polarisers.lean`](../lean/QMKitChecks/Polarisers.lean) proves that the four numbers follow the field through any filter and plate, the table above with its limit, that the two ways out of the beam splitter add up to all that came, and that the photons' chances multiply to the share of the beam.

**What it leaves out:** reflections between the pieces, the spread of a real beam in angle and colour, and what a real source and detector do: two photons at once, photons that are missed, and clicks in the dark.
