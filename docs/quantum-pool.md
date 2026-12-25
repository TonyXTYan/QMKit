# Quantum pool

In [the lab](https://tonyxtyan.github.io/QMKit/demo/pool/) a pool table is an ordinary one until you strike the cue ball. The strike has the uncertainty that Heisenberg demands, every ball on the table becomes a Gaussian wave, and after a hit the balls' places are linked, as those of entangled balls are. Then something settles where the balls are: the stop, your look, or a collapse that goes on all the time.

It is a game with a short cut in it, not a solution of the Schrödinger equation for seven balls, which nobody can put on a grid. This page has the model, and the size of what it leaves out. The code is [`demos/parts/pool.js`](../demos/parts/pool.js) for the physics and [`demos/pool.js`](../demos/pool.js) for the game. All balls weigh 1, and a ball's radius is 1.2.

## The model

The state is a sum of **branches**. In each, every ball has a state of its own: a Gaussian wave until it first meets something, and a thin beam, which is a place and a velocity, after that.

**The strike.** The cue ball gets a width $\sigma = g\sqrt\hbar$, with $g$ from the slider, and so a spread $\hbar/2\sigma$ of velocity each way. Along its way that is the speed, and across it the angle.

**Balls at rest.** A ball without any speed would be spread over the whole table, and one with a sharp place would fly apart. After a time $T$ a width $\sigma$ has become

```math
\sigma_T^2 = \sigma^2 + \left(\frac{\hbar T}{2\sigma}\right)^2,
```

which is least for $\sigma = \sqrt{\hbar T/2}$. With $T = 8$, the length of a shot, that is what each resting ball gets. It widens by $\sqrt2$ meanwhile. At $\hbar = 0.015$ it starts at 0.24, a tenth of a ball.

**A meeting.** When two waves are about to touch, they are cut into 400 pairs of thin beams, and one wave that a beam meets into 10. Places and velocities are drawn evenly from the Wigner function, which is a proper chance for a Gaussian. Each pair hits or misses as hard discs do, so momentum and energy are kept in every branch. Which branch it is says where all the balls are, so to find one tells of the others.

**Too many branches.** A break of six balls has about 40 million. Above 1,200 they are thinned by lot, and those drawn carry the weight of the rest, so all chances stay right on average.

**Friction** is put in by hand: the film of the shot slows down evenly and stops. That is the same as friction in proportion to speed on every ball alike. Nothing in quantum mechanics brings a wave to rest like that.

## Three ways to settle it

A look picks one branch by its chance, and a place for every ball in it. One look settles all of them. If the balls still roll, they go on as on an ordinary table, each with a velocity drawn together with its place from the wave's Wigner function. A real look that sharp would also kick them, which is left out.

- **When the balls stop,** as it is set at first: a moment after the stop the table looks by itself, so that you can strike again. This is a rule of the game and not physics. Friction that stops a ball does not measure it in the model. The odds are those of any look.
- **When you press Look:** the balls stay spread out for as long as you like.
- **All the time:** every 0.05 of time a noise reads each ball's place, with a variance $`V = D^2/8\lambda\,dt`$ for a ball's width $D$ and a rate $\lambda$. Branches are weighed by how well they fit, by which Born's rule stays exact, waves are narrowed as a Kalman filter does it, and velocities get kicks of variance $\hbar^2/4V$. This is [continuous spontaneous localisation](collapse.md) for distances below its length $r_C$, beyond which its rate would stop growing. After the stop it speeds up.

A strong collapse is not the classical table. The balls are then in one place, but the strike is no surer. In 30 tries with three balls it gave the shot of the classical switch once, at any rate.

## Pointing, and cheating

Point at the table while the balls are spread out. The ball that is likeliest there is ringed, and the picture shows only the branches in which it is there: where the others then lie, and how they stand with the pockets. Nobody looks, so nothing changes.

**Cheat mode** goes further. Press a spot, or a pocket, and the ball is there. That is no measurement, since nobody can choose what a measurement finds. It is **post-selection**: a branch is drawn by its weight times how well its ball fits the spot. What counts is the part of the ball's chance within a ball's radius of the spot, and in that the nearer the more, by a Gaussian of width 0.4. The ball is put on the spot, with a velocity that goes with it there, and the others lie as they do in that branch. In a laboratory it takes many tries, of which all but the wanted ones are thrown away.

The table says what odds you beat: the chance that a look would have found the middle of that ball within a ball's radius of the spot, or the ball in that pocket. Balls that a look finds lying in each other are moved apart afterwards, which the odds leave out. Below 0.4% nothing happens.

## What is left out

| What | How large | Measured by |
|---|---|---|
| Waves bend round a ball | the angles agree to 94–97% for square and half-ball hits, and to 84% for grazes | the Schrödinger equation for two balls in relative motion, 256 × 256 points, $\hbar$ = 0.1 and 0.3 |
| The shadow behind a ball | about half of all exact scattering, within 6° of straight ahead at $ka = 60$. How much momentum a hit hands over agrees to 0.5% | the exact partial waves of a hard disc |
| Interference between branches | none is kept | – |
| Thinning | a pocket's chance is off by 2 points as a rule, and by 4 at worst | 30 runs against 60,000 ordinary shots |
| Balls that lie close together | their waves would overlap, so beams that start inside another ball are moved out | part of the 4 points |
| Cushions | each beam is reflected, with no fringes in front | – |
| Heating by the collapse | a resting ball moves 0.12, 0.15, 0.18 and 0.24 of a ball at the rates 0.5, 1, 2 and 5 | 30 runs each |

Branches are added as chances. After a hit that is nearly right, since the other ball's recoil tells the branches apart. But it means that the odds are those of ordinary pool with an unsure strike. What is quantum is the limit on how sure the strike can be.

A real pool ball is about $10^{29}$ times too heavy for any of this, so $\hbar$ is turned up by that much.

## What is left of entanglement

In quantum mechanics two waves that hit each other end up entangled, since each recoils from the other. The state here is less than that: a sum of chances, $`\sum_k w_k\,\rho_k^{(1)}\otimes\rho_k^{(2)}\otimes\dots`$, with a state of its own for every ball in each branch. Such a mixture is called separable, and is not entangled.

It keeps what entanglement does to the places of the balls, which is what pointing shows: if this ball is here, the others are there. Unsure ordinary balls have the same links between their places. To tell the two apart takes a second kind of measurement, as in the [Bell test](https://tonyxtyan.github.io/QMKit/demo/bell/) or in [the EPR argument](epr.md), and the phases between branches, which are not kept.

## Luck and skill

One computer player tries many shots in its head and takes the best, one aims at the nearest ball at full power, and one shoots anywhere. These are the shots that each needed on average to clear six balls, with no penalty for a dropped cue ball:

| $\hbar$ | careful | nearest | anywhere |
|---|---|---|---|
| 0 | 3.0 | 6.9 | 34 |
| 0.015 | 5.0 | 8.0 | 35 |
| 0.03 | 6.5 | 7.6 | 33 |
| 0.1 | 8.1 | 8.0 | 34 |

So care pays up to about 0.03. At 0.1 it is luck where the balls go once one is hit.
