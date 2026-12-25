# Entangled by gravity

[Entangled by gravity](https://tonyxtyan.github.io/QMKit/demo/gravity-entanglement/) holds two masses, each in two places at once, with nothing between them but gravity, and follows how entangled they become.
This page has the formulas, what the pictures show, what stands in the way of a real experiment, and what such an experiment would and would not prove. The code is `demos/parts/gravity.js`.

Nobody has done this. The experiment was proposed in 2017 by [Bose and others](https://arxiv.org/abs/1707.06050) and by [Marletto and Vedral](https://arxiv.org/abs/1707.06036).

## Four ways, four phases

Each mass is on its left (L) or its right (R), so the pair can be in four ways, $ab$ = LL, LR, RL and RR, at distances $r_{ab}$. In each way the Newtonian energy turns the phase at its own rate, and after a time $t$

```math
\varphi_{ab} = \frac{Gm^2t}{\hbar\,r_{ab}}.
```

A part of this belongs to A alone and a part to B alone, and those entangle nothing. What the two share is

```math
\Phi = \varphi_{LL} + \varphi_{RR} - \varphi_{LR} - \varphi_{RL}.
```

With the four places in line $\Phi$ is negative, and with the masses side by side it is positive. If each mass keeps a share $`g = e^{-\gamma t}`$ of the coherence between its places, the concurrence is

```math
C = \max\left(0,\; g\left|\sin\frac{\Phi}{2}\right| - \frac{1 - g^2}{2}\right),
```

so the pair is entangled as long as $`|\sin(\Phi/2)| > \sinh(\gamma t)`$. Entanglement has to come faster than coherence goes: from the start, $\gamma$ must be below half the rate of $\Phi$.

The proposal's numbers, two masses of $`10^{-14}`$ kg with 250 µm between a mass's places and 200 µm between the masses, held for 2.5 s, give $|\Phi| = 0.31$. Four times that mass, a little further apart, is as entangled as it can be after 2.5 s. That is where the lab starts.

## What the pictures show

**The map.** Each mass comes back together in an interferometer with two exits. With a phase $\alpha$ set at A and $\beta$ at B, the chance that both take the upper exit is

```math
P = \tfrac14\left(1 + gc\,(\cos\alpha + \cos\beta) + g^2\cos\alpha\cos\beta\right), \qquad c = \cos\frac{\Phi}{2}.
```

Without entanglement the bright spots stand in a grid. As $\Phi$ grows to $\pi$ they turn into a checkerboard, while along the edges, where each mass is seen by itself, the fringes fade. The colour is the phase of the
amplitude. Each dot is a pair whose two phases were set at random, and that took both upper exits.

The axes are phases that are set, and not places on a screen. Grains this heavy would make fringes only some $`10^{-17}`$ m apart after a second of free flight.

**The arrows.** A's state is on the equator of its Bloch sphere, seen from above. If B is found on one side it is turned by $-\Phi/2$, and on the other by $+\Phi/2$. A alone is halfway between the two, and shorter: $gc$ is also the
contrast of its fringes.

**The witness.** Neither picture proves entanglement by itself. The lab therefore throws dice for the witness of [Chevalier, Paige and Kim](https://arxiv.org/abs/2005.13922), $`1 - XX \mp (YZ + ZY)`$, which is below 0 only for an entangled pair, and says how many runs
it takes until the answer lies five standard errors below. The largest $S$ of a Bell test is worked out from the state after Horodecki.

## What stands in the way

**Gas.** One atom that hits a mass tells where it is. For a ball of radius $R$ in helium of pressure $P$ and temperature $T$ the lab takes

```math
\gamma = \frac{8\pi R^2P}{\sqrt{2\pi m_{\rm He}k_BT}},
```

twice the outline of a hard ball, which is good to a factor of a few. By it, the $`10^{-15}`$ Pa and 0.15 K of the proposal come out right at the limit.

**The Casimir–Polder force** entangles too. Between two small balls it adds the energy

```math
U = -\frac{23\hbar c}{4\pi}\left(\frac{\varepsilon - 1}{\varepsilon + 2}\right)^2\frac{R^6}{r^7}.
```

Both this and gravity go as $m^2$, so for a given material the distance alone decides. For two diamonds gravity is ten times stronger from 157 µm on, and weaker below 107 µm. In the second picture the limit lies elsewhere, because it compares what entangles, $\Phi$ and not the energy.
A metal plate between the masses can block the force ([van de Kamp and others](https://arxiv.org/abs/2006.06931)). The lab has none.

**Where it could work**, the second picture, asks both questions for every mass and distance: is $\gamma$ below half the rate of $\Phi$, and does the Casimir force add less than a tenth?

Its dotted lines are the lossless time, $`\pi/|\dot\Phi|`$ by gravity alone, after which the pair would be fully entangled if nothing were lost. The words at the point count the loss: they give the largest $C$ that the pair
reaches on the way to $|\Phi| = \pi$, and when. With loss it is always less than 1 and comes sooner.

## If gravity is classical

| Gravity | What it does | Entanglement |
|---|---|---|
| Quantum | the four phases | grows |
| By measuring | finds out where each mass is and pushes the other to fit, after [Kafri, Taylor and Milburn](https://arxiv.org/abs/1401.0946). The least noise that this needs has $\gamma$ at half the rate of $\Phi$ | never, by the smallest margin |
| By the average | each mass feels the other's mean place, so $\Phi = 0$ | never |

These are two examples, and do not stand for every classical theory.

The claim behind the experiment is that two systems which only touch something classical cannot become entangled by it. If gravity is what passes between the masses, seeing them entangled would then say that gravity is not classical. How far
that goes is disputed, because it takes for granted that gravity is a go-between with states of its own. The lab's notes name both sides. The experiment would not see a graviton, and everything here is worked out with Newton's $1/r$.

## How it was checked

- The state against a master equation stepped in time, in 24 cases with and without loss: entanglement, $S$, contrast and witness agree to $`5\times10^{-7}`$.
- The condition for entanglement, and that it is never met if $\gamma$ is at least half the rate of $\Phi$: [proved in Lean](proofs.md#two-masses-and-gravity).
- The concurrence and the condition for it, with SymPy, and against the partial transpose in `tests/js/demos/gravity-entanglement.test.mjs`.
- The phases of the 2017 proposal and the 157 µm of the Casimir force, against the papers.

## What is left out

- The masses are held still. Splitting them, bringing them back and their fall take no time.
- Heat radiation, vibration, stray charges and the plate. "Other loss of coherence" can stand for any that act on each mass by itself.
- How gravity acts on clocks.
