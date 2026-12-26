# The EPR argument of 1935

In [the lab](https://tonyxtyan.github.io/QMKit/demo/epr/) pairs of particles fly apart. You measure the position or the momentum of one, and the same quantity of the other can become more predictable when the pair is correlated, although nobody has touched it. This is what [Einstein, Podolsky and Rosen](https://doi.org/10.1103/PhysRev.47.777) wrote about in Physical Review 47, 777 (1935), with position and momentum. The version with two spins, which the [Bell test](https://tonyxtyan.github.io/QMKit/demo/bell/) uses, came from David Bohm in 1951.

This page has their argument, the pairs that the lab puts in place of theirs, and what has been said against it. The code is [`demos/parts/epr.js`](../demos/parts/epr.js). $\hbar$ is 1, and lengths are in any unit.

## The argument

The question is whether a wave function tells all that there is to tell about a particle. Two statements prepare the answer.

- **When a theory is complete:** every element of reality has a counterpart in it.
- **What is real, at least:** if the value of a quantity can be predicted with certainty, and without disturbing the system in any way, then something real corresponds to it.

A particle with a definite momentum has a wave function that is spread evenly over all places. Either such a wave function leaves the position out, and is not complete, or position and momentum are not both real at once. The paper sets out to rule out the second.

It takes two particles, I and II, that have met and no longer interact, in the state of its equation (9):

```math
\Psi(x_1, x_2) = \int e^{i(x_1 - x_2 + x_0)p}\,dp.
```

- Measure the momentum of I and find $p$. What is left of $\Psi$ for II is $`e^{-i(x_2 - x_0)p}`$, so II has the momentum $-p$ for certain.
- Measure instead the position of I and find $x$. The same integral is then a needle at $x_2 = x + x_0$, so II is there for certain.

II has not been touched, and the two no longer interact, so nothing real about II can have changed. By the second statement its momentum is real, and its position is real. No wave function has both. So the description by wave functions is not complete.

You cannot do both to the same pair, since I is measured once. The authors take that up themselves: if only the quantity that is measured were real, the reality of something at II would depend on what is done at I. "No reasonable definition of reality could be expected to permit this."

## Pairs that can exist

The state (9) cannot be normalised. Its $x_2 - x_1$ and its $p_1 + p_2$ are both exact, so $x_1$ alone could be anywhere. The lab gives both a small spread, $\delta_x$ and $\delta_p$. With $x_0$ taken off $x_2$, its pairs have

```math
\Psi(x_1, x_2) \propto \exp\left[-\frac{(x_1 - x_2)^2}{4\delta_x^2} - \frac{\delta_p^2\,(x_1 + x_2)^2}{4}\right],
```

which tends to (9) as both spreads go to 0. This is the state of [`ghost.entangled`](interference.md#a-picture-from-light-that-missed-the-object), along one direction, with `delta` $= \delta_x$ and `spread` $= 1/2\delta_p$. In optics it is light squeezed in two modes, with $`\delta_x\delta_p = e^{-2r}`$.

Take the variance of $x_1$ and its covariance with $x_2$, and the same for the momenta. With $q = \delta_x\delta_p$, a reading $x_1$ makes $`\frac{1 - q^2}{1 + q^2}\,x_1`$ the best guess for $x_2$, and $p_1$ makes $`-\frac{1 - q^2}{1 + q^2}\,p_1`$ the best guess for $p_2$. They are off by

```math
\Delta x = \frac{\delta_x}{\sqrt{1 + q^2}}, \qquad \Delta p = \frac{\delta_p}{\sqrt{1 + q^2}}, \qquad \Delta x\,\Delta p = \frac{q}{1 + q^2} \le \frac12.
```

The product is 1/2 only at $q = 1$, where the two particles are not entangled. In all other cases it is below what the uncertainty relation allows for a wave function of II. The sliders start at $\delta_x = \delta_p = 0.25$, where it is 0.062.

"Certain" has become "nearly certain", so the argument needs nearly as strong a word for real. [Margaret Reid](https://doi.org/10.1103/PhysRevA.40.913) put it in a form for laboratories in 1989: if each quantity of II can be told from I so well that the product of the two errors is below $\hbar/2$, then no wave function for II alone, picked by chance and unaffected by what is done at I, accounts for it. [This review](https://arxiv.org/abs/0806.0270) tells what was measured since.

## What the pictures show

**The waves at the top.** For the pure entangled source ($q < 1$ here), before I is measured neither particle has a wave function of its own. At $q=1$ their wave function factorises and a reading on I tells nothing of II; the classical source is a mixture of product states. Each is drawn as a grey cloud that says where it may be. For the entangled state the picture suggests a few of the waves that the pair is a sum of, as in the paper's equation (7): $e^{ipx_1}$ in the one cloud goes with $e^{-ipx_2}$ in the other, so both have the same length.

An ideal, noiseless measurement of I on the pure pair is a projection. If I is found at $a$, or with the momentum $p$, then II is left with

```math
\psi(x_2) \propto \Psi(a, x_2) \qquad\text{or}\qquad \psi(x_2) \propto \int \Psi(x_1, x_2)\,e^{-ipx_1}\,dx_1,
```

and $a$ or $p$ comes with the chance $\int|\cdot|^2dx_2$ of that, which is Born's rule. The first is a Gaussian of width $\Delta x$, narrow for strongly entangled pairs. The second is a Gaussian as wide as II's cloud was, with a ripple $`e^{-ipx_2}`$: the larger the momentum, the shorter the ripple. The curve is the real part and its colour the phase. If II is left with no single wave function, as can happen after a reading with an error, the wave in the cloud is $\rho(x, \bar x)$, its density matrix out from the middle, which is shorter than the cloud. How the waves spread in flight is left out.

**II in phase space.** The grey cloud is the Wigner function of II, given what is known at that moment.

- **Before I is measured** it is the marginal cloud. It is mixed for the entangled source but pure at the separable endpoint.
- **After** with the pure source and noiseless readings the conditional cloud has $`\Delta x\,\Delta p = \frac12`$. It becomes narrower one way only if the reading was informative. With noisy readings or a mixed source the conditional cloud need not saturate that bound.
- **The thin lines** are two standard errors to each side of the prediction, and the bright line is what II was then found to have.
- **The circle** in the corner has the size of the smallest cloud there can be.

**How sharp II can be.** Every wave function of II is a point on the curve $`\Delta x\,\Delta p = \frac12`$ or above it. The ideal pure conditional clouds are on the curve. The square is the errors of the two predictions over separate groups of pairs. The expected product lies below the curve only when the chosen source and detector errors satisfy the Reid criterion; sample estimates can fluctuate across it.

**The other question to II.** Ask I for its position and II itself for its momentum, and you have two numbers for one particle. Their errors over many pairs can be sharper together than any one wave function allows, in the regime satisfying the Reid criterion. The uncertainty relation is not broken by that. It limits what can be predicted, and a subsequent measurement of position need not retain the precision inferred before the momentum measurement. The lab does not simulate that subsequent measurement.

**No message.** Whatever is asked at I, the results at II alone have the same spread. What was asked shows only when the two lists are laid side by side.

## Both values from the start

The authors ended by saying that they believed a complete theory to be possible. For the measurements in this lab there is one, and it is simple. The Wigner function of the pair is

```math
W \propto \exp\left[-\frac{(x_1 - x_2)^2}{2\delta_x^2} - \frac{\delta_p^2(x_1 + x_2)^2}{2} - \frac{(p_1 + p_2)^2}{2\delta_p^2} - \frac{\delta_x^2(p_1 - p_2)^2}{2}\right],
```

which is nowhere negative. So it can be read as the odds for four numbers that each pair carries from the start, and a detector that reads one of them finds what quantum mechanics predicts, for $x$ or $p$ on either side. That is what "Both values from the start" draws: the white dot is II's pair of numbers, and it does not move when I is asked. The lab uses the same luck for both stories, so every result stays when you switch.

John Bell pointed this out in 1986. It works for position, for momentum and for any mixture $x\cos\theta + p\sin\theta$ of them, which includes positions at a later time. It does not work for everything that can be measured on such a pair. [Banaszek and Wódkiewicz](https://arxiv.org/abs/quant-ph/9806069) showed that the parity of each particle about chosen points of phase space breaks a Bell inequality in this same state. So this lab shows the argument and no Bell violation. For that, go on to [correlations no list can hold](interference.md#correlations-no-list-can-hold).

## What was said against it

[Bohr](https://doi.org/10.1103/PhysRev.48.696) answered in the same year under the same title. He granted that nothing pushes II when I is measured. But the choice at I settles which predictions about II can be made at all, and he took those conditions to be part of what a word like "real" can refer to. So he found "without in any way disturbing a system" ambiguous, and the conclusion unfounded. He also said how to make such a pair, at least in principle: two particles go through two slits in one loose diaphragm, whose momentum is measured before and after.

Bell showed in 1964 what the argument's own premise costs. If nothing done at I matters at II, and the results at both are settled by what the pair carries, then the results for spins obey an inequality that quantum mechanics breaks. Experiments side with quantum mechanics. What is to be given up for that is still argued about, and the [Stanford Encyclopedia](https://plato.stanford.edu/archives/spr2026/entries/qt-epr/) has the history.

## Where the lab is not the paper

- The pairs have a small spread, as above, and what is known for certain in the paper is nearly certain here.
- The product of two errors, its limit of 1/2, and the picture in phase space came later.
- The state is taken as it is when the particles are measured. Free flight would shear it: $x_2 - x_1$ gets less sharp with time, and a mixture of $x$ and $p$ takes its place.
- "Only close together" is not in the paper. It is two separate packets round one centre that chance has picked, as in `ghost.classical`. Position still tells of position, but the product is above 1/2.
- The detectors can be given an error $\varepsilon$, which adds $\varepsilon^2$ to the variance of every reading. The cloud of II is drawn as it is before II is measured, so only the error on I widens it. At spreads of 0.25 the product reaches 1/2 at $\varepsilon = 0.476$.

## How it was checked

- The text above against the paper and against Bohr's answer.
- All formulas on this page, starting from equation (9), with SymPy: [`tests/symbolic/epr.py`](../tests/symbolic/epr.py).
- The widths, and the best guesses, against sums over the pair's wave function on a grid, for four pairs of spreads, in `tests/js/demos/epr.test.mjs`.
- Runs of 60,000 pairs against the widths, to four standard errors.
- The product $`\Delta(x_1 - x_2)\,\Delta(p_1 + p_2)`$ of both kinds of pairs is [proved in Lean](../lean/coverage.md#ghost). The widths of the predictions are not.
