# Quantum measurement

[The lab](https://tonyxtyan.github.io/QMKit/lab/quantum-measurement/) reads a double well of atoms with light. A pulse meets the atoms and the two are entangled. Then a detector reads the light, and the atoms jump. This page derives what the plots show. The code is [`demos/parts/meter.js`](../demos/parts/meter.js) for one pulse, [`demos/parts/meter-run.js`](../demos/parts/meter-run.js) for many, and [`demos/parts/two-mode.js`](../demos/parts/two-mode.js) for atoms that move by themselves. For a measurement with a loop that steers, see [Measurement and feedback](feedback.md).

The setting is the one in which [Zhu, Mehdi, Hope and Haine](https://arxiv.org/abs/2408.17092) (Physical Review A 111, 013104, 2025) cool atoms by feedback. Here nothing acts on what is read. The atoms can be left as they are between pulses, or tunnel and repel each other as they do in the paper.

## The atoms and the light

$\hbar = 1$ throughout. $N$ atoms share two modes, $a_L$ and $a_R$. Schwinger's operators make one spin of length $N/2$ out of them,

```math
J_z = \tfrac12\big(a_L^\dagger a_L - a_R^\dagger a_R\big), \qquad J_+ = a_L^\dagger a_R, \qquad J_x = \tfrac12(J_+ + J_-).
```

So $J_z = m$ says how the atoms are split, in whole steps from $-N/2$ to $N/2$, and $J_x$ tells how coherent the wells are. The states with a definite $m$ are the Fock states of the two wells, or **Dicke states** of the spin. The ball shows the spin's Wigner function, with all atoms on the left at the top. Under **Plots**, the density matrix $`\rho_{mm'}`$ between Dicke states can take its place. Its diagonal is $`P(m)`$, brightness is size, hue is phase, and what lies off the diagonal is the coherence between two splits. The panel also writes the state out as a sum of Dicke states, for as long as it is pure.

| Atoms start as | |
|---|---|
| Coherent | each atom on the left with amplitude $\cos\tfrac\theta2$ and on the right with $e^{i\gamma}\sin\tfrac\theta2$ |
| Fock | a definite number on the left |
| NOON | all on the left plus $e^{i\chi}$ times all on the right |
| Cat | the coherent states at $\theta$ and $\pi - \theta$, with a phase $e^{i\chi}$ between them |
| Mixed | a share $w$ of $1/(N + 1)$, where every split is as likely and none has a phase to another, and the rest coherent |

The light is one mode $b$ with $x = (b + b^\dagger)/\sqrt2$ and $y = (b - b^\dagger)/(i\sqrt2)$. The vacuum has a variance of $1/2$ in each. A pulse starts coherent with a real amplitude $\alpha$, squeezed as $`D(\alpha)S(r)|0\rangle`$ with variances $e^{-2r}/2$ in $x$ and $e^{2r}/2$ in $y$, as a cat $`|\alpha\rangle \pm |-\alpha\rangle`$ or $`|\alpha\rangle + i|-\alpha\rangle`$, or with a definite number of photons.

## Four ways to entangle

With $\varphi = \lambda t$ for the strength of a pulse:

| | $H$ | What it does to the light, for atoms at $m$ |
|---|---|---|
| Phase shift | $`-\lambda J_z\,b^\dagger b`$ | turns it by $\varphi m$ in the plane of $x$ and $y$ |
| Push | $`-\lambda J_z\,x`$ | moves it by $\varphi m$ along $y$ |
| Phase shift by $J_x$ | $`-\lambda J_x\,b^\dagger b`$ | the same turn, for $m$ of $J_x$ |
| Exchange | $`\lambda(J_+ b + J_- b^\dagger)`$ | gives and takes photons, one for each atom that changes wells |

The first three commute with what they read, so a pulse leaves the chances of each $m$ alone until its light is read. That is called a quantum non-demolition measurement. The readings of two weak pulses still differ, since each has the noise of its own light. What repeats is $m$ itself: once the atoms are down to one, they stay there. In the exchange $`J_z + b^\dagger b`$ stays and $J_z$ alone does not.

For the first three, let $`|u_m\rangle`$ be the light once it has met atoms at $m$, and $c_m$ the amplitudes of the atoms. The two together are $`\sum_m c_m|m\rangle|u_m\rangle`$. Leaving one of them out gives

```math
\rho_{mn} \to \rho_{mn}\,\langle u_n|u_m\rangle, \qquad \rho_{\text{light}} = \sum_m |c_m|^2\,|u_m\rangle\langle u_m|.
```

### What the push and the exchange are, physically

**A push is a phase shift of bright light.** Write the light as a bright mean and what is left, $b = \alpha + b'$. Then

```math
b^\dagger b = \alpha^2 + \sqrt2\,\alpha\,x' + b'^\dagger b', \qquad x' = \tfrac1{\sqrt2}(b' + b'^\dagger),
```

and $`-\lambda J_z b^\dagger b`$ falls into three parts. The first turns the atoms by the mean light shift. The second is a push of strength $`\sqrt2\,\alpha\lambda`$. The third is the small rest that bends the arrow round its circle. So atoms with a refractive index that depends on their split turn the phase of a strong beam by a little, and seen beside that beam the light has been moved sideways. $`J_zx`$ is also what a force looks like: a term $-Fx$ in the energy raises the momentum $y$ at the rate $F$, here with a force $`\lambda J_z`$ that depends on the split. A cavity whose drive goes with the atoms' split has its light pushed in this way. The push never folds over, because a line has no way round.

**An exchange is absorption and emission.** The two wells act as two levels of each atom. $`J_+b`$ takes a photon in and moves an atom to the left, and $`J_-b^\dagger`$ gives one out and moves an atom to the right. That is the model of Tavis and Cummings: Jaynes and Cummings' for one atom, with $N$ of them that all see the same light. Two cases show what it does.

- **Nearly all atoms on the right.** There $`J_+ \approx \sqrt N\,c^\dagger`$, where $c^\dagger$ puts one atom on the left, and $`H \approx \lambda\sqrt N\,(c^\dagger b + c\,b^\dagger)`$. That is a beam splitter between light and atoms. At $`\sqrt N\varphi = \pi/2`$ they have traded places. For a single photon this is exact.
- **All atoms on the left.** There $`H \approx \lambda\sqrt N\,(c\,b + c^\dagger b^\dagger)`$, with $c^\dagger$ for one atom more on the right. Photons and moved atoms come in pairs out of nothing, $`\sinh^2(\sqrt N\varphi)`$ of each at first. Each one makes the next more likely, which is how a superradiant flash begins. This is the preset "Atoms that trade places with photons".

### What the light could tell apart

**What the light could tell apart is no longer coherent.** For coherent light the overlap is $`\exp[\alpha^2(e^{i\varphi(m-n)} - 1)]`$. Its size falls with the distance on the ball and its phase holds the mean light shift, a turn of the atoms by $\bar n\varphi$ about the axis for a mean of $\bar n$ photons. The lab takes that turn out, or leaves it in, as you like. The readings are the same. The preset "One photon turns and tells nothing" has nothing but this turn.

## One reading

A detector for $q = x\cos\vartheta + y\sin\vartheta$ finds $q$ with the amplitude $`\Psi(m, q) = c_m\langle q|u_m\rangle`$, so

```math
P(m, q) = |\Psi(m, q)|^2, \qquad p(q) = \sum_m P(m, q), \qquad c_m \to \Psi(m, q)/\sqrt{p(q)}.
```

The map in the lab is $P(m, q)$. Adding it up along $m$ gives the readings, at its right, and adding it up along $q$ gives the split of the atoms, above it. A reading is a cut along a line, and what the map has on that line are the new chances of $m$.

Drag the map to see what lies beyond its frame, or one of the two shadows to move only its own axis. That changes nothing but the picture. **Centre the map** puts it back, and **Plots** has the same two moves as numbers. To look at a part of the map closely, set **Axis limits** there to **Fixed**, make them narrow, and drag.

For coherent light and $q = y$ the amplitude is a Gaussian, and it is the one that the paper uses, in its units:

```math
|\langle y|u_m\rangle|^2 = \frac1{\sqrt\pi}\,e^{-(y - \sqrt2\,\alpha\sin\varphi m)^2}.
```

**One reading is one Kraus operator.** The atoms go from $`\rho`$ to $`K_q\rho K_q^\dagger/p(q)`$ with $`K_q = \langle q|U|\text{light}\rangle`$, and $`\int K_q^\dagger K_q\,dq = 1`$. For the three couplings that leave what they read alone it is diagonal: each amplitude gets one factor, as above. For a phase shift, coherent light and $q = y$

```math
K_y = \sum_m |m\rangle\langle m|\;\pi^{-1/4}\exp\!\big[-\tfrac12(y - \sqrt2\,\alpha\sin\varphi m)^2 - i\sqrt2\,\alpha\,y\cos\varphi m + \tfrac i2\alpha^2\sin2\varphi m\big].
```

The part of its phase that depends on $m$ is $`\alpha^2\varphi m`$ to first order in $`\varphi`$, the mean light shift. For the exchange it moves atoms too, so there the lab evolves atoms and light together and then projects. A mixture goes through the same operator. Where light is lost, one reading belongs to many operators, one for each thing that the lost light could have shown, and the atoms get the sum over them.

## From a reading to an estimate

For coherent light the mean reading of $y$ for atoms at $m$ is $`\sqrt2\,\alpha\sin\varphi m`$, the height of an arrow that has turned by $`\varphi m`$. While $`\varphi m`$ is small the sine is a straight line. Turned round, a reading is the estimate

```math
J_{\text{est}} = \frac{y}{\sqrt2\,\alpha\varphi}, \qquad \sigma = \frac1{2\alpha\varphi},
```

where $`\sigma`$ is its noise, from the variance of $1/2$ that $y$ has. For other light and other angles the lab takes the mean and the slope of the reading at $m = 0$ instead. The dashed curve above the map is the distribution of $`J_{\text{est}}`$. Several pulses are put together by the weights $`1/\sigma^2`$: that is the linear fit.

### Where the phase wraps

![Left: the middle of the light for 16 atoms, one dot for each split m on a circle, with a dashed line at the reading. It passes the dots near m = 2 and m = 6. Right: the mean reading against m, a sine, with the straight line that touches it at m = 0. Past 90 degrees the sine comes down again and meets the reading a second time.](figures/measurement-folding.svg)

Here $`\alpha = 2`$, $`\varphi = 0.4`$ and the reading is $y = 1.9$. The straight line gives $`J_{\text{est}} = 1.68`$. The sine gives 1.84, and 6.01 just as well. Two things go wrong, and only the first has a remedy.

- **The line leaves the sine.** $`J_{\text{est}}`$ comes out too small by about $`\varphi^2m^3/6`$. For a coherent state that counts once it is as large as $`\sigma`$ for $`m \approx \sqrt N`$, two standard deviations out. As long as $`|\varphi m| < 90°`$ the sine itself can be turned round, $`m = \arcsin(y/\sqrt2\,\alpha)/\varphi`$.
- **The sine comes down again.** Past $`90°`$, $m$ and $`\pi/\varphi - m`$ have the same mean reading, so one $y$ fits several $m$ and no formula can tell them apart. No split is that far round if $`\varphi N < \pi`$, and for a coherent state $`2\varphi\sqrt N < \pi/2`$ is enough in practice. A reading of $x$ as well would tell the two apart, but not values that differ by $`2\pi/\varphi`$. The thin curve on the map is the true mean, and the rings on it are all $m$ that the reading fits, faint where there are no atoms. The state does not go by the estimate, so it is right either way, and can be left in several places at once. In the preset "Too strong: the phase folds over" both halves of a NOON state have a mean of zero, and the reading says nothing about the well.

The line touches the curve at $m = 0$ as long as that is the sensible place. Once the atoms are known to be on another branch of the curve, or the detector has been turned to where they are, the lab draws it through $`\langle J_z\rangle`$ instead, and $`J_{\text{est}}`$ goes by that line.

### Why repeated readings say less and less

With $V$ for the variance of $`J_z`$ and Gaussian shapes, the noise of the light adds to that of the atoms:

```math
\mathrm{Var}\,J_{\text{est}} = V + \sigma^2, \qquad r = \mathrm{corr}(J_{\text{est}}, J_z) = \sqrt{\frac{V}{V + \sigma^2}}.
```

A reading multiplies the chances of $m$ by a window of width $`\sigma`$ about $`J_{\text{est}}`$, and so

```math
\langle J_z\rangle \to \langle J_z\rangle + r^2\,(J_{\text{est}} - \langle J_z\rangle), \qquad V \to (1 - r^2)\,V.
```

**The square of the correlation is the share of the way that the state moves, and the share of the variance that goes.** Each reading narrows $`P(J_z)`$, but the light brings the same $`\sigma`$ every time. With weak pulses, $`\sigma^2 \gg V`$, the width of $`p(J_{\text{est}})`$ hardly changes. In general it shrinks from $`\sqrt{V + \sigma^2}`$ to $`\sigma`$ and no further. Meanwhile $r$ goes to zero, and near a Fock state the readings are the light's noise alone. After $n$ equal pulses the atoms' variance is $`V_0/(1 + nV_0/\sigma^2)`$.

![Widths over 40 pulses on 40 atoms at a strength of 0.05. With an amplitude of 1 the width of the estimates stays between 10.5 and 10.1, just over the light's own 10, while that of the atoms falls from 3.2 to 1.4. With an amplitude of 3 it falls from 4.6 to 3.4, just over the light's 3.3, and that of the atoms from 3.2 to 0.5.](figures/measurement-widths.svg)

One run of the lab with 40 coherent atoms and $`\varphi = 0.05`$, just before each pulse:

| Pulse | $`\Delta J_z`$ for $`\alpha = 1`$ | $`\Delta J_{\text{est}}`$ | $r$ | $`\Delta J_z`$ for $`\alpha = 3`$ | $`\Delta J_{\text{est}}`$ | $r$ |
|---|---|---|---|---|---|---|
| 1 | 3.16 | 10.48 | 0.30 | 3.16 | 4.57 | 0.68 |
| 2 | 3.02 | 10.44 | 0.29 | 2.32 | 4.05 | 0.57 |
| 5 | 2.69 | 10.35 | 0.26 | 1.49 | 3.65 | 0.41 |
| 10 | 2.31 | 10.26 | 0.22 | 1.05 | 3.49 | 0.30 |
| 40 | 1.44 | 10.10 | 0.14 | 0.55 | 3.38 | 0.16 |

The lower chart of the lab can show these widths. It takes $r$ from the exact $P(m, q)$, so $r$ is right for any light.

### Squeezing, and the kick that pays for it

A coherent state has $`\Delta J_z = \Delta J_y = \sqrt N/2`$, with the mean spin along $x$. A reading leaves $`V' = V/(1 + V/\sigma^2)`$, which is narrower: that is **spin squeezing**, made by looking. The price is **back-action**. The light turns by $`\varphi`$ for each unit of $`J_z`$, and so the phase between the wells turns by $`\varphi`$ for each photon. The number of photons is uncertain by $`\alpha`$, so the phase is kicked by $`\alpha\varphi`$ or so at random, whether or not anybody reads the light. For small kicks

```math
(\Delta J_z)^2 = \frac{N/4}{1 + N\alpha^2\varphi^2}, \qquad (\Delta J_y)^2 = \frac N4\,\big(1 + N\alpha^2\varphi^2\big), \qquad \Delta J_z\,\Delta J_y = \frac N4.
```

The product is then the least that Heisenberg's relation $`\Delta J_z\,\Delta J_y \ge |\langle J_x\rangle|/2`$ allows. With 100 atoms, $`\alpha = 3`$ and $`\varphi = 0.05`$ this gives 2.77 and 9.01. The lab has 2.82 and 8.88 after the reading in its first walkthrough, where the sine already bends a little: the product is 25.05, just above the bound of 24.78. Wineland's $`\xi^2 = N(\Delta J_z)^2/|\langle\mathbf J\rangle|^2`$, which is 1 for separate atoms, is 0.32 there. With $`\varphi = 0.4`$ the kick goes round the ball, the mean spin shrinks to less than half, and $`\xi^2`$ is 4.4: such a pulse tells more and squeezes nothing.

### The error of an estimate, and its correlation

$`J_{\text{est}} - J_z`$ is what the estimate is off by. The lab can show its spread among the widths. With $`V_{\text{est}} = \mathrm{Var}\,J_{\text{est}}`$, for any shapes at all,

```math
\mathrm{Var}(J_z - J_{\text{est}}) = V + V_{\text{est}} - 2r\sqrt{V\,V_{\text{est}}}.
```

While the mean reading is a straight line in $m$, the error is the light's noise and has nothing to do with $m$. Then $`V_{\text{est}} = V + \sigma^2`$ and

```math
\mathrm{Var}(J_z - J_{\text{est}}) = \sigma^2 = (1 - r^2)\,V_{\text{est}}, \qquad \text{while} \qquad \mathrm{Var}(J_z\,|\,y) = (1 - r^2)\,V.
```

So the square of the correlation is the share of the variance of $`J_{\text{est}}`$ that comes from the atoms, and the rest is the light's. The error of a single estimate does not fall as the atoms get narrower. What falls is the error of the state, which takes all readings together: it is $`(1 - r^2)V`$, always less than $`\sigma^2`$. If the error is larger than $`\sigma`$, the dashed line of the light alone, then the phase has begun to fold.

### The next pulse, before it is sent

With **A changed setting counts: from the next pulse**, a change of the light, the coupling or the detector shows the pulse that comes next: the atoms entangled with it, $`P(J_z)`$ as it is now, $p(q)$ as it would be, and rings and dashed lines for the widths and the correlation that it would have. All of this is known before the pulse is sent, since it needs only $`P(m, q)`$. Only the reading is left to chance. The chart "What the next pulse tells" has the same for every strength and every angle at once.

### What is left of the light

An ideal reading of $y$ leaves the light in $`|y\rangle`$, whose Wigner function is a line: sharp in $y$, and spread evenly over all $x$. It cannot be normalised, so the lab draws the line and no brightness. A count of $n$ photons leaves $`|n\rangle`$, drawn as a ring of radius $`\sqrt{2n + 1}`$. A real photodiode takes the light in, and the next pulse is a fresh one.

## The fastest way to a Fock state

Which strength and which angle should each pulse have, so that as few of them as possible bring the atoms down to one split?

**What a pulse tells.** Not to know the split is worth $`H = -\sum_m P(m)\log_2P(m)`$ bits: 6.7 for a hundred fully mixed atoms, and 4.4 for coherent ones. A reading lowers this on average by

```math
I = \sum_m\int P(m, q)\,\log_2\frac{P(m, q)}{P(m)\,p(q)}\,dq = h(q) - \sum_m P(m)\,h(q\,|\,m),
```

where $h$ is the entropy of a distribution of readings. For coherent light the second part is $`\tfrac12\log_2(\pi e)`$ for every split, strength and angle. **So the best pulse is the one whose readings are spread out the most** beyond the noise of the light. For Gaussian shapes

```math
I = \tfrac12\log_2\!\Big(1 + \frac V{\sigma^2}\Big) = -\tfrac12\log_2(1 - r^2),
```

and the correlation is a measure of what is learnt.

**Why the pulses have to get stronger.** While the mean reading is a straight line, to learn as much from each pulse $r$ has to stay the same, so $`\sigma`$ must shrink along with the atoms:

```math
\varphi = \frac{r}{\sqrt{1 - r^2}}\,\frac1{2\alpha\,\Delta J_z}, \qquad V_n = (1 - r^2)^n\,V_0.
```

The variance falls by the same factor each time, where equal pulses only reach $`V_0/(1 + nV_0/\sigma^2)`$. What limits $r$ is the fold: the light must not go so far round that it comes back, which is the case for $`\varphi\,\Delta J_z`$ much above 0.6. With $`\alpha = 3`$ that leaves $r = 0.96$ and takes the spread down to a quarter or so with each pulse. The angle has to follow too. The light of atoms near $`\langle J_z\rangle`$ points along $`\varphi\langle J_z\rangle`$, and it moves across that, so the detector reads at $`\vartheta = 90° + \varphi\langle J_z\rangle`$.

So this is how strong a pulse has to be **at least**. Beyond it the information stays about level, with dips where the light comes back to where it was. The readings are spread over all that the light can reach either way. A stronger pulse tells the places of the atoms more finely, but leaves several of them possible, and later pulses of other strengths have to sort these out.

**No order of pulses is faster than this.** The mean reading of coherent light stays within $`\pm\sqrt2\,\alpha`$, so the variance of $q$ is at most $`\tfrac12 + 2\alpha^2`$, and no distribution with this variance has more entropy than a Gaussian. Hence

```math
I \le \tfrac12\log_2(1 + 4\alpha^2), \qquad \langle n\rangle \ge \frac{H_0}{\tfrac12\log_2(1 + 4\alpha^2)}
```

for the average number of homodyne pulses that take all of the doubt $`H_0`$ away, whatever is decided on the way. It is a bound and not a recipe: the mean readings would have to be spread like a Gaussian and yet stay within their limits. With $`\alpha = 3`$ it is 2.6 bits, and the best pulse for a broad $`P(J_z)`$ tells 1.9.

In the lab, **Strength and angle: the most telling** works out $I$ for all strengths and angles before each pulse. It takes the weakest strength that tells at least 85% of the most. The very best one often folds the phase and leaves the atoms in several places, and saves less than one pulse on average. The mean number of pulses until $`\mathrm{Tr}\rho^2 > 0.99`$, for a hundred atoms over 60 runs, with an error of about 0.1:

| Start | $`\alpha`$ | Bound | Most telling | As the lab picks | Equal pulses |
|---|---|---|---|---|---|
| Coherent | 2 | 2.1 | 3.9 | 4.7 | about 85, at $`\varphi = 0.12`$ |
| Coherent | 3 | 1.7 | 3.1 | 3.5 | about 45, at $`\varphi = 0.12`$ |
| Fully mixed | 2 | 3.3 | 5.3 | 6.4 | not in 200, at $`\varphi = 0.031`$ |
| Fully mixed | 3 | 2.6 | 4.3 | 5.1 | not in 200, at $`\varphi = 0.031`$ |

![Left: the spread of Jz after each pulse on a scale of powers, the median of 40 runs from a hundred fully mixed atoms. With equal pulses it falls from 29 to about 2 in ten pulses. With picked ones it falls by about the same factor each time, to 1 after three. Right: the bits that a pulse tells against its strength, for the start and for atoms spread by 3 and by 1. Each curve rises, reaches a shoulder near 1.9 bits and stays about level. The narrower the atoms, the stronger the pulse has to be to get to the shoulder.](figures/measurement-fastest.svg)

**The limit of this.** If $`J_z`$ could have any value, a Fock state would need $`\Delta J_z \to 0`$ and so $`\varphi \to \infty`$. The closer the atoms are, the stronger the pulse has to be, to make up for the correlation that is lost, and at the Fock state itself no pulse has any. $`J_z`$ comes in whole steps, and that helps: once the light can tell neighbours apart, the pulses need not get stronger any more. For $`\varphi = \pi`$ neighbours leave the light at opposite places, and nothing beyond that sets them further apart. Only brighter light does.

But even so the last doubt never quite goes. Take two splits $a$ and $b$ that are both possible. A reading multiplies $`P_a`$ by $`p(q\,|\,a)/p(q)`$, and so on average

```math
\mathbb E\sqrt{P_a'P_b'} = \sqrt{P_aP_b}\int\!\sqrt{p(q\,|\,a)\,p(q\,|\,b)}\,dq \;\ge\; \sqrt{P_aP_b}\;\big|\langle u_a|u_b\rangle\big|,
```

for any detector whatever, since a reading cannot tell two states apart better than their overlap allows. Neighbours in coherent light have $`|\langle u_a|u_b\rangle| = e^{-2\alpha^2\sin^2(\varphi/2)}`$, and homodyne detection at the right angle reaches the bound. This is small, and it multiplies with each pulse, but it is not zero. **So no finite number of pulses of finite strength makes an exact Fock state** from atoms that are not in one. They come as near as you like, faster than any power of the number of pulses.

### One pulse at a time

**Optimise**, beside **Send a pulse**, makes the same choice once. It sets the two sliders to the strength and the angle that tell the most about $`P(J_z)`$ as the next pulse will find it, or about $`P(J_x)`$ if that is what the light reads, and sends nothing. The pulses before it stay as they were, so if a changed setting went over all pulses again, the button sets **A changed setting counts** to **From the next pulse**. Its key is O.

Is this also the pulse whose readings match $`P(J_z)`$ the best, the ones that go with $J_z$ the closest? Take Gaussian $P(m)$ with the variance $V$, read where the sine is steepest, and $`u = \varphi^2V`$. The averages of $`m\sin\varphi m`$ and $`\sin^2\varphi m`$ over a Gaussian are $`\varphi Ve^{-u/2}`$ and $`(1 - e^{-2u})/2`$, so

```math
r^2 = \frac{2\alpha^2\,(\varphi Ve^{-u/2})^2}{V\,\big(\tfrac12 + \alpha^2(1 - e^{-2u})\big)} = \frac{4\alpha^2\,u\,e^{-u}}{1 + 2\alpha^2(1 - e^{-2u})}.
```

For small $u$ this goes up with the strength, as the readings rise out of the noise, and for large $u$ it falls, as the phase folds. In between lies a best strength, and for a single Gaussian crowd the button finds nearly the same one:

| $`\alpha`$ | $`\varphi\,\Delta J_z`$ with the highest $r$ | As the button picks |
|---|---|---|
| 1 | 0.86 | 0.92 |
| 2 | 0.73 | 0.71 |
| 3 | 0.65 | 0.63 |
| 6 | 0.52 | 0.48 |

There $r$ is within half a percent of its highest. **In general the two are not the same.** If the atoms are in two crowds, as in the preset **Fade a cat of atoms**, $r$ is highest for a pulse that tells which crowd it is, at $`\varphi = 0.036`$ with $r = 0.98$ and 1.0 bits. The button picks 0.097, where $r$ is 0.89 but the pulse tells 1.6 bits, because it also says where in the crowd the atoms are. And light in an even or odd cat state has $r = 0$ whatever its phase does, since its mean stays at zero, while the shape of its readings still tells something. So the button goes by the bits.

It goes by the light as it is set. A push does not fold, so there it takes the strongest, read along $y$. The exception is light with fringes, as in a cat or a Fock state: if the atoms are in a few places only, a push by just one fringe would look like none at all. There is nothing to pick with an exchange, which changes the split that it reads, when photons are counted, when all atoms are at one split, or for a phase shift of light that has no phase.

## Many weak pulses

**The limit** in the lab is what becomes of a run when its pulses get ever weaker and ever more, while the strength $\kappa T$ of the whole run stays as it is. Each pulse then does next to nothing, and only the sum over many of them counts. By the central limit theorem that sum is Gaussian, so of each pulse only the mean and the variance of its reading are left. The record becomes a current with white noise, and the jumps of the state become a random walk, the stochastic master equation below. It is a limit of the description and not of what can be measured: a real beam comes close to it if each stretch of light that is short against everything the atoms do tells very little by itself.

Share out a strength $\kappa T$ over $K$ pulses, so that each has $`\kappa\,dt = \kappa T/K`$. In the lab $`\kappa\,dt`$ is the variance of $\varphi G$, with $G = n$ for a phase shift and $G = x$ for a push. For coherent light that is $\alpha^2\varphi^2$. To first order in $\varphi$

```math
\log\langle q|u_m\rangle \approx \log\langle q|u_0\rangle + m\varphi\,\ell(q).
```

If $\ell$ is a straight line in $q$, then with $z$ for the reading in units of its own noise, and without the mean light shift, the atoms' amplitudes go as $`e^{Lz}`$ with $`L = \sqrt{\eta\kappa\,dt}\,e^{i\beta}J`$. Many such steps are the stochastic master equation, with $dY = z\sqrt{dt}$:

```math
dY = 2\sqrt{\eta\kappa}\,\langle J\rangle\,dt + dW, \qquad
d\rho = \kappa\big(J\rho J - \tfrac12\{J^2, \rho\}\big)dt + \sqrt{\eta\kappa}\,\big(J\rho + \rho J - 2\langle J\rangle\rho\big)\,dW.
```

It is written here for $\beta = 0$, as for coherent light and a reading of $y$. At other angles part of the reading tells how the light has turned the atoms and not where they are: $`\sqrt{\eta\kappa}`$ in the current gets the factor $\cos\beta$, and $`\sqrt{\eta\kappa}\,J`$ in $d\rho$ the factor $e^{\pm i\beta}$. All of $`\eta`$ is counted that does not reach the record, the detector's losses and what the light itself hides. Since everything commutes with $J$, the equation has a closed solution. For a pure state

```math
c_m(t) \propto c_m(0)\,\exp\!\big[\sqrt\kappa\,e^{i\beta}\,m\,Y - \tfrac12\kappa\,(1 + e^{2i\beta})\,m^2t\big],
```

and what nobody reads fades the coherence between $m$ and $n$ by $`e^{-(1-\eta)\kappa(m-n)^2t/2}`$ on top.

The lab works out **both** from the same photocurrent. "Pulse by pulse" multiplies the true amplitudes of every pulse and has no approximation. "Continuous limit" is the equation above. The figure in the panel is their overlap, $`\mathrm{Tr}(\rho\sigma)/\sqrt{\mathrm{Tr}\rho^2\,\mathrm{Tr}\sigma^2}`$, which is 1 only if they are the same. Light that is lost on the way to the detector mixes the pulse with vacuum on a beam splitter, and the half that nobody sees is averaged over exactly.

**The current.** The thin line is $dY/dt$ of each pulse, and it has a noise of $\sqrt{K/T}$. The thick one is its mean over a twenty-fifth of the run.

**Three estimates of $\langle J\rangle$ from it.**

- **The state** has all that is known: how the atoms started, that $m$ comes in whole steps, and every reading.
- **The linear fit**, written into the plot as $`\frac1{2\sqrt{\eta\kappa}\,t}\int_0^t I\,dt'`$, or $`Y/(2\sqrt{\eta\kappa}\,t)`$, is the integral $Y$ of the plotted current over $`2\sqrt{\eta\kappa}\,t`$. For a current written as $`\sqrt{\eta\kappa}\,dY/dt`$ it would be over $`2\eta\kappa t`$. It knows nothing else, so it starts wild. Its variance is $1/(4\eta\kappa t)$.
- **Kalman's filter** starts from a Gaussian with the mean and the variance $V$ of the atoms. After a time $t$ its variance is $`1/(1/V + 4\eta\kappa t)`$, which is the band in the plot. It is the best there is if everything is Gaussian. It misses the state once the noise is less than a step of $m$, since it does not know that there are steps.

## Mixed atoms become pure

From $`\rho = 1/(N + 1)`$ a reading of $`J_z`$ only changes the chances of the splits, and $`\mathrm{Tr}\rho^2 = \sum_m P(m)^2`$ goes from $1/(N + 1)$ to 1 as they come down to one. For any state, with $`\delta J = J - \langle J\rangle`$, the master equation gives

```math
\frac{d}{dt}\,\mathbb E\,\mathrm{Tr}\rho^2 = 4\eta\kappa\,\mathrm{Tr}(\rho\,\delta J\,\rho\,\delta J) - (1 - \eta)\,\kappa\sum_{m,n}(m - n)^2\,|\rho_{mn}|^2.
```

The first part is what is learnt. It is never below zero, and it is zero for a pure state. The second is what goes with the light that nobody reads. So with all light read, pure atoms stay pure and mixed ones become purer on average. With light lost, a coherent state first gets less pure, and pure again as it settles on one split, where there is no coherence left to lose. Without a record nothing becomes purer: it is what the reading tells that does it.

The mean purity over 60 runs of the lab, with 10 atoms, $`\kappa T = 3`$ and 300 pulses, give or take 0.04 at most:

| Start | $`\eta`$ | $`\kappa t = 0.15`$ | 0.3 | 0.6 | 1.5 | 3 |
|---|---|---|---|---|---|---|
| Fully mixed, 0.09 | 1 | 0.30 | 0.37 | 0.48 | 0.68 | 0.87 |
| | 0.5 | 0.23 | 0.29 | 0.36 | 0.52 | 0.69 |
| | 0.2 | 0.17 | 0.21 | 0.26 | 0.35 | 0.47 |
| Coherent, 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| | 0.5 | 0.84 | 0.79 | 0.76 | 0.73 | 0.76 |
| | 0.2 | 0.72 | 0.63 | 0.56 | 0.50 | 0.51 |

## Atoms that tunnel and repel

With **Motion** on, the atoms have the Bose–Hubbard model of two modes, with the signs of the paper:

```math
H = \frac\chi2\big(n_L^2 + n_R^2\big) + K\big(a_L^\dagger a_R + a_R^\dagger a_L\big) = \chi J_z^2 + \Omega J_x + \frac{\chi N^2}4, \qquad \Omega = 2K.
```

The paper calls the tunnelling $K$ by the letter $`\kappa`$, which is the rate of the measurement here. With $-K$ the same things happen for a phase between the wells that is off by $`180°`$. The settings are $`\Omega`$ and $`N\chi`$ times the length of a run, or times the gap between two pulses. They can be held, change evenly over a run (in 50 even stages when it is continuous), or be changed by hand on the way.

Tunnelling does not commute with $`J_z`$, so there is no closed solution any more:

- **One pulse at a time.** A pulse takes no time. In between the atoms get $`e^{-iH\tau}`$, without approximation.
- **Pulse by pulse in a run.** Each pulse sits in the middle of its share $dt$ of the time, $`e^{-iH\,dt/2}K_q\,e^{-iH\,dt/2}`$.
- **The continuous limit** is the master equation with $`-i[H, \rho]\,dt`$, for the same record, whose current is taken as even within each share. It is solved by the same splitting, in steps with $`\Omega\,dt`$ and $`N\chi\,dt`$ below 0.1. For a given record the error goes as the square of the step.
- **Kalman's filter** follows the means and the covariances of all three parts of the spin. Where nothing moves it is the one above. It takes the state for a round patch on the ball, and falls behind once repulsion has bent that.
- **The linear fit** is none any more, because there is no one $`J_z`$ to fit. In a run the line is still drawn, as the average of the current. Between single pulses each reading has its own estimate instead.

The atoms do not settle on one split either while they tunnel, so their spread need not go to zero. Repulsion alone commutes with $`J_z`$. It leaves the chances as they are, and the fit holds.

## When the limit breaks

The limit needs a reading that goes up with $m$ along a **straight line**, with the **same Gaussian noise** for each $m$. The plot of one pulse shows both beside the true $p(q|m)$. There are three ways to fail.

**A pulse is too strong.** The true mean is $\sin\varphi m$ and not $\varphi m$. Over a run of coherent pulses the difference adds up, and against the noise of the whole record it is

```math
\frac{(\kappa T)^{3/2}\,|m|^3}{3\,K\alpha^2}.
```

So the limit holds while the number $K\alpha^2$ of **all photons in the run** is large against $`(\kappa T)^{3/2}|m|^3/3`$, for the largest $m$ that counts. In the lab, with 10 atoms, $\alpha = 2$ and $\kappa T = 2$, the mean overlap at the end of a run falls short of 1 by 0.006 with 50 pulses and by 0.00005 with 2000. Once $\varphi|m|$ passes $90°$ the phase folds over, and one reading fits several $m$.

**The noise is not Gaussian.** Light is called Gaussian if its Wigner function is a Gaussian: vacuum, coherent, squeezed and thermal light. Then every quadrature reads a Gaussian too, and to know its mean and its variance is to know all of it. Light with a definite number of photons and light in a cat state are not of this kind. Their Wigner functions have rings or fringes and go below zero, and their readings have dark lines.

![Left: the distribution of readings for coherent light, and the same moved a little by the atoms. Two Gaussians that nearly cover each other. Right: the same for light with two photons, moved as far. It has three humps with two dark lines between them, and near a dark line the two curves differ by a large factor.](figures/measurement-gaussian.svg)

A push moves either by the same small step $`\delta`$. How well a single reading can tell it is the Fisher information, which for a real wave $u(q)$ is $`4\int u'^2dq`$. For $n$ photons that is $4n + 2$. The mean alone gives $`1/\mathrm{Var}\,q = 1/(n + \tfrac12)`$. **So the shape of the readings tells $(2n + 1)^2$ times as much as their mean**: 25 times with two photons, and just as much, a factor of 1, for the vacuum and for any Gaussian wave without a chirp. A reading near a dark line all but rules out some of the splits, and the mean of the current does not know.

For a push with two photons in each pulse, $p(q|m)$ has two dark lines, however weak the push is. The mean of the current tells little, and the places of the dark lines tell much more. More and weaker pulses do not help. The mean overlap at the end of a run is 0.5 with 100 pulses and 0.6 with 1000.

**The light has noise that no quadrature shows.** Squeezed light with a phase shift is of this kind. Photons come in pairs there, $\ell$ has a part that goes as $q^2$, and the limit leaves it out. A push reads the same light without that, and then a wave that starts Gaussian stays so: the limit is exact at any strength.

## How it is worked out

The light is a wave along the axis that is read, in steps of 0.05, and not a list of number states. So there is no cutoff to choose, up to $\alpha = 6$ and a hundred atoms. Turned, pushed and squeezed Gaussians have closed forms with all of their phase, which is what the atoms feel. Only the exchange needs number states. The lab takes as many as leave out less than $10^{-9}$ or 200, whichever is less, and as many more as the atoms can add, and applies $e^{-iHt}$ by Chebyshev's polynomials. The ball is a sum of multipoles, in which rank $k$ is a spherical harmonic.

A change of a setting sends the same pulses again with the same random numbers. **Start again** draws new ones. A train has up to 200 pulses and a run up to 10,000, or up to 3000 where more than 40 atoms move and are mixed or lose light. With **A changed setting counts: from the next pulse**, what has been read and the state that it left stay as they are, and only what comes after goes by the new setting. That holds for the light, the coupling, the detector and the motion. Another start of the atoms, or another number of pulses in a run, is always a new run. The axes follow what is drawn, or stay at limits that you set under **Plots**. Under **Save a picture or a film**, a button writes what has been read so far into a table.

| | How it was checked |
|---|---|
| One pulse: $p(q)$, both reduced states, the state after a reading | against dense matrices in 60 number states, for 48 mixtures of coupling, light and detector, to $10^{-6}$: [`tests/symbolic/measurement.py`](../tests/symbolic/measurement.py) |
| The pulse that **Optimise** and **The most telling** pick | against a scan of strengths and angles by a separate program with the wave functions in closed form, in 220 mixtures of atoms, light and coupling: the bits agree to 0.005, and the pick tells at least 83% of the most found. [The tests](../tests/js/demos/quantum-measurement.test.mjs) repeat it for coherent light |
| The formulas on this page | derived with SymPy, in the same file. The Wolfram Language repeats the main ones ([`measurement.wls`](../tests/symbolic/measurement.wls)), and nothing rests on that alone |
| What a pulse leaves of a coherence, the closed solution of the limit, Kalman's step, how far the bend can add up, and that many pulses of coherent light become the master equation, with a bound for the rest | [proved in Lean](proofs.md#a-spin-that-light-reads), with Itô's rule put in by hand |
| Runs with motion, mixed atoms and either treatment of the light shift | against products of dense matrix exponentials in the modes' own basis, to $10^{-7}$, and the limit against the exponential of its whole generator, in the same file |
| The continuous limit | against the master equation taken step by step. Against the exact pulses, for coherent light, the mean overlap falls short of 1 by an amount that goes as $1/K$. In a single record the amplitudes are off by just the factor that Lean gives. Its phase goes only as $1/\sqrt{K\alpha^2}$ and its size as $1/(K\alpha^2)$, for records whose readings add up to no more than $R\sqrt K$, and the overlap feels the phase only by its square: [the tests](../tests/js/demos/quantum-measurement.test.mjs) |
| The ball | against the kernel that the library uses, up to 100 atoms |

**What is left out.** Atoms that are lost or scatter light, more than one mode in each well, tunnelling or repulsion while a single pulse passes, and all noise of a detector but lost light. Every pulse is one mode that comes and goes before the next. None of this has been held against an experiment.
