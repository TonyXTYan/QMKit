# Quantum measurement

[The lab](https://tonyxtyan.github.io/QMKit/demo/quantum-measurement/) reads a double well of atoms with light. A pulse meets the atoms and the two are entangled. Then a detector reads the light, and the atoms jump. This page derives what the plots show. The code is [`demos/parts/meter.js`](../demos/parts/meter.js) for one pulse and [`demos/parts/meter-run.js`](../demos/parts/meter-run.js) for many. For a measurement with a loop that steers, see [Measurement and feedback](feedback.md).

The setting is the one in which [Zhu, Mehdi, Hope and Haine](https://arxiv.org/abs/2408.17092) (Physical Review A 111, 013104, 2025) cool atoms by feedback. Here only the measurement is kept: the atoms do not tunnel, do not push each other, and nothing acts on what is read.

## The atoms and the light

$\hbar = 1$ throughout. $N$ atoms share two modes, $a_L$ and $a_R$. Schwinger's operators make one spin of length $N/2$ out of them,

```math
J_z = \tfrac12\big(a_L^\dagger a_L - a_R^\dagger a_R\big), \qquad J_+ = a_L^\dagger a_R, \qquad J_x = \tfrac12(J_+ + J_-).
```

So $J_z = m$ says how the atoms are split, in whole steps from $-N/2$ to $N/2$, and $J_x$ tells how coherent the wells are. The ball shows the spin's Wigner function, with all atoms on the left at the top.

| Atoms start as | |
|---|---|
| Coherent | each atom on the left with amplitude $\cos\tfrac\theta2$ and on the right with $e^{i\gamma}\sin\tfrac\theta2$ |
| Fock | a definite number on the left |
| NOON | all on the left plus $e^{i\chi}$ times all on the right |
| Cat | the coherent states at $\theta$ and $\pi - \theta$, with a phase $e^{i\chi}$ between them |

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

**What the light could tell apart is no longer coherent.** For coherent light the overlap is $`\exp[\alpha^2(e^{i\varphi(m-n)} - 1)]`$. Its size falls with the distance on the ball and its phase holds the mean light shift, a turn of the atoms by $\bar n\varphi$ about the axis for a mean of $\bar n$ photons. The lab takes that turn out, or leaves it in, as you like. The readings are the same. The preset "One photon turns and tells nothing" has nothing but this turn.

## One reading

A detector for $q = x\cos\vartheta + y\sin\vartheta$ finds $q$ with the amplitude $`\Psi(m, q) = c_m\langle q|u_m\rangle`$, so

```math
P(m, q) = |\Psi(m, q)|^2, \qquad p(q) = \sum_m P(m, q), \qquad c_m \to \Psi(m, q)/\sqrt{p(q)}.
```

The map in the lab is $P(m, q)$. Adding it up along $m$ gives the readings, at its right, and adding it up along $q$ gives the split of the atoms, above it. A reading is a cut along a line, and what the map has on that line are the new chances of $m$.

For coherent light and $q = y$ the amplitude is a Gaussian, and it is the one that the paper uses, in its units:

```math
|\langle y|u_m\rangle|^2 = \frac1{\sqrt\pi}\,e^{-(y - \sqrt2\,\alpha\sin\varphi m)^2}.
```

As long as $\varphi m$ is small that is a straight line with even noise. Turned round, a reading is the estimate $`y/(\sqrt2\,\alpha\varphi)`$ of $J_z$, good to $\pm1/(2\alpha\varphi)$. The dashed curve above the map is the distribution of this estimate.

**What is left of the light.** An ideal reading of $y$ leaves the light in $`|y\rangle`$, whose Wigner function is a line: sharp in $y$, and spread evenly over all $x$. It cannot be normalised, so the lab draws the line and no brightness. A count of $n$ photons leaves $`|n\rangle`$, drawn as a ring of radius $`\sqrt{2n + 1}`$. A real photodiode takes the light in, and the next pulse is a fresh one.

## Many weak pulses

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
- **The linear fit**, $`Y/(2\sqrt{\eta\kappa}\,t)`$, is the slope of the integrated current. It knows nothing else, so it starts wild. Its variance is $1/(4\eta\kappa t)$.
- **Kalman's filter** starts from a Gaussian with the mean and the variance $V$ of the atoms. After a time $t$ its variance is $`1/(1/V + 4\eta\kappa t)`$, which is the band in the plot. It is the best there is if everything is Gaussian. It misses the state once the noise is less than a step of $m$, since it does not know that there are steps.

## When the limit breaks

The limit needs a reading that goes up with $m$ along a **straight line**, with the **same Gaussian noise** for each $m$. The plot of one pulse shows both beside the true $p(q|m)$. There are three ways to fail.

**A pulse is too strong.** The true mean is $\sin\varphi m$ and not $\varphi m$. Over a run of coherent pulses the difference adds up, and against the noise of the whole record it is

```math
\frac{(\kappa T)^{3/2}\,|m|^3}{3\,K\alpha^2}.
```

So the limit holds while the number $K\alpha^2$ of **all photons in the run** is large against $`(\kappa T)^{3/2}|m|^3/3`$, for the largest $m$ that counts. In the lab, with 10 atoms, $\alpha = 2$ and $\kappa T = 2$, the mean overlap at the end of a run falls short of 1 by 0.006 with 50 pulses and by 0.00005 with 2000. Once $\varphi|m|$ passes $90°$ the phase folds over, and one reading fits several $m$.

**The noise is not Gaussian.** For a push with two photons in each pulse, $p(q|m)$ has two dark lines, however weak the push is. The mean of the current tells little, and the places of the dark lines tell much more. More and weaker pulses do not help. The mean overlap at the end of a run is 0.5 with 100 pulses and 0.6 with 1000.

**The light has noise that no quadrature shows.** Squeezed light with a phase shift is of this kind. Photons come in pairs there, $\ell$ has a part that goes as $q^2$, and the limit leaves it out. A push reads the same light without that, and then a wave that starts Gaussian stays so: the limit is exact at any strength.

## How it is worked out

The light is a wave along the axis that is read, in steps of 0.05, and not a list of number states. So there is no cutoff to choose, up to $\alpha = 6$ and a hundred atoms. Turned, pushed and squeezed Gaussians have closed forms with all of their phase, which is what the atoms feel. Only the exchange needs number states. The lab takes as many as leave out less than $10^{-9}$ or 200, whichever is less, and as many more as the atoms can add, and applies $e^{-iHt}$ by Chebyshev's polynomials. The ball is a sum of multipoles, in which rank $k$ is a spherical harmonic.

A change of a setting sends the same pulses again with the same random numbers. **Start again** draws new ones. Under **Save a picture or a film**, a button writes what has been read so far into a table.

| | How it was checked |
|---|---|
| One pulse: $p(q)$, both reduced states, the state after a reading | against dense matrices in 60 number states, for 48 mixtures of coupling, light and detector, to $10^{-6}$: [`tests/symbolic/measurement.py`](../tests/symbolic/measurement.py) |
| The formulas on this page | derived with SymPy, in the same file. The Wolfram Language repeats the main ones ([`measurement.wls`](../tests/symbolic/measurement.wls)), and nothing rests on that alone |
| What a pulse leaves of a coherence, the closed solution of the limit, Kalman's step, how far the bend can add up, and that many pulses of coherent light become the master equation, with a bound for the rest | [proved in Lean](proofs.md#a-spin-that-light-reads), with Itô's rule put in by hand |
| The continuous limit | against the master equation taken step by step. Against the exact pulses, for coherent light, the mean overlap falls short of 1 by an amount that goes as $1/K$. In a single record the amplitudes are off by just the factor that Lean gives. Its phase goes only as $1/\sqrt{K\alpha^2}$ and its size as $1/(K\alpha^2)$, for records whose readings add up to no more than $R\sqrt K$, and the overlap feels the phase only by its square: [the tests](../tests/js/demos/quantum-measurement.test.mjs) |
| The ball | against the kernel that the library uses, up to 100 atoms |

**What is left out.** Tunnelling, collisions, atoms that are lost or scatter light, a mixed state to start from, and all noise of a detector but lost light. Every pulse is one mode that comes and goes before the next. None of this has been held against an experiment.
