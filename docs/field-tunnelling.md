# Tunnelling, diagram by diagram

> **Parked.** We don't understand this lab yet, so it stays on a branch of its own and is not merged into main until we do. Take nothing here as a result. [What we don't understand](#what-we-dont-understand) is listed below.

This lab starts where [the plain tunnelling lab](https://tonyxtyan.github.io/QMKit/demo/tunnelling/) stops. There a wave meets a wall, and some of it gets through.
Here a particle of a quantum field meets the wall any number of times, each number is a Feynman diagram, and the diagrams add up to the wave that tunnels. Then one loop is put in: the particle gives off another one and takes it back.

It follows three papers from the Australian National University:

| | What the lab takes from it |
|---|---|
| Zielinski, Simenel and McGlynn, [arXiv:2405.11779](https://arxiv.org/abs/2405.11779), Eur. Phys. J. C (2024) | spin 0, one and two thin walls, all diagrams summed |
| The same, [arXiv:2406.18086](https://arxiv.org/abs/2406.18086), Eur. Phys. J. C 84, 967 (2024) | the model with a second particle, and its one-loop formula, equation (22) |
| Fleming and Simenel, [arXiv:2608.05511](https://arxiv.org/abs/2608.05511), Phys. Rev. D 114, 116019 (2026) | spin ½, and a wall of any shape |

**The numbers for the loop are our own**, and nobody outside has checked them. The paper has no numbers to compare them with. Our own too are finding the answer from the first few diagrams and splitting the loop's effect in two. The code is `demos/parts/wall-sums.js` and `demos/parts/wall-loop.js`.

## What we don't understand

- **The loop as a whole.** The sums come out alike in three ways, but all three are ours. We have not yet worked through what they mean for a real particle at a wall.
- **Loops on the particle's own line.** Our sum has them as well as the loops round the wall, and they come out about as large as the spreading of the wall, with the opposite sign. We don't know yet why, or whether we take them in rightly.
- **The wall's own cloud.** It depends on how much of the second particle the wall carries by itself. We take none for a weak wall, and don't know what would be right.
- **The page.** We have not yet opened it in a real browser or on a phone, and it has no recorded thumbnail, so that one test fails.

## What a wall is

Units: $\hbar = c = 1$ and the particle's mass $m$ is 1, so lengths are in its reduced Compton length.

For spin 0 the wall adds $U(z)$ to the mass squared,

```math
\left(\partial_t^2 - \nabla^2 + m^2 + U(z)\right)\varphi = 0 .
```

It stands still, so the energy $E$ is kept and only the momentum across the wall changes. With $`E^2 = m^2 + p^2`$ what is left is $`-\varphi'' + U\varphi = p^2\varphi`$. That is Schrödinger's equation with $U = 2mV/\hbar^2$, so at the
same momentum spin 0 gives exactly the answer of ordinary quantum mechanics. This first part is another way to a known place.

A block of height $V$ in the lab has $`U = (m + V)^2 - m^2`$, so that a particle needs the energy $m + V$ to pass over it, whatever its spin.

## Adding up the meetings

A wave that meets the wall once more is

```math
\varphi_n(z) = -\frac{i}{2p}\int e^{ip|z - z'|}\,U(z')\,\varphi_{n-1}(z')\,dz', \qquad \varphi_0 = e^{ipz}.
```

The factor $`\frac{i}{2p}e^{ip|z-z'|}`$ is what the Feynman propagator leaves once the momentum on an internal line has been summed over. The $n$-th term is the diagram with $n$ crosses.

**One thin wall**, $`U = \lambda\,\delta(z)`$: each meeting multiplies the amplitude by the same number,

```math
r = -\frac{i\lambda}{2p}, \qquad T = 1 + r + r^2 + \dots = \frac{1}{1 + i\lambda/2p}.
```

Each arrow is the last one, turned by a quarter and $\lambda/2p$ times as long.

**Two thin walls** of $\lambda/2$ each, $b$ apart, make two such series, one for waves that are alike at both walls and one for those that are opposite, with $`r_\pm = -\frac{i\lambda}{4p}\left(1 \pm e^{ipb}\right)`$.

**Spin ½** in an electric wall $V(z)$: the wave has a part that runs to the right, $a$, and one that runs to the left, $b$, and a meeting mixes them with $E$ and $m$ in place of $\frac12$ and $\frac12$:

```math
\frac{d}{dz}\begin{pmatrix} a \\ b \end{pmatrix} = -\frac{iV}{p}\begin{pmatrix} E & m\,e^{-2ipz} \\ -m\,e^{2ipz} & -E \end{pmatrix}\begin{pmatrix} a \\ b \end{pmatrix}.
```

This is equation (25) of Fleming and Simenel. The series is what one gets by solving it step by step in $V$.

## Where the sum fails, and what it says all the same

The sum settles only if each meeting makes the wave smaller. For a thin wall that needs $p > \lambda/2$. A block of height and width 1 fails below $p = 1.118$ for spin ½, and a particle passes over it only from $\sqrt3 = 1.732$ on. So failing and tunnelling are not the same: between the two the particle tunnels and the series still adds up.

Below the limit the partial sums run away, but not at random. For a thin wall

```math
S_n - T = -\frac{r^{n+1}}{1 - r},
```

so the arrows turn round $T$ whether $|r|$ is below 1 or above it. **The answer is the point that the spiral turns round.** That is what continuing the series means: $1/(1-r)$ is a perfectly good number where $1 + r + r^2 + \dots$ is none.

The papers do this step with the closed formula. The lab also does it with nothing but the diagrams so far, by Wynn's epsilon algorithm, which finds the Padé approximant in the strength of the wall. A thin wall is exact from three diagrams on, two walls from five. For a block of height
and width 1 at $p = 0.8$, seven diagrams give $T$ to seven digits, while the plain sum of 25 of them is about two million.

## One loop

The particle $\varphi$ now couples to a second one, $\Phi$, of mass $M$, which does not feel the wall:

```math
ℒ_{\rm int} = -\tfrac{1}{2}U(z)\,\varphi^2 - \tfrac{\mu}{2}\,\Phi\varphi^2 .
```

To first order in $\mu^2$, $\varphi$ gives off a $\Phi$ at one place and takes it back at another. That adds to the wave equation a push that reaches from place to place,

```math
K(z, z') = -\mu^2\int\frac{d^3k}{(2\pi)^3}\;D_M(z - z')\,\left[G_U(z, z') - G_0(z, z')\right],
```

where $D_M$ carries $\Phi$ along the line, $G_U$ carries $\varphi$ with every meeting with the wall counted, and $G_0$ is $\varphi$ without the wall. The integral is over the energy and the two momenta along the wall, turned to imaginary energy. It is finite. This is equation (22) of the second paper.

For thin walls all of the $z$-integrals can be done by hand. With $\beta$ and $\alpha$ the decay of $\varphi$ and $\Phi$ along $z$, one wall has

```math
G_U - G_0 = -\frac{\lambda}{2\beta\,(2\beta + \lambda)}\;e^{-\beta(|z| + |z'|)}, \qquad D_M = \frac{e^{-\alpha|z - z'|}}{2\alpha}.
```

The wave is split into a part that is alike on both sides of the wall and one that is opposite. The loop can only turn the phase of each, by $`-\langle K\rangle/2p`$, because $K$ is real as long as $E < m + M$. So $|T|^2 + |R|^2$ stays 1. Above that energy the wall can knock a $\Phi$ loose for good. The lab stops just short of it.

### What it does

**The wall looks stronger.** A slow, long wave only notices a wall that is stronger by the share

```math
\frac{\mu^2}{16\pi^2}\int_0^1\frac{x\,dx}{x^2m^2 + (1 - x)M^2},
```

0.0038 µ²/m² for $M = m$. Nobody could tell this from a wall that was stronger to begin with.

**The wall is spread out**, over about $1/(m + M)$. This is what is left, and is what a measurement at two momenta could find.

For one wall of $\lambda = 3$ at $p = 0.5$, with $M = m$ and $\mu = 3m$, the two take 6.2% and 1.1% off the chance to get through.

**The particle's own cloud.** Equation (22) is about loops round the wall. This lab can also add loops that hold no meeting with the wall. They do nothing to a free particle, but between two meetings with the wall $\varphi$ is not free. With the mass and the size of $\varphi$ as they are measured far away, what remains is, for one wall,

```math
\langle K\rangle = -\mu^2\lambda^2\varphi(0)^2\int_{(m+M)^2}^\infty ds\;\frac{\rho(s)}{(s - m^2)^2\;2\sqrt{s - E^2}}, \qquad \rho(s) = \frac{\sqrt{\left(s - (m+M)^2\right)\left(s - (m-M)^2\right)}}{16\pi^2 s}.
```

It has the opposite sign, and is not small beside the spreading: for $M = m$ it is between four fifths and all of it, from $\lambda = 3$ to $20$ at momenta below $m$. So in our sums the two nearly cancel for a strong wall. We don't understand this yet.

**The wall's own cloud.** The wall changes how many $\varphi$ come and go beside it, which gives rise to $\Phi$, and that acts back on the particle. This part needs one more fact: how much $\Phi$ the wall carries by itself. The lab takes none, as a whole, for a weak wall. Another choice changes the answer, so it is off until you ask for it.

## How it was checked

- The sums against the closed forms for one and two thin walls, and for a block of spin 0 and of spin ½: at 240 slices $|T|^2$ is off by at most 4 in $`10^6`$. $|T|^2 + |R|^2 = 1$ to 13 digits.
- The momentum below which the spin-½ series fails: 1.1183, where the paper has 1.118.
- The loops round the wall, in three ways. These formulas. For a weak wall, the textbook triangle diagram with Feynman parameters, forward and backward, which agrees to 6 digits. And a lattice, where $\varphi$'s Green function comes from inverting a matrix and nothing is known in advance: −0.902% and −0.902% for one wall
  ($\lambda = 3$, $p = 0.3$), −2.625% and −2.625% for two ($\lambda = 6$, $b = 3$, $p = 0.8$), for $\mu = M = m$.
- The energy can be shared between $\varphi$ and $\Phi$ on the imaginary axis in any way that keeps clear of the thresholds. The answer does not notice, to 12 digits.
- The particle's own cloud in two ways, by the integral above and by Feynman parameters. The wall's cloud also on the lattice, where it comes closer as the lattice gets finer: 2.57%, 2.62%, against 2.67%.
- `tools/field-tunnelling/` has the two checks in Python, `loop.py` and `lattice.py`.
- No proof in Lean, and no one outside has checked the loop.

## Where it stops

One loop, first order in $\mu^2$: trust it while the change is small. The coupling $\Phi\varphi^2$ has no lowest energy in the end, which does not show at this order. The wall is given from outside and does not recoil. For spin ½ there is no loop here: for an electron it would need photons, and with them renormalisation of the
charge. The height of a wall stops below $2mc^2$, where it would start to make pairs.
