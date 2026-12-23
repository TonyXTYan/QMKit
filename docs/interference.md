# Interference and entanglement

One rule runs through this page. If nothing records which way something happened, add the amplitudes and then square. If anything does, square first and then add. Entanglement is what such a record is made of.

The examples are in Python. In JavaScript the names are the same in camelCase, and [the API](../spec/api.md#naming) says which arguments go into the options object.

```python
import math
import numpy as np
import qmkit as qm

pi = math.pi
```

## Every path adds an arrow

`paths` · [demo](https://tonyxtyan.github.io/QMKit/demo/path-integral/)

A free particle goes from $a$ to $b$ in a time $t$. Each path adds an arrow $e^{iS/\hbar}$ with its action $S = \int \tfrac12 mv^2\,dt$. For the straight path $S = m(b-a)^2/2t$, and the sum over all of them is the propagator

$$
K(b, a; t) = \sqrt{\frac{m}{2\pi i\hbar t}}\; e^{im(b-a)^2/2\hbar t}
$$

Look at paths with one kink, at $y$ at the time $t_1$. The action is least on the straight line, at $y_s$, and grows as a square beside it:

$$
S(y) = S(y_s) + \frac{m}{2}\,\frac{t_1 + t_2}{t_1 t_2}\,(y - y_s)^2
$$

Near $y_s$ the arrows point the same way and add up. Further out they turn ever faster and cancel. The extra action reaches $\pi\hbar$, an arrow pointing back, at a distance `zone` from the line:

```python
kinked = qm.paths.kinked(t1=1, t2=1)
kinked.zone                                       # 1.7725
kinked.opening(0, 0, -math.inf, math.inf)         # 0.19947-0.19947j
kinked.whole.kernel(0, 0)                         # 0.19947-0.19947j
```

Added up over all $y$, the paths with one kink already give the exact propagator. That is because two propagators in a row are one, and it is why the integral can be cut into as many slices as you like.

For large $m$ or small $\hbar$ the zone shrinks onto the straight line, and that is classical mechanics.

Drawing paths at random does not work well. With $n$ free kinks drawn with weight $e^{-(S - S_0)/\hbar s}$, the mean arrow is $(1 - is)^{-n/2}$, so it shrinks by a constant factor with every kink while the noise does not:

```python
abs(qm.paths.mean_arrow(kinks=20, spread=1))      # 0.03125  one part in 32
```

## A record of the path

`eraser` · [demo](https://tonyxtyan.github.io/QMKit/demo/eraser/)

A particle passes two slits, and a partner is left in state $|0\rangle$ or $|1\rangle$ according to which: $(|A\rangle|0\rangle + |B\rangle|1\rangle)/\sqrt2$. On the screen the two ways have the amplitudes $\psi_A(x)$ and $\psi_B(x)$, and the density is $\tfrac12(|\psi_A|^2 + |\psi_B|^2)$. The cross term comes with $\langle 0|1\rangle = 0$, so there are no fringes.

Now ask the partner in a tilted basis, $|+\rangle = \cos\frac\theta2|0\rangle + e^{i\varphi}\sin\frac\theta2|1\rangle$ and its opposite. Among the particles whose partner said $+$, the state is a sum of both ways again, and

$$
P_\pm(x) = \tfrac12 P(x)\left[1 \pm \sin\theta\cos\!\left(\frac{2\pi x}{\Lambda} - \varphi\right)\right]
$$

```python
slits = qm.eraser.slits(separation=0.1, width=0.02)
read = slits.joint(5, theta=0)                    # the partner names the slit
read["plus"] == read["minus"]                     # True  no fringes in either half

asked = slits.joint(5, theta=pi / 2)              # the partner is asked for something else
asked["plus"] / slits.total(5)                    # 0.0000  half a fringe from the middle: dark
asked["minus"] / slits.total(5)                   # 1.0000  and bright in the other half
```

The two halves always add up to $P(x)$, whatever $\theta$ is. So the screen alone never shows what was done with the partner, and nothing travels back in time. Fringes and knowledge share one budget, $V^2 + D^2 \le 1$:

```python
V, D = qm.eraser.visibility(pi / 4), qm.eraser.distinguishability(pi / 4)
V**2 + D**2                                       # 1.0000
```

## Correlations no list can hold

`bell` · [demo](https://tonyxtyan.github.io/QMKit/demo/bell/)

Two spins in the singlet state are measured along $a$ and $b$. The state looks the same from every direction, so the correlation depends on the angle between them only, and it is $E = -\cos(a - b)$.

Suppose instead that each pair carries its answers with it, $A, A', B, B' = \pm1$ for two settings on each side. Then for every pair

$$
AB - AB' + A'B + A'B' = A(B - B') + A'(B + B') = \pm2
$$

because one bracket is 0 and the other $\pm2$. An average of such numbers lies between $-2$ and $2$. The singlet does not:

```python
settings = [(0, pi/4), (0, 3*pi/4), (pi/2, pi/4), (pi/2, 3*pi/4)]
qm.bell.chsh([qm.bell.correlation(a, b) for a, b in settings])         # 2.8284
qm.bell.chsh([qm.bell.local_correlation(a, b) for a, b in settings])   # 2.0000
```

`local_correlation` is a model that does carry its answers, and it reaches the bound. With white noise mixed in, the singlet's value falls in proportion to its visibility, and passes 2 at $1/\sqrt2$.

From a finite number of pairs, `estimate` gives $S$ and its standard error. The error stays honest for few counts, where the usual formula would claim certainty:

```python
r = qm.bell.estimate([[8, 42, 42, 8], [42, 8, 8, 42], [8, 42, 42, 8], [8, 42, 42, 8]])
r["S"], r["sigma_S"]                              # (2.72, 0.147)
```

## Two photons, one mirror

`hom` · [demo](https://tonyxtyan.github.io/QMKit/demo/hong-ou-mandel/)

Two photons meet at a mirror that reflects a share $R$ and passes $T = 1 - R$. One in each output can happen in two ways: both reflected or both passed. Keeping probabilities requires a relative minus sign between them, so for identical photons the amplitude is $R - T$, and at a half mirror it vanishes. They leave together.

As far as the photons differ, the two ways can be told apart, and that share adds up as probabilities do. With the overlap $\mathcal O = \operatorname{Tr}\rho_1\rho_2$,

$$
P_\text{coincidence} = R^2 + T^2 \mp 2RT\,\mathcal O
$$

with the upper sign for bosons and the lower one for fermions, which then never leave together.

```python
qm.hom.probabilities(1)["coincidence"]                           # 0.0000
qm.hom.probabilities(0)["coincidence"]                           # 0.5000
qm.hom.probabilities(1, statistics="fermions")["coincidence"]    # 1.0000
qm.hom.classical(1)                                              # 0.5000  light pulses dip halfway at most
```

`overlap(delay, sigma, …)` works $\mathcal O$ out for Gaussian packets that differ in arrival, colour, polarisation or purity.

## A picture from light that missed the object

`ghost` · [demo](https://tonyxtyan.github.io/QMKit/demo/ghost/)

One photon of a pair meets an object with a detector behind it that only says "something came". The other goes to a camera. Counting the camera's photons together with the clicks gives a picture of the object.

Sharing a place is enough for that, and needs no entanglement. The difference shows when both sides look at direction instead of place. For two separate particles $\Delta(x_1 - x_2)\,\Delta(k_1 + k_2) \ge 1$. An entangled pair can be sharp in both:

```python
entangled = qm.ghost.entangled(delta=0.1, spread=1)
classical = qm.ghost.classical(delta=0.1, spread=1)
entangled.joint("position", (0, 0), (0.05, 0))             # 2.2347
classical.joint("position", (0, 0), (0.05, 0))             # 2.2347
entangled.product, classical.product                       # (0.05, 1.0)
```

The joint density in the position plane is the same for the two sources, so there the pictures are the same. In the momentum plane the classical pairs make none, and the entangled ones still do. `ghost.thermal` is the third source, chaotic light, whose pictures stand on a high background.

## A state in two places, and how it fades

`phase_space` · [demo](https://tonyxtyan.github.io/QMKit/demo/cat/)

The Wigner function puts a state on the plane of position and momentum:

$$
W(x, p) = \frac{1}{\pi\hbar}\int \psi^*(x + y)\,\psi(x - y)\,e^{2ipy/\hbar}\,dy
$$

Summed over $p$ it is the density in $x$, and the other way round. It can be negative, and there it shows interference that no cloud of points could have.

`cat(alpha)` is an oscillator in two coherent states at once, $|\alpha\rangle + |{-\alpha}\rangle$. $W$ then has two hills with ripples between them. When quanta leak out at a rate $\kappa$, each one that leaves carries a record of the side it came from. The hills fade slowly, as $e^{-\kappa t}$. The ripples are down by

$$
f = \exp\left[-2|\alpha|^2\left(1 - e^{-\kappa t}\right)\right]
$$

which at first falls $2|\alpha|^2$ times as fast as the energy:

```python
cat = qm.phase_space.cat(alpha=2, kappa=0.1)
cat.mean_n(1) / cat.mean_n(0)                     # 0.9048  a tenth of the energy is gone
cat.coherence(1)                                  # 0.467   and more than half of the ripples
```

`wigner(psi, grid, p)` does any wavefunction on a periodic grid:

```python
grid = qm.Grid.periodic(n=128, length=20)
p = np.linspace(-4, 4, 81)
W = qm.phase_space.wigner(qm.wells.harmonic(1).psi(1, grid.x), grid, p)
W[64, 40] * pi                                    # -1.0000  one quantum, at the origin
```

## The frame can be in two places too

`frames` · [demo](https://tonyxtyan.github.io/QMKit/demo/reference-frames/)

Only distances between bodies mean anything. From a laboratory C, particles A and B have the positions $x_A, x_B$. From A, the laboratory is at $q_C = -x_A$ and B at $q_B = x_B - x_A$. Put that into the wavefunction:

$$
\psi'(q_B, q_C) = \psi(x_A = -q_C,\; x_B = q_B - q_C)
$$

If A is in two places at once and B is somewhere definite, then seen from A the laboratory and B are both in two places, always in step. A product has become an entangled state:

```python
grid = qm.Grid2D.periodic(n=64, length=16)
at = lambda x, x0: np.exp(-(x - x0)**2 / (4 * 0.4**2))
psi = grid.normalize(grid.product(at(grid.x, -2) + at(grid.x, 2), at(grid.y, 0)))

seen = qm.frames.change(psi)
qm.frames.purity(psi)                             # 1.0000
qm.frames.purity(seen)                            # 0.354
```

A purity of 1/2 would be two sharp places. It is lower because A is a little blurred in each of them, and hands that blur to all it sees. Superposition and entanglement depend on who looks. The distances, and their probabilities, do not.
