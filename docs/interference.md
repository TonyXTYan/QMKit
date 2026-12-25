# Interference and entanglement

One rule runs through this page. If nothing records which way something happened, add the amplitudes and then square. If anything does, square first and then add. Entanglement is what such a record is made of.

The examples are in Python, Julia and the Wolfram Language. In JavaScript the names are Python's in camelCase, and [the API](../spec/api.md#naming) says which arguments go into the options object.

```python
import math
import numpy as np
import qmkit as qm

pi = math.pi
```

```julia
import QMKit as qm
```

```wl
Needs["QMKit`"]
```

## Every path adds an arrow

`paths` · [lab](https://tonyxtyan.github.io/QMKit/demo/path-integral/)

A free particle goes from $a$ to $b$ in a time $t$. Each path adds an arrow $e^{iS/\hbar}$ with its action $`S = \int \tfrac12 mv^2\,dt`$. For the straight path $S = m(b-a)^2/2t$, and the sum over all of them is the propagator

```math
K(b, a; t) = \sqrt{\frac{m}{2\pi i\hbar t}}\; e^{im(b-a)^2/2\hbar t}
```

Look at paths with one kink, at $y$ at the time $t_1$. The action is least on the straight line, at $y_s$, and grows as a square beside it:

```math
S(y) = S(y_s) + \frac{m}{2}\,\frac{t_1 + t_2}{t_1 t_2}\,(y - y_s)^2
```

Near $y_s$ the arrows point the same way and add up. Further out they turn ever faster and cancel. The extra action reaches $\pi\hbar$, an arrow pointing back, at a distance `zone` from the line:

```python
kinked = qm.paths.kinked(t1=1, t2=1)
kinked.zone                                       # 1.7725
kinked.opening(0, 0, -math.inf, math.inf)         # 0.19947-0.19947j
kinked.whole.kernel(0, 0)                         # 0.19947-0.19947j
```

```julia
kinked = qm.Paths.kinked(t1 = 1, t2 = 1)
kinked.zone                                       # 1.7725
qm.opening(kinked, 0, 0, -Inf, Inf)               # 0.19947 - 0.19947im
qm.kernel(kinked.whole, 0, 0)                     # 0.19947 - 0.19947im
```

```wl
kinked = PathsKinked[1, 1];
kinked["zone"]                                    (* Sqrt[Pi] *)
N[kinked["opening", 0, 0, -Infinity, Infinity]]   (* 0.19947 - 0.19947 I *)
N[kinked["whole"]["kernel", 0, 0]]                (* 0.19947 - 0.19947 I *)
```

Added up over all $y$, the paths with one kink already give the exact propagator. That is because two propagators in a row are one, and it is why the integral can be cut into as many slices as you like.

For large $m$ or small $\hbar$ the zone shrinks onto the straight line, and that is classical mechanics.

Drawing paths at random does not work well. With $n$ free kinks drawn with weight $e^{-(S - S_0)/\hbar s}$, the mean arrow is $(1 - is)^{-n/2}$, so it shrinks by a constant factor with every kink while the noise does not:

```python
abs(qm.paths.mean_arrow(kinks=20, spread=1))      # 0.03125  one part in 32
```

```julia
abs(qm.Paths.mean_arrow(20, 1))                   # 0.03125  one part in 32
```

```wl
Abs[PathsMeanArrow[20, 1]]                        (* 1/32 *)
```

With slits in the way, let one of the $K$ kinks be on the wall, drawn evenly over the slits, and the others zigzag at random before and after it. The extra action splits into that of the path with this one kink and those of the two zigzags. So the mean arrow is the one-kink sum over the slits times a factor known beforehand, $(1 - is)^{-(K-1)/2}$, and with that factor taken out the pattern on the screen is the exact one. [The lab](https://tonyxtyan.github.io/QMKit/embed/path-integral/?sum=many&wall=two) draws it out of the paths as they come.

### Why the integral settles and a random sum hardly does

For any number of kinks the sum over all paths is a definite number, and with more kinks it tends to the exact one. The free particle hides this, because it is exact from the start. Put the particle in a trap $\tfrac12\omega^2x^2$ (here $m = 1$), cut the time $t$ into $N$ slices of $\varepsilon = t/N$, and take half of the potential at each end of a slice. All integrals over the kinks are Gaussian, and give

```math
K_N(b, a) = \frac{1}{\sqrt{2\pi i\hbar B_N}} \exp\frac{i}{\hbar B_N}\left[\frac{A_N}{2}(a^2 + b^2) - ab\right]
```

with $A_N = \cos N\varphi$, $`B_N = \varepsilon \sin N\varphi / \sin\varphi`$ and $`\cos\varphi = 1 - \varepsilon^2\omega^2/2`$. They tend to $\cos\omega t$ and $\sin(\omega t)/\omega$ with an error that falls as $1/N^2$. The lab shows this as [exact slices](https://tonyxtyan.github.io/QMKit/embed/path-integral/?sum=slices).

What a random sum adds is the scatter of chance, $1/\sqrt n$ after $n$ paths. The mean arrow has to stand out from it, and for $s = 1$ that takes some $9 \cdot 2^{K/2}$ paths for three times the scatter. So it settles for any number of kinks, only ever later, and in the limit never. The lab's [infinite kinks](https://tonyxtyan.github.io/QMKit/embed/path-integral/?sum=infinite) are a picture of that limit, cut off at 1,023 kinks to be drawn, and no calculation of it.

In [imaginary time](https://tonyxtyan.github.io/QMKit/embed/path-integral/?sum=many&imaginary=yes&wall=two), $t = -i\tau$, the arrow becomes the weight $e^{-S/\hbar}$. Paths can then be drawn as often as their weights say, and nothing cancels: the number of paths needed does not depend on the number of kinks. But the sum is then the kernel of diffusion and not the amplitude. Through two slits it is the sum of two hills, without fringes.

## A record of the path

`eraser` · [lab](https://tonyxtyan.github.io/QMKit/demo/eraser/)

A particle passes two slits, and a partner is left in state $|0\rangle$ or $|1\rangle$ according to which: $(|A\rangle|0\rangle + |B\rangle|1\rangle)/\sqrt2$. On the screen the two ways have the amplitudes $\psi_A(x)$ and $\psi_B(x)$, and the density is $\tfrac12(|\psi_A|^2 + |\psi_B|^2)$. The cross term comes with $\langle 0|1\rangle = 0$, so there are no fringes.

Now ask the partner in a tilted basis, $|+\rangle = \cos\frac\theta2|0\rangle + e^{i\varphi}\sin\frac\theta2|1\rangle$ and its opposite. Among the particles whose partner said $+$, the state is a sum of both ways again, and

```math
P_\pm(x) = \tfrac12 P(x)\left[1 \pm \sin\theta\cos\!\left(\frac{2\pi x}{\Lambda} - \varphi\right)\right]
```

```python
slits = qm.eraser.slits(separation=0.1, width=0.02)
read = slits.joint(5, theta=0)                    # the partner names the slit
read["plus"] == read["minus"]                     # True  no fringes in either half

asked = slits.joint(5, theta=pi / 2)              # the partner is asked for something else
asked["plus"] / slits.total(5)                    # 0.0000  half a fringe from the middle: dark
asked["minus"] / slits.total(5)                   # 1.0000  and bright in the other half
```

```julia
slits = qm.Eraser.slits(separation = 0.1, width = 0.02)
read = qm.joint(slits, 5, theta = 0)              # the partner names the slit
read.plus == read.minus                           # true  no fringes in either half

asked = qm.joint(slits, 5, theta = π / 2)         # the partner is asked for something else
asked.plus / qm.total(slits, 5)                   # 0.0000  half a fringe from the middle: dark
asked.minus / qm.total(slits, 5)                  # 1.0000  and bright in the other half
```

```wl
slits = EraserSlits[1/10, 1/50];
read = slits["joint", 5, 0];                      (* the partner names the slit *)
read["plus"] == read["minus"]                     (* True  no fringes in either half *)

asked = slits["joint", 5, Pi/2];                  (* the partner is asked for something else *)
asked["plus"]/slits["total", 5]                   (* 0  half a fringe from the middle: dark *)
asked["minus"]/slits["total", 5]                  (* 1  and bright in the other half *)
```

The two halves always add up to $P(x)$, whatever $\theta$ is ([proof](proofs.md#a-record-of-the-path)). So the screen alone never shows what was done with the partner, and nothing travels back in time. Fringes and knowledge share one budget, $V^2 + D^2 \le 1$:

```python
V, D = qm.eraser.visibility(pi / 4), qm.eraser.distinguishability(pi / 4)
V**2 + D**2                                       # 1.0000
```

```julia
V, D = qm.Eraser.visibility(π / 4), qm.Eraser.distinguishability(π / 4)
V^2 + D^2                                         # 1.0000
```

```wl
{v, d} = {EraserVisibility[theta], EraserDistinguishability[theta]};
Simplify[v^2 + d^2, Element[theta, Reals]]        (* 1  at every angle *)
```

## Correlations no list can hold

`bell` · [lab](https://tonyxtyan.github.io/QMKit/demo/bell/)

Two spins in the singlet state are measured along $a$ and $b$. The state looks the same from every direction, so the correlation depends on the angle between them only, and it is $E = -\cos(a - b)$.

Suppose instead that each pair carries its answers with it, $A, A', B, B' = \pm1$ for two settings on each side. Then for every pair

```math
AB - AB' + A'B + A'B' = A(B - B') + A'(B + B') = \pm2
```

because one bracket is 0 and the other $\pm2$. An average of such numbers lies between $-2$ and $2$ ([proof](proofs.md#bells-inequality)). The singlet does not:

```python
settings = [(0, pi/4), (0, 3*pi/4), (pi/2, pi/4), (pi/2, 3*pi/4)]
qm.bell.chsh([qm.bell.correlation(a, b) for a, b in settings])         # 2.8284
qm.bell.chsh([qm.bell.local_correlation(a, b) for a, b in settings])   # 2.0000
```

```julia
settings = [(0, π / 4), (0, 3π / 4), (π / 2, π / 4), (π / 2, 3π / 4)]
qm.Bell.chsh([qm.Bell.correlation(a, b) for (a, b) in settings])         # 2.8284
qm.Bell.chsh([qm.Bell.local_correlation(a, b) for (a, b) in settings])   # 2.0000
```

```wl
settings = {{0, Pi/4}, {0, 3 Pi/4}, {Pi/2, Pi/4}, {Pi/2, 3 Pi/4}};
BellChsh[BellCorrelation @@@ settings]            (* 2 Sqrt[2] *)
BellChsh[BellLocalCorrelation @@@ settings]       (* 2 *)
```

`local_correlation` is a model that does carry its answers, and it reaches the bound. With white noise mixed in, the singlet's value falls in proportion to its visibility, and passes 2 at $1/\sqrt2$. That too is [proved in Lean](proofs.md#bells-inequality).

From a finite number of pairs, `estimate` gives $S$ and its standard error. The error stays honest for few counts, where the usual formula would claim certainty:

```python
r = qm.bell.estimate([[8, 42, 42, 8], [42, 8, 8, 42], [8, 42, 42, 8], [8, 42, 42, 8]])
r["S"], r["sigma_S"]                              # (2.72, 0.147)
```

```julia
r = qm.Bell.estimate([[8, 42, 42, 8], [42, 8, 8, 42], [8, 42, 42, 8], [8, 42, 42, 8]])
(r.S, r.sigma_S)                                  # (2.72, 0.147)
```

```wl
r = BellEstimate[{{8, 42, 42, 8}, {42, 8, 8, 42}, {8, 42, 42, 8}, {8, 42, 42, 8}}];
N[{r["S"], r["sigma_S"]}]                         (* {2.72, 0.147} *)
```

## Two photons, one mirror

`hom` · [lab](https://tonyxtyan.github.io/QMKit/demo/hong-ou-mandel/)

Two photons meet at a mirror that reflects a share $R$ and passes $T = 1 - R$. One in each output can happen in two ways: both reflected or both passed. Keeping probabilities requires a relative minus sign between them, so for identical photons the amplitude is $R - T$, and at a half mirror it vanishes. They leave together.

As far as the photons differ, the two ways can be told apart, and that share adds up as probabilities do. With the overlap $𝒪 = \operatorname{Tr}\rho_1\rho_2$,

```math
P_\text{coincidence} = R^2 + T^2 \mp 2RT\,𝒪
```

with the upper sign for bosons and the lower one for fermions, which then never leave together. For bosons the formula is [proved in Lean](proofs.md#two-photons-at-a-mirror).

```python
qm.hom.probabilities(1)["coincidence"]                           # 0.0000
qm.hom.probabilities(0)["coincidence"]                           # 0.5000
qm.hom.probabilities(1, statistics="fermions")["coincidence"]    # 1.0000
qm.hom.classical(1)                                              # 0.5000  light pulses dip halfway at most
```

```julia
qm.Hom.probabilities(1).coincidence                              # 0.0000
qm.Hom.probabilities(0).coincidence                              # 0.5000
qm.Hom.probabilities(1, statistics = :fermions).coincidence      # 1.0000
qm.Hom.classical(1)                                              # 0.5000  light pulses dip halfway at most
```

```wl
HomProbabilities[1]["coincidence"]                                (* 0 *)
HomProbabilities[0]["coincidence"]                                (* 1/2 *)
HomProbabilities[1, "statistics" -> "fermions"]["coincidence"]    (* 1 *)
HomClassical[1]                                                   (* 1/2  light pulses dip halfway at most *)
```

`overlap(delay, sigma, …)` works $𝒪$ out for Gaussian packets that differ in arrival, colour, polarisation or purity.

## A picture from light that missed the object

`ghost` · [lab](https://tonyxtyan.github.io/QMKit/demo/ghost/)

One photon of a pair meets an object with a detector behind it that only says "something came". The other goes to a camera. Counting the camera's photons together with the clicks gives a picture of the object.

Sharing a place is enough for that, and needs no entanglement. The difference shows when both sides look at direction instead of place. For two separate particles $`\Delta(x_1 - x_2)\,\Delta(k_1 + k_2) \ge 1`$. An entangled pair can be sharp in both:

```python
entangled = qm.ghost.entangled(delta=0.1, spread=1)
classical = qm.ghost.classical(delta=0.1, spread=1)
entangled.joint("position", (0, 0), (0.05, 0))             # 2.2347
classical.joint("position", (0, 0), (0.05, 0))             # 2.2347
entangled.product, classical.product                       # (0.05, 1.0)
```

```julia
entangled = qm.Ghost.entangled(delta = 0.1, spread = 1)
classical = qm.Ghost.classical(delta = 0.1, spread = 1)
qm.joint(entangled, :position, (0, 0), (0.05, 0))          # 2.2347
qm.joint(classical, :position, (0, 0), (0.05, 0))          # 2.2347
(entangled.product, classical.product)                     # (0.05, 1.0)
```

```wl
entangled = GhostEntangled[0.1, 1];
classical = GhostClassical[0.1, 1];
entangled["joint", "position", {0, 0}, {0.05, 0}]          (* 2.2347 *)
classical["joint", "position", {0, 0}, {0.05, 0}]          (* 2.2347 *)
{entangled["product"], classical["product"]}               (* {0.05, 1.0} *)
```

The joint density in the position plane is the same for the two sources, so there the pictures are the same. In the momentum plane the classical pairs make none, and the entangled ones still do. `ghost.thermal` is the third source, chaotic light, whose pictures stand on a high background.

## A state in two places, and how it fades

`phase_space` · [lab](https://tonyxtyan.github.io/QMKit/demo/cat/)

The Wigner function puts a state on the plane of position and momentum:

```math
W(x, p) = \frac{1}{\pi\hbar}\int \psi^*(x + y)\,\psi(x - y)\,e^{2ipy/\hbar}\,dy
```

Summed over $p$ it is the density in $x$, and the other way round. It can be negative, and there it shows interference that no cloud of points could have.

`cat(alpha)` is an oscillator in two coherent states at once, $|\alpha\rangle + |{-\alpha}\rangle$. $W$ then has two hills with ripples between them. When quanta leak out at a rate $\kappa$, each one that leaves carries a record of the side it came from. The hills fade slowly, as $e^{-\kappa t}$. The ripples are down by

```math
f = \exp\left[-2|\alpha|^2\left(1 - e^{-\kappa t}\right)\right]
```

which at first falls $2|\alpha|^2$ times as fast as the energy:

```python
cat = qm.phase_space.cat(alpha=2, kappa=0.1)
cat.mean_n(1) / cat.mean_n(0)                     # 0.9048  a tenth of the energy is gone
cat.coherence(1)                                  # 0.467   and more than half of the ripples
```

```julia
cat = qm.PhaseSpace.cat(2, kappa = 0.1)
qm.mean_n(cat, 1) / qm.mean_n(cat, 0)             # 0.9048  a tenth of the energy is gone
qm.coherence(cat, 1)                              # 0.467   and more than half of the ripples
```

```wl
PhaseSpaceCat[alpha, "kappa" -> kappa]["coherence", t]     (* E^(-2 (1 - E^(-kappa t)) Abs[alpha]^2)  the formula above *)

cat = PhaseSpaceCat[2., "kappa" -> 0.1];
cat["mean_n", 1]/cat["mean_n", 0]                 (* 0.9048  a tenth of the energy is gone *)
cat["coherence", 1]                               (* 0.467   and more than half of the ripples *)
```

`wigner(psi, grid, p)` does any wavefunction on a periodic grid:

```python
grid = qm.Grid.periodic(n=128, length=20)
p = np.linspace(-4, 4, 81)
W = qm.phase_space.wigner(qm.wells.harmonic(1).psi(1, grid.x), grid, p)
W[64, 40] * pi                                    # -1.0000  one quantum, at the origin
```

```julia
grid = qm.PeriodicGrid(n = 128, length = 20)
p = range(-4, 4, 81)
W = qm.PhaseSpace.wigner(qm.psi.(qm.Wells.harmonic(omega = 1), 1, grid.x), grid, p)
W[65, 41] * π                                     # -1.0000  one quantum, at the origin
```

```wl
grid = GridPeriodic[128, 20];
p = Range[-4, 4, 0.1];
w = PhaseSpaceWigner[WellsHarmonic[1]["psi", 1, grid["x"]], grid, p];
w[[65, 41]] Pi                                    (* -1.0000  one quantum, at the origin *)
```

## The frame can be in two places too

`frames` · [lab](https://tonyxtyan.github.io/QMKit/demo/reference-frames/)

Only distances between bodies mean anything. From a laboratory C, particles A and B have the positions $x_A, x_B$. From A, the laboratory is at $q_C = -x_A$ and B at $q_B = x_B - x_A$. Put that into the wavefunction:

```math
\psi'(q_B, q_C) = \psi(x_A = -q_C,\; x_B = q_B - q_C)
```

If A is in two places at once and B is somewhere definite, then seen from A the laboratory and B are both in two places, always in step. A product has become an entangled state:

```python
grid = qm.Grid2D.periodic(n=64, length=16)
at = lambda x, x0: np.exp(-(x - x0)**2 / (4 * 0.4**2))
psi = grid.normalize(grid.product(at(grid.x, -2) + at(grid.x, 2), at(grid.y, 0)))

seen = qm.frames.change(psi)
qm.frames.purity(psi)                             # 1.0000
qm.frames.purity(seen)                            # 0.354
```

```julia
grid = qm.Grid2D(n = 64, length = 16)
at(x, x0) = exp(-(x - x0)^2 / (4 * 0.4^2))
psi = qm.normalize(grid, qm.product(grid, at.(grid.x, -2) .+ at.(grid.x, 2), at.(grid.y, 0)))

seen = qm.Frames.change(psi)
qm.Frames.purity(psi)                             # 1.0000
qm.Frames.purity(seen)                            # 0.354
```

```wl
grid = Grid2DPeriodic[64, 16];
at[x_, x0_] := Exp[-(x - x0)^2/(4 0.4^2)]
psi = grid["normalize", grid["product", at[grid["x"], -2] + at[grid["x"], 2], at[grid["y"], 0]]];

seen = FramesChange[psi];
FramesPurity[psi]                                 (* 1.0000 *)
FramesPurity[seen]                                (* 0.354 *)
```

A purity of 1/2 would be two sharp places. It is lower because A is a little blurred in each of them, and hands that blur to all it sees. Superposition and entanglement depend on who looks. The distances, and their probabilities, do not.

### A clock at two heights

[the same lab, with `part=clock`](https://tonyxtyan.github.io/QMKit/embed/reference-frames/?part=clock)

The page works out six published schemes, picked with `scheme`. This first one, `held`, has the idea in its plainest form.

A clock is a frame for time, and it can be in two places as well. Gravity makes a clock that is higher by $\Delta h$ run faster by the share $g \Delta h / c^2$. So one that is held for a time $T$ at two heights at once gets entangled with its own height:

```math
\frac{1}{\sqrt 2} \Big( |\text{low}\rangle |\tau\rangle + e^{i \varphi} |\text{high}\rangle |\tau + \Delta\tau\rangle \Big),
\qquad \Delta\tau = \frac{g \Delta h}{c^2} T
```

When the two paths are joined, the contrast of the fringe is how much the two clocks still look alike, $V = |\langle \tau | \tau + \Delta\tau \rangle|$. For two levels at a frequency $f$, half in each, that is

```math
V = |\cos(\pi f \Delta\tau)|
```

It is gone once the hands point opposite ways, and back once they meet again. The best possible look at the clock could tell its heights apart by $D = \sqrt{1 - V^2}$. This is the proposal of [Zych, Costa, Pikovski and Brukner (2011)](https://arxiv.org/abs/1105.4531). The moves up and down are taken to be alike on both paths, and to cancel.

Two phases are easily mixed up here:

- **The whole atom's phase**, $m g \Delta h T / \hbar$, moves the fringe. For strontium at 10 m it turns 21 billion times a second. A potential in flat space, with one time for all, gives the same phase, so by itself it is no sign of slowed time.
- **The clock's lead**, $f \Delta\tau$, is 0.47 of a turn in that second, and it takes the contrast. In other words, a level that is higher by $E$ is heavier by $E/c^2$, so its phase runs a little faster. Each level keeps a whole fringe, and the two slide out of step.

What ticks sets how high and how long it has to be. The first fading needs $`\Delta h \, T = c^2 / 2 g f`$:

| Clock | $f$ | First gone at |
|---|---|---|
| Strontium, ¹S₀ to ³P₀ | 429 THz | 10.7 m × s |
| Helium, 2³S₁ to 2¹S₀ | 193 THz | 23.8 m × s, but the upper level lives for 20 ms |
| Thorium-229, its nucleus | 2020 THz | 2.27 m × s |
| Caesium, its microwave line | 9.19 GHz | 498,000 m × s |

Atoms have been in two places [54 cm apart for about a second](https://www.doi.org/10.1038/NATURE16155), and [for 70 s](https://arxiv.org/abs/2210.07289) at a far smaller distance. The fading itself has so far been [imitated with magnetic fields](https://arxiv.org/abs/1505.05765) in place of gravity.

**Fading for good.** With many parts, each at a rate of its own, $V$ is a product with one factor for each part. It falls like a bell curve, and in practice never comes back. [Pikovski, Zych, Costa and Brukner (2015)](https://arxiv.org/abs/1311.1095) work that out for the heat in a whole object. Whether it explains why large things look classical has been disputed. [Bonder, Okon and Sudarsky](https://arxiv.org/abs/1507.05320) object that a laboratory falling with the object has no gravity to blame. [The authors' answer](https://arxiv.org/abs/1508.03296) is that a laboratory that is held up, like one in a rocket, does see the time differ. On the page the parts' rates are spread evenly between a half and one and a half times the clock's, and all start half in each level.

**The picture.** Space is upwards and time to the right. The back is painted with the phase that a clock at rest there would show, and the pink lines join equal readings. They fan out, because higher clocks tick faster. The clock's own paths run through that in the same colours, with a dial for each at the present moment. Real hands turn some 10¹⁴ times a second, so far fewer turns are drawn. How far one hand is ahead is to scale, and where that is too little to see, the picture says how many times larger it is drawn.

#### Falling, and started on the way

`scheme=falling`, after [Roura (2020)](https://arxiv.org/abs/1810.06744). In a uniform field, the arms of an atom interferometer whose atoms fall freely [gain no lead](https://arxiv.org/abs/1905.09102), however high one is above the other. What the clock gains, the lasers that join the arms take back. Roura's way out is to start the clock in flight, with a flash that comes at the same laboratory time $t_i$ on both arms, a distance $\Delta z$ apart. What is left goes by the time from the start to the top of the flight:

```math
\Delta\tau = \frac{g \Delta z}{c^2} (t_\text{top} - t_i)
```

This moves the fringes of the two levels apart by $2 \pi f \Delta\tau$. For strontium at 1 cm that is 3 mrad for each second, so it is a small shift between two fringes, not a fading. Two runs with different starts give the redshift. "Seen from the clock" is the falling frame. There is no gravity there, both arms are at rest, and the flash comes at a tilt, since the laboratory is moving. The tilt is the same $\Delta\tau$.

#### One twin travels

`scheme=twin`, after [Loriani and others (2019)](https://arxiv.org/abs/1905.09102). This needs no height. One arm stays, the other is kicked away and back twice, at a speed $v = \hbar k / m$. Moving clocks run slow, so with legs of a time $T$ the traveller falls behind by

```math
\Delta\tau = 4 T \, \frac{v^2}{2 c^2} = 2 \Big( \frac{\hbar k}{m c} \Big)^2 T
```

With strontium, 1200 steps of two photons and $T = 325$ ms, nearly all of the contrast goes. With 580 steps and 350 ms, a tenth does. If both arms travel in turn, as in the usual interferometer with three pulses, they come home with the same age, and nothing fades (`route=both`).

#### One clock in three places

`scheme=three`, after [Covey, Pikovski and Borregaard (2025)](https://arxiv.org/abs/2502.12954). One ytterbium clock is shared by three stations, one above the other, in the state $(|100\rangle + |010\rangle + |001\rangle)/\sqrt 3$. Joined again, one of three answers has the chance

```math
P = \frac{2}{3} + \frac{1}{9} \big( \cos \theta_{12} + \cos \theta_{23} + \cos \theta_{13} \big)
```

where each pair of places gives a beat. Steps of 1 km give 57 Hz for neighbours. If gravity were the same all the way up, the lower pair and the upper pair would beat alike. It gets weaker with height, by the bend of spacetime, so the two slip apart at

```math
\Delta f = f \, \frac{2 G M}{c^2} \, \frac{d^2}{r (r + d) (r + 2 d)} \approx 0.018 \text{ Hz}
```

and the sum of the two swells and fades as $`|\cos(\pi \Delta f \, t)|`$. Here `contrast` is that. This is the one scheme of the six where a push of a rocket would not do the same.

#### A photon in two fibres

`scheme=photon`, after [Zych, Costa, Pikovski, Ralph and Brukner (2012)](https://arxiv.org/abs/1206.0965). A photon has no hand, but when it arrives tells the time. In two fibres of length $l$, one $h$ above the other, the upper half comes out earlier by $\Delta\tau = g h l / c^3$, for light at the speed it has in empty space. For a pulse of width $t_\perp$,

```math
V = \exp\big( -(\Delta\tau / t_\perp)^2 \big)
```

A pulse passes once and does not come round again, so nor does the fringe. Here $\sqrt{1 - V^2}$ is for the best possible measurement of the pulse. The moment of arrival alone tells less: at $\Delta\tau = t_\perp$ it is 0.84, against 0.93. The sizes are far off: with 1 km between the fibres, a pulse of 5 fs needs some 14,000 km of each.

#### One squeezed ion

`scheme=ion`, after [Sorci, Foo, Leibfried, Sanner and Pikovski (2026)](https://arxiv.org/abs/2509.09573). One aluminium ion sits in one trap, with no second path and no height. But a squeezed state has many speeds at once, and so many rates of time. Its upper level is heavier by $E / c^2$, so in phase space the cloud that belongs to it turns a little slower. After a time $t$ the two clouds are at an angle $`x = (E / m c^2) \, \omega t / 2`$, and for a squeezing $r$ their overlap is

```math
V = \big( \cos^2 x + \cosh^2(2r) \sin^2 x \big)^{-1/4}
```

At $r = 2.26$ and 20 MHz, 6% is gone after a second. When $x = \pi$ the clouds lie on each other again. This, the three places and the two levels above are [proved in Lean](proofs.md#one-clock-several-times), from the redshifts on.

#### What it does and does not show

**Is it quantum gravity?** No. The field is a fixed, weak one from general relativity, and only the clock is quantum. In most of the schemes a uniform push does the same, and two of them need no gravity. A fringe that fades this way would show that one clock can live through two amounts of time at once. Whether gravity itself can be in two states at once is another question.

**The clock as the frame.** By its own account the clock shows one time, and it is the laboratory that is at two heights with a clock that shows two times. "Seen from" on the page swaps the two accounts, to first order in $g \Delta h / c^2$ and for an ideal clock. That is a relabelling, like the jump above. The fringe is what the laboratory measures, so it is the same in both. [Castro-Ruiz, Giacomini, Belenchia and Brukner (2020)](https://arxiv.org/abs/1908.10165) work out such changes of frame for clocks that also pull on one another, which this does not do.
