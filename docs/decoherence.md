# Three ways to decohere

Decoherence is often drawn as an arrow that sinks to the centre of the Bloch ball. That is one kind out of several. [The lab](https://tonyxtyan.github.io/QMKit/demo/decoherence/) puts three side by side, and shows what each does to all states of a qubit at once. This page derives what the pictures show. The code is [`demos/parts/qubit-noise.js`](../demos/parts/qubit-noise.js), on top of [`lindblad`](small-systems.md#loss).

## The ball of states

A state of a qubit is a density matrix, and every one of them can be written as

```math
\rho = \tfrac12\big(1 + x\sigma_x + y\sigma_y + z\sigma_z\big), \qquad r^2 = x^2 + y^2 + z^2 \le 1.
```

So the states fill a ball. The pure ones are its surface, state 0 at the top and state 1 at the bottom. The purity is $`\mathrm{Tr}\,\rho^2 = \tfrac12(1 + r^2)`$, which is 1 on the surface and one half at the centre.

Whatever happens to a qubit that is not measured is linear in $`\rho`$. If it were not, two ways to prepare the same $`\rho`$ could be told apart. So the arrow $`\mathbf r = (x, y, z)`$ goes to $`M\mathbf r + \mathbf b`$ with a real matrix $M$, and the ball becomes an ellipsoid inside itself. That ellipsoid is what the lab draws. If the surroundings forget at once, $`\rho`$ obeys

```math
\dot\rho = -\frac i\hbar[H, \rho] + \sum_j\Big(L_j\rho L_j^\dagger - \tfrac12\{L_j^\dagger L_j, \rho\}\Big),
```

and all that is left to say is which jumps $L_j$ there are.

## The three kinds

**Jumps that are Pauli matrices.** For $`L = \sqrt g\,\sigma_z`$ the bracket is $`g(\sigma_z\rho\sigma_z - \rho)`$. That turns the arrow half round about $z$ and takes away the old one, so $x$ and $y$ fall at the rate $2g$ and $z$ stays. The other two axes go the same way.

- **Dephasing** has $`L = \sqrt{\Gamma/2}\,\sigma_z`$. The parts across the axis fall as $`e^{-\Gamma t}`$.
- **Depolarising** has $`\sqrt{\Gamma/4}`$ times each of the three. Every part of the arrow is hit by two of them, so all of it falls as $`e^{-\Gamma t}`$.

**A jump that takes energy.** For $`L = \sqrt\Gamma\,|0\rangle\langle1|`$ the chance of 1 falls at the rate $`\Gamma`$ and goes to 0, while $`\langle0|\rho|1\rangle`$ falls at half that rate. This is **amplitude damping**.

With $`p = 1 - e^{-\Gamma t}`$, the share that is through:

| | $x, y$ | $z$ | Left of the volume | Where it ends |
|---|---|---|---|---|
| Dephasing | $`(1 - p)\,x,\ (1 - p)\,y`$ | $z$ | $(1 - p)^2$ | on the axis, at the height it had |
| Depolarising | $`(1 - p)\,x,\ (1 - p)\,y`$ | $`(1 - p)\,z`$ | $(1 - p)^3$ | at the centre |
| Amplitude damping | $`\sqrt{1 - p}\,x,\ \sqrt{1 - p}\,y`$ | $1 - (1 - p)(1 - z)$ | $(1 - p)^2$ | at state 0 |

This $p$ is the one that textbooks give these channels, except that dephasing is often written with the chance $p/2$ of a flip of the phase.

- **Dephasing** makes a needle. It needs no energy. A fluctuating field that shifts the level spacing does it, and so does anything around the qubit that notices whether it is in 0 or in 1. States on the axis are safe, so noise about another axis has other safe states.
- **Depolarising** makes a smaller ball. It has no preferred direction. It is the usual stand-in when the real noise of a gate isn't known, and seldom what one mechanism does by itself.
- **Amplitude damping** moves the ball as well as squeezing it. An atom that sends out a photon does this, or a circuit that loses its energy to a line.

## A sharp edge or a soft cloud

The ellipsoid has a sharp edge, and that is exact. Every state of the ball has come to a point of it, and none lies outside. It says which states there are, and not how likely each is, because that depends on how the qubit was made.

"As a soft cloud" takes one natural answer. Let the qubit be one part of a larger system, whose other part has $K$ levels, and let the whole be in a pure state picked at random, all alike. Then the density of the qubit's own state is proportional to $`(\det\rho)^{K-2}`$ ([Życzkowski and Sommers 2001](https://arxiv.org/abs/quant-ph/0012101)), and since $`\det\rho = \tfrac14(1 - r^2)`$ that is

```math
P(\mathbf r) \propto (1 - r^2)^{K-2}, \qquad \langle r^2\rangle = \frac{3}{2K + 1}.
```

- **For $K = 2$** the ball is filled evenly.
- **For larger $K$** the qubit is more entangled with the rest, so its state is more mixed and the cloud gathers in the middle. It tends to a Gaussian. The lab starts with $K = 6$.
- **At the surface** the density is 0 for $K > 2$, so the cloud fades out by itself. For $K = 2$ it is not, but there is ever less of the ball to look through towards the rim, so the picture still fades to nothing there. Neither suggests states outside the ball.

The picture looks through the cloud. At the share $`\sqrt s`$ of the way from the middle to the rim it is $(1 - s)^{K - 3/2}$ as thick as in the middle. Noise moves every state by the same linear map, and so this holds on every ellipse that the cloud becomes. The brightness of each picture is set by its thickest place, though the states do crowd together as the cloud gets smaller. The colour is the phase of the mean state along the line of sight in the ideal projection. The renderer adds a small finite screen thickness, so the displayed colour approximates that phase and is quantised; where the transverse mean vanishes, there is no defined phase and the colour fades to grey.

A single state has a soft picture of its own, its Husimi function $`\tfrac{1}{4\pi}(1 + \mathbf r\cdot\mathbf n)`$ on the sphere. For one qubit that is as broad as the sphere itself and no blob, so the lab doesn't use it.

## Pure, mixed, pure again

Cold damping approaches a pure ground state asymptotically. Start at state 1: the arrow goes straight up the axis, is gone at $`t = \ln2/\Gamma`$, and grows again on the other side. When it is gone, the qubit is as likely to have decayed as not, and nobody has looked. At finite positive time the ensemble remains mixed; only in the infinite-time limit is it pure again.

Choose **Purity experiment** beside the ball to start at the excited state. The **Equal populations** checkpoint pauses at the exact half-life (about 0.866 µs at the preset damping rate), and **Near ground** pauses at the end of the 12 µs demonstration. The analytic purity there is approximately 99.986%, not exactly 100%. The sample counts show trajectories near the ground pole (Bloch $z > 1 - 10^{-6}$), not the number of jumps. In the preset each sample lies at one of the two poles, but the counts need not be exactly equal at the half-life; the analytic probabilities are equal.

So the length of the arrow says how much is known of the state. It doesn't say how far decoherence has come.

```python
import numpy as np, qmkit as qm
none, fall = np.zeros((2, 2)), qm.fock.lower(2)
purity = lambda jump, start: [round(qm.density.purity(r), 4) for r in qm.lindblad.evolve(none, [jump], start, times=[np.log(2), 10])]
purity(fall, [0, 1])                                        # [0.5, 0.9999]  mixed on the way, nearly pure at late time
purity(np.diag([1, -1]) / np.sqrt(2), [1, 1])               # [0.625, 0.5]  dephasing does not come back
```

```js
import { density, fock, lindblad } from "./qmkit.js";
const [none, fall] = [[0, 0, 0, 0], fock.lower(2)];
const purity = (jump, rho) => lindblad.evolve({ H: none, jumps: [jump], rho, times: [Math.LN2, 10] }).map((r) => +density.purity(r).toFixed(4));
purity(fall, [0, 1]);                                       // [0.5, 0.9999]  mixed on the way, nearly pure at late time
purity([Math.SQRT1_2, 0, 0, -Math.SQRT1_2], [1, 1]);        // [0.625, 0.5]  dephasing does not come back
```

```julia
import QMKit as qm
using LinearAlgebra
none, fall = zeros(2, 2), qm.Fock.lower(2)
purity(jump, start) = [round(qm.Density.purity(r), digits=4) for r in qm.Lindblad.evolve(none, [jump], start, [log(2), 10])]
purity(fall, [0, 1])                                        # [0.5, 0.9999]  mixed on the way, nearly pure at late time
purity(Diagonal([1, -1]) / sqrt(2), [1, 1])                 # [0.625, 0.5]  dephasing does not come back
```

```wl
Needs["QMKit`"];
none = {{0, 0}, {0, 0}}; fall = FockLower[2];
purity[jump_, start_] := N[DensityPurity /@ LindbladEvolve[none, {N[jump]}, start, {Log[2], 10}]];
purity[fall, {0, 1}]                                        (* {0.5, 0.9999}  mixed on the way, nearly pure at late time *)
purity[DiagonalMatrix[{1, -1}]/Sqrt[2], {1, 1}]             (* {0.625, 0.5}  dephasing does not come back *)
```

In warm surroundings the qubit takes energy in as well. With a share $w$ of the jumps going up, $`\sqrt{\Gamma(1 - w)}\,|0\rangle\langle1|`$ and $`\sqrt{\Gamma w}\,|1\rangle\langle0|`$, it settles at $z = 1 - 2w$. That is a mixture, and for $`w = \tfrac12`$ it is the centre. The lab has $w$ among its advanced settings.

## Why $T_2$ is at most $2T_1$

$T_1$ is the time in which the energy settles, and $T_2$ that in which the phase is lost. Damping alone has $`T_1 = 1/\Gamma`$ and $`T_2 = 2/\Gamma`$. Could a qubit be drawn to state 0 and keep its phase for longer? Say that $x$ and $y$ are multiplied by $a$, and that $1 - z$ is multiplied by $c$. A pure state at a small angle $`\theta`$ from the top then has

```math
r^2 = a^2\sin^2\theta + \big(1 - c\,(1 - \cos\theta)\big)^2 = 1 + (a^2 - c)\,\theta^2 + O(\theta^4),
```

which is outside the ball unless $`a^2 \le c`$. For $a = e^{-t/T_2}$ and $c = e^{-t/T_1}$ that is $`T_2 \le 2T_1`$. Damping sits right at the limit: near the top its ellipsoid touches the ball as closely as anything can. Dephasing on top only shortens $T_2$:

```math
\frac1{T_2} = \frac1{2T_1} + \frac1{T_\varphi}.
```

"All at once" has all three kinds on one qubit. Their rates add up: $`1/T_1 = \Gamma_{\rm damp} + \Gamma_{\rm depol}`$ and $`1/T_2 = \tfrac12\Gamma_{\rm damp} + \Gamma_{\rm depol} + \Gamma_{\rm deph}`$, with dephasing about $z$.

## The same arrow from single qubits

Under "Single qubits" every dot is one qubit with a pure state of its own. None of them ever leaves the surface. What gets shorter is their average, which is the arrow:

```math
\rho(t) = \text{mean of } |\psi(t)\rangle\langle\psi(t)| \text{ over all runs}.
```

Choose **Pure, mixed, pure again**. Drag the time slider or the chart, or focus the chart and use the left and
right arrows. The solid curve follows the purity of the ensemble. Each simulated qubit stays on the surface,
at 100% purity. With the preset's damping rate, the excited population falls to one half at
$`t=\log(2)/0.8\approx0.87`$ µs. The two populations are then equal, the mean arrow vanishes and the ensemble
purity reaches 50%. The counts below the ball are a finite sample. They can differ by a few qubits even
when the two populations in the master equation are equal. Keep going to see why the arrow grows again.

- **Dephasing:** each qubit wanders round the axis by a random angle. If its variance is $`2\Gamma t`$, the mean of $`e^{i\varphi}`$ is $`e^{-\Gamma t}`$.
- **Depolarising:** each makes small random turns about all three axes, with the variance $`\Gamma t`$ about each. The dots spread over the whole surface.
- **Amplitude damping:** in a short time $dt$ a qubit gives off its quantum with the chance $`\Gamma\,|c_1|^2dt`$, and is then in 0. If nothing comes, that is news too. It makes 1 less likely, and the qubit creeps up. In the long run a share $`|c_1|^2`$ of the qubits jumps, with $c_1$ as at the start, and the others get to 0 by creeping alone. After a time $t$ it is $`|c_1|^2(1 - e^{-\Gamma t})`$. That is for cold surroundings: warm ones go on making them jump both ways.

The lab takes 240 steps in a run. Within a step, and at its end, the average is right for each kind of noise by itself. For the turns about all three axes that takes a little care: a turn by a vector of three normal numbers, each with the variance $v$, multiplies the average by

```math
\tfrac13\big(1 + 2(1 - v)\,e^{-v/2}\big) = 1 - v + \tfrac5{12}v^2 - \dots,
```

which is not quite $e^{-v}$. So the lab picks the $v$ that gives $`e^{-\Gamma dt}`$. Where kinds of noise act together that disturb each other, like damping with dephasing about $x$, they take turns within a step, the outer ones in halves before and after. That leaves an error of the order $dt^2$ in the average, less than 0.01 of the ball's radius in the tested settings (not yet a uniform bound). It doesn't get smaller with more dots, while the luck of the dots, about $`1/\sqrt N`$ for $N$ of them, does. The arrow, the ball and the cloud come from the master equation and have neither.

These are not the only runs with that average. Rare sudden flips of the phase give the same dephasing, and light that is measured in another way gives other runs for a damped atom. Only $`\rho`$ is common to all, and it is all that shows in a measurement by someone who doesn't know how a run went.

Nor does decoherence need chance. If the surroundings end up in different states for 0 and for 1, qubit and surroundings are entangled and pure together, while the qubit alone has the same $`\rho`$ as above.

## Next to the neighbours

- [Qubits decohering](https://tonyxtyan.github.io/QMKit/demo/qubit-decoherence/) takes one state of up to 40 qubits and shows how its Wigner function fades.
- The [Bloch sphere](https://tonyxtyan.github.io/QMKit/demo/bloch/) has one qubit under pulses, with $T_1$ and $`T_\varphi`$ among its advanced settings.
- The [cat state](https://tonyxtyan.github.io/QMKit/demo/cat/) loses its fringes to a leak, for light instead of a qubit.

## What is left out

The surroundings forget at once, so there are no revivals and no slow drifts. Slow noise in the phase, which many real qubits have, makes the coherence fall as a Gaussian and not as $`e^{-\Gamma t}`$, and an echo undoes part of it. Rates don't depend on what is done to the qubit. The turning about $z$ is the only Hamiltonian.

## What works it out

"Worked out by", among the advanced settings, picks QMKit in JavaScript or in Rust, [as in most labs](demos.md#what-works-a-lab-out). Both give the same balls to 10 digits, and the same single qubits to the last bit. It makes no difference to the eye, because there is little to do. Measured with Node.js 22 on a cloud server with four cores:

| | JavaScript | Rust |
|---|---|---|
| The master equation for a frame with three balls | 0.20 ms | 0.12 ms |
| A whole run of 160 single qubits under each of the three | 5 ms | not offered |
| Drawing a ball, sharp or soft | 3 to 4 ms | the same |

- **The single qubits** are always worked out in JavaScript. The same loop as WebAssembly from Rust took as long, so the lab has no such copy. A frame that plays on takes one step of the run, under 0.1 ms.
- **A graphics card** has nothing to gain here. The balls are one 3 × 3 matrix each, and a step of a few hundred qubits is over before a card could be asked for it.
- **Most of a frame is drawing**, which is the page's own work with either.

## How it was checked

- The library's solution against every closed form on this page, for states all over the ball, to 12 digits, and no state outside the ball: `tests/js/demos/decoherence.test.mjs`.
- The average of 4,800 single qubits against the arrow, for seven kinds of noise and three times, to four standard errors. Within a step, 40,000 of them at the highest rate and the longest run. The error of the steps themselves without any luck, for 2,160 sets of rates.
- The soft cloud against 40,000 random pure states of a qubit with 2, 3 and 6 levels beside it.
- The table, the soft cloud, the condition for $T_2$ and the averages over runs, starting from the master equation, with SymPy: [`tests/symbolic/decoherence.py`](../tests/symbolic/decoherence.py).
- **In Lean** ([the statements](proofs.md#three-ways-to-decohere)): the table, the condition for $T_2$, the averages over the random turns and the leaks for any number of steps, that four steps of Newton's rule find $v$, and the soft cloud: its density for any $K$, how thick it looks, the mean of $r^2$, and that a linear map keeps its form. The lab's code is [held against these formulas](../lean/bridge/parts/noise.py).
- Most of it once more in the Wolfram Language, by other routes: [`tests/symbolic/decoherence.wls`](../tests/symbolic/decoherence.wls). Nothing rests on that alone.
- In JavaScript and in Rust, for every kind of noise and both ways to show it: `tests/js/backends.test.mjs`.

**Only calculated, not proved in Lean:** the uniform 0.01 assertion for kinds of noise that take turns within a step. The sampled tests found errors below 0.01 over 2,160 sets of rates, four starting arrows, and the whole steps. The parameter-dependent formula below removes the need to sample starting arrows, but its floating-point evaluation is not a formal bound over the entire settings range.

### Exact maximum splitting error at fixed settings

This is a real-arithmetic derivation for the ideal expected channels, not a bound on Monte Carlo fluctuations, floating-point rounding, or the finite Newton iteration for the depolarising random turns. Write the damping rate as $a$, the depolarising rate as $p$, the dephasing rates on the three Cartesian components as $d_x,d_y,d_z$ (zero along the selected axis), and the angular rate as $`\omega=-2\pi`$ times the turning setting. The Bloch equations separate into an $xy$ block and a scalar equation for $z$:

```math
A_{xy}=-kI+Q,\quad k=p+a/2+(d_x+d_y)/2,\quad
Q=\begin{pmatrix}q&-\omega\\\omega&-q\end{pmatrix},\quad q=(d_y-d_x)/2,\quad
\dot z=-Kz+c,\quad K=a+p+d_z,\quad c=a(1-2w).
```

Since $`Q^2=(q^2-\omega^2)I`$, for a step $h$ the exact transverse map is

```math
E(h)=e^{-kh}\left[\cosh(sh)I+\frac{\sinh(sh)}{s}Q\right],\qquad s^2=q^2-\omega^2.
```

Use ordinary sine and cosine when $s$ is imaginary and the limit $h$ for the quotient at zero. The step in the lab is damping half, turning half, dephasing and depolarising, turning half, damping half. Depolarising and dephasing commute, and damping is isotropic in the transverse plane. Hence its transverse map is

```math
S(h)=e^{-(p+a/2)h}R(\omega h/2)
\operatorname{diag}(e^{-d_xh},e^{-d_yh})R(\omega h/2).
```

Both $z$ maps have exactly the same linear factor $e^{-Kh}$. The exact and split translations, respectively, are

```math
e_z(h)=c\frac{1-e^{-Kh}}{K},\qquad
s_z(h)=(1-2w)(1-e^{-ah/2})(1+e^{-(a/2+p+d_z)h}).
```

The quotient has limit $h$ when $K=0$. The damping half steps give the two terms in $s_z$; no rotation or depolarisation adds a translation. After $n$ full steps and a fractional final step of duration $f$, the transverse difference is $D=S(f)S(h)^n-E(f)E(h)^n$ and the longitudinal difference does not depend on the starting arrow:

```math
b_z=e^{-Kf}(s_z(h)-e_z(h))\sum_{j=0}^{n-1}e^{-Kjh}+s_z(f)-e_z(f).
```

The squared error from an initial Bloch vector is therefore $`\|D(x,y)^T\|^2+b_z^2`$. Its maximum on the unit ball is exactly

```math
\sqrt{\lambda_{\max}(D^TD)+b_z^2}.
```

Indeed, the transverse length is at most one, and equality is attained by a unit right singular vector of $D$ in the equatorial plane. [The independent JavaScript check](../tests/js/demos/decoherence-bound.test.mjs) evaluates this expression and compares it with the actual mean-map composition, including a fractional step. It still remains to formalise the expression in Lean and bound its maximum over the allowed settings and times, including numerical error if a claim about the running code is desired.

### Why the ideal projected hue is a mean phase

Let $B$ be the two rows of the affine Bloch map seen by the camera, after subtracting the projected translation. Assume the rows have rank two. At projected coordinate $y$, the minimum-norm preimage is $u_0=B^T(BB^T)^{-1}y$. Every preimage is $u_0+tv$ for a unit vector $v$ in the kernel of $B$, orthogonal to $u_0$. The cloud density on this chord is proportional to $`(1-\|u_0\|^2-t^2)^{K-2}`$ on a symmetric interval. Its first moment in $t$ is zero by oddness. Thus its conditional mean is $u_0$ and the mean after the affine map is $Mu_0+b$. The hue uses the argument of its $x+iy$ component when that is nonzero. This is the phase of the mean, not a mean of individual phases. The conditional mean is defined for interior rays with positive column density. With a singular projection this argument requires a separate lower-rank treatment.

In `seen.middle` the actual calculation instead uses $`B^T(BB^T+\epsilon I)^{-1}y`$, where $`\epsilon=(1.3/\text{globe radius})^2`$ makes very thin ellipsoids remain visible. The equality to the unregularised chord mean is therefore exact only as this regularisation tends to zero for a rank-two projection. Hue quantisation and the pale colour near zero coherence are additional display choices. The ideal symmetry result is not yet formalised in Lean.
