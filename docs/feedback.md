# Measurement and feedback

Watch an atom, work out where it is, and push it back. Two questions decide how well that goes: what a look says, and what it does to the atom. This page derives both from one assumption, shows how `lindblad.monitor` and `feedback.oscillator` turn them into steps, and finds the force and the strength that cool best. [Feedback cooling](https://tonyxtyan.github.io/QMKit/demo/feedback-cooling/) and [Calming a condensate](https://tonyxtyan.github.io/QMKit/demo/calm-condensate/) show it at work.

```python
import math
import numpy as np
import qmkit as qm
```

```js
import * as qm from "./qmkit.js";
```

```julia
import QMKit as qm
```

```wl
Needs["QMKit`"]
```

## One weak look

Let a meter show a number $r$ that is Gaussian around the position $x$, and the more spread out the shorter the look. A look of length $dt$ at the strength $k$ multiplies the wave by

```math
\psi(x) \to e^{-k\,dt\,(r - x)^2}\,\psi(x)
```

That is the only assumption. The rest follows.

**What it says.** The chance of $r$ is the square of the factor, averaged over $|\psi|^2$. So $r$ has the variance $`1/(4k\,dt)`$ around $x$, and a run of looks gives $x$ with white noise of density $1/4k$.

**What it does.** Average over every $r$. The coherence between $x$ and $x'$ is left with

```math
\int e^{-k\,dt\,[(r - x)^2 + (r - x')^2]}\,dr \;\propto\; e^{-k\,dt\,(x - x')^2/2}
```

which is a random kick of the momentum: $\langle p^2\rangle$ grows by $\hbar^2k$ a unit of time.

**The two together.** The noise of the record times the rate of the kicks is $\frac{1}{4k}\cdot\hbar^2k = \hbar^2/4$ at any strength. That is the uncertainty relation for a watched position. If only a share $\eta$ of the light is seen, the rest is a second look whose result nobody reads: the kicks stay, the noise becomes $1/4\eta k$, and the product $\hbar^2/4\eta$.

The same holds for anything that can be looked at. Here it is a spin that is up or down, $x = \pm1$, with the look written out by hand:

```python
r = 3.7947                                                  # what the meter shows is 2x and noise
wave = np.exp(-0.1 * (r / 2 - np.array([1, -1])) ** 2)      # k = 1, dt = 0.1, from equal parts of both
wave[0] ** 2 / (wave ** 2).sum()                            # 0.8202

look = qm.lindblad.monitor(np.zeros((2, 2)), [np.diag([1, -1])], dt=0.1)
abs(look.follow([1, 1], record=[r])[0]) ** 2                # 0.8202
```

```js
const r = 3.7947;                                           // what the meter shows is 2x and noise
const [up, down] = [1, -1].map((x) => Math.exp(-0.1 * (r / 2 - x) ** 2) ** 2);  // k = 1, dt = 0.1, from equal parts of both
up / (up + down);                                           // 0.8202

const look = qm.lindblad.monitor({ H: [0, 0, 0, 0], jumps: [[1, 0, 0, -1]], dt: 0.1 });
look.follow([1, 1], { record: [r] }).re[0] ** 2;            // 0.8202
```

```julia
r = 3.7947                                                  # what the meter shows is 2x and noise
wave = exp.(-0.1 .* (r / 2 .- [1, -1]) .^ 2)                # k = 1, dt = 0.1, from equal parts of both
wave[1]^2 / sum(abs2, wave)                                 # 0.8202

look = qm.Lindblad.monitor(zeros(2, 2), [[1 0; 0 -1]], 0.1)
abs2(qm.follow(look, [1, 1], [r])[1])                       # 0.8202
```

```wl
r = 3.7947;                                                 (* what the meter shows is 2x and noise *)
wave = Exp[-0.1 (r/2 - {1, -1})^2];                         (* k = 1, dt = 0.1, from equal parts of both *)
wave[[1]]^2/Total[wave^2]                                   (* 0.8202 *)

look = LindbladMonitor[{{0, 0}, {0, 0}}, {{{1, 0}, {0, -1}}}, 0.1];
Abs[look["follow", {1, 1}, {r}][[1]]]^2                     (* 0.8202 *)
```

`lindblad.monitor` takes any matrix $L$ for what is watched. Its record is $`\sqrt\eta\,\langle L + L^\dagger\rangle`$ and noise of density 1, so for a position $`L = \sqrt k\,x`$ and the record is $2\sqrt{\eta k}$ times the $r$ from above. `feedback` divides that out and gives $x$. Papers choose differently, and [`conventions`](units.md#one-number-for-another) translates.

## From looks to an equation

Let $dt \to 0$. Then $`r\,dt = \langle x\rangle dt + dW/2\sqrt k`$ with $dW^2 = dt$, and to first order in $dt$ the look above, followed by the normalisation, is

```math
d\rho = \mathcal L\rho\,dt + \sqrt\eta\,\big(L\rho + \rho L^\dagger - \langle L + L^\dagger\rangle\rho\big)\,dW,
\qquad
\mathcal L\rho = -\frac i\hbar[H, \rho] + L\rho L^\dagger - \tfrac12\{L^\dagger L, \rho\}
```

The first part is the loss of [`lindblad.evolve`](small-systems.md#loss), and averaging over $dW$ leaves only that. The second is what one learns. It has $\langle L + L^\dagger\rangle$ in it, so it is not linear in $\rho$. It becomes linear if the state may lose its norm:

```math
d\tilde\rho = \mathcal L\tilde\rho\,dt + \mathcal B\tilde\rho\,dY,
\qquad
\mathcal B\rho = \sqrt\eta\,(L\rho + \rho L^\dagger)
```

where $dY$ is the record times $dt$. The trace of $\tilde\rho$ says how likely the record was, and $`\rho = \tilde\rho/\mathrm{Tr}\,\tilde\rho`$.

## A step of the equation

If nothing got in the way of anything else, the linear equation would be solved by one exponential. Itô's rule $dY^2 = dt$ takes $\frac12\mathcal B^2$ off the part with $dt$:

```math
\tilde\rho \to e^{D\,dt + \mathcal BY}\tilde\rho,
\qquad
D = \mathcal L - \tfrac12\mathcal B^2
```

`lindblad.monitor` splits it the way a split-step solver splits kinetic and potential energy:

```math
\tilde\rho \to e^{D\,dt/2}\,e^{\mathcal BY}\,e^{D\,dt/2}\,\tilde\rho
```

Each of the three maps keeps a state a state:

- $e^{\mathcal BY}\rho = K\rho K^\dagger$ with $`K = e^{\sqrt\eta\,YL}`$.
- $D\rho = G\rho + \rho G^\dagger + (1 - \eta)L\rho L^\dagger$ with $G = -\frac i\hbar H - \frac12L^\dagger L - \frac12\eta L^2$. That has the form of a loss equation, but for the trace, so $`e^{D\,dt/2}`$ keeps $\rho$ positive as well.
- Where $\eta = 1$ the last term is gone, and a pure state stays one. The step then works on $\psi$ and not on $\rho$.

With several jumps the $\mathcal B$'s go there and back, $\frac12, \frac12, \dots, 1, \dots, \frac12, \frac12$. Every exponential is a power series, in pieces short enough that no digits cancel. After each piece the state is made whole again, because its likelihood can leave the range of numbers while the state does not.

One more thing is taken out first. The middle $`c = \mathrm{Tr}\,L/n`$ of a jump says nothing about the state. $L - c$, with $\frac{i\hbar}2(c^*L - cL^\dagger)$ added to $H$, moves the same states and only takes $`2\sqrt\eta\,\mathrm{Re}\,c`$ off the record.

**The record of a step** is drawn from one normal number $\xi$ for each jump, which the caller gives, so that all languages can make the same run. Its mean is $`\sqrt\eta\,\langle L + L^\dagger\rangle`$ halfway through the step, and its spread has the first correction for how much the state itself is unsure of. The formula is in the [API](../spec/api.md#lindblad).

### Why not Euler's rule

Because it does not give states. Put $H = 0$, $L = \sigma_z$, $\eta = 1$ and an arrow along $x$ into the equation, and add up one step. The arrow becomes

```math
(1 - 2\,dt,\; 0,\; 2\,dW), \qquad \text{length}^2 = 1 + 4\,(dW^2 - dt) + 4\,dt^2
```

It is longer than 1 whenever $dW^2 > dt$, which is one step in three, however short the step. A chance below 0 follows, and since the equation is quadratic in $\rho$, the error can feed itself and run away. The map $\rho \to M\rho M^\dagger$ of Rouchon and Ralph, with the terms of $dY^2$ in $M$, cures that. It is right to first order in $dt$. The split above is as safe and one order better on average.

### How far off a step is

The mean of one step over the noise ought to be $`e^{\mathcal L\,dt}\rho`$. This is by how much the largest entry misses, for a spin with $H = \sigma_x$, $`L = 0.7\,\sigma_z`$, $\eta = 0.6$ and $\psi = (0.6, 0.8i)$:

| $dt$ | Euler | Rouchon and Ralph | `lindblad.monitor` |
|---|---|---|---|
| 0.1 | $8.2\cdot10^{-3}$ | $3.6\cdot10^{-3}$ | $3.3\cdot10^{-5}$ |
| 0.05 | $2.1\cdot10^{-3}$ | $1.0\cdot10^{-3}$ | $4.4\cdot10^{-6}$ |
| 0.025 | $5.4\cdot10^{-4}$ | $2.6\cdot10^{-4}$ | $7.9\cdot10^{-7}$ |

The first two columns fall as $dt^2$. The last falls as $dt^3$ once $dt$ is small, so the mean of a run is right to $dt^2$. Two watched jumps that do not commute cost one order. A single run is another matter. The record gives one number for each step and not what happened inside, so no rule can follow it more closely than about $dt$.

## An oscillator needs no matrix

For $H = p^2/2m + \frac12m\omega^2x^2$ and a watched position a Gaussian state stays one, because the look multiplies by a Gaussian. Five numbers hold it. Write $V_x$, $V_p$ and $C$ for the variances and the covariance, $K = k + h$ for all that kicks, with $h$ the `heating` that nobody sees, and $F$ for the force. The equation for $\rho$ gives

```math
\begin{aligned}
d\langle x\rangle &= \langle p\rangle\,dt/m + 2\sqrt{\eta k}\,V_x\,dW \\
d\langle p\rangle &= (F - m\omega^2\langle x\rangle)\,dt + 2\sqrt{\eta k}\,C\,dW
\end{aligned}
```

```math
\begin{aligned}
\dot V_x &= 2C/m - 4\eta k\,V_x^2 \\
\dot V_p &= -2m\omega^2C + \hbar^2K - 4\eta k\,C^2 \\
\dot C &= V_p/m - m\omega^2V_x - 4\eta k\,V_xC
\end{aligned}
```

There is noise in the means only. What is known about the oscillator does not depend on what the record says, nor on the force. This is the Kalman filter of a classical particle, with a kick that the uncertainty relation asks for.

**Where it settles.** Set the last three rates to 0. The second gives $C$, then the first $V_x$ and the third $V_p$:

```math
C = \frac{\hbar^2K}{m\omega^2 + \sqrt{m^2\omega^4 + 4\eta k\,\hbar^2K}},
\qquad
V_x = \sqrt{\frac{2C}{4\eta k\,m}},
\qquad
V_p = m\,V_x\,(m\omega^2 + 4\eta k\,C)
```

They multiply out to $V_xV_p - C^2 = \hbar^2K/4\eta k$, so the purity is $\sqrt{\eta k/K}$. All the light and no other heating make the state pure, whatever it was. These are `variances` and `purity`. Whatever was wrong at the start fades from the variances at the rate $`4\eta k\,V_x`$ in the end, and from the means at half of it.

**An exact step.** Over a step of any length, the place, the momentum and the area $`\int x\,dt`$ under the path are Gaussian together, with the force and the kicks in them, and sines and cosines say how. The record is the area divided by $dt$, with noise of variance $`1/4\eta k\,dt`$. Conditioning a Gaussian on one of its numbers is exact too, and that is the step of `stepper`. So $dt$ limits only how often the force changes. Differences such as $a - \sin a$ are summed as a series where $`a = \omega\,dt`$ is small, or the kicks would lose their digits.

## The best force

Let the force cost something, or an infinite one is best: make $\langle\text{energy}\rangle + \lambda\langle F^2\rangle$ least. The variances do not depend on the force, so it can only work on the means, and the best one is linear in them:

```math
F = -g\,\langle p\rangle - m\,s\,\langle x\rangle
```

A cost to go that is quadratic in $\langle x\rangle$ and $\langle p\rangle$ leaves two equations for $g$, $s$ and $\lambda$:

```math
2\lambda m\,(2\omega^2s + s^2) = \omega^2,
\qquad
2\lambda m\,(g^2 - 2s) = 1
```

Divide one by the other and the price is gone: $g^2 = 4s + s^2/\omega^2$. So there is one stiffness for each gain,

```math
s = \frac{\omega\,g^2}{\sqrt{4\omega^2 + g^2} + 2\omega}
```

and `control(gain)` takes it unless you give another. The means still wander, because each record moves them by $`2\sqrt{\eta k}\,(V_x, C)`$. The variance of that is a linear equation, and `energy` is what both add up to.

A very hard force stops $\langle p\rangle$ at once and lets $\langle x\rangle$ slide back at the rate $\omega$. The wander left is $`\langle x\rangle^2 = 4\eta k\,V_x^2/2\omega = C/m\omega`$, which costs $\omega C$ in all, and the least energy that any force can hold is

```math
\text{floor} = m\omega^2V_x + 2\eta k\,V_xC + \omega C
```

## The best strength

As long as the kicks are weak, $`4\eta k\,\hbar^2K \ll m^2\omega^4`$, the floor is about

```math
\frac{\hbar\omega}2\sqrt{\frac{k + h}{\eta k}}
```

Without other heating it falls to $\hbar\omega/2\sqrt\eta$ as the look gets weaker: $\tfrac12 \hbar\omega$ if all the light is seen, for whoever has the time. With other heating $h$ a weak look loses the atom and a strong one heats it, and there is a best strength between:

```python
floor = lambda k: qm.feedback.oscillator(strength=k, efficiency=0.6, heating=0.1).floor
best = min((k / 100 for k in range(1, 200)), key=floor)
best                                                        # 0.22  twice what heats it besides
floor(best)                                                 # 0.9479  in ħω
floor(best / 10), floor(best * 10)                          # (1.5822, 1.5010)
```

```js
const floor = (k) => qm.feedback.oscillator({ strength: k, efficiency: 0.6, heating: 0.1 }).floor;
const strengths = Array.from({ length: 199 }, (_, i) => (i + 1) / 100);
const best = strengths.reduce((a, b) => (floor(b) < floor(a) ? b : a));
best;                                                       // 0.22  twice what heats it besides
floor(best);                                                // 0.9479  in ħω
[floor(best / 10), floor(best * 10)];                       // [1.5822, 1.5010]
```

```julia
floor_at(k) = qm.Feedback.oscillator(strength = k, efficiency = 0.6, heating = 0.1).floor
best = argmin(floor_at, (1:199) ./ 100)
best                                                        # 0.22  twice what heats it besides
floor_at(best)                                              # 0.9479  in ħω
(floor_at(best / 10), floor_at(best * 10))                  # (1.5822, 1.5010)
```

```wl
floor[k_] := FeedbackOscillator[k, 0.6, 0.1]["floor"];
best = First[MinimalBy[Range[199]/100., floor]];
best                                                        (* 0.22  twice what heats it besides *)
floor[best]                                                 (* 0.9479  in hbar omega *)
{floor[best/10], floor[10 best]}                            (* {1.5822, 1.5010} *)
```

## Two algorithms, one answer

The formulas for the oscillator and the matrices for anything know nothing of each other in the code. So one can check the other. Here the oscillator is steered for ten steps by formula, and then its records and forces are given to a density matrix of 30 levels. The heating is a second jump that nobody watches:

```python
bead = qm.feedback.oscillator(strength=0.1, efficiency=0.6, heating=0.1)
loop, steps = bead.control(gain=0.5), bead.stepper(dt=0.05)

a = qm.fock.lower(30)
x, H = (a + a.T) / math.sqrt(2), np.diag(np.arange(30) + 0.5)
watch = qm.lindblad.monitor(H, [math.sqrt(0.1) * x] * 2, dt=0.05, efficiency=[0.6, 0], drives=[-x])

known, rho = bead.thermal(0), np.diag([1.0] + [0] * 29)
for noise in [1, -0.5, 2, 0.3, -1.2] * 2:
    force = loop.force(known)
    seen = steps.step(known, noise, force)
    known = seen["state"]
    rho = watch.follow(rho, record=[2 * math.sqrt(0.06) * seen["record"], 0], drive=[force])

known["x"], bead.energy(known)                              # (0.1616, 0.5505)
[qm.density.expect(rho, of).real for of in (x, H)]          # [0.1616, 0.5505]
```

```js
const bead = qm.feedback.oscillator({ strength: 0.1, efficiency: 0.6, heating: 0.1 });
const [loop, steps] = [bead.control({ gain: 0.5 }), bead.stepper({ dt: 0.05 })];

const n = 30;
const x = Float64Array.from({ length: n * n }, (_, q) => (Math.abs((q % n) - Math.floor(q / n)) === 1 ? Math.sqrt(Math.max(q % n, Math.floor(q / n)) / 2) : 0));
const H = Float64Array.from({ length: n * n }, (_, q) => (q % (n + 1) ? 0 : q / (n + 1) + 0.5));
const jump = x.map((v) => Math.sqrt(0.1) * v);
const watch = qm.lindblad.monitor({ H, jumps: [jump, jump], dt: 0.05, efficiency: [0.6, 0], drives: [x.map((v) => -v)] });

let known = bead.thermal(0);
let rho = Float64Array.from({ length: n * n }, (_, q) => (q ? 0 : 1));
for (const noise of [1, -0.5, 2, 0.3, -1.2, 1, -0.5, 2, 0.3, -1.2]) {
  const force = loop.force(known);
  const seen = steps.step(known, { noise, force });
  known = seen.state;
  rho = watch.follow(rho, { record: [2 * Math.sqrt(0.06) * seen.record, 0], drive: [force] });
}

[known.x, bead.energy(known)];                              // [0.1616, 0.5505]
[x, H].map((of) => qm.density.expect(rho, of).re);          // [0.1616, 0.5505]
```

```julia
bead = qm.Feedback.oscillator(strength = 0.1, efficiency = 0.6, heating = 0.1)
loop, steps = qm.control(bead, 0.5), qm.stepper(bead, 0.05)

a = qm.Fock.lower(30)
x, H = (a + a') / sqrt(2), [(i == j) * (i - 0.5) for i in 1:30, j in 1:30]
watch = qm.Lindblad.monitor(H, [sqrt(0.1) * x, sqrt(0.1) * x], 0.05; efficiency = [0.6, 0], drives = [-x])

function both(known, rho)
    for noise in repeat([1, -0.5, 2, 0.3, -1.2], 2)
        force = qm.force(loop, known)
        known, record = qm.step(steps, known, noise; force)
        rho = qm.follow(watch, rho, [2sqrt(0.06) * record, 0], [force])
    end
    return known, rho
end
known, rho = both(qm.thermal(bead, 0), [Float64(i == j == 1) for i in 1:30, j in 1:30])

(known.x, qm.energy(bead, known))                           # (0.1616, 0.5505)
[real(qm.Density.expect(rho, of)) for of in (x, H)]         # [0.1616, 0.5505]
```

```wl
bead = FeedbackOscillator[0.1, 0.6, 0.1];
{loop, steps} = {bead["control", 0.5], bead["stepper", 0.05]};

a = N[FockLower[30]];
{x, h} = {(a + Transpose[a])/Sqrt[2.], DiagonalMatrix[Range[30] - 0.5]};
watch = LindbladMonitor[h, {Sqrt[0.1] x, Sqrt[0.1] x}, 0.05, {0.6, 0}, {-x}];

{known, rho} = Fold[
   Function[{now, noise}, With[{force = loop["force", now[[1]]]}, With[{seen = steps["step", now[[1]], noise, force]},
      {seen["state"], watch["follow", now[[2]], {2 Sqrt[0.06] seen["record"], 0}, {force}]}]]],
   {bead["thermal", 0], DiagonalMatrix[UnitVector[30, 1]]}, Join[#, #] &[{1, -0.5, 2, 0.3, -1.2}]];

{known["x"], bead["energy", known]}                         (* {0.1616, 0.5505} *)
Re[DensityExpect[rho, #]] & /@ {x, h}                       (* {0.1616, 0.5505} *)
```

They differ by $1\cdot10^{-5}$ here and by $2\cdot10^{-6}$ at $dt = 0.02$: that is the matrix step, since the other is exact. The matrix costs the cube of its size for each step. It is for what is not Gaussian, such as a [cat](https://tonyxtyan.github.io/QMKit/demo/cat/), a spin, or a trap that is not a parabola.

## In each language

| | Where | The matrix step | The oscillator |
|---|---|---|---|
| Python | [`lindblad.py`](../python/qmkit/lindblad.py), [`feedback.py`](../python/qmkit/feedback.py) | whole matrices, NumPy | plain numbers |
| JavaScript | [`qmkit.js`](../js/qmkit.js) | only the entries that are not 0 | plain numbers |
| Rust | [`lindblad.rs`](../rust/qmkit-core/src/lindblad.rs), [`feedback.rs`](../rust/qmkit-core/src/feedback.rs) | only the entries that are not 0 | plain numbers |
| Julia | [`lindblad.jl`](../julia/src/lindblad.jl), [`feedback.jl`](../julia/src/feedback.jl) | whole matrices | plain numbers |
| Wolfram | [`SmallSystems.wl`](../wolfram/Kernel/SmallSystems.wl), [`Feedback.wl`](../wolfram/Kernel/Feedback.wl) | whole matrices, `MatrixExp`, numbers only | exact numbers and symbols as well |

The Rust core is also `qmkit_rs` in Python and a WebAssembly module in a page, with the calls above. In Rust itself nothing has a default:

```rust
use qmkit_core::feedback::{Control, Oscillator, Stepper};

fn main() -> qmkit_core::Result<()> {
    let bead = Oscillator::new(0.1, 0.6, 0.1, 1.0, 1.0, 1.0)?; // strength, efficiency, heating, omega, m, hbar
    let (steering, steps) = (Control::new(&bead, 0.5, None)?, Stepper::new(bead, 0.05)?);
    let mut known = bead.thermal(0.0)?;
    for noise in [1.0, -0.5, 2.0, 0.3, -1.2, 1.0, -0.5, 2.0, 0.3, -1.2] {
        (known, _) = steps.step(&known, noise, steering.force(known.x, known.p))?;
    }
    assert_eq!(format!("{:.4} {:.4}", known.x, bead.energy(&known)?), "0.1616 0.5505");
    Ok(())
}
```

In the Wolfram Language a symbol for the strength gives the formula:

```wl
FeedbackOscillator[1/10, 3/5, 1/10]["purity"]               (* Sqrt[3/10] *)
```

## How it is checked

| What | Against |
|---|---|
| A step of `monitor` | 38 reference values worked out with 40 digits, where every map is a matrix on the entries of $\rho$ |
| Its mean over the noise | `evolve`, with every noise there can be weighed by Gauss and Hermite's rule, so that no chance is in it |
| `variances`, `purity`, `stiffness`, `spread`, `energy`, `floor` | 100 reference values from general solvers for filters and for the best control, which know nothing of the formulas above |
| `stepper` | 48 reference values from matrix exponentials for the area and the kicks together, at $dt = 0.01$ and $1.5$ |
| The two against each other | run by run, as above |
| A steered run in the long run | `energy`, over many turns |
| The filter's equations, every closed form and the integrals in `stepper` | the master equation, by [SymPy](../tests/symbolic/feedback.py), with the Python code itself run on symbols. The order of a step of `monitor` [as well](../tests/symbolic/monitor.py) |
| Where the filter settles, the floor, the best force, and that a step always leaves a state | [proofs in Lean](proofs.md#watching-and-steering) |

All five languages have to give the same reference values. [Accuracy and tests](accuracy.md) says how to run it all.

## What is not in it

- **A delay.** The force answers the record at once. In a laboratory it comes late, and before the delay reaches a quarter of a turn the push that was meant to brake goes along with the motion.
- **A force with a limit.** The best force is best for a price on its square, not for a largest value.
- **Many modes.** The condensate demo is one classical wave with noise put in, and says so. Atoms lost from it, and correlations between them, need more.
- **Clicks with a reference beam.** `trajectory` has [clicks](small-systems.md#single-runs), and `monitor` has the limit of many.

## Reading

- K. Jacobs and D. A. Steck, [A straightforward introduction to continuous quantum measurement](https://arxiv.org/abs/quant-ph/0611067), Contemporary Physics 47, 279 (2006), derives the equation from Gaussian looks as here.
- A. C. Doherty and K. Jacobs, [Feedback control of quantum systems using continuous state estimation](https://arxiv.org/abs/quant-ph/9812004), Physical Review A 60, 2700 (1999), has the watched oscillator and its best force.
- P. Rouchon and J. F. Ralph, [Efficient quantum filtering for quantum feedback control](https://arxiv.org/abs/1410.5345), Physical Review A 91, 012118 (2015), has the step that the table compares with.
