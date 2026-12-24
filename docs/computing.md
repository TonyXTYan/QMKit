# Quantum information

Interference put to work: two algorithms, a gate and a protocol. QMKit works them out exactly on an ordinary computer, which is possible because they are small. The examples are in Python, Julia and the Wolfram Language. In JavaScript the names are Python's in camelCase, and [the API](../spec/api.md#naming) says which arguments go into the options object.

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

## Searching

`grover` · [demo](https://tonyxtyan.github.io/QMKit/demo/grover/)

One of $N$ places is right, and a test tells you so when you are there. Start from the even sum $|s\rangle$ of all places. Everything that follows stays in one plane, spanned by the right place $|w\rangle$ and the even sum of the others, and $|s\rangle$ stands at the small angle $\theta = \arcsin(1/\sqrt N)$ from the others.

A step is two mirrors. The test turns the sign of $|w\rangle$, which mirrors the state at the axis of the others. Then every amplitude is mirrored at the mean, which mirrors the state at $|s\rangle$. Two mirrors with an angle $\theta$ between them make a turn by $2\theta$, so after $k$ steps

```math
P_k = \sin^2\big((2k + 1)\theta\big)
```

and the top is reached after about $\frac{\pi}{4}\sqrt N$ steps.

```python
search = qm.grover.search(items=1024)
search.best                               # 25
search.success(25)                        # 0.9995
search.success(50)                        # 0.0002  go on, and it turns away again
search.classical(25)                      # 0.0244  opening 25 places one by one
```

```julia
search = qm.Grover.search(1024)
search.best                               # 25
qm.success(search, 25)                    # 0.9995
qm.success(search, 50)                    # 0.0002  go on, and it turns away again
qm.classical(search, 25)                  # 0.0244  opening 25 places one by one
```

```wl
search = GroverSearch[1024];
search["best"]                            (* 25 *)
N[search["success", 25]]                  (* 0.9995 *)
N[search["success", 50]]                  (* 0.0002  go on, and it turns away again *)
N[search["classical", 25]]                (* 0.0244  opening 25 places one by one *)
```

The gain is a square root because amplitudes grow in step with $k$, and probabilities as their square.

## Finding a period

`shor` · [demo](https://tonyxtyan.github.io/QMKit/demo/shor/)

To split $N$, take a number $a$ and find the period $r$ of $a^x \bmod N$. If $r$ is even, then $a^r - 1 = (a^{r/2} - 1)(a^{r/2} + 1)$ is a multiple of $N$, and unless one bracket is a multiple by itself, each shares a factor with $N$:

```python
r = qm.shor.order(2, 21)
r                                         # 6
qm.shor.factors(2, r, 21)                 # [3, 7]
```

```julia
r = qm.Shor.order(2, 21)
r                                         # 6
qm.Shor.factors(2, r, 21)                 # [3, 7]
```

```wl
r = ShorOrder[2, 21]                      (* 6 *)
ShorFactors[2, r, 21]                     (* {3, 7} *)
```

`order` finds $r$ by trying, which takes too long for a large $N$. A quantum computer holds all $x$ below $Q = 2^t$ at once, computes $a^x$ beside them, and is left with a comb of those that gave the same value: $x_0, x_0 + r, x_0 + 2r, \dots$ A Fourier transform turns the comb into peaks near the multiples of $Q/r$. Where the comb started changes only the phase, so it does not matter.

```python
t = qm.shor.qubits(21)                    # 9  enough that 2^t is at least 21^2
register = qm.shor.register(period=6, qubits=9)
[c for c in range(512) if register.probability(c) > 0.1]    # [0, 85, 171, 256, 341, 427]
```

```julia
t = qm.Shor.qubits(21)                    # 9  enough that 2^t is at least 21^2
register = qm.Shor.register(period = 6, qubits = 9)
[c for c in 0:511 if qm.probability(register, c) > 0.1]     # [0, 85, 171, 256, 341, 427]
```

```wl
t = ShorQubits[21]                        (* 9  enough that 2^t is at least 21^2 *)
register = ShorRegister[6, 9];
Select[Range[0, 511], register["probability", #] > 0.1 &]    (* {0, 85, 171, 256, 341, 427} *)
```

A reading $c$ is near $jQ/r$, so $c/Q$ is near the fraction $j/r$, whose denominator is below $N$. There is only one such fraction that near, because $Q \ge N^2$, and the continued fraction finds it:

```python
qm.shor.period(85, 9, base=2, modulus=21)     # 6
qm.shor.period(171, 9, base=2, modulus=21)    # 0  here j/r is 2/6 = 1/3, and 3 is not a period
qm.shor.chance(2, 21)                         # 0.328
```

```julia
qm.Shor.period(85, 9, 2, 21)              # 6
qm.Shor.period(171, 9, 2, 21)             # 0  here j/r is 2/6 = 1/3, and 3 is not a period
qm.Shor.chance(2, 21)                     # 0.328
```

```wl
ShorPeriod[85, 9, 2, 21]                  (* 6 *)
ShorPeriod[171, 9, 2, 21]                 (* 0  here j/r is 2/6 = 1/3, and 3 is not a period *)
N[ShorChance[2, 21]]                      (* 0.328 *)
```

So one run gives the factors a third of the time, with no second try and no repairs. Better use of a reading would do better.

## A gate between two ions

`ions` · [demo](https://tonyxtyan.github.io/QMKit/demo/ion-gate/)

Two ions in a trap share one motion. Light near its frequency pushes them with a force that depends on their spins: the part of the state with $J = m$ is pushed $m$ times as hard. In the frame of the motion the push turns at the rate $\delta$, so that part goes round a circle in phase space, and after $2\pi/\delta$ it is back where it began.

It is not quite the same as before. Going round a loop in phase space earns a phase, the area over $\hbar$, and the area goes with $m^2$. So the motion ends up knowing nothing, and the spins have a phase that depends on both of them together, which is what entangles:

```math
\Theta = \left(\frac{\Omega}{\delta}\right)^2(\delta t - \sin\delta t), \qquad \Theta = \frac{\pi}{2}\ \text{ at }\ \delta = 2\Omega,\ t = \frac{2\pi}{\delta}
```

```python
plan = qm.ions.design(coupling=0.5)
gate = qm.ions.gate(coupling=0.5, detuning=plan["detuning"])
end = plan["time"]

gate.populations(end)                     # {"both0": 0.5, "odd": 0.0, "both1": 0.5}
gate.fidelity(end)                        # 1.0000
```

```julia
plan = qm.Ions.design(0.5)
gate = qm.Ions.gate(coupling = 0.5, detuning = plan.detuning)

qm.populations(gate, plan.time)           # (both0 = 0.5, odd = 0.0, both1 = 0.5)
qm.fidelity(gate, plan.time)              # 1.0000
```

```wl
plan = IonsDesign[1/2];
gate = IonsGate[1/2, plan["detuning"]];

gate["populations", plan["time"]]         (* <|"both0" -> 1/2, "odd" -> 0, "both1" -> 1/2|> *)
gate["fidelity", plan["time"]]            (* 1 *)
```

The size of the loop does not depend on where it starts, so the ions need not be cold. But the loop has to close. If it does not, the motion keeps a record of the spins, and a warm motion keeps a better one:

```python
warm = qm.ions.gate(coupling=0.5, detuning=plan["detuning"], nbar=5)
warm.fidelity(end)                        # 1.0000
gate.fidelity(1.02 * end)                 # 0.9980  two per cent too long
warm.fidelity(1.02 * end)                 # 0.9789  the same mistake, warm
```

```julia
warm = qm.Ions.gate(coupling = 0.5, detuning = plan.detuning, nbar = 5)
qm.fidelity(warm, plan.time)              # 1.0000
qm.fidelity(gate, 1.02 * plan.time)       # 0.9980  two per cent too long
qm.fidelity(warm, 1.02 * plan.time)       # 0.9789  the same mistake, warm
```

```wl
warm = IonsGate[1/2, plan["detuning"], "nbar" -> 5];
warm["fidelity", plan["time"]]            (* 1 *)
gate["fidelity", 1.02 plan["time"]]       (* 0.9980  two per cent too long *)
warm["fidelity", 1.02 plan["time"]]       (* 0.9789  the same mistake, warm *)
```

This is the limit in which the ions move much less than a wavelength. In a real trap a warm start costs something even in a loop that closes.

## Sending a state

`teleport` · [demo](https://tonyxtyan.github.io/QMKit/demo/teleportation/)

Alice has a qubit in an unknown state, and one half of the pair $(|00\rangle + |11\rangle)/\sqrt2$. Bob has the other half. Write her two qubits in the basis of the four entangled states, and the whole thing becomes a sum of four terms of equal weight, in each of which Bob's qubit has her state up to a known half turn. She measures which term it is. Two bits tell Bob which half turn to undo.

```python
v = (0, 0.6, 0.8)
answers = qm.teleport.arrows(v)           # Bob's arrow after each of the four answers
answers.sum(axis=0)                       # [0, 0, 0]
qm.teleport.fix(answers[2], 2)            # [0, 0.6, 0.8]
```

```julia
v = (0, 0.6, 0.8)
answers = qm.Teleport.arrows(v)           # Bob's arrow after each of the four answers, a row each
sum(answers, dims = 1)                    # [0 0 0]
qm.Teleport.fix(answers[3, :], 2)         # [0, 0.6, 0.8]  the answers count from 0, and rows from 1
```

```wl
v = {0, 3/5, 4/5};
answers = TeleportArrows[v];              (* Bob's arrow after each of the four answers, a row each *)
Total[answers]                            (* {0, 0, 0} *)
TeleportFix[answers[[3]], 2]              (* {0, 3/5, 4/5}  the answers count from 0, and rows from 1 *)
```

The four arrows add up to nothing. Until the two bits arrive, Bob's qubit says nothing about $v$, so nothing outran them. And Alice's measurement has left her with none of it, so nothing was copied.

If the pair is worn, with a share `quality` of its correlation left, the arrow arrives shorter by that share. Measuring the qubit and sending the result reaches a fidelity of 2/3 without any pair, so a pair is worth having above a quality of 1/3:

```python
qm.teleport.fidelity(1 / 3)               # 0.6667
```

```julia
qm.Teleport.fidelity(1 / 3)               # 0.6667
```

```wl
TeleportFidelity[1/3]                     (* 2/3 *)
```
