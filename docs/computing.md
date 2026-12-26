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

`grover` · [lab](https://tonyxtyan.github.io/QMKit/demo/grover/)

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

`shor` · [lab](https://tonyxtyan.github.io/QMKit/demo/shor/)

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

`ions` · [lab](https://tonyxtyan.github.io/QMKit/demo/ion-gate/)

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

`teleport` · [lab](https://tonyxtyan.github.io/QMKit/demo/teleportation/)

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

### A register, and a cat

A register of $n$ qubits goes one qubit at a time, each with a pair and two bits of its own. That is enough even if the qubits are entangled with each other, or with something that stays at home: what is done to one qubit is linear, and leaves the rest as it is. So Bob ends up with the state of the whole, up to one half turn for each qubit.

`register` gives what his qubits hold after a list of answers. In $`|q_1 q_2 \ldots\rangle`$ the first qubit is the first digit of the number of the amplitude. The answers 2 and 3 flip a digit, and 1 and 3 change the sign where it is 1. The same call undoes it:

```python
import numpy as np

psi = np.array([0.8, 0, 0, 0.6])                    # 0.8 |00⟩ + 0.6 |11⟩
there = qm.teleport.register(psi, [2, 1])           # Alice found 2 on the first qubit and 1 on the second
there.real                                          # [0, -0.6, 0.8, 0]
qm.teleport.register(there, [2, 1]).real            # [0.8, 0, 0, 0.6]
```

```julia
psi = [0.8, 0, 0, 0.6]                              # 0.8 |00⟩ + 0.6 |11⟩
there = qm.Teleport.register(psi, [2, 1])           # Alice found 2 on the first qubit and 1 on the second
real(there)                                         # [0, -0.6, 0.8, 0]
real(qm.Teleport.register(there, [2, 1]))           # [0.8, 0, 0, 0.6]
```

```wl
psi = {4/5, 0, 0, 3/5};                             (* 4/5 |00⟩ + 3/5 |11⟩ *)
there = TeleportRegister[psi, {2, 1}]               (* {0, -3/5, 4/5, 0}  Alice found 2 on the first qubit and 1 on the second *)
TeleportRegister[there, {2, 1}]                     (* {4/5, 0, 0, 3/5} *)
```

The [lab](https://tonyxtyan.github.io/QMKit/demo/teleportation/) writes a cat into such a register. Its picture has $64 \times 64 = 2^{12}$ pixels, so 12 qubits have an amplitude for each: $|\psi|^2$ is the brightness of a pixel and the phase of $\psi$ its colour. Six qubits count the rows and six the columns. Then

- **the original is destroyed.** Each of Alice's measurements takes one qubit out of the picture, and in the end hers hold nothing of it. So the cat is moved and not copied, as it has to be.
- **she learns nothing.** Every list of 12 answers has the chance $4^{-12}$, whatever the picture is.
- **Bob has noise until the 24 bits arrive.** His qubits hold one of $`4^{12} = 16\,777\,216`$ scrambled cats. The mean over all of them is an even grey, so nothing he can do to his qubits tells him anything. The bits travel no faster than light.
- **only the state moves.** Bob needs 12 qubits at his end beforehand, and 12 halves of pairs is what they are.
- **nobody sees the cat by looking once.** A look at the 12 qubits finds one pixel and ends the state. A picture takes thousands of runs, each with a cat made anew, and shows no phases.

A flip of the first qubit of a row or column swaps the halves of the picture, and one of the last swaps neighbours. A changed sign turns every other stripe to the opposite colour. That is what the scrambled cats are made of.

A pair with the share `quality` of its correlation left does what a perfect one does with the chance $(1 + 3\cdot\texttt{quality})/4$, and otherwise leaves one of the other three half turns. For all $n$ qubits to come through, all pairs have to:

```python
qm.teleport.intact(0.99)                            # 0.9925  one qubit
qm.teleport.intact(0.99, qubits=12)                 # 0.9136  the cat
qm.teleport.intact(0.9, qubits=12)                  # 0.3924
```

```julia
qm.Teleport.intact(0.99)                            # 0.9925  one qubit
qm.Teleport.intact(0.99, 12)                        # 0.9136  the cat
qm.Teleport.intact(0.9, 12)                         # 0.3924
```

```wl
TeleportIntact[0.99]                                (* 0.9925  one qubit *)
TeleportIntact[0.99, 12]                            (* 0.9136  the cat *)
TeleportIntact[0.9, 12]                             (* 0.3924 *)
```

This is the chance that no qubit is left with a wrong half turn. It is also the fidelity for a register that is as entangled as can be with one that stays behind. A register in a state of its own does at least as well, because a wrong half turn can leave a state as it was: at a quality of 0.9, $|00\rangle$ arrives with $0.95^2 = 0.9025$, where `intact` is $0.8556$. The mean over all states of $n$ qubits is $(2^n\cdot\texttt{intact} + 1)/(2^n + 1)$, which for one is `fidelity`.

In the lab, colour is this share and grey the rest, and the dots show each digit of a pixel's address flipped with the chance $(1 - \texttt{quality})/2$: ghosts of the cat, half the picture away, a quarter, and so on.

Light also gets lost on the way: a good fibre, with 0.2 dB a kilometre, takes half of the photons in 15 km. If Alice goes on without a pair, that qubit of the register is destroyed, and Bob can only put a coin in its place, a qubit that is 0 or 1 with even odds. If nobody notes which pairs were lost, a pair lost with the chance $\ell$ is the same as a worn one of the quality $(1 - \ell)\cdot\texttt{quality}$. If they do, Alice can wait until all have arrived and only then touch the register. That takes $n/(1 - \ell)$ pairs on average and costs the state nothing, which is why what goes down the fibre is halves of pairs and never the state itself.

The lab draws all of this as a circuit, a row for each qubit from left to right. Alice's joint measurement is a CNOT from the register's qubit onto her half of the pair, a Hadamard gate on the register's qubit, and a reading of both. The two bits that come out are the answer in binary: the first, 2, asks Bob for a flip X, and the second, 1, for a change of sign Z. A log keeps the bits of each run and the pixel that Bob's look finds. The qubits go in one batch, or one by one, each measured, told and put right before the next. The state that arrives is the same, because what is done to one qubit does not disturb the others; one by one, Bob waits for bits $n$ times and not once.

How far this is from an animal: among the largest things teleported so far are the state of [two photons at once](https://www.nature.com/articles/nphys417), [one logical qubit spread over seven ions](https://arxiv.org/abs/2404.16728), and the [common swing of the spins of $10^{11}$ to $10^{12}$ atoms](https://arxiv.org/abs/1212.6746), which is one oscillator's worth of state and not that of each atom. A cat has some $10^{26}$ atoms.

### Half of a pair, and swapping

If the qubit that Alice sends is half of an entangled pair, whose other half is with Charlie, then afterwards Charlie's qubit is entangled with Bob's. The two have never been near each other. Seen from the middle, two pairs have been turned into one, which is called entanglement swapping. It is the same act: a measurement on one half of each of two pairs.

`swap` gives how the outer two then come out along x, y and z, for each answer of the middle: 1 for always alike, −1 for always opposite. `first` and `second` are the qualities of the two pairs.

```python
qm.teleport.swap()[0]                               # [1, -1, 1]   the answer 0, |00⟩ + |11⟩
qm.teleport.swap(0.9, 0.8)[3]                       # [-0.72, -0.72, -0.72]  the wears multiply
qm.teleport.swap().sum(axis=0)                      # [0, 0, 0]    all runs in one heap
```

```julia
qm.Teleport.swap()[1, :]                            # [1, -1, 1]   the answer 0, |00⟩ + |11⟩
qm.Teleport.swap(0.9, 0.8)[4, :]                    # [-0.72, -0.72, -0.72]  the wears multiply
sum(qm.Teleport.swap(), dims = 1)                   # [0 0 0]      all runs in one heap
```

```wl
TeleportSwap[][[1]]                                 (* {1, -1, 1}  the answer 0, |00⟩ + |11⟩ *)
TeleportSwap[9/10, 4/5][[4]]                        (* {-18/25, -18/25, -18/25}  the wears multiply *)
Total[TeleportSwap[]]                               (* {0, 0, 0}  all runs in one heap *)
```

Two qubits that are not entangled can bring the sizes of the three numbers to 1 in all, and no further. Here they reach $3 \cdot \texttt{first} \cdot \texttt{second}$, so the outer two are entangled as long as the product of the qualities is above 1/3. But it shows only once the runs are sorted by the middle's answer. All together they cancel, which is why neither end can notice what the middle does, or whether it does anything.

For the same reason it does not matter when the middle measures. It can wait until both ends have written down their results, and the runs still sort into four heaps with these numbers. [Ma and others](https://arxiv.org/abs/1203.4834) did that with photons. No result is changed by it: the late answer says which heap a run belongs to. If the middle looks at its two qubits one by one instead, the runs can be sorted too, but only z comes out alike, and the three add up to 1 at most.

[SymPy and the Wolfram Language](../tests/symbolic/teleport.py) work all of this out from the qubits, and [Lean](proofs.md#searching-teleporting-and-two-ions) proves it for any number of them.
