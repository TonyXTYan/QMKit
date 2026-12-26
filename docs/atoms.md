# Atoms and spins

From one two-level atom to half a million in one wave. The examples are in Python, Julia and the Wolfram Language. In JavaScript the names are Python's in camelCase, and [the API](../spec/api.md#naming) says which arguments go into the options object.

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

## A driven two-level atom

`qubit` · [lab](https://tonyxtyan.github.io/QMKit/demo/bloch/)

In the frame that turns with the drive, an atom with levels 0 and 1 has the Hamiltonian

```math
H = \frac{\hbar}{2}\left(\Omega\cos\varphi\,\sigma_x + \Omega\sin\varphi\,\sigma_y + \Delta\,\sigma_z\right)
```

$\Omega$ is the strength of the drive, $\varphi$ its phase and $\Delta$ its detuning. Any state is an arrow on the Bloch sphere, and any such $H$ turns the arrow about $(\Omega\cos\varphi, \Omega\sin\varphi, \Delta)$ at the rate $W = \sqrt{\Omega^2 + \Delta^2}$. Starting from the pole, the arrow gets furthest from it by twice the axis's own angle, so the chance to be excited peaks at $\Omega^2/W^2$ ([proof](proofs.md#a-driven-two-level-atom)):

```python
qm.qubit.rotate((0, 0, 1), omega=1, delta=0, phase=0, t=pi / 2)      # (0, -1, 0)
qm.qubit.rabi(omega=1, delta=1, t=pi / math.sqrt(2))                 # 0.5000
```

```julia
qm.Qubit.rotate((0, 0, 1), omega = 1, delta = 0, phase = 0, t = π / 2)    # (0, -1, 0)
qm.Qubit.rabi(omega = 1, delta = 1, t = π / sqrt(2))                      # 0.5000
```

```wl
QubitRotate[{0, 0, 1}, 1, 0, 0, Pi/2]                 (* {0, -1, 0} *)
QubitRabi[1, 1, Pi/Sqrt[2]]                           (* 1/2 *)
```

**Ramsey's trick.** To measure $\Delta$ well, turn the arrow onto the equator with a short pulse, let it run for a long time, and turn it again. The arrow gains the angle $\Delta t$ while nobody touches it, so a detuning of only $\pi/t$ takes the atom from one state to the other. The drive's own strength no longer limits the width:

```python
qm.qubit.ramsey(omega=10, delta=0, wait=2 * pi)      # 1.0000
qm.qubit.ramsey(omega=10, delta=0.5, wait=2 * pi)    # 0.0025
```

```julia
qm.Qubit.ramsey(omega = 10, delta = 0, wait = 2π)      # 1.0000
qm.Qubit.ramsey(omega = 10, delta = 0.5, wait = 2π)    # 0.0025
```

```wl
QubitRamsey[10, 0, 2 Pi]                              (* 1 *)
QubitRamsey[10, 0.5, 2 Pi]                            (* 0.0025 *)
```

It would be 0 for pulses that take no time.

## Watched atoms

`zeno` · [lab](https://tonyxtyan.github.io/QMKit/demo/zeno/)

A state starts to leave slowly. The amplitude to have left grows as $t$, so the chance grows as $t^2$, and a look that finds the atom still there starts it again from the beginning. $n$ looks in a fixed time leave a chance of order $n\cdot(1/n)^2 = 1/n$. For a pulse that would turn the atom over once,

```math
P_n = \cos^{2n}\!\left(\frac{\pi}{2n}\right) \approx 1 - \frac{\pi^2}{4n}
```

```python
[qm.zeno.driven(n) for n in (1, 10, 100)]            # [0.0000, 0.7805, 0.9756]
```

```julia
[qm.Zeno.driven(n) for n in (1, 10, 100)]            # [0.0000, 0.7805, 0.9756]
```

```wl
N[ZenoDriven /@ {1, 10, 100}]                         (* {0.0000, 0.7805, 0.9756} *)
```

A decay into a wide band has a square law too, but only for about $1/\text{width}$. Look more often than that and the decay slows. If the level sits beside the band and not inside it, looking can also speed the decay up, because short intervals blur the energy until the band is in reach:

```python
decay = qm.zeno.decay(rate=1, width=1, detuning=5)
decay.golden                                         # 0.0385  left alone
decay.watched_rate(0.4)                              # 0.130   looked at now and then: faster
decay.watched_rate(0.01)                             # 0.0050  looked at all the time: slower
```

```julia
decay = qm.Zeno.decay(rate = 1, width = 1, detuning = 5)
decay.golden                                         # 0.0385  left alone
qm.watched_rate(decay, 0.4)                          # 0.130   looked at now and then: faster
qm.watched_rate(decay, 0.01)                         # 0.0050  looked at all the time: slower
```

```wl
decay = ZenoDecay[1, 1, 5];
decay["golden"]                                       (* 1/26  left alone *)
decay["watched_rate", 0.4]                            (* 0.130   looked at now and then: faster *)
decay["watched_rate", 0.01]                           (* 0.0050  looked at all the time: slower *)
```

## A particle in a lattice

`lattice` · [lab](https://tonyxtyan.github.io/QMKit/demo/bloch-oscillations/)

$V = V_0\sin^2(\pi x/d)$ joins only plane waves whose wavenumbers differ by $2\pi/d$. For each $k$ that leaves a small matrix, and its eigenvalues are the bands $E_n(k)$, each repeating with $2\pi/d$. The natural unit of energy is the recoil, $E_R = \pi^2\hbar^2/2md^2$.

A constant force $F$ moves the wavenumber steadily, $`\hbar\,dk/dt = F`$. But $E(k)$ is periodic, so the velocity $\frac1\hbar dE/dk$ is too, and a steady push makes the particle swing with the period $h/Fd$, over a distance of the band's width divided by $F$:

```python
E_R = pi**2 / 2
lattice = qm.lattice.optical(depth=4 * E_R)
lattice.width / E_R, lattice.gap / E_R               # (0.345, 1.969)
lattice.bloch_period(force=1)                        # 6.2832
lattice.swing(force=1)                               # 1.702
```

```julia
E_R = π^2 / 2
lattice = qm.Lattice.optical(depth = 4E_R)
(lattice.width / E_R, lattice.gap / E_R)             # (0.345, 1.969)
qm.bloch_period(lattice, 1)                          # 6.2832
qm.swing(lattice, 1)                                 # 1.702
```

```wl
recoil = Pi^2/2;
lattice = LatticeOptical[4 recoil];
N[{lattice["width"], lattice["gap"]}/recoil]          (* {0.345, 1.969} *)
N[lattice["bloch_period", 1]]                         (* 6.2832 *)
lattice["swing", 1]                                   (* 1.702 *)
```

Push hard and the particle crosses the gap at the zone's edge instead of turning back. `zener(force)` is the share that does, in the formula of Landau and Zener, which takes the two bands as straight lines that would cross. That suits a weak lattice. To see it happen, start from `lattice.packet(grid)`, add $-Fx$ to the potential in `evolve1d`, and count with `lattice.populations`.

## Kicked by a lattice

`bragg` · [calculator](https://tonyxtyan.github.io/QMKit/demo/bragg/) · [two resonances from one pulse](https://tonyxtyan.github.io/QMKit/demo/superposed-bragg/)

Two beams make a lattice of light. An atom takes $n$ photons from one and gives $n$ to the other, so its momentum changes by $2n\hbar k$, with $k$ half the lattice's wavenumber. Count momenta in $\hbar k$, energies in $\hbar\omega_r = \hbar^2k^2/2M$ and times in $1/\omega_r$. A state of momentum $m + q$ then has the energy $(m+q)^2$, and a lattice of depth $\Omega\cos 2kz$ joins $m$ to $m \pm 2$ with $\Omega/2$. An atom at $-n$ and one at $+n$ have the same energy, the orders between them do not, so a long, gentle pulse passes atoms from one to the other and leaves nothing in between. For $n = 1$ its area $`\int\Omega\,dt`$ is all that counts, and $\pi$ makes a mirror. For a square pulse there is a [proof](proofs.md#bragg-pulses), with a bound on what the other orders change:

```python
long = qm.bragg.pulse(order=1, rabi=0.4, width=pi / 0.4, shape="square")
long.area, long.transfer()                            # (3.1416, 0.999)
long.transfer(0.1)                                    # 0.315   an atom a tenth of a recoil off resonance
```

```julia
long = qm.Bragg.pulse(order = 1, rabi = 0.4, width = π / 0.4, shape = :square)
(long.area, qm.transfer(long))                        # (3.1416, 0.999)
qm.transfer(long, 0.1)                                # 0.315   an atom a tenth of a recoil off resonance
```

```wl
long = BraggPulse[1, 0.4, Pi/0.4, "square"];
{long["area"], long["transfer"]}                      (* {3.1416, 0.999} *)
long["transfer", 0.1]                                 (* 0.315   an atom a tenth of a recoil off resonance *)
```

A long pulse is choosy, since $q$ takes the two states apart by $4nq$. A short one accepts more velocities, but then energy is no longer sharp enough to keep the other orders empty, and a $\pi$ pulse stops being a mirror:

```python
rabi = lambda width: pi / (math.sqrt(2 * pi) * width) # a Gaussian of area π
[qm.bragg.pulse(1, rabi(w), w).transfer() for w in (0.8, 0.4, 0.1)]   # [1.000, 0.997, 0.302]
```

```julia
rabi(width) = π / (sqrt(2π) * width)                  # a Gaussian of area π
[qm.transfer(qm.Bragg.pulse(order = 1, rabi = rabi(w), width = w)) for w in (0.8, 0.4, 0.1)]   # [1.000, 0.997, 0.302]
```

```wl
rabi[width_] := Pi/(Sqrt[2 Pi] width)                 (* a Gaussian of area Pi *)
Table[BraggPulse[1, rabi[w], w]["transfer"], {w, {0.8, 0.4, 0.1}}]    (* {1.000, 0.997, 0.302} *)
```

The best mirror for a cloud lies in between. The calculator finds it, for helium-3 and helium-4 and in the lab's units.

One pulse can hold several lattices, each with a frequency and a phase of its own: its `tones`. A frequency finds its own velocity, so a pulse times $\cos(\omega_m t + \varphi_m)$ turns over atoms at $q = \omega_m/4$ and at $-\omega_m/4$ and gives them the phases $\varphi_m$ and $-\varphi_m$. That is how a Bell test sets the phases of two atoms apart ([arXiv:2411.09284](https://arxiv.org/abs/2411.09284), [arXiv:2609.02009](https://arxiv.org/abs/2609.02009)). What two such atoms then show is [proved in Lean](proofs.md#bells-inequality) for ideal pulses. Each tone has half of the light, so a mirror takes an area of $2\pi$:

```python
cosine = [(0.5, 1, 0.7), (0.5, -1, -0.7)]             # (share, rate, phase): ω_m = 1, φ_m = 0.7
two = qm.bragg.pulse(1, rabi(5) * 2, 5, tones=cosine)
two.transfer(np.array([-0.25, 0, 0.25]))              # [0.997, 0.000, 0.997]
```

```julia
cosine = [(0.5, 1, 0.7), (0.5, -1, -0.7)]             # (share, rate, phase): ω_m = 1, φ_m = 0.7
two = qm.Bragg.pulse(order = 1, rabi = 2rabi(5), width = 5, tones = cosine)
qm.transfer.(two, [-0.25, 0, 0.25])                   # [0.997, 0.000, 0.997]
```

```wl
cosine = {{0.5, 1, 0.7}, {0.5, -1, -0.7}};            (* {share, rate, phase}: ω_m = 1, φ_m = 0.7 *)
two = BraggPulse[1, 2 rabi[5], 5, "tones" -> cosine];
two["transfer", {-0.25, 0, 0.25}]                     (* {0.997, 0.000, 0.997} *)
```

## Atoms that arrive together

`hbt` · [lab](https://tonyxtyan.github.io/QMKit/demo/hanbury-brown-twiss/)

Two atoms leave a small source of size $s$ and two detectors click. There are two ways that can happen, straight and crossed. For identical atoms nothing records which, so the amplitudes add, for bosons with a plus and for fermions with a minus. The phase between the two ways depends on where in the source the atoms began. Averaged over a Gaussian source,

```math
g^{(2)}(d) = 1 \pm e^{-d^2/\ell^2}, \qquad \ell = \frac{\hbar t}{ms}
```

At the same spot bosons come twice as often as chance would have it, and fermions never:

```python
qm.hbt.g2(0, length=1), qm.hbt.g2(0, 1, "fermions")   # (2.0, 0.0)
qm.hbt.g2(0, length=1, blur=0.5, axes=3)              # 1.3536  a detector that blurs hides the effect
```

```julia
(qm.Hbt.g2(0, 1), qm.Hbt.g2(0, 1, statistics = :fermions))   # (2.0, 0.0)
qm.Hbt.g2(0, 1, blur = 0.5, axes = 3)                 # 1.3536  a detector that blurs hides the effect
```

```wl
{HbtG2[0, 1], HbtG2[0, 1, "fermions"]}                (* {2, 0} *)
HbtG2[0, 1, "blur" -> 1/2, "axes" -> 3]               (* 1 + 1/(2 Sqrt[2])  a detector that blurs hides the effect *)
```

The length is short. For metastable helium from a source of 12 µm that falls 63 cm:

```python
u = qm.units.SI
kg = 1.66053906892e-27                                # one atomic mass unit
fall = math.sqrt(2 * 0.63 / 9.81)
he4, he3 = (qm.hbt.length(12e-6, fall, m=A * kg, hbar=u.hbar) for A in (4.0026, 3.0160))
he4 * 1e3, he3 * 1e3                                  # (0.474, 0.629)  mm
he3 / he4                                             # 1.327   the masses' ratio, the other way up
```

```julia
u = qm.Units.SI
kg = 1.66053906892e-27                                # one atomic mass unit
fall = sqrt(2 * 0.63 / 9.81)
he4, he3 = (qm.Hbt.length(size = 12e-6, t = fall, m = A * kg, hbar = u.hbar) for A in (4.0026, 3.0160))
(he4 * 1e3, he3 * 1e3)                                # (0.474, 0.629)  mm
he3 / he4                                             # 1.327   the masses' ratio, the other way up
```

```wl
u = UnitsSI;
kg = 1.66053906892*^-27;                              (* one atomic mass unit *)
fall = Sqrt[2 0.63/9.81];
{he4, he3} = HbtLength[12*^-6, fall, # kg, u["hbar"]] & /@ {4.0026, 3.0160};
{he4, he3} 10^3                                       (* {0.474, 0.629}  mm *)
he3/he4                                               (* 1.327   the masses' ratio, the other way up *)
```

Jeltes and others compared the two isotopes in such a fall in 2007 (*Nature* 445, 402). Atoms from a condensate are all in one wave. There is only one way, and `"coherent"` gives a flat 1.

## A big spin

`spin` · [Stern–Gerlach lab](https://tonyxtyan.github.io/QMKit/demo/stern-gerlach/) · [squeezing lab](https://tonyxtyan.github.io/QMKit/demo/squeezing/) · [decoherence lab](https://tonyxtyan.github.io/QMKit/demo/qubit-decoherence/)

A spin $j$ behaves like $2j$ spins of one half that do everything together. Turn it by an angle and measure again: the chances are the squares of the rotation matrix's elements (proved [for one half](proofs.md#a-spin-one-half) and [for all others](proofs.md#larger-spins-and-number-states)).

```python
qm.spin.rotation(0.5, pi / 3)**2                      # [[0.75, 0.25], [0.25, 0.75]]
qm.spin.rotation(1, pi / 2)**2                        # [[0.25, 0.5, 0.25], [0.5, 0.0, 0.5], [0.25, 0.5, 0.25]]
```

```julia
qm.Spin.rotation(1 // 2, π / 3) .^ 2                  # [0.75 0.25; 0.25 0.75]
qm.Spin.rotation(1, π / 2) .^ 2                       # [0.25 0.5 0.25; 0.5 0.0 0.5; 0.25 0.5 0.25]
```

```wl
SpinRotation[1/2, Pi/3]^2                             (* {{3/4, 1/4}, {1/4, 3/4}} *)
SpinRotation[1, Pi/2]^2                               (* {{1/4, 1/2, 1/4}, {1/2, 0, 1/2}, {1/4, 1/2, 1/4}} *)
```

$n$ independent spins along $x$ have the noise $n/4$ in every direction across it, so an angle read from them is uncertain by $1/\sqrt n$. The noise has to be there, but it need not be round. Under $H \propto J_z^2$ each value of $J_z$ turns at its own rate, which shears the round patch into a cigar: quiet one way, loud the other. `twist` gives its moments in closed form. What counts for reading an angle is the quiet noise against the length of the arrow, which shrinks as the patch wraps round the ball:

```python
qm.spin.twist(n=100, angle=0.05)["least"]             # 0.0491  the noise, against independent spins
qm.spin.twist(n=100, angle=0.05)["wineland"]          # 0.0630  the squared error of the angle
qm.spin.twist(n=100, angle=0.20)["wineland"] > 1      # True    twisted too far
```

```julia
qm.Spin.twist(100, 0.05).least                        # 0.0491  the noise, against independent spins
qm.Spin.twist(100, 0.05).wineland                     # 0.0630  the squared error of the angle
qm.Spin.twist(100, 0.20).wineland > 1                 # true    twisted too far
```

```wl
SpinTwist[100, 0.05]["least"]                         (* 0.0491  the noise, against independent spins *)
SpinTwist[100, 0.05]["wineland"]                      (* 0.0630  the squared error of the angle *)
SpinTwist[100, 0.20]["wineland"] > 1                  (* True    twisted too far *)
```

0.063 is 12 decibels better than independent spins.

`evolve` takes any field and any twist, $H = \sum_a B_a J_a + \sum_{ab} \chi_{ab} J_a J_b$, and `squeezing` gives the same figures for any state. Two twists at right angles, $H \propto J_yJ_z + J_zJ_y$, press the patch in along $z$ and draw it out along $y$ for as long as it is small, so the best they do falls as $1/n$ and not as $n^{-2/3}$:

```python
start = qm.spin.twisted(100, 0)                       # every spin along x
two = qm.spin.evolve(start, 0.021, twist=[[0, 0, 0], [0, 0, 1], [0, 1, 0]])
qm.spin.squeezing(two)["wineland"]                    # 0.0376  the best of one twist is 0.063
qm.spin.squeezing(two)["fisher"]                      # 36.1    with the cleverest measurement, over that of independent spins
```

```julia
start = qm.Spin.twisted(100, 0)                       # every spin along x
two = qm.Spin.evolve(start, 0.021; twist = [0 0 0; 0 0 1; 0 1 0])
qm.Spin.squeezing(two).wineland                       # 0.0376  the best of one twist is 0.063
qm.Spin.squeezing(two).fisher                         # 36.1    with the cleverest measurement, over that of independent spins
```

```wl
start = N[SpinTwisted[100, 0]];                       (* every spin along x *)
two = SpinEvolve[start, 0.021, "twist" -> {{0, 0, 0}, {0, 0, 1}, {0, 1, 0}}];
SpinSqueezing[two]["wineland"]                        (* 0.0376  the best of one twist is 0.063 *)
SpinSqueezing[two]["fisher"]                          (* 36.1    with the cleverest measurement, over that of independent spins *)
```

The picture of a state on the ball is a weighted sum of the chances $p_m$ along each direction, $W(\theta, \varphi) = \sum_m \Delta_m p_m$. The weights decide which picture: a number $s$ runs from the Husimi function at $-1$ through the Wigner function at $0$ to the P function at $1$. For three spins:

```python
qm.spin.kernel(1.5, -1)                               # [1.0, 0.0, 0.0, 0.0]  only "all of them up" counts
qm.spin.kernel(1.5)                                   # [1.686, -1.003, 0.385, -0.068]
qm.spin.kernel(1.5, 1)                                # [4.0, -6.0, 4.0, -1.0]  binomial coefficients with signs
```

```julia
qm.Spin.kernel(1.5, -1)                               # [1.0, 0.0, 0.0, 0.0]  only "all of them up" counts
qm.Spin.kernel(1.5)                                   # [1.686, -1.003, 0.385, -0.068]
qm.Spin.kernel(1.5, 1)                                # [4.0, -6.0, 4.0, -1.0]  binomial coefficients with signs
```

```wl
SpinKernel[3/2, -1]                                   (* {1, 0, 0, 0}  only "all of them up" counts *)
SpinKernel[1.5]                                       (* {1.686, -1.003, 0.385, -0.068} *)
SpinKernel[3/2, 1]                                    (* {4, -6, 4, -1}  binomial coefficients with signs *)
```

Those of the P function grow as $2^n$ and nearly cancel, so with it a small error in the state becomes a large one in the picture.

## Atoms in one wave

`condensate` · [lab](https://tonyxtyan.github.io/QMKit/demo/condensate/)

In a harmonic trap at a temperature $T$, with $\omega$ the geometric mean of its three frequencies, the excited states hold at most $\zeta(3)(kT/\hbar\omega)^3$ bosons, because their occupation cannot pass that of a gas with zero chemical potential. Below the temperature at which that number equals $N$, the rest have only the ground state to go to:

```math
kT_c = \hbar\omega\left(\frac{N}{\zeta(3)}\right)^{1/3}, \qquad \frac{N_0}{N} = 1 - \left(\frac{T}{T_c}\right)^3
```

```python
ideal = qm.condensate.trap(atoms=1e5, axial=1, radial=1)
ideal.fraction(0.5)                                   # 0.8750
```

```julia
ideal = qm.Condensate.trap(atoms = 1e5, axial = 1, radial = 1)
qm.fraction(ideal, 0.5)                               # 0.8750
```

```wl
ideal = CondensateTrap[10^5, 1, 1];
ideal["fraction", 1/2]                                (* 7/8 *)
```

Atoms that repel each other push the condensate out until the repulsion balances the trap, which gives its density the shape of an inverted parabola, and they push some atoms out of it. Half a million helium-4 atoms, with $a$ = 7.5 nm:

```python
trap = qm.condensate.trap(5e5, axial=2 * pi * 50, radial=2 * pi * 400, a=7.5e-9, m=4.0026 * kg, hbar=u.hbar)
trap.kTc / 1.380649e-23 * 1e6                         # 0.717  µK
trap.fraction(0.5)                                    # 0.776
```

```julia
trap = qm.Condensate.trap(atoms = 5e5, axial = 2π * 50, radial = 2π * 400, a = 7.5e-9, m = 4.0026kg, hbar = u.hbar)
trap.kTc / 1.380649e-23 * 1e6                         # 0.717  µK
qm.fraction(trap, 0.5)                                # 0.776
```

```wl
trap = CondensateTrap[5*^5, 2 Pi 50, 2 Pi 400, 7.5*^-9, 4.0026 kg, u["hbar"]];
trap["kTc"]/1.380649*^-23 10^6                        (* 0.717  in microkelvin *)
trap["fraction", 0.5]                                 (* 0.776 *)
```

Switch the trap off and the two parts fly apart differently. The thermal cloud becomes round, because its speeds are the same in all directions. The condensate was squeezed hardest across the trap's axis, so it bursts out that way, and a cigar turns into a pancake:

```python
axial, radial = trap.core(0.3)
axial / radial                                        # 8.0
axial, radial = trap.core(0.3, flight=0.3)
axial / radial                                        # 0.195
axial, radial = trap.cloud(0.3, flight=0.3)
axial / radial                                        # 1.000
```

```julia
axial, radial = qm.core(trap, 0.3)
axial / radial                                        # 8.0
axial, radial = qm.core(trap, 0.3, 0.3)               # after a flight of 0.3 s
axial / radial                                        # 0.195
axial, radial = qm.cloud(trap, 0.3, 0.3)
axial / radial                                        # 1.000
```

```wl
{axial, radial} = trap["core", 0.3];
axial/radial                                          (* 8.0 *)
{axial, radial} = trap["core", 0.3, 0.3];             (* after a flight of 0.3 s *)
axial/radial                                          (* 0.195 *)
{axial, radial} = trap["cloud", 0.3, 0.3];
axial/radial                                          (* 1.000 *)
```

The shift of $T_c$ by interactions and the finite number of atoms are left out. [The API](../spec/api.md#condensate) says what is kept.

Atoms that are fermions do the opposite: they fill the levels one each, and their cloud stops shrinking. [The Fermi sea and Fermi mixtures](fermi-sea.md) has that gas, `fermi`, and what the two do to each other in one trap.
