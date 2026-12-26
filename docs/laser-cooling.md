# Laser cooling

Six beams of light stop atoms that fly as fast as a car on a motorway, hold them in the middle of a vacuum chamber, and leave them less than a thousandth of a degree above absolute zero. This is a magneto-optical trap, and most experiments with cold atoms begin with one. In [the lab](https://tonyxtyan.github.io/QMKit/demo/cooling-arcade/) you have its three knobs and too little time. This page derives what the light does, and says how good the model is.

`cooling` · [the API](../spec/api.md#cooling)

```python
import math
import qmkit as qm
```

```julia
import QMKit as qm
```

```wl
Needs["QMKit`"]
```

## A push from light

An atom that takes a photon from a beam also takes its momentum, $\hbar k$ along the beam. It gives the photon back in any direction, so on average that push is nothing. After many photons only the beam's push is left:

```math
F = \hbar k \times \text{photons taken a second}.
```

An atom at rest with one excited state takes them at the rate

```math
R = \frac{\gamma}{2}\,\frac{s}{1 + s + 4\delta^2/\gamma^2},
```

where $s$ is the brightness of the light against the saturation intensity, $\delta$ how far its frequency is above the atom's line, and $\gamma$ the rate at which an excited atom decays, which is also the width of the line. That is the steady state of the optical Bloch equations ([proof](proofs.md#laser-cooling)). However bright the light, no more than $\gamma/2$ photons are taken, because a strongly driven atom is excited half of the time.

For rubidium one photon changes the speed by only 5.9 mm/s. But at up to 19 million photons a second the push is 11,000 times gravity.

## Friction

Now tune the light a little *below* the line, and shine it from both sides. An atom that moves sees the beam that comes towards it shifted up, onto its line, by $kv$. It takes more from that beam than from the other one, and slows down, whichever way it goes. With beams along all three axes it is slowed in every direction.

```python
light = qm.cooling.trap(detuning=-1, saturation=0.5)      # each of the six beams has half the saturation intensity
light.force([0, 0, 0], [0, 0, 0.1])[2]                    # -0.00635
light.force([0, 0, 0], [0, 0, -0.1])[2]                   # 0.00635
light.damping                                             # 0.0625
```

```julia
light = qm.Cooling.trap(detuning = -1, saturation = 0.5)  # each of the six beams has half the saturation intensity
qm.force(light, [0, 0, 0], [0, 0, 0.1])[3]                # -0.00635
qm.force(light, [0, 0, 0], [0, 0, -0.1])[3]               # 0.00635
light.damping                                             # 0.0625
```

```wl
light = CoolingTrap[-1, 1/2];                             (* each of the six beams has half the saturation intensity *)
light["force", {0, 0, 0}, {0, 0, 0.1}][[3]]               (* -0.00635 *)
light["force", {0, 0, 0}, {0, 0, -0.1}][[3]]              (* 0.00635 *)
light["damping"]                                          (* 1/16 *)
```

The unit of frequency here is $\gamma$, that of length $1/k$, and $\hbar = 1$, so a speed of 1 shifts the line by its own width. For rubidium that is 4.7 m/s. Slow atoms feel $F = -\alpha v$ with

```math
\alpha = -\frac{8\hbar k^2 s\,\delta/\gamma}{(1 + 6s + 4\delta^2/\gamma^2)^2}.
```

Above the line $\alpha$ is negative: the same light speeds atoms up. In the lab, cross the line with a full trap and see.

## A middle to come back to

Friction alone lets atoms drift away. Two coils with opposite currents make a field that is zero in the middle and grows from there: by $b$ a unit of length along their axis $z$, and by half of that the other way across it. A field shifts the line. The excited state has three sublevels, $m = -1$, 0 and 1 along the field, and their lines move by $-\mu B/\hbar$, 0 and $\mu B/\hbar$.

Circular light drives them unequally. If the angle between the beam's spin and the field at the atom has the cosine $c$, the shares of its light are

```math
\left(\frac{1 + c}{2}\right)^2,\qquad \frac{1 - c^2}{2},\qquad \left(\frac{1 - c}{2}\right)^2
```

for $m = 1$, 0 and $-1$. With the right turn on every beam, an atom away from the middle is closer to the line of the beam that pushes it back. The light turns one way on the axis of the coils and the other way across it, because the field does too.

Near the middle that is a spring, $F_z = -\kappa z$ with $`\kappa = \alpha\,\mu b/\hbar k`$, and half as strong across the axis:

```python
trap = qm.cooling.trap(detuning=-1, saturation=0.5, gradient=0.1)
trap.stiffness                                            # 0.00625
trap.force([0, 0, 1], [0, 0, 0])[2]                       # -0.00637
trap.force([1, 0, 0], [0, 0, 0])[0]                       # -0.00314
```

```julia
trap = qm.Cooling.trap(detuning = -1, saturation = 0.5, gradient = 0.1)
trap.stiffness                                            # 0.00625
qm.force(trap, [0, 0, 1], [0, 0, 0])[3]                   # -0.00637
qm.force(trap, [1, 0, 0], [0, 0, 0])[1]                   # -0.00314
```

```wl
trap = CoolingTrap[-1, 0.5, 0.1];
trap["stiffness"]                                         (* 0.00625 *)
trap["force", {0, 0, 1}, {0, 0, 0}][[3]]                  (* -0.00637 *)
trap["force", {1, 0, 0}, {0, 0, 0}][[1]]                  (* -0.00314 *)
```

A real trap in SI units, for rubidium-87 at 2 linewidths below its line and 12 G/cm. Slow atoms creep to the middle in milliseconds, since friction is far stronger than the spring:

```python
gamma, k, mass = 2 * math.pi * 6.0666e6, 2 * math.pi / 780.2412e-9, 86.90918 * 1.66053906892e-27
real = qm.cooling.trap(-2 * gamma, 1, gradient=0.12, moment=9.2740100657e-24, gamma=gamma, k=k, hbar=1.054571817e-34)
real.damping / mass                                       # 1433    a second: how fast a speed dies away
real.kT / 1.380649e-23 * 1e6                              # 419     µK
math.sqrt(real.kT / real.stiffness) * 1e6                 # 146     µm, half the width of the cloud along z
real.force([0, 0, 0], [0, 0, 5])[2] / mass                # -11981  m/s², on an atom at 5 m/s
```

```julia
gamma, k, mass = 2π * 6.0666e6, 2π / 780.2412e-9, 86.90918 * 1.66053906892e-27
real = qm.Cooling.trap(detuning = -2gamma, saturation = 1, gradient = 0.12, moment = 9.2740100657e-24, gamma = gamma, k = k, hbar = 1.054571817e-34)
real.damping / mass                                       # 1433    a second: how fast a speed dies away
real.kT / 1.380649e-23 * 1e6                              # 419     µK
sqrt(real.kT / real.stiffness) * 1e6                      # 146     µm, half the width of the cloud along z
qm.force(real, [0, 0, 0], [0, 0, 5])[3] / mass            # -11981  m/s², on an atom at 5 m/s
```

```wl
{gamma, k, mass} = {2 Pi 6.0666*^6, 2 Pi/780.2412*^-9, 86.90918*1.66053906892*^-27};
real = CoolingTrap[-2 gamma, 1, 0.12, Infinity, 9.2740100657*^-24, gamma, k, 1.054571817*^-34];
real["damping"]/mass                                      (* 1433     a second: how fast a speed dies away *)
real["kT"]/1.380649*^-23 10^6                             (* 419      in microkelvin *)
Sqrt[real["kT"]/real["stiffness"]] 10^6                   (* 146      in micrometres, half the width of the cloud along z *)
real["force", {0, 0, 0}, {0, 0, 5}][[3]]/mass             (* -11981   m/s², on an atom at 5 m/s *)
```

## How cold

Each photon is a kick. The kicks from the two beams of an axis cancel on average, but their number is random, and every photon that goes out kicks in a direction of its own, a third of it for each axis. So the momentum wanders: $\langle p^2\rangle$ grows by $(\hbar k)^2(2R + 6R/3)$ a unit of time, where $R$ is what an atom at rest takes from each beam. Friction takes away $2\alpha\langle p^2\rangle/m$. The two balance at $\langle p^2\rangle/m = kT$ with

```math
kT = \frac{\hbar\gamma}{8}\,\frac{1 + 6s + 4\delta^2/\gamma^2}{|\delta|/\gamma}.
```

This is lowest at $\delta = -\frac{\gamma}{2}\sqrt{1 + 6s}$, where $kT = \frac{\hbar\gamma}{2}\sqrt{1 + 6s}$, so with faint light and half a linewidth below the line it gets to the **Doppler limit**, $\hbar\gamma/2$:

```python
qm.cooling.coldest()                                      # {'detuning': -0.5, 'kT': 0.5}
qm.cooling.coldest(0.5)                                   # {'detuning': -1.0, 'kT': 1.0}
qm.cooling.coldest(gamma=gamma, hbar=1.054571817e-34)["kT"] / 1.380649e-23 * 1e6    # 145.6  µK for rubidium
```

```julia
qm.Cooling.coldest()                                      # (detuning = -0.5, kT = 0.5)
qm.Cooling.coldest(saturation = 0.5)                      # (detuning = -1.0, kT = 1.0)
qm.Cooling.coldest(gamma = gamma, hbar = 1.054571817e-34).kT / 1.380649e-23 * 1e6   # 145.6  µK for rubidium
```

```wl
CoolingColdest[]                                          (* <|"detuning" -> -1/2, "kT" -> 1/2|> *)
CoolingColdest[1/2]                                       (* <|"detuning" -> -1, "kT" -> 1|> *)
CoolingColdest[0, gamma, 1.054571817*^-34]["kT"]/1.380649*^-23 10^6                 (* 145.6  in microkelvin, for rubidium *)
```

That is the whole game. Strong light far below the line reaches out for fast atoms. Faint light close to the line makes them cold.

## Which light saturates an atom

Six beams of $s$ each saturate an atom at rest together, so its rate has $1 + 6s$ in it. A fast atom sees them at different frequencies, and only the one near its line counts. Neither limit will do for all atoms in a trap, so each part $i$ of the light, one third of a beam as above, is taken at the rate

```math
\frac{\gamma}{2}\,\frac{s_i}{1 + S_i + 4\delta_i^2/\gamma^2},\qquad S_i = \sum_j \frac{s_j}{1 + 4(\delta_i - \delta_j)^2/\gamma^2(1 + S/2)},
```

with $\delta_i$ the detuning that the atom sees, and $S$ all the light. Parts seen at one frequency count in full, and those further away than the broadened width of the line hardly.

This is a formula put between two limits, not a derivation, so [`tests/symbolic/cooling.py`](../tests/symbolic/cooling.py) holds it against the exact answer where there is one: a line of atoms between two beams that turn opposite ways, each of which drives an excited state of its own. For that the optical Bloch equations are nine linear ones. At rest both agree to all digits. For speeds up to $6\gamma/k$ and detunings from $-0.3\gamma$ to $-4\gamma$ the push differs by

| Each beam, $s$ | at worst, of the largest push | as a rule | all light in full, at worst | each beam by itself, at worst |
|---|---|---|---|---|
| 0.1 | 1.3% | 0.3% | 8% | 2% |
| 0.3 | 2.7% | 0.8% | 19% | 6% |
| 1 | 4.5% | 1.7% | 34% | 13% |
| 3 | 8.3% | 2.5% | 44% | 20% |
| 8 | 10.0% | 3.2% | 48% | 27% |

The friction of slow atoms alone is further off: too small by up to 6%, 14%, 22% and 10% for the first four rows, always most at $-0.3\gamma$, and too large by up to 46% in the last.

## The atoms of the lab

| | Line | $\gamma/2\pi$ | One photon | Doppler limit |
|---|---|---|---|---|
| Rubidium-87 | 780 nm | 6.07 MHz | 5.9 mm/s | 146 µK |
| Sodium-23 | 589 nm | 9.79 MHz | 29.5 mm/s | 235 µK |
| Strontium-88 | 461 nm | 30.2 MHz | 9.8 mm/s | 726 µK |
| Helium-4, metastable | 1083 nm | 1.63 MHz | 92 mm/s | 39 µK |

Every atom is a point with a place and a speed. In each step it takes a random number of photons, with Poisson's chances for the rates above, and each photon kicks it, in and out. Where more than six are due in a step their sum is drawn from a bell curve with the same mean and spread. It also falls, by gravity. A step is a fifth of $m/\hbar k^2$, 4 µs for rubidium, in which friction takes at most a fifteenth of a speed.

**The simulated clouds have the temperatures of the theory.** 300 atoms, averaged over 12 moments:

| $\delta/\gamma$, $s$ | Theory, rubidium | Simulated | Theory, helium | Simulated |
|---|---|---|---|---|
| −0.5, 0.02 | 154 µK | 155 µK | 41 µK | 46 µK |
| −1, 0.3 | 247 µK | 250 µK | 66 µK | 60 µK |
| −2, 1 | 419 µK | 421 µK | 112 µK | 100 µK |
| −4, 3 | 755 µK | 758 µK | 202 µK | 169 µK |

For helium the theory of slow atoms is not enough. One photon gives it a twentieth of the speed that shifts its line by a width, so its atoms are not always slow in that sense.

**Metastable helium** carries 19.8 eV of energy inside. Two such atoms that meet can ionise one of them, and both are lost. Light makes it far worse, because an excited atom is felt from much further away. Pairs vanish as

```math
\frac{dn}{dt} = -\beta n^2,\qquad \beta = 2K\,\pi_s\pi_p + \beta_0\,\pi_s^2,
```

with $\pi_p$ the share of excited atoms and $\pi_s = 1 - \pi_p$. The lab takes $K = 10^{-7}$ cm³/s, measured by Tol and others between 5 and 30 MHz below the line with an error of 40%, and $\beta_0 = 1.6\cdot10^{-10}$ cm³/s from what Stas and others found without light. This is why real traps for helium are run tens of linewidths below the line, with a large and thin cloud.

Two dots can meet if they share a cell of 0.06 mm, and go together with the chance that this gives for the atoms they stand for. With more than a million atoms to a dot the cells grow, and small clouds lose too few.

**Capture.** The lab marks the fastest atom that is stopped on its way through the middle of the beams, without chance in the kicks. For rubidium at 12 G/cm and with beams of 10 mm it is 30 m/s for $\delta = -2\gamma$ and $s = 1$, and 56 m/s for $-7\gamma$ and $s = 5$. A gas at room temperature has few atoms that slow, and those few are what a trap fills from.

## What is left out

- **Colder than Doppler.** Real rubidium and sodium have ground states with several sublevels, and beams that make a pattern of polarisation cool those to a few photon kicks. That was found in 1988 and came as a surprise. The atoms here have one ground state, so nothing gets below $\hbar\gamma/2$. Strontium-88 truly is like that. Metastable helium has sublevels but a kick so large that it stays at the limit too, as Chang and others measured.
- **Repumping.** Rubidium and sodium also have a second ground state that this light does not see, and a second laser has to bring them back. Here they never fall into it.
- **Light among the atoms.** In a large cloud, atoms shade each other and push each other apart with the light that they give back. Then the density stops growing, in the first careful study from some 80,000 atoms on. Here each dot moves by itself, whatever number of atoms it stands for in the density.
- **Waves.** The atoms are points and the light has no phase. There are no standing waves of light, and nothing of the atoms' own waves, which matter below about a photon's kick.
- **Many excitations at once.** Rates of an atom that settles at once: right if speed and place change little in the 5 to 100 ns that it takes to decay.

In the lab each dot is slowed down 600 to 14,000 times for the eye. The colours are those of the light: 780 nm is the very edge of what can be seen, and 1083 nm is infrared, so helium is drawn in black or white.

## What is proved

[In Lean](proofs.md#laser-cooling): the shares of the light, the rate at rest from the optical Bloch equations, friction, spring and temperature as the limits of the code's own sum over 18 parts, the lowest temperature, and the parts that only the lab has. [SymPy](../tests/symbolic/cooling.py) derives the formulas once more and makes the comparison above. How good the rule for $S_i$ is in three dimensions, with a field, is not known here.

## Where to read more

- T. W. Hänsch and A. L. Schawlow, *Optics Communications* 13, 68 (1975): cooling with light, as an idea.
- E. L. Raab, M. Prentiss, A. Cable, S. Chu and D. E. Pritchard, *Physical Review Letters* 59, 2631 (1987): the first magneto-optical trap, for sodium.
- P. D. Lett and others, *Journal of the Optical Society of America B* 6, 2084 (1989): the theory of this page, and atoms that turned out colder than it allows.
- R. Chang and others, *Physical Review A* 90, 063407 (2014), [arXiv:1409.2519](https://arxiv.org/abs/1409.2519): metastable helium at the Doppler limit.
- T. Walker, D. Sesko and C. Wieman, *Physical Review Letters* 64, 408 (1990): atoms that push each other apart.
- P. J. J. Tol and others, *Physical Review A* 60, R761 (1999), [arXiv:physics/0103063](https://arxiv.org/abs/physics/0103063), and R. J. W. Stas and others, *Physical Review A* 73, 032713 (2006), [arXiv:cond-mat/0601414](https://arxiv.org/abs/cond-mat/0601414): what helium atoms do to each other, with light and without.
- Lines: D. A. Steck, [*Rubidium 87 D Line Data*](https://steck.us/alkalidata/rubidium87numbers.pdf) and [*Sodium D Line Data*](https://steck.us/alkalidata/sodiumnumbers.pdf). M. Yasuda and others, *Physical Review A* 73, 011403 (2006), [arXiv:physics/0501053](https://arxiv.org/abs/physics/0501053), for strontium. E. Courtade and others, *European Physical Journal D* 21, 25 (2002), [arXiv:physics/0203040](https://arxiv.org/abs/physics/0203040), for helium.
