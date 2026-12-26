# The Fermi sea and Fermi mixtures

`fermi` · [lab](https://tonyxtyan.github.io/QMKit/demo/fermi-sea/)

Any number of bosons can share a state, and no two fermions can. At room temperature that hardly matters. Cold enough, bosons gather in the lowest state, and fermions fill the states from the bottom up, one each. What they fill is called the Fermi sea.

[The lab](https://tonyxtyan.github.io/QMKit/demo/fermi-sea/) cools the two side by side. It has three views: a few atoms on the levels of a trap, two whole clouds, and two gases that push or pull each other. This page has the physics behind each, the atoms with their sources, and what is left out. The code is `fermi` in the library, and [`demos/parts/fillings.js`](../demos/parts/fillings.js), [`demos/parts/mixture.js`](../demos/parts/mixture.js) and [`demos/parts/isotopes.js`](../demos/parts/isotopes.js).

An atom is a fermion if the number of its protons, neutrons and electrons is odd. It has as many electrons as protons, so the neutrons decide: helium-3 has one and is a fermion, helium-4 has two and is a boson.

## How full a level is

Take one level of energy $E$ in touch with a large gas that has the temperature $T$ and the chemical potential $\mu$, and write $x = (E - \mu)/kT$. Each atom in the level costs a factor $e^{-x}$. A fermion is there or it is not, so the weights are $1$ and $e^{-x}$. For bosons they are $1, e^{-x}, e^{-2x}, \dots$ without end. The mean numbers are

```math
\bar n_\text{Fermi} = \frac{1}{e^x + 1}, \qquad \bar n_\text{Bose} = \frac{1}{e^x - 1}\quad(x > 0).
```

Everything else on this page follows from these two, or from the counting behind them.

- **Never more than one:** $0 < \bar n_\text{Fermi} < 1$ for every $x$. As $T \to 0$ it becomes a step, 1 below $\mu$ and 0 above.
- **No limit:** $\bar n_\text{Bose}$ grows without bound as $x \to 0$.
- **One classical limit:** $\bar n_\text{Fermi} < e^{-x} < \bar n_\text{Bose}$, and both differ from $e^{-x}$ by less than a share $e^{-x}/(1 - e^{-x})$ of it. A gas so thin or so warm that no level is likely to hold an atom does not show which kind it is.
- **The lowest filling:** of all ways to put $N$ fermions on levels, one in each of the lowest $N$ has the least energy. If the levels all differ it is the only one.

## A few atoms on a line

The levels of a harmonic trap along a line are $\hbar\omega$ apart. Count the energy from the lowest one, in $\hbar\omega$. The number of atoms $N$ is fixed, as in a real trap, so there is no $\mu$, and the sums are over fillings with exactly $N$ atoms.

Write down the levels of the $N$ fermions, lowest first. The first is at least 0, the second at least 1, the last at least $N - 1$. Take this staircase away. What is left is a list that never goes down, and any such list can come up. That is a filling for $N$ bosons.

So to each filling of the fermions belongs one of the bosons, and its energy is lower by

```math
0 + 1 + \dots + (N - 1) = \frac{N(N-1)}{2}.
```

The same amount for every filling changes no chances. With $q = e^{-\hbar\omega/kT}$ both have the sum of states

```math
Z_N = \prod_{k=1}^{N}\frac{1}{1 - q^k}, \qquad \bar E_\text{Bose} = \sum_{k=1}^{N}\frac{k\,q^k}{1 - q^k}, \qquad \bar E_\text{Fermi} = \bar E_\text{Bose} + \frac{N(N-1)}{2},
```

the second except for a factor $`q^{N(N-1)/2}`$. In this trap the two gases have the same excitations and the same heat capacity at every temperature. That is special to levels at equal distances along a line.

The product also says how to draw a filling. Let $c_k$ be how many quanta are shared by just the $k$ highest atoms. The $c_k$ are independent, and $c_k = c$ has the chance $`(1 - q^k)\,q^{kc}`$. The lab draws one number for each $k$ when it starts, and keeps them while it cools. So the atoms fall and never rise, and one draw serves both pictures. The small picture has the exact means, not an average over draws.

## A trapped Fermi gas

In three dimensions, with $\bar\omega$ the geometric mean of the trap's frequencies and many atoms, there are $E^2/2(\hbar\bar\omega)^3$ levels per energy. $N$ atoms fill them up to the Fermi energy:

```math
E_F = kT_F = \hbar\bar\omega\,(6N)^{1/3}.
```

Compare the [condensate](atoms.md#atoms-in-one-wave), whose $`kT_c = \hbar\bar\omega\,(N/\zeta(3))^{1/3}`$ is $`0.518\,E_F`$ for as many bosons of the same mass. The two scales are neighbours, but at $T_c$ something sudden happens, and at $T_F$ nothing does.

At a temperature $`T = t\,T_F`$ the chemical potential follows from the number of atoms, and the energy from the chemical potential. With $`F_s(u) = -\mathrm{Li}_s(-e^u)`$, which is `fermi.integral`:

```math
6t^3 F_3(\mu/kT) = 1, \qquad \bar E = 3kT\,\frac{F_4(\mu/kT)}{F_3(\mu/kT)}.
```

```python
import math
import qmkit as qm

ideal = qm.fermi.trap(atoms=1e5, axial=1, radial=1)
ideal.EF                                              # 84.34
ideal.energy(0) / ideal.EF                            # 0.75
ideal.energy(1) / ideal.EF                            # 3.031
ideal.occupation(ideal.EF, 0.1)                       # 0.419
```

```julia
import QMKit as qm

ideal = qm.Fermi.trap(atoms = 1e5, axial = 1, radial = 1)
ideal.EF                                              # 84.34
qm.energy(ideal, 0) / ideal.EF                        # 0.75
qm.energy(ideal, 1) / ideal.EF                        # 3.031
qm.occupation(ideal, ideal.EF, 0.1)                   # 0.419
```

```wl
Needs["QMKit`"]

ideal = FermiTrap[10^5, 1, 1];
ideal["EF"]                                           (* 84.34 *)
ideal["energy", 0]/ideal["EF"]                        (* 0.75 *)
ideal["energy", 1.]/ideal["EF"]                       (* 3.031 *)
ideal["occupation", ideal["EF"], 0.1]                 (* 0.419 *)
```

The energy of an ordinary gas would be $3kT$. The mean energy of a fermion is above that at every temperature, and never below $\tfrac34E_F$. A trapped cloud's size goes with the square root of that energy. So a cloud of fermions stops shrinking when it is cooled, at the Fermi radius $\sqrt{2E_F/m}/\omega$, although its atoms do not push each other. This is the pressure that [Truscott and others](https://doi.org/10.1126/science.1059318) photographed in 2001 in lithium-6, beside a cloud of lithium-7 that went on shrinking.

Half a million helium-3 atoms, in kelvin and metres:

```python
pi, u = math.pi, qm.units.SI
kg = 1.66053906892e-27                                # one atomic mass unit
trap = qm.fermi.trap(5e5, axial=2 * pi * 120, radial=2 * pi * 400, m=3.016029 * kg, hbar=u.hbar)
trap.EF / 1.380649e-23 * 1e6                          # 1.853  µK
trap.edge()[0] * 1e6                                  # 134.1  µm along the axis
trap.edge()[1] * 1e6                                  # 40.2   µm across it
trap.cloud(0.1)[0] * 1e6                              # 48.9  µm, as a standard deviation
```

```julia
u = qm.Units.SI
kg = 1.66053906892e-27                                # one atomic mass unit
trap = qm.Fermi.trap(atoms = 5e5, axial = 2π * 120, radial = 2π * 400, m = 3.016029kg, hbar = u.hbar)
trap.EF / 1.380649e-23 * 1e6                          # 1.853  µK
qm.edge(trap)[1] * 1e6                                # 134.1  µm along the axis
qm.edge(trap)[2] * 1e6                                # 40.2   µm across it
qm.cloud(trap, 0.1)[1] * 1e6                          # 48.9  µm, as a standard deviation
```

```wl
u = UnitsSI;
kg = 1.66053906892*^-27;                              (* one atomic mass unit *)
trap = FermiTrap[5*^5, 2 Pi 120, 2 Pi 400, 3.016029 kg, u["hbar"]];
trap["EF"]/1.380649*^-23 10^6                         (* 1.853  in microkelvin *)
trap["edge"] 10^6                                     (* {134.1, 40.2}  in micrometres *)
trap["cloud", 0.1][[1]] 10^6                          (* 48.9  as a standard deviation *)
```

Switch the trap off, and the cloud becomes round, since the filled speeds are the same in all directions. A condensate turns from a cigar into a pancake. This is another way to tell the two apart.

## Two clouds, one trap

The lab puts one pair of isotopes in one trap, with a temperature for both. Both feel the same potential, as spins do that are stretched along a magnetic field, or isotopes in light far from resonance. So $m\omega^2$ is the same for both, and the heavier atoms swing more slowly.

Fermions need company to get cold. Cooling by evaporation works because the atoms that stay collide and share out what energy is left. Two fermions in one spin state cannot meet at one point, and cold atoms hardly meet in any other way. So they are cooled by atoms of another kind, which is called sympathetic cooling, or by a second spin state of their own. [DeMarco and Jin](https://doi.org/10.1126/science.285.5434.1703) did the second with potassium-40 in 1999, and [McNamara and others](https://doi.org/10.1103/PhysRevLett.97.080404) the first with metastable helium-3 and helium-4 in 2006.

In this view the two do not act on each other. The fermions are the ideal gas above, and the bosons are [`condensate`](atoms.md#atoms-in-one-wave) with their own repulsion. The curves of energy are for the ideal gases, without the repulsion of the bosons.

## Two gases that touch

Now let the two feel each other, at absolute zero. The theory is [Mølmer's](https://doi.org/10.1103/PhysRevLett.80.1804): every place in the trap is taken as a uniform gas with the densities $n_F$ and $n_B$ found there, and the total is made as small as possible for the given numbers of atoms. The energy per volume is

```math
\frac{E}{V} = \frac35 A\,n_F^{5/3} + \frac12 U_{BB}\,n_B^2 + U_{BF}\,n_B n_F, \qquad A = \frac{\hbar^2(6\pi^2)^{2/3}}{2m_F},\quad U_{BB} = \frac{4\pi\hbar^2 a_{BB}}{m_B},\quad U_{BF} = \frac{2\pi\hbar^2 a_{BF}}{m_r},
```

with $m_r$ the reduced mass. Making it least gives, with $V$ the trap,

```math
A\,n_F^{2/3} + U_{BF}\,n_B = \mu_F - V, \qquad U_{BB}\,n_B + U_{BF}\,n_F = \mu_B - V
```

where both are present. The lab solves this at each place by a formula for the root of a cubic, and finds the two $\mu$ by Newton's method. Where one place could be filled in more than one way, it takes the one of least grand potential, so a wall between two phases is where it belongs.

**When there is no such gas.** A mixture is stable against small changes as long as $`U_{BB}\,\partial\mu_F/\partial n_F > U_{BF}^2`$. In terms of the fermions' wave number $k_F = (6\pi^2n_F)^{1/3}$ this is

```math
k_F < k^* = 2\pi\,\frac{m_r^2}{m_Fm_B}\,\frac{a_{BB}}{a_{BF}^2},
```

equation (9) of [Viverit, Pethick and Smith](https://arxiv.org/abs/cond-mat/9911080). The sign of $a_{BF}$ is not in it. What happens beyond does depend on it:

- **They pull:** nothing stops the two from getting denser together. The gas collapses. The lab says so and draws nothing.
- **They push:** they part. A pure condensate and a pure Fermi gas can lie side by side once

```math
k_F \ge \tfrac{15}{8}\,k^*,
```

with $k_F$ of the pure Fermi gas. This follows from equal pressures, $\frac25An_F^{5/3} = \frac12U_{BB}n_B^2$, and from no fermion gaining by going over, $U_{BF}n_B \ge An_F^{2/3}$. For lithium-6 with potassium-41 it reads $a_{BF} > 1.15\sqrt{a_{BB}/k_F}$, the condition that [Lous and others](https://arxiv.org/abs/1802.01954) give for their experiment.

In between, a pure Fermi gas lies beside a mixture. For metastable helium $k^*$ is $1.4\cdot10^7$ per metre, which takes $4\cdot10^{13}$ fermions per cm³. The helium-4 in the lab's first example pushes most of the helium-3 out of its middle, but smoothly.

**Two spin states.** The same with $\frac35A(n_1^{5/3} + n_2^{5/3}) + U_{12}n_1n_2$. For equal densities it is stable up to $k_F|a| = \pi/2$, which is Stoner's condition for a ferromagnet. By then the theory is no longer any good. Its next term, from Huang, Lee and Yang, is

```math
\frac{4(11 - 2\ln2)}{35\,\pi}\cdot\frac{3}{2}\,k_Fa \approx 0.52\,k_Fa
```

times the term that is kept. So the lab gives $k_F|a|$ at the densest place, and calls the picture rough from 0.3. It draws nothing from $k_F|a| = \pi/2$ at the densest place on.

If two spin states attract each other, they form pairs when they are cold enough and flow without friction. For weak attraction the temperature is

```math
\frac{T_c}{T_F} = \frac{e^\gamma}{\pi}\left(\frac2e\right)^{7/3}e^{-\pi/2k_F|a|} \approx 0.28\,e^{-\pi/2k_F|a|},
```

after Gor'kov and Melik-Barkhudarov, as in equation (33) of [this review](https://arxiv.org/abs/0706.3360). It is for as many atoms of each spin, whose Fermi momenta are then the same. If one state is denser, weak pairing soon breaks up, and this formula no longer holds. The lab gives the number for equal numbers only, and no picture of it.

**How far it can be trusted.** The motion that it takes to change a condensate's density over a short distance costs energy too, and that is left out here. A solver that keeps it, in [`tests/symbolic/fermi-sea.py`](../tests/symbolic/fermi-sea.py), finds the collapse at an attraction that is 6% stronger for $10^4$ atoms of each kind, and 1% stronger for $10^5$. For 1.2 million rubidium-87 and 750 000 potassium-40 atoms in the trap of [Ospelkaus and others](https://arxiv.org/abs/cond-mat/0507219) the lab's theory has the collapse at −309 $a_0$. They saw it, and found that consistent with −281 ± 15 $a_0$. Later measurements of the same length gave −215 ± 10 $a_0$, which the lab uses. At their numbers it then expects no collapse. The lab's example "Too much pull" has more atoms in a tighter trap.

## The atoms

Masses are from the [atomic mass evaluation of 2020](https://doi.org/10.1088/1674-1137/abddaf), and from NIST's table for ytterbium. Scattering lengths are in Bohr radii, $a_0 = 0.0529$ nm. Each value holds for the spin states and the field in the table, and is quoted from the work beside it.

| Fermion | Beside it | Between them | Between two bosons | States and field | From |
|---|---|---|---|---|---|
| helium-3 | helium-4 | 548 ± 57 | 142.0 | metastable, spins stretched, any field | [Kannan and others](https://arxiv.org/abs/2408.04279), measured as 29(3) nm. Helium-4: [Moal and others](https://arxiv.org/abs/cond-mat/0509286), 7.512(5) nm |
| lithium-6 | lithium-7 | 40.8 | 70 | lithium-7 in its second lowest state, 832 G | [Ferrier-Barbut and others](https://arxiv.org/abs/1404.2548) |
| lithium-6 | sodium-23 | −76 ± 5 | 64.3 | spins stretched, any field | [Schuster and others](https://arxiv.org/abs/1202.1199). Sodium: [Knoop and others](https://arxiv.org/abs/1102.0572) |
| lithium-6 | potassium-41 | 60.9 | 60.9 | both in their lowest state, near 335 G; a resonance at 335.057 G, 0.949 G wide, tunes the first | [Lous and others](https://arxiv.org/abs/1802.01954) |
| potassium-40 | rubidium-87 | −215 ± 10 | 98.98 | spins stretched, any field | [Ferlaino and others](https://arxiv.org/abs/cond-mat/0510630). Rubidium: [van Kempen and others](https://arxiv.org/abs/cond-mat/0110610) |
| strontium-87 | strontium-84 | −57.6 ± 0.6 | 122.8 | ground state, any field | [Stein, Knöckel and Tiemann](https://arxiv.org/abs/1001.2741) |
| ytterbium-173 | ytterbium-174 | 138.7 ± 1.5 | 104.9 | ground state, any field | [Kitagawa and others](https://arxiv.org/abs/0708.0752), 7.34(8) and 5.55(8) nm |
| lithium-6 | another spin state | −290 | | its two lowest states, 330 G | as used by [Gross, Gan and Dieckmann](https://arxiv.org/abs/1605.03298) |
| potassium-40 | another spin state | 174 | | $F = \frac92$, $m = -\frac92$ and $-\frac72$, far from a resonance at 202.1 G, 7.8 G wide | [Regal, Greiner and Jin](https://arxiv.org/abs/cond-mat/0308606) |
| ytterbium-173 | another spin state | 199 ± 2 | | any two directions of its nucleus, any field | [Kitagawa and others](https://arxiv.org/abs/0708.0752), 10.55(11) nm |

"Spins stretched" means that both atoms have their spins fully along the field, so that a pair can only be a triplet. The slider for the scattering length goes beyond the published value. A magnetic field can do that near a resonance. Only where one is in the table does the lab name the field, and only within 25 widths of it.

There is no pair of helium-3 in two spin states. Metastable atoms ionise each other when they meet, unless their spins are stretched, and no scattering length for that mixture was found.

## What is left out

- **In the clouds:** what the two kinds do to each other, the discrete levels, and any change of $T_c$ by repulsion.
- **In the gases that touch:** all temperatures but zero, the condensate's wave nature at its edge, the energy of a wall between two phases, and fluctuations.
- **In time:** the run is a slow change, with the gas at rest at each moment. How fast it could follow, and how a collapse goes on, is not worked out.
- **Losses:** at high density atoms are lost when three of them meet. The lab does not count that.

## How it was checked

The library's numbers are held to a table worked out by quadrature with 30 digits, in all five languages. The lab's fillings are compared with sums over every filling, and its gases with the virial theorem and the limits above ([the tests](../tests/js/demos/fermi-sea.test.mjs)). SymPy derives the formulas of this page ([`tests/symbolic/fermi-sea.py`](../tests/symbolic/fermi-sea.py)), and Wolfram repeats them. In Lean, the general statements of the first three sections are proved, that the library's integrals, chemical potential, energies and pictures are what they should be, and when two gases mix, part or collapse: [the list](proofs.md#bosons-fermions-and-mixtures).
