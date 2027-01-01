# Standard Model Feynman diagrams

[Standard Model Feynman diagrams](https://tonyxtyan.github.io/QMKit/demo/standard-model/) has every particle and every vertex of the Standard Model, and a board to put diagrams together on. Each diagram stands for a complex number, and the lab works it out from the diagram itself.
This page has the rules with their signs, how the numbers come about, what they were checked against, and where they stop being right.

## In the lab

The views stand on three shelves: **Build** has the sandbox and the levels, **Explore** the processes, the loops, the protons and the mirror, and **Reference** the vertices and the particles.

| View | What it shows |
|---|---|
| Sandbox | drag vertices from the tray onto the board. Lines that fit join by themselves. Find all diagrams of one of sixteen reactions, or draw anything. The equation of the diagram and the Lagrangian behind it grow as you draw, and for the energy, the angle and the spins that you pick each diagram's [amplitude stands beside it as a number](#one-amplitude-as-a-number) |
| Levels | ten things to make, from two muons to a pair of Higgs bosons, and ten classics of the textbooks, from the decay of a muon to Bhabha scattering, with up to three stars each |
| Processes | ten things that diagrams explain, from muon pairs at the top of the $Z$ to the decays of the Higgs. Press a diagram to leave it out |
| Loops | the electron's magnetism from one loop to five: the seven diagrams with two loops and what each gives, then all 72, 891 and 12,672 with more |
| Protons | protons and neutrons as three quark lines: a neutron falls apart, a proton catches an antineutrino, an electron looks inside, and two of them hold on to each other |
| Mirror | something that spins beside its image: one particle that flies, cobalt-60 or a muon that falls apart. [The $W$ tells the two apart](#left-right-and-the-mirror) |
| Vertices | all nineteen, with their rules, the terms of the Lagrangian behind them, and what their lines carry |
| Particles | all seventeen, with their masses and the vertices they have. A switch shows them left-handed or right-handed, as matter or as antimatter, with a W beside those that the $W$ feels |

Time runs from left to right. A line is matter if it has an arrow, a photon if it is a wave, a $W$ or $Z$ if it is a zigzag, a gluon if it is a coil, and a Higgs if it is dashed.

In the sandbox, pull a loose end to where it should go, press a line to cut it, and drag a vertex back to the tray to be rid of it. "Undo" takes back one step, "Restart" too, and each reaction and level is as you left it when you come back. Two ends join if they are the same particle and its arrow runs on through both. If they do not, the lab says why. As diagrams are found,
the small chart adds their arrows end to end, and the table says what those found so far would give by themselves.

### The colours

"Colours" has four schemes, for all views, each shown by a small diagram. One is on at a time, because two would want the same lines. Lines, vertices, and what belongs to them in the equation and the Lagrangian get the same one, and the key stands under the picture.

| Scheme | What has a colour |
|---|---|
| By particle | quarks, charged leptons, neutrinos, photon, gluon, W and Z, Higgs |
| By force | the photon, gluon, W and Z, and Higgs, and each vertex by the force that acts there |
| By electric charge | every line, darker or lighter with the size of its charge: 0, ⅓, ⅔ or 1 |
| By generation | matter of the first, second and third generation |

Where a scheme says nothing about something, it stays as it was. A vertex with a Higgs line counts as the Higgs', and one of W, photon and Z together as weak. The colours are no phases: only the arrows that add up have a hue that means one. The lab starts without a scheme.
Colours that can stand next to each other in a picture were picked to differ for people who see red and green alike too, those of particles and carriers less than those within each group, and there the shape of the line tells them apart.

### The equation and the Lagrangian

Beside the board, or under it on a phone, stands what the diagram says as an equation. It is written while you draw, also for a vertex that is still in your hand. For the photon's part in $`e^+e^- \to \mu^+\mu^-`$ it is

```math
iℳ_1 = \bar v(p_2)\,(ie\gamma^\mu)\,u(p_1)\;\frac{-ig_{\mu\nu}}{q^2}\;\bar u(p_3)\,(ie\gamma^\nu)\,v(p_4), \qquad q = p_1 + p_2.
```

- **Each piece belongs to something.** Point at a factor, or press it, and its line or vertex lights up on the board, with its term in the Lagrangian. It works the other way round too.
- **Matter** is written against its arrow, with a spinor at each end. $T^a$ acts on the colour of a quark, which is not written out.
- **Momenta.** $`p_1, p_2, \dots`$ are those of the outer lines as they are, first those that come in. $q$ runs along the arrow of matter. The three momenta in $\Gamma$ run into the vertex, so one that goes out has a minus sign.
- **Indices.** Each end of a line of spin 1 has a letter of its own. Very large diagrams use up the letters, and go on with $\mu'$, $\nu'$ and so on.
- **Loose ends** have no factor, so their index stays open. Outer lines that are not joined yet stand pale at the end.
- **A sign in front** is there if two alike have changed places against the first diagram of the same reaction. The sign of a whole reaction means nothing.
- **A width**, $`+\,im\Gamma`$, stands below the stroke for a line that can be nearly real, wherever the lab's numbers have it. Which $e$ and which $`\sin^2\theta`$ go in is [told below](#which-numbers-go-in).
- **Loops** are written as integrals over $`\ell`$, with $-1$ for each closed line of matter and $1/S$ if inner lines can change places in $S$ ways. No number is worked out for them. A loop of gluons also needs ghosts, which the lab leaves out.
- **One diagram is not the rate.** The equation is of the one on the board. The lab adds all diagrams of the reaction and then squares.

The Lagrangian has 25 terms once the Higgs field has settled at $v$. Those that the diagram needs are bright, and those that you have used before stay lit more faintly. The levels have the equation and the Lagrangian too, and every other view has the Lagrangian beside it or, on a phone, under it: a process lights the terms of the diagrams that count, a particle all that it has a part in, and the 12,672 diagrams with five loops need three terms. Point at a term to see what has it, and press one to see its vertex. "Equation and Lagrangian" under Advanced hides them. Six say how each kind of particle travels:

```math
\begin{aligned}
ℒ_{\text{free}} = {}& -\tfrac14(\partial_\mu A_\nu - \partial_\nu A_\mu)^2 - \tfrac12(\partial^\mu A_\mu)^2 - \tfrac14(\partial_\mu G^a_\nu - \partial_\nu G^a_\mu)^2 - \tfrac12(\partial^\mu G^a_\mu)^2 + \sum_\psi\bar\psi(i\gamma^\mu\partial_\mu - m)\psi
\\ & - \tfrac12W^+_{\mu\nu}W^{-\mu\nu} + m_W^2W^+_\mu W^{-\mu} - \tfrac14Z_{\mu\nu}Z^{\mu\nu} + \tfrac12m_Z^2Z_\mu Z^\mu + \tfrac12(\partial_\mu H)^2 - \tfrac12m_H^2H^2,
\end{aligned}
```

where $`W^\pm_{\mu\nu} = \partial_\mu W^\pm_\nu - \partial_\nu W^\pm_\mu`$, and likewise for $Z$ and $F$. The other nineteen are one for each kind of vertex:

```math
\begin{aligned}
ℒ_{\text{matter}} = {}& -eQ\,\bar\psi\gamma^\mu\psi A_\mu + g_s\,\bar q\gamma^\mu T^aq\,G^a_\mu - \frac{g}{\cos\theta}\bar\psi\gamma^\mu(T_3P_L - Q\sin^2\theta)\psi Z_\mu - \frac{g}{\sqrt2}\left(V\bar u\gamma^\mu P_Ld\,W^+_\mu + \text{h.c.}\right) - \frac mv\bar\psi\psi H,
\\ ℒ_{\text{three}} = {}& ie\left[(W^+_{\mu\nu}W^{-\nu} - W^-_{\mu\nu}W^{+\nu})A^\mu - W^+_\mu W^-_\nu F^{\mu\nu}\right] + ig\cos\theta\left[(W^+_{\mu\nu}W^{-\nu} - W^-_{\mu\nu}W^{+\nu})Z^\mu - W^+_\mu W^-_\nu Z^{\mu\nu}\right] - g_sf^{abc}(\partial_\mu G^a_\nu)G^{b\mu}G^{c\nu},
\\ ℒ_{\text{four}} = {}& -\tfrac14g_s^2f^{abe}f^{cde}G^a_\mu G^b_\nu G^{c\mu}G^{d\nu} + \tfrac12g^2\left[(W^+\!\cdot W^+)(W^-\!\cdot W^-) - (W^+\!\cdot W^-)^2\right] - g^2\cos^2\theta\left[(W^+\!\cdot W^-)(Z\cdot Z) - (W^+\!\cdot Z)(W^-\!\cdot Z)\right]
\\ & - e^2\left[(W^+\!\cdot W^-)(A\cdot A) - (W^+\!\cdot A)(W^-\!\cdot A)\right] - eg\cos\theta\left[2(W^+\!\cdot W^-)(A\cdot Z) - (W^+\!\cdot A)(W^-\!\cdot Z) - (W^+\!\cdot Z)(W^-\!\cdot A)\right],
\\ ℒ_{\text{Higgs}} = {}& \left(m_W^2W^+_\mu W^{-\mu} + \tfrac12m_Z^2Z_\mu Z^\mu\right)\left(\frac{2H}v + \frac{H^2}{v^2}\right) - \frac{m_H^2}{2v}H^3 - \frac{m_H^2}{8v^2}H^4.
\end{aligned}
```

The two parts with $`(\partial\cdot A)^2`$ and $`(\partial\cdot G)^2`$ are a choice of gauge, Feynman's, and give light and gluons their propagator. No rate depends on them. $W$ and $Z$ are in unitary gauge.

```js
import { LAGRANGIAN, equationOf } from "./demos/parts/diagram-equation.js";
import { laidOut } from "./demos/parts/feynman-sandbox.js";
import { reactionOf as named } from "./demos/parts/feynman.js";

const board = laidOut(named(["e", "e~"], ["m", "m~"]), 0);
equationOf(board).pieces.map((p) => p.text ?? `${p.top} / ${p.low}`);   // v̄(p₂), (i e γ^μ), u(p₁), −i g_μν / q², …
LAGRANGIAN.length;                                                      // 25
```

### One amplitude as a number

In the sandbox three things can be set for the reaction, and the lab then says what each of its diagrams gives, and what they give together.

- **Energy** is $`\sqrt s`$, that of the two together about their common middle. For something that falls apart it is its mass.
- **Angle** is that between the first that comes out and the first that comes in, about the same middle. For a decay it is measured from the axis that the spin of what falls apart is told along. Two fly apart back to back. Three or four are taken with equal momenta and as far from each other as they can be, at 120° or towards the corners of a tetrahedron: of all the ways to share out the energy this is one.
- **Spins** are told along each particle's own flight, in $`\hbar`$: $`\pm\frac12`$ for matter, $`\pm1`$ for light and gluons, and $`\pm1`$ or $0$ for $W$ and $Z$, where $0$ is one that swings along its flight. "Let the lab pick" takes the spins that bring most diagrams to bear, and never those for which they cancel to nothing.

| Row | What it is |
|---|---|
| $`ℳ_1, ℳ_2, \dots`$ | each diagram, for these spins. On a board only what has been found |
| All added | $`\sum_iℳ_i`$ |
| $`\lvertℳ\rvert^2`$ for these spins | $`\lvert\sum_iℳ_i\rvert^2`$ |
| Interference | how much more or less that is than $`\sum_i\lvertℳ_i\rvert^2`$, which is what there would be if the diagrams did not know of each other. How it is split depends on the gauge |
| $`\lvertℳ\rvert^2`$ over all spins | the average over spins and colours that come in, of the sum over those that go out |
| $`d\sigma/d\Omega`$ at this angle | $`\frac{1}{64\pi^2s}\frac{p_{\text{out}}}{p_{\text{in}}}`$ times that, for two into two. If the two that come out are alike it counts either of them, so over the whole sphere it adds up to $`2\sigma`$, as [the chart against the angle](#from-a-diagram-to-a-rate) does |
| Colours | which ones the numbers are for, where there are any |

Three things have to be known to read them.

- **The phase of all together means nothing**, and depends on how spinors are written down. So all $`ℳ_i`$ of a reaction are turned by the same angle, until the first that is not 0 is real and positive.
- **One diagram by itself can depend on the gauge**, and so can the angle between two of them. Here $W$ and $Z$ are in unitary gauge, and light has polarisations without a part along time. For an electron and a photon at 1 GeV, 60° and all spins against the flight the two diagrams give $-0.159$ and $-0.053$. Add $`4k/\text{GeV}`$ to the first photon's polarisation, which changes nothing that can be measured, and they give $+0.101$ and $-0.312$: now they pull against each other. The sum is $-0.212$ both times. Only that is physics.
- **The unit** is $`\text{GeV}^{4 - n}`$ with $n$ lines outside, so two into two has none.

At 10 GeV, with a left-handed electron and muon and their antiparticles right-handed, the photon's diagram for muon pairs gives $`e^2(1 + \cos\theta) = 0.1427`$ at 60° and the Z's $-0.0007$. At the mass of the $Z$ the second is $`-2.17\,i`$: a quarter turn from the first, so they do not interfere there at all.

```js
import { complex, numbersOf } from "./demos/parts/diagram-numbers.js";

const it = numbersOf(["e", "e~"], ["m", "m~"], { E: 10, angle: Math.PI / 3, spins: "LRLR" });
it.list[0][0];                       // 0.1427  the photon's, real because it is the first
complex(it.sum);                     // "0.1420"
it.mean;                             // 0.01123  |ℳ|² over all spins
```

`spins` has a letter for each line in order, those that come in first: `L` for against the flight, `R` for along it and `0` for no spin along it, or `auto`. The same words set it in an address: `?goal=muons&total=10&angle=60&spins=LRLR`.

### The levels

A level names a particle to make, a few things that may go in, and the vertices on the tray. Pick what goes in, draw a way for it to happen, and move the energy. Every line that is loose in the end comes out on the right, and pressing one turns it into another particle.

The score is the rate of the whole reaction, with all diagrams that have the same lines outside. One diagram by itself would not do: for $W$ bosons and photons its size depends on how light is described, and nature adds them all anyway. It is measured against the best there is in that level,

```math
\text{share} = \frac{\sigma(\text{your reaction}, E)}{\max \sigma}, \qquad \sigma \propto \sum_{\text{spins}}\left|\sum_i ℳ_i\right|^2,
```

where the maximum runs over everything that can go in and come out, and over the energies of the level. Making the particle at all earns one star, 30% two, and 90% three. The tests find each maximum again by trying everything. In the second level something falls apart, and its rate $`\Gamma`$ takes the place of $`\sigma`$.

Levels 11 to 20 are classics of the textbooks: muon decay, Compton, Møller and Bhabha scattering, annihilation and pair creation, a neutrino or an electron that meets another particle, and muon pairs from electrons and from quarks. There all lines outside are given, and what earns the stars is the diagrams that you find yourself: one star for the first, two for half of them and three for all. "Something to try" opens the same ten in the sandbox, with their energy, angle and spins to set.

The small chart keeps the rates seen so far. Stars stay in the browser from one visit to the next.

### Protons and neutrons

Each is three lines with a bracket round them. The pale coils between the lines stand for the gluons that hold them together, and no number comes from them. The lab takes what the strong force does from measurement: $`g_A = 1.2753`$, the magnetic moments, and how the charge is spread.

**A neutron falls apart.** A $d$ turns into a $u$ and lets go of a $W$. With $`\Delta = m_n - m_p`$ and $`E_\nu = \Delta - E_e`$,

```math
\frac{1}{\tau} = \frac{G_F^2|V_{ud}|^2}{2\pi^3\hbar}\,(1 + 3g_A^2)(1 + \delta)\int_{m_e}^{\Delta} F(E_e)\,p_eE_eE_\nu^2\,dE_e, \qquad F = \frac{x}{1 - e^{-x}},\quad x = \frac{2\pi\alpha E_e}{p_e},
```

with $`\delta = 0.0395`$ for light that is sent out and taken back ([Czarnecki, Marciano and Sirlin](https://arxiv.org/abs/1907.06737)). This gives 877 s. Measured are 878.4 ± 0.5 s, and the error of $`g_A`$ alone allows for 1.5 s. The slider changes $`\Delta`$ and leaves the rest as it is. Below $`m_e`$ a neutron lasts for ever, and hydrogen does not.

**A proton catches an antineutrino.** The same vertices, turned round:

```math
\sigma = \frac{G_F^2|V_{ud}|^2}{\pi}\,(1 + 3g_A^2)(1 + \delta_i)\,p_eE_e\left(1 - \frac{7E_\nu}{m_p}\right), \qquad E_e = E_\nu - \Delta,
```

with $`\delta_i = 0.0247`$ and the recoil to first order ([Vogel and Beacom](https://arxiv.org/abs/hep-ph/9903554)). A reactor's spectrum is that of uranium-235 alone ([Huber and Schwetz](https://arxiv.org/abs/hep-ph/0407026)).

**An electron looks inside.** The curves are Rosenbluth's formula with Hofstadter's dipole $`(1 + Q^2/0.71\,\text{GeV}^2)^{-2}`$, and Galster's fit for the charge inside a neutron. The dashed curve is for a point with the charge of a proton and no magnetism beyond Dirac's.

**Two of them hold on.** A $u$ and a $d$ change places, which between the two looks like a pion. What is passed across with mass $m$ reaches about $`\hbar/mc`$, 1.4 fm for a pion, and the chart is $`e^{-r/\lambda}`$ with that length.

```js
import { betaRate, caught, reach, thrown } from "./demos/parts/nucleons.js";

1 / betaRate();                       // 877  s, how long a neutron lasts
1 / betaRate(1.0);                    // 5409  s, if it were heavier than a proton by 1 MeV only
caught(4);                            // 6.73e-43  cm², for 4 MeV
thrown(0.55, Math.PI / 2, "p");       // 1.3e-8  barn, at 550 MeV and 90°
reach(139.57);                        // 1.41  fm
```

### Left, right and the mirror

A mirror turns over whatever goes round, but leaves alone what flies past it. So a particle whose spin points against its flight, a left-handed one, has a right-handed image. Is what the mirror shows also something that nature does? For light, the strong force and gravity it is. For the $W$ it is not: it takes hold of left-handed matter and right-handed antimatter only.

"Left-handed" is said of two things, and the lab keeps them apart.

- **The spin along the flight**, or helicity. It is what a detector sees, and what the switch in the mirror sets.
- **The half of the field** that $`P_L`$ picks out, or chirality. It is what a force goes by, and what the switch in the table of particles sets.

Without mass the two are the same. With mass, a left-handed electron of speed $v$ has a share

```math
\frac{|u_L|^2}{|u|^2} = \frac{E + p}{2E} = \frac12\left(1 + \frac vc\right)
```

of itself in the left half, and a right-handed one $`\frac12(1 - v/c)`$. For antimatter it is the other way round. A force with strengths $`g_L`$ and $`g_R`$ on the two halves then takes hold of it with $`\ell g_L^2 + (1 - \ell)g_R^2`$, where $`\ell`$ is that share. This is the length of the bars, against the larger of $`g_L^2`$ and $`g_R^2`$. Nature does what the mirror shows if the particle is at rest or $`g_L^2 = g_R^2`$, and not otherwise.

**Cobalt-60.** Its nucleus gives one unit of spin to an electron and an antineutrino. Both then have their spin along that of the nucleus, and the $W$ makes the electron left-handed, so it flies the other way. With $P$ for how well the spins are lined up,

```math
W(\theta) \propto 1 - P\,\frac vc\cos\theta .
```

[Wu, Ambler, Hayward, Hoppes and Hudson](https://doi.org/10.1103/PhysRev.105.1413) saw it in 1957 with $P$ and $v/c$ both near 0.6, months after [Lee and Yang](https://doi.org/10.1103/PhysRev.104.254) had pointed out that nobody had looked. The lab starts with their two numbers.

**A muon.** With $x$ for the energy of its electron against the most that it can have, and without the electron's mass,

```math
\frac{d\Gamma}{dx\,d\cos\theta} \propto x^2\left[3 - 2x \mp P(2x - 1)\cos\theta\right],
```

with $-$ for a muon and $+$ for an antimuon. [Garwin, Lederman and Weinrich](https://doi.org/10.1103/PhysRev.105.1415) saw this one, in the same issue.

**With matter and antimatter swapped too**, the mirror is right again for everything here. Almost: the phase in the mixing of quarks leaves a difference, whose size is

```math
J = \text{Im}(V_{us}V_{cb}V_{ub}^*V_{cs}^*) = 3.1\times10^{-5}.
```

It takes all three generations at once, and was first seen in [kaons in 1964](https://doi.org/10.1103/PhysRevLett.13.138). No diagram in this lab shows it.

```js
import { felt, jarlskog, lean, leftHalf, mirrored } from "./demos/parts/handedness.js";

leftHalf("right", "matter", 0.99);                                    // 0.005  of a fast right-handed electron is there for the W
felt("e", "right", "matter", 0.99).map((f) => f.share);               // [1, 0.745, 0.005]  for the photon, the Z and the W
lean("cobalt", "matter", { speed: 0.6, lined: 0.6 });                 // -0.36  with Wu's numbers
jarlskog();                                                           // 3.117e-5
```

## What a vertex keeps

A line is named by the particle that runs along it into the vertex, and an electron that leaves counts as a positron that enters. Then electric charge, the number of quarks, the number of leptons and colour all add up to nothing at every vertex. The lab's list has 74 ways to fill the
nineteen vertices, and all of them do.

[Lean](proofs.md#the-standard-model-lab) proves that charge, quark number and the lepton number of each generation are kept at every filling, and so from end to end of any diagram whose joins pair opposite ends. Colour is checked on the same list of fillings; the Lean proof does not cover the colour tensors. The sandbox still has to refuse a join that reuses an end already taken.

## The rules

The lab uses the rules of Peskin and Schroeder with one change of sign: the electron's charge is $-e$ with $e > 0$. The metric is $(+,-,-,-)$ and all momenta run into the vertex. With $`D_\mu = \partial_\mu + ieQA_\mu + \dots`$ for the electroweak part and $`D_\mu = \partial_\mu - ig_sT^aG^a_\mu`$ for gluons,

| Vertex | Rule |
|---|---|
| matter and photon | $`-ieQ\gamma^\mu`$ |
| matter and $Z$ | $`-\frac{ig}{\cos\theta}\gamma^\mu(T_3P_L - Q\sin^2\theta)`$ |
| matter and $W$ | $`-\frac{ig}{\sqrt2}V\gamma^\mu P_L`$ |
| quark and gluon | $`+ig_s\gamma^\mu T^a`$ |
| matter and Higgs | $-im/v$ |
| $`W^+W^-\gamma`$, $`W^+W^-Z`$ | $`+ie\,\Gamma`$, $`+ig\cos\theta\,\Gamma`$ |
| three gluons | $`g_sf^{abc}\,\Gamma`$ |

with the lines in that order in

```math
\Gamma^{\mu\nu\rho} = g^{\mu\nu}(p_1 - p_2)^\rho + g^{\nu\rho}(p_2 - p_3)^\mu + g^{\rho\mu}(p_3 - p_1)^\nu.
```

The lab shows the rules of the other twelve. Lines inside have the propagators of unitary gauge, so each of them is a particle that exists:

```math
\frac{i(\gamma\cdot p + m)}{p^2 - m^2}, \qquad \frac{-i}{q^2 - m^2}\left(g_{\mu\nu} - \frac{q_\mu q_\nu}{m^2}\right), \qquad \frac{-ig_{\mu\nu}}{q^2}, \qquad \frac{i}{q^2 - m_H^2}.
```

A relative sign is easy to get wrong here, and a wrong one shows: with $`-ie\,\Gamma`$ for $`W^+W^-\gamma`$ the rate of $`e^+e^- \to W^+W^-`$ grows without end, and light's own symmetry fails.

## From a diagram to a rate

`demos/parts/feynman.js` does this for any reaction with up to four lines outside, and for decays into three.

1. **All diagrams.** It joins the outer lines two and three at a time, in every way that a vertex allows, until one line is left. This gives each tree diagram once: 3 for $`e^+e^- \to \mu^+\mu^-`$, 6 for $`e^+e^- \to e^+e^-`$, 4 for two gluons into two.
2. **One number each.** Spinors and polarisation vectors for each choice of helicities go through the rules and propagators as matrices. Masses are kept. Swapping two fermions changes the sign.
3. **Colours.** The matrices $`T^a`$ and the numbers $`f^{abc}`$ are written out and summed over all colours.
4. **The sum, squared.** For diagrams $i$ and $j$ the lab keeps $`\sum ℳ_iℳ_j^*`$ over helicities and colours. Leaving a diagram out leaves out a row and a column. What is left adds up to $`|\sumℳ_i|^2`$ over those that stay.
5. **Angles.** The integral goes in steps that get finer towards the angle where a line inside is nearly real. Two alike in the end count once in $\sigma$, but the chart against the angle shows either of them, so its sum over all directions is twice $\sigma$.
6. **Three in the end.** The rate of a decay is an integral over the mass of a pair and an angle in it. Where a line inside can be real, as the $W$ in $`t \to b\,e^+\nu_e`$, its pair is taken, with steps that get finer around its mass.

The arrows in the lab are $`ℳ_i`$ for one choice of helicities, turned together so that the first points to the right.

```js
import { crossSection, fitting, reactionOf, total } from "./demos/parts/feynman.js";
import { running } from "./demos/parts/rates.js";

const muons = reactionOf(["e", "e~"], ["m", "m~"]);
muons.diagrams.length;                                                   // 3  photon, Z and Higgs
total(crossSection(muons, 91.1879, fitting(muons, 91.1879, running)));   // 1983  pb, at the top of the Z
const pairs = reactionOf(["e", "e~"], ["W-", "W+"]);
total(crossSection(pairs, 500, fitting(pairs, 500)));                    // 7.18  pb with all four
total(crossSection(pairs, 500, fitting(pairs, 500)), [false, false, false, true]);   // 133  pb with the neutrino's alone
```

A name with `~` is an antiparticle. `m` is the muon, `l` the tau, `ve`, `vm` and `vt` the neutrinos, `A` the photon.

## Which numbers go in

Measured values are those of the Particle Data Group, 2026. Three numbers set all electroweak couplings, and which three is a choice. `fitting` makes it:

| For | From | Why |
|---|---|---|
| reactions with $W$, $Z$ or Higgs outside | $`G_F`$, $`m_W`$, $`m_Z`$, with $`\sin^2\theta = 1 - m_W^2/m_Z^2 = 0.223`$ | the diagrams cancel only if the couplings fit each other exactly |
| matter that meets through a photon or $Z$ | $`G_F`$, $`m_Z`$, the measured $`\sin^2\theta = 0.2315`$, and $`\alpha`$ at the energy | this takes in the largest loops, so the $Z$ comes out as measured |
| light on electrons | $`\alpha`$ at rest | it is what soft light sees |

Quarks mix by the matrix $V$ with its three angles and its phase, $`s_{12} = 0.22501`$, $`s_{23} = 0.04183`$, $`s_{13} = 0.003732`$ and $`\delta = 1.147`$. A vertex has $V$ where the up-type quark leaves and $`V^*`$ where it enters. The rows and columns stand at right angles to each other. Without that, $`u\bar c \to W^+W^-`$ by way of $d$, $s$ and $b$ would grow without end.

The strong coupling runs with two loops from 0.118 at the mass of the $Z$. Unstable particles inside have their measured widths.

## Loops

A loop has a momentum that nothing fixes, so a diagram with one is an integral. The sandbox counts loops and writes the integral. It has numbers for one kind: draw a diagram of the magnetism of an electron, a muon or a tau there, with nothing but photons, and it says which one it is and, with one loop or two, what it gives. Four processes have them, with known results, in `demos/parts/rates.js`, and the electron's magnetism has a view of its own.

**The charge that runs.** A photon that carries $Q$ sees the charge through pairs that come and go,

```math
\alpha(Q) = \frac{\alpha}{1 - \Delta\alpha(Q)}, \qquad \Delta\alpha_f = \frac{2\alpha}{\pi}\int_0^1 x(1-x)\ln\left(1 + x(1-x)\frac{Q^2}{m_f^2}\right)dx
```

for each lepton. At low energy quarks are hadrons, and no diagram gives their part. It is taken from measured rates of $`e^+e^-`$ into hadrons ([Burkhardt and Pietrzyk](https://arxiv.org/abs/1106.2991)).

**The electron as a magnet.** $a = (g-2)/2$ is a series in $`\alpha/\pi`$ that starts with Schwinger's $`\frac12`$. The lab has five terms, for $1, 7, 72, 891$ and $`12{,}672`$ diagrams. For the fifth it uses 5.891, from [Volkov](https://arxiv.org/abs/2404.00649). An older value,
6.737, was [corrected](https://arxiv.org/abs/2412.06473) to agree with it.

### Two loops

The view called Loops takes the magnetism further. With two loops there are seven diagrams. With $`\eta = 1 - \xi`$ for the gauge ($`\xi = 1`$ is Feynman's, $`0`$ Landau's) and $`L = \ln(m/\lambda)`$ for a small mass $`\lambda`$ that is lent to the photon, they give, in units of $`(\alpha/\pi)^2`$,

| Diagram | How many | What it gives | At $`\xi = 1`$ |
|---|---|---|---|
| crossed | 1 | $`\frac{6 + 13\pi^2 - 30\pi^2\ln 2 + 45\zeta(3)}{36} - \eta\frac{12 + \pi^2}{36} - \frac{\eta^2}{16}`$ | $`-0.467645`$ |
| ladder | 1 | $`\frac{33 + 8\pi^2}{144} + \eta\frac{12 + \pi^2}{36} + \frac{\eta^2}{16}`$ | $`0.777478`$ |
| corner | 2 | $`\frac{-201 + 4\pi^2 + 24\pi^2\ln 2 - 36\zeta(3)}{144} - \eta\frac{21 - 2\pi^2}{144} + \frac{(3 - \xi)L}{4}`$ | $`-0.282010 + L/2`$ |
| on the line | 2 | $`\frac{33 - 4\pi^2}{144} + \eta\frac{21 - 2\pi^2}{144} - \frac{(3 - \xi)L}{4}`$ | $`-0.044989 - L/2`$ |
| with a pair | 1 | $`\frac{119}{36} - \frac{\pi^2}{3}`$ | $`0.015687`$ |

and together

```math
\frac{197}{144} + \frac{\pi^2}{12} + \frac34\zeta(3) - \frac{\pi^2}{2}\ln 2 = -0.328479,
```

the number that Petermann and Sommerfield found in 1957. $`\xi`$ and $L$ have gone. That is the point of the view: what one diagram gives depends on how light is written down, and on how the infinities of its loops are taken off, so by itself it means nothing. Only the sum can be measured.

Three choices are behind the single numbers. The photon's propagator is $`-\left(g_{\mu\nu} - \eta\,k_\mu k_\nu/(k^2 - \lambda^2)\right)/(k^2 - \lambda^2)`$. The mass is the measured one. Each part inside that changes an electron's charge has that change at rest taken off where it occurs, one for every vertex and one for every line inside. What vanishes with $`\lambda`$ is left out.
In the gauge $`\xi = 3`$ of Fried and Yennie $L$ drops out of every diagram.

```js
import { TWO, count, diagrams, seven } from "./demos/parts/loops.js";

seven(1, 0.01)[1];                             // 0.777478  the ladder, in Feynman's gauge
seven(3, 0.01).reduce((a, b) => a + b);        // -0.328479  all seven, in any gauge
diagrams(3).length;                            // 72
diagrams(5).filter((d) => !d.rings.length).length;   // 6354  along a single electron line
count(10);                                     // 34845294582
```

### How the diagrams multiply

`diagrams(n)` finds all diagrams with $n$ loops: it pairs the photon ends along the electron line and on closed electron loops in every way, drops what falls in two when one line is cut, and keeps one of those that differ only in the names of their vertices. Closed loops with an odd number of photons are left out,
since the same loop run the other way takes away what they give. That leaves $1, 7, 72, 891$ and $`12{,}672`$ for one to five loops, and the lab draws every one of them.

How many there are with more follows without drawing. In a world without space or time every diagram counts 1, and the sum over all is an integral over one number $A$ ([Cvitanović, Lautrup and Pearson](https://doi.org/10.1103/PhysRevD.18.1939)). With the mean over a normal distribution of $A$,

```math
S = \frac{\langle(1 - xA^2)^{-3/2}\rangle}{\langle(1 - xA^2)^{-1/2}\rangle}, \qquad D = \frac{\langle A^2(1 - xA^2)^{-1/2}\rangle}{\langle(1 - xA^2)^{-1/2}\rangle}, \qquad \Gamma = \frac{\langle A^2(1 - xA^2)^{-3/2}\rangle}{\langle(1 - xA^2)^{-1/2}\rangle\,S^2D},
```

and the number wanted stands before $`x^n`$ in $`\Gamma`$. Each further loop brings about $2n$ times as many. A loop also makes a diagram smaller by $`\alpha/\pi \approx 1/430`$, so if every diagram counted alike the terms would start to grow at about 214 loops. In truth the diagrams cancel each other to a large part, and nobody knows where the terms turn.
Dyson argued in 1952 that they must: a sum that settled down would also settle down for a world in which like charges attract, and there empty space would fall apart into pairs. The slider for $`1/\alpha`$ shows it with the five terms that are known. At $`\alpha \approx 1`$ they stop shrinking.

**The Higgs into light.** The $W$ goes round the loop with $`A_1 = -8.3`$ and the top with $`N_cQ_t^2A_{1/2} = +1.8`$, so they pull against each other. The rate is 9.3 keV.

**The Higgs into gluons** goes by the top and the bottom, with the strong force to third order.

## In other calculators

Under the settings of the sandbox, "Check it in another calculator" writes the reaction on the board as a file for a program that others use for such work. It has the lab's masses and strengths in it, and in a comment the number that the lab gets with just those.

| Program | What the file does | How far it is from the lab |
|---|---|---|
| [MadGraph5_aMC@NLO](https://launchpad.net/mg5amcnlo) | draws all diagrams, and finds the rate of a decay or $`\sigma`$ by trying events | at most twice its own error, which is 0.03 to 0.3%, in eight of the sandbox's reactions, 1% below at 1 MeV, and 0.2% above for the top quark |
| [FeynCalc](https://feyncalc.github.io) with [FeynArts](https://feynarts.de), in Mathematica | derives $`\lvertℳ\rvert^2`$ as a formula, and puts the lab's energy and angle into it | 13 digits or more |

The lab has a cross-section where two particles become two, and a rate for a decay into two or three, such as $`\mu^- \to \nu_\mu e^- \bar\nu_e`$. MadGraph's file then finds that number, and has the lab's in a comment. The lab has none where light or a gluon that goes out makes the rate depend on a choice of cuts, as in $`Z \to e^+e^-\gamma`$, nor where a collision makes three or more, as in $`e^+e^- \to \mu^+\mu^-\gamma`$ or $`e^+e^- \to W^+W^-Z`$. For those MadGraph's file makes a program for $`\lvertℳ\rvert^2`$ alone, and has the lab's value and its momenta in a comment. FeynCalc's file never adds up over directions: it works out $`\lvertℳ\rvert^2`$ at one choice of momenta, for any reaction with up to four lines outside, decays into three among them. With more it stops at the amplitudes, because the square may take very long.

Three things differ on purpose.

- **One set of strengths.** The lab's own page takes the measured angle of the weak force for reactions of fermions alone, and lets the electric charge run. These programs want one set for all vertices, so the file has the one that fits together, and the lab's number beside it is for that set too. At the top of the $Z$ it is 2,006 pb for muon pairs in place of 1,983.
- **Mixing of quarks.** MadGraph takes it as a series in $`\lambda = 0.225`$ and has $`\lvert V_{tb}\rvert = 1`$, where the lab has 0.9991. That is the 0.2% for the top quark. Its $u$, $d$ and $s$ weigh nothing.
- **More diagrams.** FeynArts draws the parts of the Higgs field that the $W$ and the $Z$ have taken up as lines of their own, so it counts more diagrams. Their sum is the same.

At 1 MeV, for light on an electron, it is MadGraph that is off: its $`\lvertℳ\rvert^2`$ is the lab's to 16 digits, and Klein and Nishina's formula gives the lab's $`\sigma`$.

For work beyond single diagrams there are also [FORM](https://www.nikhef.nl/~form/) for long traces, and [Sherpa](https://sherpa-team.gitlab.io) and [Whizard](https://whizard.hepforge.org) for whole collisions. The lab writes no files for those.

## How it was checked

None of these share code with the lab.

- **Textbook formulas**, with every sum over helicities and colours done: Bhabha, Møller, muon pairs, $`e^+e^- \to \gamma\gamma`$, and $`q\bar q \to gg`$, $`gg \to q\bar q`$, $`qg \to qg`$, $`qq' \to qq'`$ and $`gg \to gg`$ agree to between 6 and 9 digits. Compton scattering is Klein and Nishina's formula from 1 keV to 60 MeV.
- **One spin at a time.** The amplitudes that the lab shows are $`e^2(1 \pm \cos\theta)`$ for muon pairs with the photon, and with the $Z$ beside it the ratio of the propagators and the charges, real and imaginary part. For Møller scattering they are $`2e^2s/\lvert t\rvert`$ and $`2e^2s/\lvert u\rvert`$, for Compton $`\lvertℳ\rvert^2 = 4e^4\,s/\lvert u\rvert`$ and $`4e^4\,\lvert u\rvert/s`$, and a muon with its spin up or down falls apart as $`64\,G_F^2\,((p - ms)\cdot p_{\bar\nu})(p_e\cdot p_\nu)`$. Added up over all spins they are the $`\lvertℳ\rvert^2`$ that the rates are made of, to 9 digits.
- **The mirror.** How the electrons of a muon leave is worked out from the lab's own amplitudes too, over all ways that the two neutrinos can go, for muons and antimuons, and agrees with the formula above to $`2\times10^{-3}`$ of all. SymPy gets both formulas, the share in the left half and $J$ from spinors and the three angles. [Lean](proofs.md#the-standard-model-lab) proves the share, for which forces and speeds the image is right, and the angles that are drawn.
- **Symmetry.** With a photon's or gluon's momentum in place of its polarisation, the sum of all diagrams must be 0. It is, to $`10^{-12}`$ of the largest, in nine reactions with $W$ bosons, quarks and gluons. Without one of the diagrams it is not.
- **High energy.** For $`W^+W^- \to ZZ`$ with bosons that swing along their flight, one diagram grows as $`E^4`$. Without the Higgs, what is left tends to $`s/v^2`$. With it, it tends to how the parts of the Higgs field scatter that $W$ and $Z$ have taken up, to 0.2%.
- **Measurements.** The muon lasts 2.19 µs, measured 2.197. A $Z$ goes into $`e^+e^-`$ at 83.4 MeV, measured 84.0. At the top of the $Z$ there are 20.75 hadronic events for each pair of muons, measured 20.77. $`1/\alpha`$ at the $Z$ is 128.96. The Higgs' shares are those of the
  [LHC Higgs working group](https://arxiv.org/abs/1610.07922) to 4% of each.
- **Protons and neutrons.** The neutron's life is 877 s, measured 878.4. The area for an antineutrino agrees with the [Strumia and Vissani](https://arxiv.org/abs/astro-ph/0302055) formula to 1% from 2 to 8 MeV. Without structure Rosenbluth's formula goes over into Mott's and Dirac's.
- **Another program.** [MadGraph5_aMC@NLO](https://launchpad.net/mg5amcnlo) has the same $`\lvertℳ\rvert^2`$ in 47 reactions with all nineteen vertices, up to 116 diagrams, for each of 1,169 choices of helicities, added up over colours. They agree to 14 digits, or to $`10^{-6}`$ and better where MadGraph leaves out the mass of a light quark. It had the lab's masses, strengths and mixing. [`standard-model-madgraph.mjs`](../tests/symbolic/standard-model-madgraph.mjs) does it again for whoever has MadGraph.
- **A formula from a third.** FeynCalc's $`\lvertℳ\rvert^2`$ in Mathematica is the lab's to 13 digits in thirteen reactions, among them Bhabha and Møller scattering, $`q\bar q \to gg`$, $`e^+e^- \to W^+W^-`$ and the muon's decay.
- **A second derivation.** [`standard-model.py`](../tests/symbolic/standard-model.py) gets the rules of $W$, $Z$, photon and Higgs from the Lagrangian with SymPy, and sums ten reactions over helicities with traces instead of spinors. Every interference between two diagrams comes out the same as in the lab, sign and all, to 14 digits. [`standard-model.wls`](../tests/symbolic/standard-model.wls) derives the textbook formulas in the Wolfram Language.
- **The equations that it writes.** [`standard-model-equations.py`](../tests/symbolic/standard-model-equations.py) reads the words on the screen, sign by sign and index by index, and works them out with other $\gamma$ matrices. In 29 reactions with all nineteen vertices, each of the 88 equations gives the number that the lab has for its diagram, to 13 digits. It also reads the 25 terms of the Lagrangian: $i$ times each of the nineteen is the rule of its vertex, and $i$ over each free one its propagator.
- **The seven with two loops** are derived in [`two-loops.py`](../tests/symbolic/two-loops.py) from the rules above: traces in $D$ dimensions, integration by parts down to three integrals, and counterterms. It finds the sum to 9 digits in five gauges and with four masses for the photon. The ladder, the crossed one and the pair agree with Volkov's numerical values ([table 2](https://arxiv.org/abs/1507.06435)). He takes the infinities off the other four in another way, and their sum agrees.
- **The numbers of diagrams** are counted in three ways: by finding all, by the formula with exact fractions, and against the literature up to ten loops.
- **Proofs** that the field equations of this Lagrangian are solved by the lab's diagrams, each with its sign, that vertices and diagrams keep what they must, that the gauge drops out of the seven, and of three formulas of the code, are [in Lean](proofs.md#the-standard-model-lab).

One comparison is meant to differ. The rate of $W$ pairs lies 10 to 25% above the points of [OPAL](https://arxiv.org/abs/0708.1311), because the electrons lose light before they meet and the lab leaves that out.

## Where it stops

- Tree diagrams are the lowest order. They are off by some percent, and those with gluons by half or more.
- An unstable particle inside a diagram has its whole measured width as soon as $q^2 > 0$. It should fade far below the mass, as there is less to fall apart into. For the muon's decay by way of a $W$ this makes the rate too small by $`(\Gamma_W/m_W)^2`$, 0.07%. At the peaks it changes nothing.
- Light sent out by the beams is left out. At the top of the $Z$ it takes away about a quarter.
- Quarks and gluons come out as if they were free. The peaks of $`\psi`$ and $`\Upsilon`$ are not in $R$.
- Three quark lines are a drawing. What holds them together is not worked out, and the numbers for it are measured ones. The dipole is good to some percent, up to a few GeV.
- The seven formulas of two loops leave out what vanishes with the mass lent to the photon. No single diagram with three loops or more gets a number, only all together.
- Neutrinos have no mass, so they do not mix. The phase in the mixing of quarks is there, but matter and antimatter differ by it only where a loop takes part, or two ways with different quarks end in the same place. The mirror only says how small the difference is.
- The board takes any diagram, but the lab works out rates only for two in and two out, and for decays into two or three. Amplitudes it has for up to five lines outside, but not for five gluons, which have 32,768 choices of colour.
- A decay into three that sends out light or a gluon, like $`Z \to e^-e^+\gamma`$, has no rate here. The softer the light, the more often it happens, without end. Only with loops, or a least energy that a detector sees, is there a number. `endless` in `feynman.js` says for which decays that is so.

## The code

| File | What it has |
|---|---|
| `demos/parts/standard-model.js` | particles, vertices, couplings, and $`\alpha_s`$ |
| `demos/parts/feynman.js` | all tree diagrams of a reaction, their amplitudes, cross sections and widths |
| `demos/parts/diagram-levels.js` | the levels, their best rates, and how a board stands in one |
| `demos/parts/diagram-numbers.js` | the amplitude of each diagram for an energy, an angle and spins, and how it is written |
| `demos/parts/handoff.js`, `handoff-view.js` | the reaction as a file for MadGraph and FeynCalc, and what the lab has for the same |
| `demos/parts/handedness.js` | left and right, how much the $W$ meets, and what a mirror shows |
| `demos/parts/rates.js` | loops, $R$, and the decays of the Higgs |
| `demos/parts/feynman-sandbox.js` | the board: what joins, which particle each line is, which diagram it makes |
| `demos/parts/diagram-equation.js` | the equation of a board, piece by piece, and the Lagrangian |
| `demos/parts/lagrangian.js`, `lagrangian-view.js` | which of its terms the views without a board need, and where it stands there |
| `demos/parts/equation-sheet.js` | the sheet that shows them |
| `demos/parts/diagram-colours.js` | the colour schemes, and their key |
| `demos/parts/diagram-picture.js` | drawing a board or a vertex, large or as a stamp |
| `demos/parts/collisions.js` | the ten processes |
| `demos/parts/loops.js` | all diagrams with loops, how many there are, and what the seven of two loops give |
| `demos/parts/loops-told.js`, `loops-view.js` | what the view of loops says, its pictures, and which diagram a board of the sandbox is |
| `demos/parts/nucleons.js` | protons and neutrons: which quark line runs where, and the numbers |
| `demos/parts/nucleon-view.js` | the picture of them |
| `demos/parts/standard-model-view.js` | the other pictures, and what a hand does |

All but the sheet and the two pictures at the end need nothing from the lab, so another page can use them to work out or draw diagrams of its own.
