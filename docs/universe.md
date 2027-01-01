# Build your own universe

In [the lab](https://tonyxtyan.github.io/QMKit/demo/universe/) you choose which forces there are and which particles feel them. That is all it takes to write down a quantum field theory. The lab says at once whether the theory holds together, how its forces change with energy, and what its Lagrangian is. It also has [dark matter](#dark-matter) and [several theories of gravity](#gravity) to put in, [a chart of all symmetry groups](#all-symmetry-groups), [a film of matter as it clumps](#how-matter-clumps), with dark matter and without, and [a galaxy that turns](galaxy.md) as measured beside one that turns as a theory says.

It starts with our own universe. The physics comes from [`js/gauge.js`](../js/gauge.js), and [its guide](gauge.md) has the formulas and what they were checked against. This page is about the lab.

## How to play

- **Pull a particle up or down** to change its charge. It moves in steps of 1/6, or finer where a universe has finer charges.
- **Drag one in** from the tray, or tap it there. **Drag one onto the tray** to take it out.
- **Tap a pair of scales** to see what lies on it, particle by particle.
- **Under the picture's settings** each force and each particle has a row, with any group, any representation of a list, any charge, and the strength of each force. "Undo" takes back one step at a time. "Start again" and another universe to start from go into it too, so what you built is one step away.
- **"Dark matter"** and **"Gravity"** put in one of the known ideas and say how it stands with experiments.
- **In "Symmetries"** tap a group to see what it is, and add it as a force.
- **With keys:** left and right go from particle to particle, up and down change the charge, plus and minus the number of copies, and Delete takes one out.

A particle is drawn as its states. The dots side by side are the states under the first force, such as the three colours of a quark, and those below each other the states under the others. Rings stand for a mirror-image representation, such as $\bar 3$. Squares in a dashed frame are scalars.

### The colours

"Colours" has three schemes, in the hues of [the Standard Model lab](standard-model.md), with a key under the picture. The lab starts without one. The colours are no phases.

| Scheme | What has a colour |
|---|---|
| By particle | each state by what it is: quark, charged lepton, neutrino or scalar. In the Lagrangian and the chart also the forces |
| By force | each force, in the chart and in the Lagrangian. A particle has a mark on its edge for each force that it feels, and a pair of scales one for each force that it is about |
| By electric charge | each state, darker or lighter with the size of its charge |

One particle can hold several kinds. In our universe $\ell$ is a neutrino above an electron. In SU(5) the $\bar 5$ is three antiquarks, an electron and a neutrino, and in SO(10) the 16 is a whole family. On the scales such a particle is striped, with as much of each colour as it has states of that kind, and in the Lagrangian the stripes are a line under its term.

The electric charge is $T_3 + Y$, or $`T_{3L} + T_{3R} + \tfrac12(B - L)`$ where left and right are alike, and in the larger groups what that becomes there. This takes for granted that the forces break as ours do. A quark here is what has a quark's three colours, whatever its charge, and a lepton what has no colour and a lepton's charge. Pull a lepton to another charge and it is no longer one of ours, so it turns grey. So does what comes in a representation that none of ours has, such as a weak triplet, and what feels a new force of more than one boson, because the lab can't know what that does to it. In a very small picture the key gives way to the picture. Copies are one particle here, so there is no scheme by generation.

[The galaxy](galaxy.md) takes the same schemes, with one colour for its stars and gas and one for the dark matter around them.

**A puzzle to begin with** is "Only quarks: find the rest". Three scales tip. Which two particles level them?

## What the scales weigh

A force is carried by bosons, and it rests on a symmetry. Quantum physics can break that symmetry although the equations have it. This is an anomaly. For a force it is fatal: chances no longer add up to 100%. Whether it happens is a matter of adding up all matter in a triangle diagram with a boson at each corner.

Each pair of scales is one such sum over the left-handed matter. Positive shares lie on the right and negative ones on the left.

| Scales | Bosons at the corners | What a particle weighs |
|---|---|---|
| strong³ | three gluons | $A$: 1 for the 3, $-1$ for the $\bar 3$, for each state under the other forces |
| strong² · Y | two gluons and one of hypercharge | ½ of its $Y$, for each colour triplet |
| weak² · Y | two weak bosons and one of hypercharge | ½ of its $Y$, for each weak doublet |
| Y³ | three of hypercharge | $Y^3$, for each state |
| gravity² · Y | two gravitons and one of hypercharge | $Y$, for each state |
| weak pairs | none: this is Witten's condition | 1 for each doublet, and $2T$ for a larger kind. The number has to be even |

Larger representations weigh more. With one boson of a U(1) a particle in the representation $R$ weighs its charge times the index $T(R)$, which is ½ for a doublet of SU(2) or a triplet of SU(3), and 2 for a triplet of SU(2). Witten's condition counts $2T(R)$, which is 1 for a doublet, 4 for a triplet of SU(2) and 35 for its six states. Other groups go the same way. For some there is nothing to weigh with three bosons of the group itself, as for SO(10), whose matter is always level there. Beside a U(1) it does weigh: the 16 of SO(10) with charge 1 puts +2 on the scale with two bosons of SO(10).

## Why our charges are what they are

Take the five kinds of matter in our universe, with three colours and weak doublets as they are, and leave the charges open. Call them $q, u, d, \ell, e$. The scales ask for

```math
2q + u + d = 0,\qquad 3q + \ell = 0,\qquad 6q + 3u + 3d + 2\ell + e = 0 .
```

So $\ell = -3q$, $e = 6q$ and $u = -2q - d$. What is left is the cubic one:

```math
6q^3 + 3u^3 + 3d^3 + 2\ell^3 + e^3 = -18\,q\,(d - 2q)(d + 4q) = 0 .
```

If $q$ is not 0, then $d = 2q$ and $u = -4q$, or the two change names. With $q = \tfrac16$ these are the charges of the Standard Model: $\tfrac16, -\tfrac23, \tfrac13, -\tfrac12, 1$. The size of $q$ is only a choice of unit.

**This is why a hydrogen atom is neutral.** The electric charge is $Q = T_3 + Y$. A proton then has $2Q_u + Q_d = \tfrac12 + 3q$ and an electron $-\tfrac12 + \ell = -\tfrac12 - 3q$. They cancel for any $q$, and only because the scales tie leptons to quarks.

**With $N$ colours** the same steps give $\ell = -Nq$, $e = 2Nq$, $d = (N - 1)q$ and $u = -(N + 1)q$, and the lab's universes with four and five colours have these charges with $q = 1/2N$. But a family then has $N + 1$ weak doublets. For four colours that is 5, so three families have 15, an odd number, and the universe falls to Witten's condition. Two or four families are fine.

## How strong the forces are

"Forces" shows $1/\alpha$ for each force against the energy, so the lowest line is the strongest force. To first order (one loop) each is straight,

```math
\frac1{\alpha(\mu)} = \frac1{\alpha(\mu_0)} - \frac{b}{2\pi}\ln\frac{\mu}{\mu_0},
```

and $b$ follows from the particles that you chose. Pull at a point to change where a line starts.

- **Falling to 0 on the left:** the force gets strong at low energies, as ours does that holds the proton together. The lab gives the scale, but only as an order of magnitude, and it counts all particles as light. For our universe that makes some 0.05 GeV of what is in fact a few tenths of a GeV.
- **Falling to 0 on the right:** the coupling becomes infinite at high energies, and the theory needs something new before that.
- **Where they meet:** the size of a U(1) charge is a matter of taste until something fixes it. If the matter could be part of one bigger force, that fixes it, and the lab uses that size: $\tfrac35$ of $1/\alpha_Y$ for ours. "Strength of a U(1)" under Advanced goes back to the charges as written, and then no meeting with a U(1) is marked.

- **Two U(1)s:** if some matter has both charges, the two leak into each other, and $1/\alpha$ is a table with an entry for the mixing. The two lines are its diagonal, for the charges as you wrote them. The theory ends where the table is no longer positive, which comes before either line is at 0. Both lines stop there, at a cross. What the mixing itself is, [the module](gauge.md#how-strong-are-its-forces) gives. It starts from 0 here.

**Where the numbers come from.** For our three forces they are measured, at the mass of the Z boson, 91.1879 GeV: $\alpha_s = 0.118$, $\sin^2\theta = 0.2312$ and $1/\alpha = 127.95$ in the MS-bar scheme ([Particle Data Group, 2026](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-standard-model.pdf); the last is $1/\alpha(0) = 137.036$ less the running given there). A particle with a mass of its own counts only above that mass, so there a line has a kink. The other universes start as follows.

| Universe | Its forces start at | Their strengths are |
|---|---|---|
| Left and right alike | $10^{10}$ GeV | what ours would be there, with both weak forces equal and $Y = T_{3R} + \tfrac12(B - L)$ |
| Leptons as a fourth colour | $10^{14}$ GeV | the same, with $B - L$ as a part of the four colours |
| SU(5), SO(10) | $10^{15}$ and $10^{16}$ GeV | $1/\alpha = 42$ and 40, near where our lines come close |
| A fourth force | the Z boson | made up, 60 for the new one. Nobody has seen it |

## Dark matter

Less than a fifth of all matter in our universe is of the kinds that we know: 15.6% ([Particle Data Group, 2026](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-dark-matter.pdf)). The rest pulls and doesn't shine, and nobody knows what it is. "What is the dark matter?" is our universe with the task to find a particle that would do.

**What the lab can tell** from the list alone is whether a particle would be dark. A moon marks one that could be. The rule is:

| A particle that | could be dark matter? |
|---|---|
| feels none of our forces | yes. This is so for whatever feels only a new force |
| feels the strong force | no, it would stick to nuclei |
| has an electric charge in all its states | no, light would show it |
| has a state without electric charge, and $Y \ne 0$ | hardly. That state has $T_3 = -Y$, so it feels the Z boson, and would have hit the nuclei in detectors many orders of magnitude too often. Only a small split into two masses avoids that |
| has a state without electric charge, and $Y = 0$ | yes |

It takes for granted that the forces break as ours do, with the electric charge $T_3 + Y$. Where a bigger force decides, as in SU(5), it says nothing. Neutrinos are dark, but far too light and fast to hold a galaxy together.

**What it can't tell** is whether the particle lasts for billions of years, and whether the hot start of the universe would leave the right amount. The triplet, for one, could decay to a lepton and a Higgs boson unless a further symmetry forbids it.

**The ideas to choose from.** All leave every scale level.

| | What comes in | How it stands |
|---|---|---|
| A triplet | $\chi$ with $T = 1$, $Y = 0$ | It would have to weigh 2.86 TeV to be all of dark matter ([Bottaro and others, 2021](https://arxiv.org/abs/2107.09688)). Telescopes for gamma rays come close to an answer, which depends on how dark matter lies in galaxies ([VERITAS, 2026](https://arxiv.org/abs/2612.07892)) |
| A pair of doublets | $\chi$ and $\chi^c$ with $Y = \pm\tfrac12$ | 1.08 TeV, and only if something splits its dark state in two ([Bottaro and others, 2022](https://arxiv.org/abs/2205.04486)) |
| A sterile neutrino | $N$, which feels nothing, here with 10 keV | X-ray telescopes leave it little room in the simplest theories ([NuSTAR, 2024](https://arxiv.org/abs/2405.17861)) |
| An axion | a real scalar $a$ and a heavy quark pair $Q$, $Q^c$ at $10^{12}$ GeV | Few of its possible masses have been searched, for example by [ADMX, 2025](https://arxiv.org/abs/2504.07279) |
| A scalar that only the Higgs field knows | a real scalar $S$ | Little more than a narrow range is left, near half the mass of the Higgs boson ([2024](https://arxiv.org/abs/2410.21089)) |
| A dark force of its own | a new SU(3) with $\chi$ and $\chi^c$, which feel nothing else | Clusters of galaxies show that dark matter hardly touches itself: less than 0.47 cm² for each gram ([Particle Data Group, 2026](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-dark-matter.pdf)). How strong the force starts is made up |

**The axion** plays with the scales in a way of its own. It rests on a symmetry that no force goes with, under which $Q$ and $Q^c$ have charges that don't cancel. Its scale with two gluons tips, on purpose. For a force that would be fatal, and here it gives the axion its term $`\frac{a}{f_a}\frac{g_s^2}{32\pi^2}G\tilde G`$ and its mass, $`5.70\,\mu\mathrm{eV}\cdot 10^{12}\,\mathrm{GeV}/f_a`$ ([Grilli di Cortona and others, 2016](https://arxiv.org/abs/1511.02867)). $Q$ has the charge of a down quark, so that it can decay into ordinary quarks ([Di Luzio, Mescia and Nardi, 2017](https://arxiv.org/abs/1610.07593)).

Not every idea is a particle. Black holes from the first second, as heavy as asteroids, could be dark matter too, and would change nothing in this lab. So would [MOND](#gravity), which does without.

## Gravity

Gravitons are in two of the pictures. In the chart, gravity's strength between two particles of the energy $E$ is

```math
\alpha = G E^2 = \left(\frac{E}{1.22\cdot10^{19}\ \mathrm{GeV}}\right)^2 .
```

Gravity pulls at energy itself, so it grows by itself, while the other forces change slowly and for another reason. At 100 GeV $1/\alpha$ is about $10^{34}$, far above the chart. Its line falls into the picture near $10^{18}$ GeV and is at 1 at Planck's mass. That is no running of $G$: there is no single way to define one ([Anber and Donoghue, 2011](https://arxiv.org/abs/1111.2875)). Below that energy gravitons are a sound quantum theory. Beyond it, in the shaded part, nobody knows what holds.

In the Lagrangian the gravitons are

```math
-\frac{1}{16\pi G}R - \sqrt{8\pi G}\,h_{\mu\nu}T^{\mu\nu},
```

with $`g_{\mu\nu} = \eta_{\mu\nu} + \sqrt{32\pi G}\,h_{\mu\nu}`$, the signs of $R$ as in Landau and Lifshitz, a factor $\sqrt{-g}$ that goes with every line, and only the first power of $h$ written out where it meets matter.

| | What changes in the lab | How it stands |
|---|---|---|
| Einstein's | the line and the terms above. A graviton has 2 states | It has passed every test |
| None | the scale "gravity² · Y" is gone, so a few more lists of charges are allowed | |
| A graviton with a mass | 5 states and the term of Fierz and Pauli, $`-\tfrac12m^2(h_{\mu\nu}h^{\mu\nu} - h^2)`$ | $m < 1.92\cdot10^{-23}$ eV ([LIGO, Virgo and KAGRA, 2026](https://arxiv.org/abs/2603.19020)). The theory holds at most up to $(m^2M)^{1/3}$, with $M = 1/\sqrt{8\pi G}$ ([Hinterbichler, 2012](https://arxiv.org/abs/1105.3735)). That is $10^{-15}$ GeV here, so it has no line |
| With a scalar field | Brans and Dicke's $\sigma$ in place of $1/G$, one state more. It pulls at what is at rest and not at what is nearly as fast as light, so the line is higher by the share $1/(2\omega + 3)$, which nobody can see | $`\omega > 140\,000`$ ([Voisin and others, 2020](https://arxiv.org/abs/2005.01388)) |
| In more dimensions | the line falls much sooner. "Extra dimensions" under Advanced sets how many | The scale $M_D$ is at least 11.2, 8.5, 7.1, 6.4 and 5.9 TeV for 2 to 6 of them ([ATLAS, 2021](https://arxiv.org/abs/2102.10874)) |
| MOND | a term for slow and weak gravity, and no line | It fits how galaxies turn, and leaves matter missing in clusters ([Lelli and others, 2026](https://arxiv.org/abs/2612.15663)). There are [relativistic versions](https://arxiv.org/abs/2007.00082), and none is a quantum theory |

**With $n$ extra dimensions**, each a circle of the radius $R$, every wave of the graviton around the circles is a heavier copy of it. Up to the energy $E$ there are $V_n(ER)^n$ of them, with $V_n$ the volume of a ball of radius 1, and at particles this fast each pulls as hard as the first:

```math
\alpha = G E^2\,\big(1 + V_n (ER)^n\big),\qquad \frac{1}{8\pi G} = R^n M_D^{n+2} .
```

So $\alpha$ grows as $E^{n+2}$ and reaches 1 at 1.7 times $M_D$ for two extra dimensions, and at 1.2 times for six. The line is drawn for the smallest $M_D$ that is still allowed.

**Why "without a mass" matters.** However light the graviton is, its third kind of state doesn't go away in the simplest theory: it would pull 4/3 as hard for the same turn of light. Such a theory fails in the solar system unless what the third state does to itself hides it there.

## All symmetry groups

"Symmetries" shows every kind of symmetry that a force can have: U(1), the four families SU, SO with odd and with even numbers, and Sp, and the five that belong to none, G₂, F₄, E₆, E₇ and E₈. That there are no others was found by Killing and Cartan around 1890. A force can also have several of these side by side.

- **The families never end.** The chart stops at eight, and [`js/gauge.js`](gauge.md) goes on to 24.
- **The column** is the rank: how many charges of one force a particle can have at once. A quark has two that together say which colour it has.
- **The small picture** is the Dynkin diagram, which holds all there is to know about the group. Each ring or dot is one of the basic steps between states, a root. Lines say at which angle two of them stand: 120° for one, 135° for two and 150° for three. A dot is the shorter of two lengths.
- **Bosons** are as many as the group has directions, such as $n^2 - 1$ for SU($n$).
- **The half-filled disc** marks groups that can tell matter from its mirror image, because they have representations that differ from their conjugates: SU($n$) from 3 on, SO(10), SO(14) and so on, and E₆. Our families of matter are of that kind, so one force in place of our three needs such a group. That is why people try SU(5), SO(10) and E₆. It isn't the only way for a symmetry to forbid a mass, though. A single left-handed field with four states under SU(2) is its own mirror image but for a sign. It can't have a mass alone, and tips no scale either.
- **The same under two names:** SO(3) and Sp(2) are SU(2), SO(5) is Sp(4), SO(6) is SU(4), SO(2) is U(1), and SO(4) is SU(2) twice. This is about the forces, which depend on the Lie algebra alone. As groups they can differ by a few elements.

Other symmetries have no place in the chart, because no force of this kind rests on them: those of space and time, symmetries with finitely many elements, and supersymmetry.

## How matter clumps

"Clumping" is a film from 50 000 years after the Big Bang until today: a flat square that grows with the universe and is 100 Mpc or 330 million light years wide today. The three squares are dark matter, the gas in the same universe, and the gas in a universe without dark matter. Both start with the ripples that the afterglow of the Big Bang shows, and with the same luck.

**What happens.** Until atoms form, 370 000 years after the start, light holds the gas and pushes it apart wherever it is squeezed. Dark matter doesn't feel light, so its ripples grow already, and the gas falls into them later. Without dark matter the gas starts from ripples of some hundred-thousandths. They grow a few hundred times until today and come to a few hundredths. Matter closes in on itself only near 1.

**What is worked out.** 128² particles of each kind pull at each other. With $x$ in a box that grows along and $p = a^2\dot x$,

```math
\dot p = -\nabla\varphi,\qquad \nabla^2\varphi = \tfrac32\,\frac{H_0^2}{a}\sum_i\Omega_i\,\delta_i,\qquad H^2 = H_0^2\Big(\frac{\Omega_r}{a^4} + \frac{\Omega_m}{a^3} + \Omega_\Lambda\Big),
```

on a mesh of 128² points. Dark matter's ripples today, if they had only grown in step, are those of [Planck, 2018](https://arxiv.org/abs/1807.06209), with $\sigma_8 = 0.811$ and the shape of Bardeen and others (1986). While light weighs as much as matter they grow as $1 + 3a/2a_\text{eq}$. The gas without dark matter comes out of the age of light as sound, with the reach and the fading of [Eisenstein and Hu, 1998](https://arxiv.org/abs/astro-ph/9709112).

**What it leaves out.**

- **Space is flat here.** Particles are threads that pull at each other in two dimensions. Faint ripples grow exactly as in three. Clumps don't get as dense, and there are fewer directions to fall in from.
- **Gas** only falls. Its pressure, its cooling, stars and black holes aren't in here, so where galaxies would be there is a bright knot. Between atoms and the first stars gas has too much pressure for the smallest clumps, which this mesh doesn't show anyway.
- **The kinds of dark matter** look alike at this size. A sterile neutrino would smooth out clumps smaller than a galaxy.
- **The two universes** are compared when they have the same size. Without dark matter there is more dark energy in its place, so that space stays flat, and today comes later.

**Independent numerical check of a collapsed sheet.** The [planar-collapse reference](../tests/symbolic/optional/clumping-sheet-reference.py) evolves a sinusoidal growing perturbation in a pure matter universe from scale factor 0.1 (initial displacement divergence of amplitude 0.2). The initial phase, displacement and momentum are identical in the lab's particle mesh and in an independent one-dimensional periodic sheet solver. The latter computes gravity by ranking sheet positions, without a force mesh, and uses explicit midpoint steps in the logarithm of the scale factor instead of the lab's kick-drift-kick steps. Before the first crossing at scale factor 0.5, it also agrees with the exact growing planar solution.

At scale factor 0.8, after the sheets have crossed and produced multiple streams at one position, these are the differences between the lab (step 0.02) and the reference (step 0.00025):

| Mesh | RMS position (share of box side) | RMS canonical momentum (box side units, $H_0=1$) | Largest absolute difference in the first four density Fourier coefficients |
|---|---:|---:|---:|
| 32² | 0.00221 | 0.00432 | 0.01442 |
| 64² | 0.00079 | 0.00110 | 0.00093 |
| 128² | 0.00028 | 0.00044 | 0.00037 |

Halving the reference time step from 0.0005 changed these quantities by at most 0.000014 across the tested cases. Halving the lab step from 0.04 to 0.02 changed them by at most 0.00019. The benchmark checks the nonlinear planar limit of the actual particle mesh and its convergence, not collapsed knots with arbitrary two-dimensional initial conditions, the radiation-to-matter transition, gas release, or physical three-dimensional structure. In particular, the test makes no claim about the structure or density of simulated galaxies. The reference is run separately with Python/NumPy and Node.

It is known from full calculations too that a universe with gas alone stays smooth, unless gravity itself is different ([Dodelson and Liguori, 2006](https://arxiv.org/abs/astro-ph/0608602)).

## How a galaxy turns

"Galaxy" has five measured galaxies, and lets their stars go as fast as each kind of gravity and dark matter would have them. [Its own page](galaxy.md) has the formulas, the sources and what was checked.

## The Lagrangian

The third picture writes the theory down as physicists do, with a line for each force and each particle, and for gravity. It changes as you pull. "Copy the Lagrangian" gives it as LaTeX.

```math
ℒ = -\tfrac14 G^a_{\mu\nu}G^{a\mu\nu} - \dots + i\,\bar q\,\gamma^\mu D_\mu q + \dots + |D_\mu H|^2 - V(H) + \dots
```

- **Signs** are $D_\mu = \partial_\mu - ig_sT^aG^a_\mu$ for the strong force and for any force you add yourself, and $`D_\mu = \partial_\mu + ig\,\tfrac12\tau^iW^i_\mu + ig'YB_\mu`$ for the weak force and hypercharge, with the metric $(+,-,-,-)$. A sign in front of $g$ changes nothing that can be measured.
- **All matter is left-handed.** The right-handed electron appears as its antiparticle, $e^c$, which is left-handed and has the charge $+1$. $T^a$ are the generators in the particle's own representation, so for a $\bar 3$ they are $-(T^a)^*$.
- **Masses of their own**, as dark matter can have, are written out: $`m\,\chi\chi^c`$ for a pair, and $`\tfrac12m\,\chi\chi`$ for a particle that is its own mirror image. Two copies of a pair under the weak force have a mass only with each other, $`m\,\chi_1\chi_2`$.
- **What it names and doesn't list:** the terms between scalars and matter, which give our particles their masses, and the potential of the scalars.

## The universes to start from

| | What it is | Holds together? |
|---|---|---|
| Our universe | the Standard Model | yes |
| What is the dark matter? | ours again, as a puzzle | yes |
| Only quarks | the puzzle | no |
| No weak force | quarks and electrons with the strong and the electric force ([Harnik, Kribs and Perez, 2006](https://arxiv.org/abs/hep-ph/0604027), who find that such a universe could have stars and chemistry) | yes |
| Four colours, five colours | $N$ colours with charges to suit | four: only for an even number of families. Five: yes |
| A fourth force | a U(1) for $B - L$, without and with right-handed neutrinos | no, and yes |
| Left and right alike | a second weak force for right-handed matter | yes |
| Leptons as a fourth colour | Pati and Salam, 1974: SU(4) × SU(2) × SU(2) | yes |
| All three forces in one | Georgi and Glashow, 1974: SU(5) | yes |
| A family as one particle | SO(10), strictly Spin(10), with a 16 for each family | yes |
| An empty universe | our three forces and nothing else | there is nothing to weigh |

## For research

"The numbers and the file", under the controls, has the table of charges, every condition with each particle's share as an exact fraction, $b$, the poles and the crossings, and the theory as JSON. The file is the format of [`js/gauge.js`](gauge.md#writing-down-a-theory) with the strengths added:

```json
{
  "name": "B − L",
  "group": { "colour": "SU(3)", "weak": "SU(2)", "Y": "U(1)", "X": "U(1)" },
  "fermions": { "q": { "colour": "3", "weak": "2", "Y": "1/6", "X": "1/3", "copies": 3 } },
  "scalars": { "S": { "X": 2 } },
  "start": { "at": 91.1879, "inverse": { "colour": 8.47, "weak": 29.6, "Y": 98.4, "X": 60 } }
}
```

A group can go by any of its names in a file: Spin(10) is read as SO(10), and SO(6) as SU(4). A file can hold what the controls don't offer: any representation by its Dynkin labels, a `mass` above which a particle counts, and right-handed fields, written as such and shown as their left-handed antiparticles. There is room for 6 forces and 30 fields. Nothing is sent anywhere. For more than that, use the module itself in Node.

## Where it stops being right

- **"Can't exist"** means: not as a quantum theory with just these forces and particles. A heavy particle that is missing from the list could still save it. **"Holds together"** means that no anomaly forbids it, and nothing more.
- **Other anomalies.** Triangles and Witten's condition are all there is for one simple group, and for the products that are listed in [the module's guide](gauge.md#where-it-stops). For any other product the lab doesn't claim it.
- **"Could be dark matter"** is about charges alone, as [above](#dark-matter).
- **Few masses, no breaking.** Our weak force breaks at 246 GeV, and at low energies there is only electromagnetism. Here all forces go on as they are.
- **One loop.** Crossings are good to a factor of ten or so in energy. Where a line comes near 0 nothing holds any more.
- **Atoms, stars and life** can't be worked out from the list alone, and the lab says nothing about them.

## What was checked

`node tests/js/demos/universe.test.mjs` repeats it.

- **The universes** come out as the theories in [`gauge.json`](../tests/reference/gauge.json), which are checked against SymPy, Lean and the literature.
- **The puzzle** has one answer among all 625 pairs of charges from $-2$ to 2 in steps of 1/6.
- **A mirror partner** levels whatever its particle tipped, for each representation on offer of all 21 groups.
- **Dark matter:** each kind leaves every triangle as it was, in every universe that has room for it. Which particles are dark is held against a table made by hand from $T_3 + Y$.
- **Gravity:** the action, the states of a graviton and how it pulls, [in the table below](#dark-matter-and-gravity-three-ways). For two extra dimensions and 11.2 TeV the radius is 3.8 µm, as published.
- **The groups:** their bosons against $n^2 - 1$, $n(n-1)/2$ and $n(n+1)/2$, and that all 32 differ.
- **Clumping:** the equations, [in the table below](#dark-matter-and-gravity-three-ways). On the mesh, waves down to a quarter of the box grow as they should to 0.3%, and those of a twelfth to 2%. The strength of today's ripples was compared with the program [CAMB](https://camb.info) for the same universe: within 10% down to 12 Mpc, and 13% less at 3 Mpc. Without dark matter CAMB's strongest ripple has 0.005 for the square of its size in each unit of $\ln k$, and the film's sums 0.007, though the waves of its sound don't all sit at the same places.
- **The strengths** that the universes at high energies start with are what the engine gives for ours there.

### Dark matter and gravity, three ways

[In Lean](proofs.md#a-universe-with-dark-matter-and-gravity) a formula is proved, from the line before it. [SymPy](../tests/symbolic/universe-dark.py) and [the Wolfram Language](../tests/symbolic/universe-dark.wls) derive it anew by algebra, and where it says "numbers" they only compare values. Nothing here rests on Wolfram alone. [A further test](../lean/bridge/parts/cosmos.py) holds the lab's code against these formulas. The formulas for how a galaxy turns are on [its own page](galaxy.md).

| Formula | Lean | SymPy | Wolfram |
|---|---|---|---|
| Einstein's action is that of a faint wave $h$, with $`g = \eta + \sqrt{32\pi G}\,h`$ | no | for a wave along one axis | for every wave |
| A graviton has 2 states, and 5 with a mass | yes | yes | yes |
| Newton's law from gravitons, and with a mass 4/3 of it at distances far below $1/m$ | yes | yes | yes |
| $e^{-mr}/r$ is $`4\pi/(k^2 + m^2)`$ as waves | yes | yes | yes |
| Brans and Dicke's field: $`1 + 1/(2\omega + 3)`$ at rest, nothing for light | yes, from its two equations | yes, from the action | yes, from the action |
| Copies of the graviton pull alike at what is as fast as light | yes, in every number of dimensions | in four | in four |
| Their number is $V_n(ER)^n$ | yes, in the limit | numbers | numbers |
| The size of extra dimensions, and that $\alpha = 1$ once, between $M_D$ and $2M_D$ | yes | numbers | numbers |
| A massive graviton's theory holds up to $(m^2M)^{1/3}$ | by counting powers | by counting powers | by counting powers |
| MOND's Lagrangian, and around a round mass $g^2 = a_0g_N$ where gravity is weak | its slope, and the last step | yes | yes |
| Dark matter leaves every scale level | yes, beside any matter | yes | no |
| Which states have no electric charge, and which of these feel the Z boson | yes | numbers | numbers |
| The axion's mass, $`m_af_a = \frac{\sqrt{m_um_d}}{m_u + m_d}m_\pi f_\pi`$ to lowest order | yes, from the energy of pions | yes | yes |
| The equation for faint ripples | from Newton's law for the growing universe to $\ln a$ | from Newton's law for a fluid | solved with matter, and with dark energy |
| $1 + 3a/2a_\text{eq}$ beside light, and $a^p$ where some matter is held | yes | yes | yes |
| Why a flat box will do | yes, until sheets of matter cross | yes | yes |
| The age of the universe | without light | without light, and numbers with it | the same |
| The speed of sound, and how a ripple of sound turns | yes | how far it gets | no |
| How a mesh blurs waves, how large the first ripples are in it, and that no particle pushes itself | yes | the first two | the first |

**Taken from others, and not derived here:**

- **Measured or fitted:** the shares of matter and light, the strength of the first ripples, their shape by Bardeen and others, where light smooths them away by Eisenstein and Hu, and all limits from experiments.
- **Worked out in the papers:** how heavy a triplet and a doublet would have to be, the axion's 5.70 µeV with its next order (the lowest gives 5.80), and that a massive graviton's worst terms can be made to cancel.
- **The time steps and the mesh** of the film are tested against the equation for faint ripples, not proved. How clumps look once they have closed in has no formula to hold it against.
