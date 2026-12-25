# Standard Model Feynman diagrams

[Standard Model Feynman diagrams](https://tonyxtyan.github.io/QMKit/demo/standard-model/) has every particle and every vertex of the Standard Model, and a board to put diagrams together on. Each diagram stands for a complex number, and the lab works it out from the diagram itself.
This page has the rules with their signs, how the numbers come about, what they were checked against, and where they stop being right.

## In the lab

| View | What it shows |
|---|---|
| Sandbox | drag vertices from the tray onto the board. Lines that fit join by themselves. Find all diagrams of one of twelve reactions, or draw anything |
| Levels | ten things to make, from two muons to a pair of Higgs bosons, with up to three stars each |
| Processes | ten things that diagrams explain, from muon pairs at the top of the $Z$ to the decays of the Higgs. Press a diagram to leave it out |
| Vertices | all nineteen, with their rules, the terms of the Lagrangian behind them, and what their lines carry |
| Particles | all seventeen, with their masses and the vertices they have |

Time runs from left to right. A line is matter if it has an arrow, a photon if it is a wave, a $W$ or $Z$ if it is a zigzag, a gluon if it is a coil, and a Higgs if it is dashed.

In the sandbox, pull a loose end to where it should go, press a line to cut it, and drag a vertex back to the tray to be rid of it. Two ends join if they are the same particle and its arrow runs on through both. If they do not, the lab says why. As diagrams are found,
the small chart adds their arrows end to end, and the table says what those found so far would give by themselves.

### The levels

A level names a particle to make, a few things that may go in, and the vertices on the tray. Pick what goes in, draw a way for it to happen, and move the energy. Every line that is loose in the end comes out on the right, and pressing one turns it into another particle.

The score is the rate of the whole reaction, with all diagrams that have the same lines outside. One diagram by itself would not do: for $W$ bosons and photons its size depends on how light is described, and nature adds them all anyway. It is measured against the best there is in that level,

```math
\text{share} = \frac{\sigma(\text{your reaction}, E)}{\max \sigma}, \qquad \sigma \propto \sum_{\text{spins}}\left|\sum_i ℳ_i\right|^2,
```

where the maximum runs over everything that can go in and come out, and over the energies of the level. Making the particle at all earns one star, 30% two, and 90% three. The tests find each maximum again by trying everything. In the second level something falls apart, and its rate $`\Gamma`$ takes the place of $`\sigma`$.

The small chart keeps the rates seen so far. Stars stay in the browser from one visit to the next.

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
5. **Angles.** The integral goes in steps that get finer towards the angle where a line inside is nearly real.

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

A loop has a momentum that nothing fixes, so a diagram with one is an integral. The sandbox counts loops and works out none. Four processes have them, with known results, in `demos/parts/rates.js`.

**The charge that runs.** A photon that carries $Q$ sees the charge through pairs that come and go,

```math
\alpha(Q) = \frac{\alpha}{1 - \Delta\alpha(Q)}, \qquad \Delta\alpha_f = \frac{2\alpha}{\pi}\int_0^1 x(1-x)\ln\left(1 + x(1-x)\frac{Q^2}{m_f^2}\right)dx
```

for each lepton. At low energy quarks are hadrons, and no diagram gives their part. It is taken from measured rates of $`e^+e^-`$ into hadrons ([Burkhardt and Pietrzyk](https://arxiv.org/abs/1106.2991)).

**The electron as a magnet.** $a = (g-2)/2$ is a series in $`\alpha/\pi`$ that starts with Schwinger's $`\frac12`$. The lab has five terms, for $1, 7, 72, 891$ and $`12{,}672`$ diagrams. For the fifth it uses 5.891, from [Volkov](https://arxiv.org/abs/2404.00649). An older value,
6.737, was [corrected](https://arxiv.org/abs/2412.06473) to agree with it.

**The Higgs into light.** The $W$ goes round the loop with $`A_1 = -8.3`$ and the top with $`N_cQ_t^2A_{1/2} = +1.8`$, so they pull against each other. The rate is 9.3 keV.

**The Higgs into gluons** goes by the top and the bottom, with the strong force to third order.

## How it was checked

None of these share code with the lab.

- **Textbook formulas**, with every sum over helicities and colours done: Bhabha, Møller, muon pairs, $`e^+e^- \to \gamma\gamma`$, and $`q\bar q \to gg`$, $`gg \to q\bar q`$, $`qg \to qg`$, $`qq' \to qq'`$ and $`gg \to gg`$ agree to between 6 and 9 digits. Compton scattering is Klein and Nishina's formula from 1 keV to 60 MeV.
- **Symmetry.** With a photon's or gluon's momentum in place of its polarisation, the sum of all diagrams must be 0. It is, to $`10^{-12}`$ of the largest, in nine reactions with $W$ bosons, quarks and gluons. Without one of the diagrams it is not.
- **High energy.** For $`W^+W^- \to ZZ`$ with bosons that swing along their flight, one diagram grows as $`E^4`$. Without the Higgs, what is left tends to $`s/v^2`$. With it, it tends to how the parts of the Higgs field scatter that $W$ and $Z$ have taken up, to 0.2%.
- **Measurements.** The muon lasts 2.19 µs, measured 2.197. A $Z$ goes into $`e^+e^-`$ at 83.4 MeV, measured 84.0. At the top of the $Z$ there are 20.75 hadronic events for each pair of muons, measured 20.77. $`1/\alpha`$ at the $Z$ is 128.96. The Higgs' shares are those of the
  [LHC Higgs working group](https://arxiv.org/abs/1610.07922) to 4% of each.
- **A second derivation.** [`standard-model.py`](../tests/symbolic/standard-model.py) gets the rules of $W$, $Z$, photon and Higgs from the Lagrangian with SymPy, and sums ten reactions over helicities with traces instead of spinors. Every interference between two diagrams comes out the same as in the lab, sign and all, to 14 digits. [`standard-model.wls`](../tests/symbolic/standard-model.wls) derives the textbook formulas in the Wolfram Language.
- **Proofs** that vertices and diagrams keep what they must, and of three formulas of the code, are [in Lean](proofs.md#the-standard-model-lab).

One comparison is meant to differ. The rate of $W$ pairs lies 10 to 25% above the points of [OPAL](https://arxiv.org/abs/0708.1311), because the electrons lose light before they meet and the lab leaves that out.

## Where it stops

- Tree diagrams are the lowest order. They are off by some percent, and those with gluons by half or more.
- Light sent out by the beams is left out. At the top of the $Z$ it takes away about a quarter.
- Quarks and gluons come out as if they were free. The peaks of $`\psi`$ and $`\Upsilon`$ are not in $R$.
- Neutrinos have no mass, so they do not mix. The phase in the mixing of quarks is there, but matter and antimatter differ by it only where a loop takes part, or two ways with different quarks end in the same place.
- The board takes any diagram, but the lab works out rates only for two in and two out, and for decays into two or three.

## The code

| File | What it has |
|---|---|
| `demos/parts/standard-model.js` | particles, vertices, couplings, and $`\alpha_s`$ |
| `demos/parts/feynman.js` | all tree diagrams of a reaction, their amplitudes, cross sections and widths |
| `demos/parts/diagram-levels.js` | the levels, their best rates, and how a board stands in one |
| `demos/parts/rates.js` | loops, $R$, and the decays of the Higgs |
| `demos/parts/feynman-sandbox.js` | the board: what joins, which particle each line is, which diagram it makes |
| `demos/parts/diagram-picture.js` | drawing a board or a vertex, large or as a stamp |
| `demos/parts/collisions.js` | the ten processes |
| `demos/parts/standard-model-view.js` | the four pictures, and what a hand does |

The first five need nothing from the lab, so another page can use them to work out or draw diagrams of its own.
