# Build your own universe

In [the lab](https://tonyxtyan.github.io/QMKit/demo/universe/) you choose which forces there are and which particles feel them. That is all it takes to write down a quantum field theory. The lab says at once whether the theory holds together, how its forces change with energy, and what its Lagrangian is.

It starts with our own universe. The physics comes from [`js/gauge.js`](../js/gauge.js), and [its guide](gauge.md) has the formulas and what they were checked against. This page is about the lab.

## How to play

- **Pull a particle up or down** to change its charge. It moves in steps of 1/6, or finer where a universe has finer charges.
- **Drag one in** from the tray, or tap it there. **Drag one onto the tray** to take it out.
- **Tap a pair of scales** to see what lies on it, particle by particle.
- **Under the picture's settings** each force and each particle has a row, with any group, any representation of a list, any charge, and the strength of each force. "Undo" takes back one step at a time.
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

**Where the numbers come from.** For our three forces they are measured, at the mass of the Z boson, 91.1879 GeV: $\alpha_s = 0.118$, $\sin^2\theta = 0.2312$ and $1/\alpha = 127.95$ in the MS-bar scheme ([Particle Data Group, 2026](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-standard-model.pdf); the last is $1/\alpha(0) = 137.036$ less the running given there). The other universes start as follows.

| Universe | Its forces start at | Their strengths are |
|---|---|---|
| Left and right alike | $10^{10}$ GeV | what ours would be there, with both weak forces equal and $Y = T_{3R} + \tfrac12(B - L)$ |
| Leptons as a fourth colour | $10^{14}$ GeV | the same, with $B - L$ as a part of the four colours |
| SU(5), SO(10) | $10^{15}$ and $10^{16}$ GeV | $1/\alpha = 42$ and 40, near where our lines come close |
| A fourth force | the Z boson | made up, 60 for the new one. Nobody has seen it |

## The Lagrangian

The third picture writes the theory down as physicists do, with a line for each force and each particle, and it changes as you pull. "Copy the Lagrangian" gives it as LaTeX.

```math
ℒ = -\tfrac14 G^a_{\mu\nu}G^{a\mu\nu} - \dots + i\,\bar q\,\gamma^\mu D_\mu q + \dots + |D_\mu H|^2 - V(H) + \dots
```

- **Signs** are $D_\mu = \partial_\mu - ig_sT^aG^a_\mu$ for the strong force and for any force you add yourself, and $`D_\mu = \partial_\mu + ig\,\tfrac12\tau^iW^i_\mu + ig'YB_\mu`$ for the weak force and hypercharge, with the metric $(+,-,-,-)$. A sign in front of $g$ changes nothing that can be measured.
- **All matter is left-handed.** The right-handed electron appears as its antiparticle, $e^c$, which is left-handed and has the charge $+1$. $T^a$ are the generators in the particle's own representation, so for a $\bar 3$ they are $-(T^a)^*$.
- **What it names and doesn't list:** the terms between scalars and matter, which give our particles their masses, and the potential of the scalars.

## The universes to start from

| | What it is | Holds together? |
|---|---|---|
| Our universe | the Standard Model | yes |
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
- **No masses, no breaking.** Our weak force breaks at 246 GeV, and at low energies there is only electromagnetism. Here all forces go on as they are.
- **One loop.** Crossings are good to a factor of ten or so in energy. Where a line comes near 0 nothing holds any more.
- **Atoms, stars and life** can't be worked out from the list alone, and the lab says nothing about them.

## What was checked

`node tests/js/demos/universe.test.mjs` repeats it.

- **The universes** come out as the theories in [`gauge.json`](../tests/reference/gauge.json), which are checked against SymPy, Lean and the literature.
- **The puzzle** has one answer among all 625 pairs of charges from $-2$ to 2 in steps of 1/6.
- **A mirror partner** levels whatever its particle tipped, for each representation on offer of all 21 groups.
- **The strengths** that the universes at high energies start with are what the engine gives for ours there.
