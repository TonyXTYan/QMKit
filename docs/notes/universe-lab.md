# A plan for the lab of universes

A plan of 25 December 2026, by Claude. The aim is Tony's: a playground beyond the Standard Model, where you pick symmetries and particles, turn the constants, and see what universe comes out. There is a preset for ours and others for fun. High school students should enjoy it, and it should be of use to people who do research. So far there are the module under it, [`js/gauge.js`](../../js/gauge.js) with [its guide](../gauge.md), and [a first lab](../universe.md).

## Two layers on one engine

- **On top, a game.** Drag fields into a universe. Each condition is a pair of scales that has to balance, and `shares` says what lies on them. The verdict is a sentence, such as "This universe can't exist: its weak force counts seven doublets, and it needs an even number."
- **Under Advanced, the numbers.** The table of charges, every condition with its shares, $b$, the lines of $1/\alpha$, poles, and the theory as a file to copy, save and open.

Every sentence of the game comes from a number that Advanced shows. A verdict that the engine can't work out isn't given.

## What can be said, and how surely

| Question | Can it be worked out? | How |
|---|---|---|
| Can the universe exist? | yes, exactly | anomalies: **done** |
| How do its forces change, do they meet, does one become infinite? | yes, to one loop, and to two later | $b$: **done** |
| Which forces get strong at low energies, and roughly where? | the sign for certain, the scale as an order of magnitude | poles: **done** |
| Which masses and couplings does the symmetry allow? | yes, exactly | count the singlets in products of representations |
| What is conserved by accident, such as baryon number? Can a proton decay? | yes, for the interactions that are allowed without a high scale | linear equations for the charges of the allowed terms |
| What is left of the symmetry once a scalar has a value, and which bosons get mass? | yes, for a value that you choose | the generators that leave it alone, at lowest order |
| How long does a proton live in a unified theory? | only as an order of magnitude | $\tau \sim M^4/\alpha^2m_p^5$ |
| Are there atoms? | partly | see below |
| Which value does the scalar field choose by itself? | only for small cases | its potential has many parameters, and loops change it |
| The masses of protons and other hadrons, which nuclei hold | no | they need a simulation on a lattice, for each universe |
| The masses of electrons and quarks | no | they go in as constants, here as in our universe |
| Stars, chemistry, life | no | nothing here can say. Such lines may be told as stories, and marked as such |

**Atoms.** An atom needs a long-range force that is not strong, a light stable particle with a charge, and a heavy stable one with the opposite charge. The first three points can be read off the theory. From them the size $\hbar/m\alpha c$ and the energy $\tfrac12m\alpha^2c^2$ follow, as long as $\alpha$ is small. Whether the heavy one is a nucleus that holds together can't be said outside our universe. So the verdict is "no atoms" where one of the first is missing, and "atoms are possible" otherwise.

The fun cases need care. "No weak force, so no atoms" would be wrong: such a universe has been worked out, and it can have nuclei, chemistry and stars ([Harnik, Kribs and Perez, 2006](https://arxiv.org/abs/hep-ph/0604027)).

## In which order

1. **The module.** Anomalies and one loop. Done, with its checks.
2. **A first lab on that alone.** Done: [`demos/universe.js`](../../demos/universe.js), with [its guide](../universe.md). Balance a universe by hand: the quarks are there, find the leptons. Then the three lines, with the constants to turn. Presets: our universe, SU(5), Pati–Salam, left-right symmetric, $B - L$ with and without right-handed neutrinos, and no weak force. All of them are in [`gauge.json`](../../tests/reference/gauge.json) already, checked.
3. **What the symmetry allows.** Singlets in a product of representations, by weights. From that the allowed masses and couplings, what is conserved by accident, and whether anything forbids the decay of the proton. To be tested on the Standard Model, where $B$ and $L$ come out, and on SU(5), where only $B - L$ does.
4. **Breaking.** Choose the value of a scalar. What is left of the group, the charges after it, the masses of the bosons in units of the value. To be tested on the photon and $m_W/m_Z$, and on SU(5) falling to the Standard Model. Then runs that pass through a breaking, and the estimate for the proton.
5. **Two loops** for the gauge couplings, whose formula is known for every theory. To be tested against published tables and [PyR@TE](https://arxiv.org/abs/2007.12700). A file that PyR@TE reads would go with it.
6. **Atoms**, as above, and the verdicts that rest on them.

Since 26 December the lab also has dark matter, theories of gravity, a chart of all symmetry groups and a film of matter that clumps, all by Tony's wish. A galaxy that turns, under each theory of gravity, is being worked out on its own and can come in as one more picture, a value of the setting `show`.

After 2 the module could move into the library, in all five languages. It is small, and its test file is ready for that.

## What is to be shared with the Standard Model lab

[The lab of diagrams](https://github.com/TonyXTYan/QMKit/pull/115) has the measured masses and couplings, and the running of the strong force to two loops with its quarks. When both are in, the preset for our universe should take its starting values from there, and there should be one list of the constants of nature and not two. The two describe particles differently, and rightly so: there an electron is one line with a mass, here it is two Weyl fields without one.
