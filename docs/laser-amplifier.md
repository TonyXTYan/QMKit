# Amplify light

The lab [Amplify light](https://tonyxtyan.github.io/QMKit/demo/laser-amplifier/) sends pulses of a few photons through pumped atoms, counts what comes out, and sets it beside the chances worked out for it. The physics is in [`demos/parts/amplify.js`](../demos/parts/amplify.js), which draws nothing. [Build a laser](laser.md) has amplifiers with real numbers.

## One atom

A pulse is light in one mode. With $n$ photons in it, a lifted atom that it passes falls and gives one more with the chance

```math
P_{n \to n+1} = Q\,(n + 1),
```

for a small $Q$. That is the square of what the creation operator does, $\langle n+1|a^\dagger|n\rangle = \sqrt{n+1}$. The $n$ is stimulated emission. The 1 is there without any light, and it is the part of spontaneous emission that goes into this mode. All the rest goes elsewhere. An atom in the lower level takes a photon with the chance $Qn$.

The pulse is long enough for each of its photons to have its own try, so the lab uses $1 - (1 - Q)^{n+1}$, which stays below 1. Where the lower level empties at once, as in Nd:YAG, that is all there is. Where atoms below take light, as in ruby and in erbium, an atom can go up and down again in one pulse, and $\tfrac12\bigl(1 - (1 - 2Q)^{n+1}\bigr)$ takes its place: strong light leaves such an atom up or down with even chances.

## Weak light

Let $a$ be how strongly the atoms give and $b$ how strongly they take over the length of the amplifier, both in units of $Q$ times the atoms in that level. As long as the light does not change the atoms, $n$ goes up at the rate $a(n+1)$ and down at $bn$. The mean and the mean square then follow

```math
\frac{d\langle n\rangle}{dz} = (a - b)\langle n\rangle + a,\qquad
\frac{d\langle n^2\rangle}{dz} = 2(a - b)\langle n^2\rangle + (3a + b)\langle n\rangle + a .
```

With the gain $G = e^{a - b}$ and $n_0$ photons that go in,

```math
\langle n\rangle = Gn_0 + S,\qquad S = \frac{a}{a - b}\,(G - 1),
```

```math
\mathrm{Var}(n) = n_0\,G(G - 1)\,\frac{a + b}{a - b} + S(S + 1).
```

- **Nothing in:** $S$ photons come out, with the spread of thermal light. Blue in the picture.
- **Half of the atoms lifted, with atoms below that take light:** $a = b$, and nothing is gained. Such an amplifier has to be pumped past that.
- **One in:** the number that comes out scatters nearly as much as it is large. It is no sure copy.

## Why it has to be noisy

Send in a laser beam, whose number of photons scatters by the root of its mean $n$. Its signal to noise is $\langle n\rangle^2/\mathrm{Var}(n) = n$. As long as the atoms do not run out, the variance after the amplifier is about $Gn(1 + 2S)$ for many photons, so signal to noise is worse by

```math
F = \frac{1 + 2S}{G} = \frac1G + 2\,\frac{a}{a-b}\,\frac{G - 1}{G}\ \ge\ 2 - \frac1G .
```

For strong gain that is a factor of two, or 3 dB, at the best. This is not a matter of how well it is built, but it holds for one kind of amplifier: linear, that is, not run dry, and with the same gain for every phase of the light. Such an amplifier turns the amplitude $a$ into $`\sqrt G\,a`$, and that alone would not keep $[a, a^\dagger] = 1$. Something has to be added, $`\sqrt{G - 1}\,b^\dagger`$, and it brings at least its own vacuum noise with it (Haus and Mullen, Caves). The 3 dB are against a beam that has just the noise of a laser and a detector that misses nothing.

An amplifier that makes one phase larger and the other smaller by the same factor keeps the commutator by itself. It need not add noise to that one phase, and a parametric amplifier can work so. This lab has none.

## Strong light

Each photon that is gained costs a lifted atom. For many photons chance no longer matters, and with $N(z)$ for what the atoms still hold,

```math
\frac{\partial n}{\partial z} = Q\,nN,\qquad \frac{\partial N}{\partial t} = -Q\,\dot n N .
```

Frantz and Nodvik solved this. For $n_0$ photons in, and $G$ for weak light,

```math
n = \frac1Q\,\ln\!\Bigl(1 + G\,\bigl(e^{Qn_0} - 1\bigr)\Bigr).
```

Little light grows by $G$. Much light gains $\ln(G)/Q$ photons, which is all that the atoms held. Where atoms below take light, $2Q$ stands in place of $Q$, and only the half above even is to be had. The line in the first graph is not this formula but the mean worked out from atom to atom, with the 1 in it.

An amplifier with weak light in it amplifies well and leaves most of its energy behind. One with strong light takes it all and hardly amplifies. Hence chains: a first stage for gain, a last one for energy. Or several ways through the same atoms, which the lab has too.

## The chances in the second graph

They are worked out and not sampled. From atom to atom, the chance of each number of photons moves up or down by one. Photons and lifted atoms together stay as many as they were. So for each such sum the number of photons alone says how many lifted atoms the next way through will find. Two things are taken as even: how lifted atoms are spread among the others, and in later ways through that this is still so. Ten thousand pulses agree in mean and spread.

All of that is for rested atoms, which the pump has had time for. The pulses in the picture find what the last one left and the pump has made good since. So the lab counts them apart from those that it sends a hundred at a time, each through rested atoms, and only the latter have to follow the line.

## The toy's numbers

There are 144 atoms, and $Q$ is 0.035. In a real rod there are some $10^{18}$ lifted atoms, and $Q = \sigma/A$: in Nd:YAG, with $`\sigma = 2.8\times10^{-19}\,\mathrm{cm}^2`$ and a beam of $`1\,\mathrm{mm}^2`$, it is $3\times10^{-17}$. What decides is the product, which is the logarithm of the gain, and it is the same few units in both.

A pulse takes seconds here. In life it is through in nanoseconds, and the pump needs a good part of a millisecond to fill the atoms again. So the pump and all falling by chance stand still while a pulse is inside. An emptied store fills as $1 - e^{-t/\tau(1 - u)}$, where $u$ is the share that is lifted in the end, and $\tau$ is 1.2 s.

## What is left out

- **Other modes.** Real atoms also give light into beams that go at an angle or backwards, and those grow too and use up what is stored.
- **Light by chance between the pulses.** The dashes that fly off are only drawn.
- **Time within a pulse.** The front of a strong pulse finds more gain than its end, so it comes out steeper. The lab counts only how many photons there are.
- **Colours.** The gain has no width here, so short pulses do not get longer.

## Sources

| What | From |
|---|---|
| Pulses in an amplifier that runs dry | L. M. Frantz and J. S. Nodvik, *J. Appl. Phys.* **34**, 2346 (1963) |
| Photon by photon | K. Shimoda, H. Takahasi and C. H. Townes, *J. Phys. Soc. Japan* **12**, 686 (1957) |
| Why there is noise | H. A. Haus and J. A. Mullen, *Phys. Rev.* **128**, 2407 (1962); C. M. Caves, *Phys. Rev. D* **26**, 1817 (1982) |

## Checks

- [`tests/js/demos/laser-amplifier.test.mjs`](../tests/js/demos/laser-amplifier.test.mjs): the pulses against the chances, the chances against the formulas here.
- [`tests/symbolic/laser-amplifier.py`](../tests/symbolic/laser-amplifier.py): the formulas, with SymPy. [`laser-amplifier.wls`](../tests/symbolic/laser-amplifier.wls) has them in the Wolfram Language.
- [In Lean](proofs.md#an-amplifier-photon-by-photon): the mean and the spread, the least noise, and Frantz and Nodvik's formula.
