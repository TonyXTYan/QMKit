# Four stories of one double slit

[Interpretations](https://tonyxtyan.github.io/QMKit/demo/interpretations/) shows one double slit in four pictures side by side: as Copenhagen tells it, as many worlds, as a pilot wave and
as QBism. The dots on the four screens are the same dots. This page says how each picture is meant, what it leaves out, how the paths of the pilot wave
are worked out and checked, and where all of it comes from.

None of the four is favoured here. Each is drawn as those who hold it would tell it, and what is said against it stands beside it.

## The experiment

A particle flies from two slits to a screen. Along the way, $x$, it is a plane wave with wavenumber $k = 2\pi/\lambda$, so it moves at $v = \hbar k/m$, and the distance
from the slits stands for the time, $x = vt$. Along the screen, $y$, the wave is free from the slits on. Each open slit gives one Gaussian,

```math
\psi(y, t) \propto \sum_j \exp\left(-\frac{(y - c_j)^2}{4\sigma^2 + 2i\hbar t/m}\right)
```

where $c_j$ is the middle of a slit and $\sigma$ a quarter of its width, so that 95% of what a slit lets through is within that width. These are the soft slits
of Philippidis, Dewdney and Hiley [1]. This form solves the Schrödinger equation exactly. Taken as a steady beam it is the paraxial approximation, good for small angles.
The lab has $\hbar = m = 1$.

Three things are only there for the eye. The wave comes past as a train, so that it can be seen to move. At each distance its brightest place is equally bright, though the wave
thins out as it spreads. And a dot's position across the screen means nothing. Particles that would miss the screen are left out, in all four pictures.

## One list of dots

For each particle the program draws one random number $u$ between 0 and 1. The dot is the place $y$ on the screen with a share $u$ of the probability below it,

```math
\int_{-\infty}^{y} |\psi(y', T)|^2 \, dy' = u
```

which is Born's rule. There is one such list, and all four pictures draw it with the same line of code.

In Copenhagen, many worlds and QBism, $u$ is only a way to draw a random place and stands for nothing. In the pilot wave it does stand for something: where the particle
started. The start is the place with a share $u$ of $|\psi(y, 0)|^2$ below it. From there the program follows the guiding equation to the screen, knowing nothing of the dot. That the path
ends on the dot is a result, and the page counts how often it does.

## Copenhagen

**The picture.** A wave of chances goes to the screen. One dot appears. The wave is gone, and the curve of chances beside the screen has become a single line.

**How to take it.** Copenhagen is a name for a family of views, and Heisenberg only gave it in 1955 [2]. Bohr took the wave function as a symbol in a scheme for working out what an experiment
will show, so for him there was no real wave to collapse [2, 3]. Heisenberg did speak of a collapse, and von Neumann wrote it down as a rule for measurements. So the wave that goes out can be read as something that happens or as
a calculation that has come to its end. The picture cannot show the difference. What the views share is that chances are all that can be said ahead of a result, that the result
belongs to the experiment as a whole, and that to ask which way the particle went, where nothing in the experiment would tell, makes no sense.

**What is said against it.** It does not say what counts as a measurement, or where the line runs between what is measured and what measures.

## Many worlds

**The picture.** The same wave, which never collapses. Behind the screen the world branches at every landing: a line for each stretch of the screen, as thick as its weight. The bright line is the branch
with the dots that show: it ends at the height of the new dot, and splits there at the next landing. The others have dots of their own, and people who see them.

**How to take it.** For Everett [4] all branches are equally actual. The lab cuts the screen into as many of them as you ask for, because the theory has no number of its own.
Branches come from decoherence: the screen, the air and the light around take up a record of where the particle is, and the parts of the wave with different records stop interfering.
That goes on gradually and has no finest grain, so how many branches there are is a question without an answer [5]. Weights are another matter. Each part has $|\psi|^2$ of its stretch, however it is cut. The picture shows
the tree along one branch, for the last dots, since the whole of it would not fit anywhere.

**Other branches.** Shown alone, many worlds has more room. A press on the end of a branch follows that one. Its dot is then on all four screens, the pilot wave gets the path that leads there, and the agents of QBism learn from
that dot in place of the other. The dots after it stay, because how one particle lands says nothing of the next. The arrow keys up and down do the same for the newest dot, and a button leads back to the dots that were drawn.

**How Born's rule comes out.** The weight of a branch is the product of the weights $w_i$ of the stretches where its dots are,

```math
W = w_{i_1} w_{i_2} \cdots w_{i_N}
```

which shrinks with every dot, whichever branch it is. So one weight tells little, and all branches together tell more. Mark the stretches that have more than their even share of $|\psi|^2$. Say that $m$ of the $n$ stretches are marked and have $|\psi|^2 = p$ together.
After $N$ dots, the branches with $k$ dots there weigh

```math
P(k) = \binom{N}{k}\, p^k (1-p)^{N-k}
```

together. This piles up at $k/N = p$, which is Born's rule, with a width of $\sqrt{p(1-p)/N}$. Branches whose dots break the rule are all still there, and their weight together goes to 0. That is the law of large numbers. The same branches
counted one each give the same formula with $m/n$ in place of $p$. They pile up at the share of stretches that are marked, whatever $|\psi|^2$ is, and that share moves when the screen is cut in another way: set the number of branches under Advanced. No experiment finds it.

This shows what the weights do. It does not show why a weight should be a chance, because $|\psi|^2$ went in at the start: that a small total weight may be neglected is just what has to be argued for. One way to put it is about not knowing where one is [6]. The dot has landed and nobody
has looked yet. Then there is someone in every branch, who cannot say which one it is, and the numbers at the ends of the newest branches are the chances to give to each, if weight is what counts. A look leaves one of them. Whether the "if" can be derived is
what the next paragraph is about.

**What is said against it.** If every result happens, what does it mean that one is likelier? Deutsch and Wallace derive Born's rule from how a rational person in such a world would decide,
and others start from symmetry or from not knowing which branch one is in. Whether any of these succeeds is argued over [6, 7]. The lab takes no side and shows a branch drawn by Born's rule.

## Pilot wave

**The picture.** The same wave, and in it a particle that is always somewhere. It goes through one slit, the wave goes through both, and the wave steers it. The thin lines are the paths of the particles before it.

**How to take it.** The velocity comes from the wave by the guiding equation of de Broglie and Bohm [8],

```math
\frac{dy}{dt} = \frac{\hbar}{m}\,\mathrm{Im}\,\frac{\partial_y \psi}{\psi}
```

Three things follow for this experiment. They are [proved in Lean](proofs.md#a-pilot-wave), and the lab's tests check them:

- **Paths never meet.** Each place has one velocity at each moment, so two paths that met would be one.
- **None crosses the middle.** With both slits open the wave is its own mirror image, so the velocity is 0 on the line between the slits. A dot in the upper half came through the upper slit [1, 9].
- **Starts spread as $|\psi|^2$ end up spread as $|\psi|^2$.** That is what makes the dots agree.

The spread of the starts is not a free choice in the theory's usual form. It is called quantum equilibrium, and Dürr, Goldstein and Zanghì argue that it is typical, much as thermal equilibrium is [10]. It also means that nobody can know a start better than
$|\psi|^2$ tells, so the end is as unpredictable as in the other stories. The wave never collapses here either: the parts without the particle just stop mattering to it.

The lab has one particle. With several that are entangled, the velocity of each depends on where all the others are at that moment, however far away. The theory says so openly, and by Bell's theorem no
theory of this kind can do without it.

**What is said against it.** The nonlocal steering needs a preferred frame of rest in the usual versions, though it can send no signal. The paths themselves cannot be seen without disturbing them, and
some have called them surreal, because in certain experiments a detector in one arm answers although the path runs through the other. Hiley, Callaghan and Maroney reply to that in [9].

## QBism

**The picture.** Slits, a screen and dots, but no wave. On the two sides of the screen are the bets of two agents, Alice and Bob: a bar for each stretch of the screen, as long as the chance that they give the
next particle to land there. They see the same dots, and each dot changes the bets of both.

**How to take it.** For Fuchs, Mermin and Schack [11] a quantum state is one agent's judgement of what that agent will experience on acting on the world, and the probabilities are degrees of
belief, which could be bets. The famous collapse is that agent's change of mind on seeing a result. Born's rule describes no mechanism. It says how an agent's bets ought to hang together [12]. A friend who has not looked yet
rightly keeps the old bets, and the two do not contradict each other. A QBist's dot is a dot in someone's experience, so four agents would strictly have four of them.

So two agents may have two states for one experiment. Here both know the slits, and neither is certain of the phase $\varphi$ between the waves from the two. If the wave of the upper slit is turned by
$\varphi$, the chance of a dot at $y$ is

```math
p(y \mid \varphi) \propto \left| \psi_1(y) + e^{i\varphi} \psi_2(y) \right|^2
```

and what an agent bets is the mean of that, with a weight for each phase. Alice begins with the same weight for all of them, and those bets have no fringes. Bob begins with weights
$e^{\kappa \cos(\varphi - \pi)}$, which make a dark middle, and $\kappa$ says how sure Bob is of it. It is a slider under Advanced. A dot at $y$ multiplies every weight by $p(y \mid \varphi)$, which is Bayes's rule and the same for both.

The bets draw together as the dots add up. With $\kappa = 6$ they first move apart, since Alice learns faster than Bob, and after some 25 dots they are hard to tell apart. That works because neither had ruled a phase out. Whoever gives a phase no
weight at all never comes round to it, and there are cases where two agents see the same data for ever and do not agree [15]. An agent who is sure of $\varphi = 0$ bets $|\psi|^2$ from the first dot
on and has nothing to learn.

A QBist would not say that there is a true phase which the two are ignorant of. Each of them has one state, for the whole run of particles. An agent who takes the particles as alike, one as good as another, has a state that can be written as such a
mixture, and that is the quantum de Finetti theorem [14]. The "unknown phase" is only a way to write it down. In many worlds or with a pilot wave, where there is a wave, two people could be just as unsure of it, and there it would be ignorance. The dots themselves
the program draws with $\varphi = 0$, as in the other three pictures.

**What is said against it.** It says little about what the world is like when no agent acts on it, and it is asked why physics works so well if it is about expectations. QBists answer that the rule itself, which nobody could have guessed, is the clue about the world.

## Can an experiment decide?

Not this one. All four have $|\psi|^2$ for the dots, the QBist's as the bet of an agent who has settled on the phase.

In 2011 Kocsis and others [13] measured the average momentum of single photons at each place behind two slits, by weak measurements, and joined it up into lines that look like the
paths in the lab. All four views predict that result, since it follows from the wave alone. It shows what the guiding equation's velocity is as a measurable average, and is no evidence that a single photon took such a line.

Theories in which the wave really does collapse, by a law of its own and without anyone measuring, are not a fifth story. They change the Schrödinger equation, so their fringes fade where the others' stay, and experiments with
ever heavier particles look for that.

## The paths

`demos/parts/slit-paths.js` has the wave and the paths, with no drawing. It works in Node too:

```js
import { SlitWave } from "./demos/parts/slit-paths.js";

const wave = new SlitWave({ separation: 7, width: 1.4, wave: 1.1, distance: 22 });
const start = wave.starts.place(0.7);  // 70% of |ψ|² at the slits is below this place
const path = wave.path(start);         // [t, y] pairs up to the screen
path.at(-1)[1];                        // 3.513846
wave.lands.place(0.7);                 // 3.513846  by Born's rule, with no path
```

The equation is solved by the rule of Dormand and Prince, which picks its own steps and shortens them where a path hurries across a dark fringe. `tests/js/demos/interpretations.test.mjs` checks the paths by
three other ways, the first of them over the whole range of the sliders:

| Check | Agreement |
|---|---|
| On a line, paths that never meet keep their order, so the share of $\lvert\psi\rvert^2$ below each stays the same. The end then follows from two integrals and no equation of motion | within $5 \times 10^{-6}$ |
| The wave on a grid by `evolve1d.splitStep`, with its slope taken from the grid's points, and the particles moved by that | within $2 \times 10^{-3}$, the grid's own error |
| One slit, where the path is known in closed form: $`y - c`$ grows as the packet's width does | within $10^{-5}$ |

It also checks that no two paths meet, that none crosses the middle, that 8,000 dots follow $|\psi|^2$, and that the four pictures draw the same dots in the same places.

## The branches

`demos/parts/branches.js` has the weights and the piles. With the `wave` from above:

```js
import { branch, pile, weigh, within } from "./demos/parts/branches.js";

const [low, high] = [-12, 12].map((y) => wave.lands.below(y));    // the screen, and what misses it is left out
const below = Array.from({ length: 241 }, (_, i) => (wave.lands.below(i / 10 - 12) - low) / (high - low));
const weights = weigh(below, 9);                                  // of nine stretches, which add up to 1
const { born, even } = branch(weights, new Int32Array(9));
[born, even];                                          // 0.520224, 0.333333
within(pile(100, born), 100, born, 0.1);               // 0.954202  the weight of the branches within 10 points of Born's rule
within(pile(100, even), 100, born, 0.1);               // 0.027567  the same branches, counted one each
```

The tests compare the piles with a sum over every single branch, 6,561 of them for nine stretches and four dots, and they agree to $10^{-10}$.

## The bets

`demos/parts/bets.js` has the agents. With the `wave` from above:

```js
import { Phases, prior } from "./demos/parts/bets.js";

const phases = new Phases(wave, 12);  // the screen goes from −12 to 12
const [alice, bob] = [prior({}), prior({ sure: 6, phase: Math.PI })];
const middle = phases.parts(Float64Array.of(0));
const bet = (who) => phases.chances(phases.bets(who), middle)[0];  // the chance per length of a dot at y = 0

[bet(alice), bet(bob)];  // 0.063106, 0.005551
for (let i = 0; i < 25; i++) phases.see(0.1);
[bet(alice), bet(bob)];  // 0.122603, 0.119000
```

The weights are kept at 720 phases. The tests work out the same bets the long way round, from the library's packets and all the dots at once, and they agree to $10^{-6}$. They also check that the bets hang together: averaged over the next dot as an
agent expects it, the bets after that dot are the bets of now.

## Sources

1. C. Philippidis, C. Dewdney and B. J. Hiley, *Quantum interference and the quantum potential*, Il Nuovo Cimento B **52**, 15 (1979)
2. J. Faye, [*Copenhagen interpretation of quantum mechanics*](https://plato.stanford.edu/entries/qm-copenhagen/), Stanford Encyclopedia of Philosophy
3. H. Zinkernagel, [*Niels Bohr on the wave function and the classical/quantum divide*](https://arxiv.org/abs/1603.00353) (2016)
4. H. Everett, *"Relative state" formulation of quantum mechanics*, Reviews of Modern Physics **29**, 454 (1957)
5. D. Wallace, [*Decoherence and ontology*](https://pitp.phas.ubc.ca/confs/7pines2010/individualreadings/03-wallace.pdf) (2009)
6. L. Vaidman, [*Many-worlds interpretation of quantum mechanics*](https://plato.stanford.edu/entries/qm-manyworlds/), Stanford Encyclopedia of Philosophy, on the derivations and their critics
7. A. Kent, [*One world versus many*](https://arxiv.org/abs/0905.0624) (2009), a critic
8. S. Goldstein, [*Bohmian mechanics*](https://plato.stanford.edu/entries/qm-bohm/), Stanford Encyclopedia of Philosophy
9. B. J. Hiley, R. E. Callaghan and O. Maroney, [*Quantum trajectories, real, surreal or an approximation to a deeper process?*](https://arxiv.org/abs/quant-ph/0010020) (2000)
10. D. Dürr, S. Goldstein and N. Zanghì, [*Quantum equilibrium and the origin of absolute uncertainty*](https://arxiv.org/abs/quant-ph/0308039), Journal of Statistical Physics **67**, 843 (1992)
11. C. A. Fuchs, N. D. Mermin and R. Schack, [*An introduction to QBism with an application to the locality of quantum mechanics*](https://arxiv.org/abs/1311.5253), American Journal of Physics **82**, 749 (2014)
12. R. Healey, [*Quantum-Bayesian and pragmatist views of quantum theory*](https://plato.stanford.edu/entries/quantum-bayesian/), Stanford Encyclopedia of Philosophy
13. S. Kocsis and others, [*Observing the average trajectories of single photons in a two-slit interferometer*](https://doi.org/10.1126/science.1202218), Science **332**, 1170 (2011)
14. C. M. Caves, C. A. Fuchs and R. Schack, [*Unknown quantum states: the quantum de Finetti representation*](https://arxiv.org/abs/quant-ph/0104088), Journal of Mathematical Physics **43**, 4537 (2002)
15. C. A. Fuchs and R. Schack, [*Priors in quantum Bayesian inference*](https://arxiv.org/abs/0906.1714) (2009)
