# How a galaxy turns

In [the universe lab](https://tonyxtyan.github.io/QMKit/demo/universe/), the picture "Galaxy" shows one galaxy twice. On the left its stars go round as fast as was measured. On the right the same stars go as fast as the gravity and the dark matter that you choose would have them, and rings show where the marked ones really are. The chart below has both speeds against the distance from the middle.

This page says what is put in, what comes out, and where each idea stands. The formulas are in [`demos/parts/galaxy.js`](../demos/parts/galaxy.js), which works by itself, without the lab. For slides, [a frame with the galaxy alone](https://tonyxtyan.github.io/QMKit/embed/universe/?show=galaxy) takes [any of its settings](settings.md) in the address.

## What comes out

How far each curve is from the measured one, in km/s (the root of the mean square). "Fitted" is how many numbers were adjusted to the galaxy.

| | Fitted | DDO 154 | IC 2574 | NGC 2403 | NGC 3198 | NGC 2841 |
|---|---|---|---|---|---|---|
| Fastest measured speed | | 48 | 68 | 136 | 157 | 323 |
| Einstein's gravity, stars and gas alone | 0 | 23.7 | 23.8 | 50.7 | 56.1 | 130.5 |
| A graviton with a mass, 100 kpc | 0 | 23.7 | 23.8 | 50.9 | 56.8 | 133.1 |
| A scalar field at 1/3 of gravity | 0 | 21.3 | 20.3 | 42.4 | 45.8 | 106.7 |
| MOND | 0 | 4.4 | 13.5 | 6.4 | 10.9 | 55.5 |
| Any cold dark matter | 1 | 4.8 | 13.1 | 4.0 | 8.2 | 39.8 |
| Axions of $10^{-22}$ eV | 1 | 4.0 | 13.0 | 13.5 | 18.7 | 37.9 |
| Dark matter that scatters, 3 cm²/g | 1 | 1.7 | 9.5 | 7.5 | 5.9 | 7.0 |

- **What shines is not enough** in any of the five, and neither a graviton with a mass nor a scalar field mends that.
- **One number for each galaxy**, the mass of its dark halo, brings the curve close. That shows that a halo could be there, not that it is.
- **MOND does about as well with none.** NGC 2841 is a known hard case for it: it needs a distance larger than the one measured, or another weight for its stars.
- **A galaxy can't tell** a heavy triplet from a pair of doublets, a sterile neutrino, a Higgs portal scalar or the usual axion. They are cold and slow, so the lab draws the same curve for all.

## What is put in

**The galaxies** are from SPARC ([Lelli, McGaugh and Schombert, 2016](https://doi.org/10.3847/0004-6256/152/6/157)), under the licence [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [from their table of mass models](https://doi.org/10.5281/zenodo.16284118) with no number changed. It has the measured speed of the gas, and the speeds that the gas, the disc of stars and the bulge would give alone with Newton's gravity.

**The weight of the stars** is 0.5 suns for the light of one in the disc and 0.7 in the bulge, in infrared light of 3.6 µm, as [McGaugh, Lelli and Schombert (2016)](https://arxiv.org/abs/1609.05917) take it. Under Advanced it can be changed, both by the same factor.

**The shape of a halo** comes from simulations of cold dark matter and not from the galaxy. Its density is $\rho \propto 1/x(1+x)^2$ with $x = r/r_s$ (Navarro, Frenk and White), and $r_s$ follows from its mass by the relation of [Dutton and Macciò (2014)](https://arxiv.org/abs/1402.7073), for the cosmos of Planck. Halos scatter around it by a factor of 1.3 either way, which "How dense its middle is" can do too.

**The dots** stand where the light of the disc is. The fainter ones for gas are spread evenly, not as the gas is. Shade is all dark matter along the line of sight, a step for each factor of ten.

**"Colours"** has the schemes of [the Standard Model lab](standard-model.md), in the same hues.

| Scheme | Stars and gas | Dark matter |
|---|---|---|
| By particle | quarks, for the protons and neutrons that hold nearly all of their weight. Most of that is energy of the strong force, and not mass of the quarks | as its particle is in the other pictures: a neutrino, a scalar, or grey for a kind that we don't have, such as a triplet |
| By force | the electromagnetic force, by which they shine | the weak force if it feels it, the Higgs field for a scalar that only that knows, and grey for what feels next to nothing but gravity |
| By electric charge | that of an electron, as they have charges inside, though none as a whole | none |

## An orbit

A star on a circle has $v^2 = r g$, where $g$ is the pull inwards. If mass lies in shells, only what is within the orbit pulls:

```math
v^2 = \frac{G M(r)}{r} .
```

So where the light ends $v$ should fall as $1/\sqrt r$. It stays level instead, which takes $M \propto r$, or a density of exactly $`\rho = v^2/4\pi G r^2`$. A disc isn't made of shells, and for Einstein's gravity the table has the pull of the disc itself.

## Kinds of dark matter

**Cold** is anything heavy and slow that hardly touches itself. The halo's mass within $r$ is

```math
M(r) = 4\pi\rho_s r_s^3\Big[\ln(1 + x) - \frac{x}{1 + x}\Big],
```

which grows without end and more slowly than $r$, so such a curve falls in the end. A sterile neutrino of a few keV is a little warm and would make small halos somewhat softer. That is left out.

**A very light axion** is a wave. Its length is $h/mv$, which is 800 pc for $10^{-22}$ eV at the speed of NGC 3198. The waves pile up into a soft core in the middle, with

```math
\rho = \frac{\rho_c}{\big(1 + 0.091\,(r/r_c)^2\big)^8},
```

whose size follows from the axion's mass and the halo's as [Schive and others (2014)](https://arxiv.org/abs/1407.7762) found in simulations. Further out it is the usual halo, joined where the densities are equal, and as dense as it takes for the whole to weigh what it should. For the lightest axions in small halos the core would be thinner than the halo everywhere. There it is made narrower by as little as it takes to touch, a third at most. The sizes in simulations scatter by about a factor of two ([Bar and others, 2018](https://arxiv.org/abs/1805.00122)). Where the core would be wider than its whole halo there is no answer, and the lab says so. For an axion of 5.7 µeV, which would also solve a riddle of the strong force, the waves are some 440 m long and nothing of this shows.

| Limit on the axion's mass, if it is all of dark matter | From |
|---|---|
| above $2\cdot10^{-20}$ eV (95%) | gas between the galaxies ([Rogers and Peiris, 2021](https://arxiv.org/abs/2007.12705)) |
| above $3\cdot10^{-19}$ eV (99%) | the calm stars of the faintest dwarf galaxies ([Dalal and Kravtsov, 2022](https://arxiv.org/abs/2203.05750)) |
| not $10^{-24}$ to $10^{-20}$ eV | the very curves of SPARC, if the relation of simulations holds ([Bar, Blum and Sun, 2022](https://arxiv.org/abs/2111.03070)) |

**Dark matter that scatters on itself** evens out its warmth in the middle, like a gas. Within $r_1$, where each particle has been hit once in 10 billion years, the pressure $\rho\sigma^2$ holds against the pull of dark matter and of what shines:

```math
\frac{\sigma^2}{\rho}\frac{d\rho}{dr} = -\frac{G\,(M + M_\text{shining})}{r^2},\qquad \rho(r_1)\,\frac{\sigma_\text{s}}{m}\,\frac{4\sigma}{\sqrt\pi}\,t = 1 .
```

At $r_1$ the density and the mass go on into the usual halo without a step, which fixes $\sigma$ and the density of the middle. It is the model with which [Ren, Kwa, Kaplinghat and Yu (2019)](https://arxiv.org/abs/1808.05695) fitted these galaxies, and 3 cm²/g is their value. Clusters of galaxies allow no more than 0.13 cm²/g at 95% ([Andrade and others, 2022](https://arxiv.org/abs/2012.06611)), and the Particle Data Group's 0.47 comes from clusters that went through each other. So it must scatter much less at the 1500 km/s there than at the 100 km/s here.

Where stars pull very hard, as in NGC 2841, there can be no answer at all. The lab then takes the closest one if the two sides miss each other by less than a tenth, and says so if they miss by more.

## Kinds of gravity

| | What the lab takes | How it stands |
|---|---|---|
| A graviton with a mass | $\Phi = -GMe^{-r/\lambda}/r$ with $\lambda = \hbar/mc$, added up over shells within the orbit and beyond it | $\lambda$ has to be longer than some 640 kpc for clusters to hold together, and longer than about 100 Mpc by the weakest lensing. Gravitational waves alone ask only for a third of a parsec ([Particle Data Group, 2026](https://pdg.lbl.gov/2026/listings/rpp2026-list-graviton.pdf)). The two long ones are rough estimates |
| A scalar field besides | the pull times $`1 + \alpha\,(1 - M(r_s)/M(r))`$ beyond $r_s$, inside which the field hides, and never less than 1 | with $\alpha = 1/3$, as in $f(R)$ theories, orbits are $\sqrt{4/3}$ or 15% faster at most. Galaxies leave next to nothing of it: $\lvert f_{R0}\rvert < 1.4\cdot10^{-8}$ ([Desmond and Ferreira, 2020](https://arxiv.org/abs/2009.08743)) |
| Extra dimensions | nothing changes | a circle has a radius below 30 µm ([Lee and others, 2020](https://arxiv.org/abs/2002.11761)), and the pull at a distance $r$ differs by about $e^{-r/R}$, with $r/R > 10^{24}$ |
| MOND | $`g = g_N/\big(1 - e^{-\sqrt{g_N/a_0}}\big)`$ with $a_0 = 1.2\cdot10^{-10}$ m/s² ([McGaugh, Lelli and Schombert, 2016](https://arxiv.org/abs/1609.05917)) | it leaves matter missing in clusters, and its usual forms disagree with Saturn's orbit, by $8.7\sigma$ in one study ([Desmond, Hees and Famaey, 2024](https://arxiv.org/abs/2401.04796)) |

**A graviton with a mass only slows inward circular orbits in this model.** Its pull fades and never grows, and shells beyond the orbit pull outwards. A negative signed circular-speed-squared value means the shell approximation predicts a net outward pull and no inward circular orbit at that radius. It is not a zero speed. The lab leaves gaps in the theory curve and omits the corresponding theoretical stars; it does not integrate their trajectories. A fit residual is unavailable if any measured radius has no predicted circular speed. This does not establish that the real flattened galaxy lacks circular orbits. So it can't stand in for dark matter, whatever its mass. The extra pull of its third kind of state, which [the lab's guide](universe.md#gravity) tells of, is left out here: it would act like the scalar field.

**MOND's two limits** follow from the formula. Where the pull is strong it is Newton's, and where it is weak it is $`\sqrt{g_N a_0}`$, so that far out

```math
v^4 = G M a_0
```

and the curve is level. In between, $`\sqrt{GMa_0} \le v^2 \le GM/r + \sqrt{GMa_0}`$. Strictly, MOND is an equation for a field, and this formula is exact only for a ball. The pull of neighbouring galaxies matters in MOND too and is left out.

## What it leaves out

- **Errors of distance and tilt.** They move a whole curve, and the bars in the chart are without them. For NGC 2841 they matter most.
- **Halos that respond.** Gas that sinks into the middle pulls dark matter along, and exploding stars push it out. Both change the middle of a halo.
- **A disc as shells.** For a graviton with a mass, scattering dark matter, and a scalar field that hides, the disc counts as if its mass lay in shells. For a thin exponential disc at radii of one, three and eight disc lengths, the shell approximation to a Yukawa force differs from the exact disc by less than 4% of the highest speed for $\lambda$ of three disc lengths, and 0.6% for ten. These are sampled discrepancies, not bounds over all radii, disc shapes or gravity laws.
- **What a disc's pull stands for.** The mass $rv^2/G$ of a disc can fall a little further out, because a disc pulls harder than a ball at its edge. A scalar field that hides inside such a place adds nothing there.
- **Circles only.** Stars bob up and down, drift, and gather in arms and bars. A flat disc of the measured speeds has none of that.
- **Other theories:** there are many more of both kinds. Black holes from the first second would act like cold dark matter.

## In your own code

```js
import { curves, Spinning } from "./demos/parts/galaxy-run.js";
import { drawGalaxy } from "./demos/parts/galaxy-view.js";
import { Recorder } from "./demos/kit/draw.js";
import { themes } from "./demos/kit/style.js";

const fit = curves({ galaxy: "ngc3198", dark: "triplet" });
fit.off;   // 8.2  km/s off the measured speeds
fit.halo;  // 5.3e11  suns

const galaxy = new Spinning({ gravity: "mond" }, Math.random);
galaxy.advance(5); // seconds
const picture = new Recorder("galaxy-"); // draws SVG. The 2D context of a canvas does as well
drawGalaxy(picture, { frame: { galaxy: galaxy.frame() }, w: 900, h: 600, theme: themes.dark });
const svg = picture.svg(900, 600, { title: "A galaxy", paper: themes.dark.paper });
```

`USUAL` in `galaxy.js` lists every setting with its unit. `speeds(given, radii, halo)` gives the numeric speeds, alongside an array `v2` of signed circular-speed-squared values and `valid` marking whether each speed is defined. A numeric zero at an invalid point is only a legacy placeholder; use the validity flag to distinguish it from a genuine zero. `curves().theory` and the outer theory speed use `null` for invalid values. `fitted(given)` searches for the best valid mass; if no valid residual is found, the UI labels the mass as a trial, not a fit.

## What was checked

| | How |
|---|---|
| **Proved in Lean** ([`Galaxy.lean`](../lean/QMKitChecks/Galaxy.lean)) | $v^2 = rg$; the potential of a shell with Newton's gravity and with a graviton that has a mass; that the latter never makes an orbit faster; which density gives a level curve; the mass of the usual halo and of a wave's core; a gas with one warmth that rests; the $\sqrt{1+\alpha}$ of a scalar field; the rolled-up dimension and how little it does; and all bounds for MOND above |
| **Derived with SymPy** ([`galaxy.py`](../tests/symbolic/galaxy.py)) | the same formulas from the equation of each theory, the series that stand for them at small numbers, and the exact disc against shells |
| **Derived again in Wolfram** ([`galaxy.wls`](../tests/symbolic/galaxy.wls)) | 18 of them by other routes, and one scattering halo with Wolfram's own solver |
| **Independent scattering solver (optional SciPy)** | [`galaxy-sidm-reference.py`](../tests/symbolic/optional/galaxy-sidm-reference.py): adaptive DOP853 integration and an independent root solve, compared directly with the lab's JavaScript. Three exactly matched spherical fixtures (one with a Hernquist luminous mass), including five inner radii per fixture; the largest relative enclosed-mass discrepancy is 0.037% and density discrepancy 0.011%. This does not validate the closest-match branch or the spherical approximation for the disc. |
| **The code against Lean's definitions** | [`lean/bridge/compare.py`](../lean/bridge/compare.py) |
| **Halos, fits and the picture** | `node --test tests/js/demos/galaxy.test.mjs`: each halo has the mass that its density adds up to, one that scatters rests, and the stars go as fast as the curve says |

**Only calculated, not proved:** the fits, the solver for a scattering halo, the relations from simulations (halo's shape, wave's core), and that a disc may count as shells. Nothing here needs Wolfram, and no number rests on it alone.
