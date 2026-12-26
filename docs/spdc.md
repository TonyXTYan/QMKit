# Photon pairs from a crystal

In [the lab](https://tonyxtyan.github.io/QMKit/demo/spdc/) a laser runs through a crystal, and now and then one of its photons becomes two. This is spontaneous parametric down-conversion, seen as pairs first by [Burnham and Weinberg](https://doi.org/10.1103/PhysRevLett.25.84) in 1970. Turn, heat or pole the crystal, and see where the pairs go, which colours they have, and what the two share.

[Hong, Ou and Mandel's dip](https://tonyxtyan.github.io/QMKit/demo/hong-ou-mandel/), the [quantum eraser](https://tonyxtyan.github.io/QMKit/demo/eraser/), [ghost imaging](https://tonyxtyan.github.io/QMKit/demo/ghost/) and the [Bell test](https://tonyxtyan.github.io/QMKit/demo/bell/) take such pairs as given. Here is where they come from.

The physics is a module of its own, [`js/crystals.js`](../js/crystals.js). It works in Node or on a page and needs nothing else. Lengths are in µm, times in fs, angular frequencies in rad/fs and temperatures in °C:

```js
import { colours, cut, exchange, matchAngle, matchPeriod, purity, rate, ring } from "./js/crystals.js";

matchAngle({ crystal: "bbo", type: "I" }, { pump: 0.405 });          // 0.5035
const bbo = cut({ crystal: "bbo", type: "I", angle: 0.5114 });       // 29.3°
ring(bbo, { pump: 0.405 });                                          // [0.054]

matchPeriod({ crystal: "ktp", type: "II" }, { pump: 0.405 });        // 10.11
const warm = cut({ crystal: "ktp", type: "0", period: 3.5, temperature: 40 });
colours(warm, { pump: 0.405 });                                      // [0.7954, 0.8251]
```

It stands beside the library: Python, Rust, Julia and Wolfram do not have it.

## Why a crystal

A pair keeps the energy and the momentum of the laser's photon:

```math
\omega_p = \omega_s + \omega_i, \qquad \mathbf k_p = \mathbf k_s + \mathbf k_i.
```

The two new photons are called signal and idler. With $k = n\omega/c$ the second line asks that $`n_p\omega_p = n_s\omega_s + n_i\omega_i`$ for pairs that go straight on. In glass or water blue light has the larger index, so the left side is always too large. What is missing is $`\Delta k = k_p - k_s - k_i`$. There are two ways out.

**Two polarisations.** In a crystal with an optic axis, the ordinary wave has the index $n_o$ in every direction. The extraordinary one, at the angle $\theta$ to the axis, has

```math
\frac1{n(\theta)^2} = \frac{\cos^2\theta}{n_o^2} + \frac{\sin^2\theta}{n_e^2}.
```

In BBO and KDP $n_e < n_o$. So an extraordinary laser can be slowed down or sped up by turning the crystal until $\Delta k = 0$.

**Poling.** In KTP and lithium niobate the sign of the crystal's response can be flipped every few micrometres. Flip it just when the new light has got out of step with what was made before, and it adds up again. With the period $\Lambda$ that is

```math
\Delta k = k_p - k_s - k_i \mp \frac{2\pi}{\Lambda},
```

at the cost of a factor $2/\pi$ in strength. The same polarisation can then be used for all three waves, which makes use of a crystal's strongest coefficient.

| Type | Laser | Signal and idler | Here |
|---|---|---|---|
| 0 | V | V and V | poled KTP, poled lithium niobate |
| I | e | o and o | BBO |
| II | e, or H | e and o, or H and V | BBO, KDP, poled KTP |

`cut` makes a crystal, and `mismatch`, `index`, `groupIndex`, `dispersion` and `walkOff` belong to it. `wave` gives $k_z$ for any direction: the exact root for one optic axis, and Fresnel's equation for the three indices of KTP. The flat face of a crystal keeps the sideways part of $\mathbf k$, so what comes out follows from that. This is Snell's law.

## How sharply it must match

Each slice of the crystal adds a little amplitude, with the phase that has built up until there. Over the length $L$ the slices add up to

```math
\frac1L\int_{-L/2}^{L/2} e^{i\Delta k z}\,dz = \frac{\sin x}{x}, \qquad x = \frac{\Delta k\,L}{2}.
```

So a long crystal is pickier than a short one: twice the length, half the width in $\Delta k$. If the domains are laid out so that the strength rises and falls along the crystal as a Gaussian, the side lobes go. The advanced setting "Rises and falls" takes $`e^{-x^2/6}`$, whose slices have the same mean square distance from the middle.

**The rings.** The camera is far behind the crystal and adds up the light of all colours at each point, for a laser that is a plane wave. A colour that matches with some sideways momentum comes out in a cone. In type I all cones are centred on the laser. In type II the signal's cone and the idler's lean to opposite sides, because the extraordinary wave's $k_z$ is not the same to the left and to the right. Where two such rings of equal colours cross, [Kwiat and others](https://doi.org/10.1103/PhysRevLett.75.4337) found polarisations that are entangled.

This sum over directions and colours is the slowest part of the lab, so it can also be done in Rust or by the graphics card, and by itself the lab takes the fastest one: see [what works a lab out](demos.md#what-works-a-lab-out). What a card needs for that is $\Delta k$ without the rounding of its single precision. In a crystal of 20 mm, $`\Delta k\,L`$ is what is left of phases above $10^5$. So `fallBy` in `js/crystals.js` works out how far $k_z$ falls short of its value straight ahead, and never takes one large number from another nearly as large.

**The colours.** The map shows which colours go straight on for each angle, temperature or period. Beside it are all colours and angles for the crystal as it is set now.

**The filter** lets through two colours, those of the pair that the detectors are set for: twice the laser's wavelength where equal colours match, and otherwise the two that go straight on. It is the same in every picture. In "Photon by photon" a pair is drawn if at least one of its photons lands in the picture.

## The joint spectrum

A laser of one exact colour leaves $\omega_s + \omega_i$ no choice. A pulse has a spread, and the amplitude of a pair is a product of two things, one from the laser and one from the crystal:

```math
f(\omega_s, \omega_i) \propto \exp\left[-\frac{(\omega_s + \omega_i - \omega_p)^2}{4\sigma^2}\right]\,\frac{\sin x}{x}, \qquad x = \frac{L}{2}\,\Delta k(\omega_s, \omega_i).
```

The laser's part lies along the falling diagonal. How the crystal's part lies depends on how fast pulses of the three colours run in it. If the laser's pulse is faster than one of the photons and slower than the other, it lies the other way, and the two can make a round spot. If the laser keeps up with one of them exactly, it is upright or flat.

Find the idler and do not ask for its colour. What is left of the signal is a mixture, with the purity

```math
P = \sum_n \lambda_n^2, \qquad f(\omega_s, \omega_i) = \sum_n \sqrt{\lambda_n}\,u_n(\omega_s)\,v_n(\omega_i),
```

where the second line is Schmidt's sum with $\sum\lambda_n = 1$. For a round spot one term is enough, and $P = 1$. That is what a source of single photons needs if photons from two crystals are to meet and be alike. `schmidt` finds the weights, and `purity` the sum of their squares on a grid as fine as the pulse and the crystal ask for.

```js
const kdp = cut({ crystal: "kdp", type: "II", angle: matchAngle({ crystal: "kdp", type: "II" }, { pump: 0.415 }) });
purity(kdp, { pump: 0.415, width: 0.004, length: 5000 });                         // 0.9199
purity(kdp, { pump: 0.415, width: 0.004, length: 5000, reach: 0.055 });           // 0.954
```

The second line counts only colours within about 20 nm of the middle. The faint side lobes of $\sin x/x$ reach far, and those few pairs in a hundred cost some purity. Filters, or a crystal that rises and falls, remove them.

**At a half mirror** the photons part if their two orders can be told apart, and leave together if they can't. The depth of the dip is what the amplitude has in common with itself after signal and idler are exchanged, $`\mathrm{Re}\int f^*(\omega_s, \omega_i)\,f(\omega_i, \omega_s)\,e^{i(\omega_s - \omega_i)\tau}`$.

## Entangled polarisations

In type II one photon is H and the other V. Send each to its own detector so that nobody can say which is which, and the pair is

```math
\frac{|HV\rangle + |VH\rangle}{\sqrt2},
```

if nothing else gives the order away. Two things can.

- **Time.** H and V run through the crystal at different speeds. A pair born at the front is pulled apart by the whole delay $D$, and one born at the back not at all. So the head start is anything from 0 to $D$. A second crystal of half the length, turned by 90°, moves that to $-D/2$ to $D/2$. Then the two orders look alike. In general a compensator that takes off the share $s$ of $D$ leaves $`V = 1 - |1 - 2s|`$ of the overlap, if both photons have the same narrow range of colours.
- **Colour.** If H photons are redder than V photons, the colour tells.

`exchange` works out the overlap $V$ for any laser, crystal and delay. The state's concurrence is $|V|$, and the largest value it gives in a Bell test is $`2\sqrt{1 + V^2}`$: 2.83 at best, and 2 when the order can be told.

```js
const ktp = cut({ crystal: "ktp", type: "II", period: 10, temperature: 60 });
const alike = exchange(ktp, { pump: 0.405, width: 1e-6, length: 10000 });
Math.abs(alike(0).re) < 0.01;                                        // true
alike.apart;                                                         // 1760.7
alike(alike.apart).re > 0.99;                                        // true
```

`apart` is the delay in fs that puts it right: 1.76 ps for a crystal of 10 mm.

## How many pairs

For a poled crystal, `rate` gives the pairs a second into one beam. It is equation 39 of [Schneeloch and others](https://arxiv.org/abs/1807.10885), J. Opt. 21, 043501 (2019), with the integral over the spectrum done for the real $\Delta k$. Both beams have to stay as narrow as they are all through the crystal, so the lab says when a waist is too small for that.

```js
rate(ktp, { pump: 0.405, length: 10000, power: 1e-3, waist: 50 });   // 80460, from 1 mW
```

The number goes with the laser's power. With $n$ pairs in a pulse on average, two at once come about $n/2$ times as often as one alone, or $n$ times if all pairs share one mode. So a source that is bright for each pulse is no longer one of single pairs. The lab draws one pair at a time and says so when a pulse has more than 0.1. Far above that the picture of pairs ends: the light is squeezed, as the vacuum is amplified, and its brightness grows as $`\sinh^2`$ and no longer as the power.

No rate is given for the rings of BBO and KDP, since the formula is for one narrow beam and not for a cone, nor for a crystal whose strength rises and falls.

`double` is the reverse, two photons of the laser that become one of twice the frequency. It solves the coupled equations of the two waves, so that the first one's loss counts. With perfect matching the share is $\tanh^2$. `doubleBeam` does it for a focused beam, after Boyd and Kleinman: [Build a laser](laser.md#light-of-half-the-wavelength) derives that and puts the crystal behind a laser.

## The crystals

| | Index | Range | Strength |
|---|---|---|---|
| BBO | [Tamošauskas and others 2018](https://doi.org/10.1364/OME.8.001410) | 0.188 to 5.2 µm | |
| KDP | [Zernike 1964](https://doi.org/10.1364/JOSA.54.001215) | 0.214 to 1.53 µm | |
| KTP | Kato and Takaoka, Appl. Opt. 41, 5040 (2002). Warmth and expansion: [Emanueli and Arie 2003](https://doi.org/10.1364/AO.42.006661) | 0.43 to 3.54 µm | $`d_{33} = 14.6`$, $`d_{24} = 3.7`$ pm/V |
| Lithium niobate with 5% MgO | [Gayer and others 2008](https://doi.org/10.1007/s00340-008-2998-2), with the erratum. Expansion: [Kim and Smith 1969](https://doi.org/10.1063/1.1657244) | 0.5 to 4 µm | $`d_{33} = 25`$ pm/V |

The strengths are [Shoji and others'](https://doi.org/10.1364/JOSAB.14.002268), measured at 1064 nm and used at every colour. The coefficients of KTP's index were read in the database of refractiveindex.info, and those for its warmth in a thesis that quotes them and in [another paper's table](https://arxiv.org/abs/1607.03964), not in the originals.

A laser at 405 nm lies outside the range in which KTP's index was measured, and the lab says so whenever that is the case. The wavelength ranges are those of the index fits, not guarantees of transparency, nonlinear response or agreement with a particular specimen. A value outside them is an extrapolation of the formula, not a measurement. The temperature limits used by the lab do not establish the accuracy of the predicted absolute matching temperature, even within them. The strength is also assumed constant with wavelength, rather than independently measured throughout these ranges.

## Against experiments

| | Measured | Here |
|---|---|---|
| Lithium niobate, 19.5 µm, for equal colours from 782.09 nm ([Schneeloch](https://arxiv.org/abs/1807.10885)) | 107.2 °C | 98.9 °C |
| The same crystal, pairs a second and mW | 95.6 ± 2.7 million | 103 million |
| KTP, type II, 10 µm, for equal colours from 406.2 nm ([arXiv:1512.07698](https://arxiv.org/abs/1512.07698)) | 82 °C, 89 °C | 112 °C (99 °C by the authors' formula) |
| KTP, type II, pairs a second and mW, in a waveguide (Schneeloch) | 35.5 ± 0.8 million | 18 million, their formula 24 million |
| BBO, type I, cut at 29.3°, 405 nm, half opening of the ring ([arXiv:1001.4182](https://arxiv.org/abs/1001.4182)) | 3° | 3.1° |
| KDP, 5 mm, pulses of 4 nm at 415 nm, purity without filters ([Mosley and others](https://arxiv.org/abs/0711.1054)) | above 0.95 | 0.92, or 0.95 within 20 nm |

- **Temperatures** are off by some 10 to 30 °C, and so are those from other published formulas. In KTP 10 °C is 0.03 µm of the period. A real crystal is tuned until it works.
- **The rate of KTP** in a waveguide depends on a strength and on modes that are not well known. The paper's own formula, with its inputs, is a third below what was measured.
- **Mosley and others** worked out 0.98 with their focused beams. Focusing mixes directions and smears out the side lobes. The lab has plane waves.

## Where the lab is simpler than a laboratory

- The laser is a plane wave for the rings and the spectra. Its waist only blurs where a partner lands, and sets the rate. Tight focusing changes both the shape and the brightness.
- Walk-off, the angle between the extraordinary wave and its energy, is worked out and shown as a number. That it makes thick BBO less bright and its rings patchy is left out.
- There is no loss, and no reflection at the faces. Pulses have no chirp.
- A crystal's response has the same strength in all directions shown.
- Colours stand for wavelengths. Most of the light is infrared, which nobody sees.

## How it was checked

- **SymPy** derives the waves for any direction from Maxwell's equations, the walk-off, the sum over slices, the triangle of overlaps, the state's Bell value and the doubling: [`tests/symbolic/spdc.py`](../tests/symbolic/spdc.py). The same file works out indices, waves, angles, periods, purities, overlaps and rates a second time in NumPy, from the published formulas and by other methods.
- [`tests/js/crystals.test.mjs`](../tests/js/crystals.test.mjs) holds the module against those numbers and against the experiments above.
- [`tests/js/demos/spdc.test.mjs`](../tests/js/demos/spdc.test.mjs) checks in the lab that every pair on the camera has opposite momenta, that 40,000 of them land as the long exposure says, that every picture has the same filter, and that counts behind the polarisers follow the state.
- [`tests/js/backends.test.mjs`](../tests/js/backends.test.mjs) holds the camera's picture from Rust and from the graphics card against JavaScript's, for every crystal of the lab. Rust's is the same to 9 digits or more. The card's is within a thousandth of the brightest point everywhere, and mostly within some $10^{-5}$.
- **Lean** proves the waves in a crystal, how far their $k_z$ falls to the sides, the sum over slices, the factor $2/\pi$, that purities and overlaps are 1 at most and when they are 1, the best Bell value, and the equations of doubling: [what is proved](proofs.md#photon-pairs-from-a-crystal).
- **The Wolfram Language** derives the same from scratch in [`tests/symbolic/spdc.wls`](../tests/symbolic/spdc.wls). Nothing here depends on it.
