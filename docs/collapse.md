# Quantum mechanics or collapse

[Quantum mechanics or collapse](https://tonyxtyan.github.io/QMKit/demo/collapse/) sends the same particles through one interferometer twice: once as quantum mechanics has it, and once with
continuous spontaneous localisation, CSL, the best known theory in which quantum mechanics breaks down for heavy things. Beside it is a map of the theory's two numbers, with experimental limits and, for finite-cutoff X-rays, an illustrative sensitivity estimate.
This page has the formulas, where each limit comes from, and how they were checked. The code is `demos/parts/collapse.js`.

Many worlds and Copenhagen are not compared, because they predict the same numbers in every experiment. CSL does not: it changes the equation.

## The model

CSL adds a noise that is coupled to the mass density, smeared over a length $r_C$. Averaged over the noise, the density matrix follows

```math
\frac{d\rho}{dt} = -\frac{i}{\hbar}[H,\rho] - \frac{\lambda}{2\pi^{3/2}r_C^3m_0^2}\int d^3z\,[M(z),[M(z),\rho]], \qquad M(z) = \sum_n m_n\,e^{-(z-x_n)^2/2r_C^2}.
```

$\lambda$ is the rate for a single nucleon, and $m_0$ is taken as the atomic mass unit u. A rigid body in two places $\Delta$ apart then loses its coherence at the rate

```math
\Gamma(\Delta) = \lambda m^2\int d^3s\;p(s)\left[e^{-s^2/4r_C^2} - e^{-(s-\Delta)^2/4r_C^2}\right],
```

with $m$ in u, where $p(s)$ is how often two points of the body lie $s$ apart. For a body much smaller than $r_C$ that is $`\lambda m^2(1 - e^{-\Delta^2/4r_C^2})`$. The lab has solid balls, for which $p(s)$ is known, so
one integral is left.

| | The rate grows as |
|---|---|
| ball smaller than $r_C$ | $m^2$ |
| ball larger than $r_C$, paths further apart than the ball is wide | $m$ |
| ball larger than $r_C$, paths closer than that | $m^{2/3}$ |
| paths closer than $r_C$ | $\Delta^2$ |
| paths much further apart | no longer with $\Delta$ |

## The fringes

In the lab the two paths move apart evenly for half of the flight time $T$, up to $\Delta$, and then come together. That is a Mach–Zehnder interferometer with short pulses, and also what decides the first harmonic of a Talbot–Lau
interferometer. What is left of the contrast is

```math
C = \exp\left(-\lambda m^2T\left[1 - \frac{\sqrt\pi}{2}\,\frac{\operatorname{erf}x}{x}\right]\right), \qquad x = \frac{\Delta}{2r_C},
```

for a small body, and the same with the mean of $\Gamma$ over the flight for a ball. The noise is white, or has a memory much shorter than the flight.

Gas takes contrast on both screens. Each hit of a molecule tells where the ball is, since the paths are never closer than a molecule's wavelength of some 0.02 nm. At pressure $P$ there are

```math
\gamma = \frac{16\pi\sqrt{2\pi}}{\sqrt3}\,\frac{PR^2}{\bar v\,m_{\rm gas}}
```

a second ([Romero-Isart 2011](https://arxiv.org/abs/1110.4495), eq. 27), here for nitrogen at 300 K. That is for the size of the ball; the pull between an atom and a molecule reaches further, so single atoms are hit more often. The particle's
own heat radiation, light, vibration and gravity are left out.

### Telling collapse from decoherence

Fewer fringes alone prove nothing. What an experiment can do is change one thing at a time:

- **The gas:** its share goes down in step with the pressure, and can be carried on to zero.
- **The temperature** of the particle and of the walls: heat radiation goes up steeply with it, and a collapse does not.
- **The mass and the material:** a collapse asks only for the mass and the shape. Gas and radiation ask for the surface, the charge or the colour.
- **The distance:** for a body much smaller than $r_C$, the collapse rate saturates when the separation is well above $r_C$; for a large body it also depends on its size and the overlap of the two mass distributions.

A loss that is left after all that would be news. A limit needs less: whatever was lost, a collapse did not take more.

## The limits

Collapse pushes, too. The same noise makes everything jitter with a random force of strength

```math
\langle F(t)F(t')\rangle = \hbar^2\eta\,\delta(t-t'), \qquad \eta = \frac{\lambda r_C^3}{\pi^{3/2}m_0^2}\int d^3k\;k_x^2\,e^{-k^2r_C^2}\,|\tilde\varrho(k)|^2,
```

where $\tilde\varrho$ is the Fourier transform of the mass density. For plates stacked along $x$ it comes down to a sum over their faces, so all limits but two are formulas. Each uses the number that its paper measured.

| Limit | What was measured | Its frequency | Source |
|---|---|---|---|
| X-rays | $\lambda/r_C^2 < 0.0037$ s⁻¹m⁻² (95%), from xenon that gives off none | above $`2.4\times10^{17}`$ Hz | [XENONnT](https://arxiv.org/abs/2506.05507), March 2026 |
| LISA Pathfinder, force | $`3.15\times10^{-30}`$ N²/Hz between two cubes of 1.928 kg and 46 mm | about 3 mHz | [Carlesso and others 2018](https://arxiv.org/abs/1708.04812) |
| LISA Pathfinder, torque | $`5.7\times10^{-34}`$ N²m²/Hz between the same cubes | 3 mHz | [the same group 2025](https://arxiv.org/abs/2501.08971) |
| Cantilever | $`2.07\times10^{-36}`$ N²/Hz (95%) on 47 layers of 370 nm, tungsten oxide and silica, 113 by 82 µm | 3.5 kHz | [Vinante and others 2020](https://arxiv.org/abs/2002.09782) |
| Heat | under $10^{-11}$ W/kg in cold metals, which is $`\lambda < 3.1\times10^{-11}`$ s⁻¹ at 100 nm | that of sound as long as $r_C$ | [Adler and Vinante 2018](https://arxiv.org/abs/1801.06857) |
| Cold atoms | $`\lambda/r_C^2 < 5\times10^6`$ s⁻¹m⁻² (95%), from how a cloud at 50 pK spreads | about 1 Hz | [Bilardello and others 2016](https://arxiv.org/abs/1605.01891) |
| Sodium clusters | fringes of clusters of 172,000 u: a classicalisation time of $`2.84\times10^{15}`$ s (95%) at $\hbar/\sigma_q = 10$ nm | the flight, 12 ms | [Pedalino and others 2026](https://arxiv.org/abs/2507.21211), Nature 649, 866 |
| Rubidium | $`\lambda < 1.27\times10^{-5}`$ s⁻¹ at 10 µm, from atoms 0.5 s in flight and 3 mm apart | the flight | [Zhu and others 2026](https://arxiv.org/abs/2605.26860), a preprint |

They were read on 25 December 2026. The clusters' paper gives its result for a wider family of theories. CSL is the member with $`r_C = \hbar/\sqrt2\sigma_q`$ and $`\lambda = (m_0/m_e)^2/\tau_e`$.

What each of them assumes:

- **All of them:** the noise is coupled to mass, as here. A test of one length says little about another, and each line is only as good as the model at that $r_C$.
- **White noise.** With a cutoff $f_c$, the noise is weaker by $1 + (f/f_c)^2$ at a frequency $f$. X-rays need the noise to reach $10^{17}$ Hz and more, while guesses for a cutoff start at about $10^{10}$ Hz. So this limit, the only one here that reaches the first
  proposal, is also the easiest to escape. The search was fitted to white noise from 1 to 140 keV, and a cutoff in
  between changes the shape of the spectrum and not only its size, so the published number can't simply be scaled. The lab takes the whole range to be as faint as at 140 keV. This is a pointwise lower signal template, useful as a sensitivity estimate. But the observed confidence limit need not be ordered by pointwise signal strength: a stronger template can place more counts where the data fluctuate upwards and give a weaker observed limit. The finite-cutoff curve is illustrative, not a confidence exclusion or a guaranteed upper bound on a refitted limit. The published white-noise limit is unchanged; a fit to the actual spectrum (including background and response) would be needed to quote a finite-cutoff confidence limit. For heat the lab uses eq. 23 of [Carlesso, Ferialdi and Bassi 2018](https://arxiv.org/abs/1805.10100), with sound at 3 km/s.
- **No dissipation.** If the noise has a temperature of its own, bodies stop heating once they reach it. That weakens the limits from heat and from pushes, and hardly those from fringes ([Toroš and others 2017](https://arxiv.org/abs/1601.03672)).
- **LISA Pathfinder** counts all the noise it saw as collapse, so its limit is on the safe side. LIGO's, worked out the same way from its first runs, is weaker over the whole of this map, and so are those of
  [a mirror of 8 mg](https://arxiv.org/abs/2611.37853) and the pendulums it is compared with, although they listen at other frequencies.
- **The cantilever** here is its layered weight alone, without the magnet and the lever that carry it.

The grey floor is no limit but a wish: that a disc of graphene 10 µm in radius should not be in two places 10 µm apart for longer than 10 ms. Another choice of what has to be definite moves it by powers of ten.

## Checks

`node tests/js/demos/collapse.test.mjs` has these, and what it takes from papers is said there:

- $\Gamma$ for a ball agrees with the integral over $k$ to a part in $10^6$, from paths a ten-thousandth of $r_C$ apart to a hundred times it.
- The clusters' exponent agrees with the formula in that paper, which has other variables, to 2 parts in $10^5$.
- The force on a cube and the torque agree with their integrals over $k$.
- For the mirror of 8 mg the formula gives $`1.64\times10^{-7}`$ s⁻¹ where its paper has $`1.66\times10^{-7}`$.
- The cantilever's line has the dip to $`1.4\times10^{-10}`$ s⁻¹ near 140 nm, the bump beside it and the lowest point of $`1.2\times10^{-12}`$ s⁻¹ near 10 µm that its paper shows.

The step from the master equation to $\Gamma(\Delta)$ is [proved in Lean](proofs.md#a-collapse), for any body.

Apart from the tests, Schrödinger's equation with the noise in it was solved step by step for two packets that meet, 1,600 times each, and the average has the contrast of the formula to within the 2% that so many runs allow.
