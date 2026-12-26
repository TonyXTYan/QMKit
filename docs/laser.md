# Build a laser

In [the lab](https://tonyxtyan.github.io/QMKit/demo/laser/) a laser is put together from parts: a chip or a crystal that gives light, a lens, a filter, mirrors or a grating, and an amplifier. They have to be lined up, and the current, the temperature and a piezo tune the light. This page derives what the lab computes, says where each number comes from, and compares the result with lasers that people have built.

The physics is in [`demos/parts/laser.js`](../demos/parts/laser.js) and uses no part of the library. [`demos/laser.js`](../demos/laser.js) is the lab, and its pictures are in [`demos/parts/laser-view.js`](../demos/parts/laser-view.js).

## Threshold

Light goes round between two mirrors. On its way it is amplified, and some of it is lost or let out. A laser starts where the gain of a round trip makes good all of that. Beyond it the gain hardly rises any more: what is pumped in on top comes out as light.

For a chip of length $L$ whose ends reflect the shares $R_1$ and $R_2$ of the power, with an internal loss $\alpha_i$, the gain that lasing takes is

```math
g_\mathrm{th} = \alpha_i + \frac{1}{2L}\ln\frac{1}{R_1R_2}.
```

Quantum wells give a gain that grows with the logarithm of the current and falls off as a parabola on both sides of its best wavelength $\lambda_0$:

```math
g(I, \lambda) = g_0\ln\frac{I}{I_0} - b\,(\lambda - \lambda_0)^2 .
```

Hence the threshold is $`I_\mathrm{th} = I_0\,e^{(g_\mathrm{th} + b(\lambda - \lambda_0)^2)/g_0}`$. It grows by a factor $e$ for every 120 K at 780 nm and every 200 K for the gain chip. Above it the light that the chip makes is $`\eta\,\frac{h\nu}{e}(I - I_\mathrm{th})`$. Of that the ends let out $\alpha_m/(\alpha_m + \alpha_i)$, where $\alpha_m$ is the second part of $g_\mathrm{th}$, and they share it as

```math
\frac{P_2}{P_1} = \frac{(1 - R_2)\sqrt{R_1}}{(1 - R_1)\sqrt{R_2}} .
```

## One photon becomes two

The strip under the bench looks inside the gain, atom by atom. The pump lifts atoms. A lifted atom falls after a while and gives a photon that goes anywhere. If a photon of the right colour passes first, the atom may fall right then, and its photon has the same direction, frequency and phase. This is stimulated emission, and it is what the letters of *laser* say: light amplification by stimulated emission of radiation.

[`demos/parts/lasing.js`](../demos/parts/lasing.js) plays this by chance, with 72 atoms. A photon that passes near a lifted atom makes it fall with the probability $q$, and the front mirror lets out 60%. With $N$ lifted atoms of which a photon passes a share $c = 0.4$, a round trip multiplies the light by about $e^{2Ncq}$ and by $1 - 0.6$ at the mirror. $q$ is chosen so that twelve lifted atoms just make good the loss:

```math
2\cdot12\,c\,q = -\ln(1 - 0.6).
```

Nothing else about lasers is put in, and a threshold comes out. Below twelve the avalanches die. Above, the light grows until it empties the atoms as fast as they are lifted, and their number stays near twelve however hard they are pumped.

The strip shares one number with the laser on the bench, how many times above threshold it is, drawn as $`1 + 1.6\tanh\frac{r - 1}{1.6}`$ from threshold on, so that there are never too many photons to see. Everything else is scaled to be seen: a real crystal has $10^{14}$ lifted atoms or more, light crosses it in less than a tenth of a nanosecond, and a mirror lets out a few per cent. With so few atoms the light flickers far more than a real laser's. Atoms that take light away are left out: this is a laser of four levels, whose lower level is always empty. In a chip the atoms stand for pairs of an electron and a hole.

## A chip with a mirror outside

This is the heart of every ECDL, short for extended-cavity diode laser. Light leaves the chip, comes back from a grating or a mirror, and meets the light inside. Seen from inside the chip, its front end $r_2$ and what stands outside, $r_x$, are one mirror. Adding up all the ways to and fro between them gives

```math
r(\nu) = \frac{r_2 + r_x e^{i\theta}}{1 + r_2r_x e^{i\theta}},\qquad \theta = \frac{4\pi\nu L_x}{c},
```

with $L_x$ the way from the chip to the far end. So the gain that lasing takes goes up and down with the frequency, once every $c/2L_x$, and the phase of $r$ turns with it.

A mode is a frequency at which the light is in step with itself after a round trip:

```math
\frac{4\pi n L}{c}(\nu - \nu_0) + \arg r(\nu) - \alpha\,\bigl(g_\mathrm{th}(\nu) - g_\mathrm{ref}\bigr)L = 2\pi m .
```

The last term is Henry's: where lasing takes more gain there are more electrons in the chip, and they change its index. The lab goes through the frequencies near the grating's, finds all that fit, and takes the one that needs the least current. When something moves, that can be another one from one moment to the next. This is a mode hop.

How the frequency follows a push on the chip comes from the slope of the same equation. With $\tau = 2nL/c$, a push that would move a bare chip by $\delta$ moves the laser by $\delta/F$:

```math
F = 1 + \frac{1}{\tau}\left(\frac{d\arg r}{2\pi\,d\nu} + \frac{\alpha}{2\pi}\frac{d\ln|r|}{d\nu}\right).
```

For the ECDL that the lab starts with $F$ is 25. So its current moves it 25 times less than the bare diode, and so does its temperature.

## Which wavelength

**The grating** sends the first order straight back at Littrow's angle, $\lambda = 2d\sin\theta$. Any other wavelength comes back turned by $\delta\lambda/(d\cos\theta)$ and misses the chip. For a Gaussian beam of radius $w$ the light that finds its way back falls to $1/e$ at

```math
\Delta\lambda = \frac{\lambda\,d\cos\theta}{\pi w},
```

which is 89 pm, or 44 GHz, for 1,800 lines to the mm and a beam 1.1 mm in radius. **The filter** passes $0.9/(1 + (2\delta/\Delta)^2)$ of the light, with $\Delta$ its full width at half height.

**Temperature and current** move the chip's modes and the top of its gain. At 780 nm the modes go by $-30$ GHz a kelvin and the top of the gain by $-125$. A milliampere warms the chip by about a tenth of a kelvin.

**The piezo** changes $L_x$, and the mode of the outer cavity follows it until a neighbour does better. If the grating turns along with it in just the right way ("Grating turns with the piezo" under Advanced), it keeps up, and only the chip's own modes are left to cause a hop.

## Lining up

A mirror that is turned by an angle $\epsilon$ turns the light by $\alpha = 2\epsilon$. Of a Gaussian beam that comes back turned by $\alpha$, the share

```math
F_\mathrm{back} = e^{-(\pi w\alpha/\lambda)^2}
```

is still the same beam. That is why a wide beam is hard to line up, and why a cat's eye is so easy: there a lens focuses the light onto the mirror, and $w$ is 10 µm in place of 1.1 mm. Apart from this at most half of the light finds back into the chip, since its beam is not round. The lab has 50% for that, under Advanced.

## A crystal between two mirrors

A beam stays between two mirrors with the radii $R_1$ and $R_2$ at a distance $L$ only if

```math
0 < g_1g_2 < 1,\qquad g_i = 1 - \frac{L}{R_i}.
```

The lab multiplies the ray matrices of a round trip and takes the Gaussian beam that comes back as it was. In a crystal of length $l$ and index $n$ a ray goes as if it were only $l/n$ long. If a mirror is turned, the beam runs along the line through both centres of curvature, and leaves the middle of the pumped spot.

Atoms that are pumped give light at the rate that $\sigma$, their cross section, says, and an excited atom lasts for a time $\tau$. For a beam and a pumped spot that are both Gaussian, with radii $w$ and $w_p$, the pump power at threshold is

```math
P_\mathrm{th} = \left(\frac{ℒ}{2} + \alpha_0 l\right)\frac{h\nu_p\,\pi(w^2 + w_p^2)}{2\,\eta\,\sigma\tau},
```

where $ℒ$ is what a round trip loses and $\alpha_0$ what the crystal takes of its own light when nothing pumps it. In Nd:YAG and Ti:sapphire the lower level of the light empties by itself and $\alpha_0 = 0$: they are lasers of four levels. In Yb:YAG some atoms are always there, so part of the pump only clears the crystal. Such a laser is called quasi-three-level.

Above threshold the light takes the gain down. With $S$ the strength of the light at the middle against the one that halves the gain, and $a = (w/w_p)^2$, the gain of the pumped part goes as

```math
a\int_0^1\frac{u^a\,du}{1 + Su},
```

and what the crystal takes itself as $\ln(1 + S)/S$. The lab finds the $S$ at which gain and loss are equal. There is exactly one. The power out is the light inside times what the far mirror lets through. The pump slider says how much the crystal takes up, not how much falls on it.

## Switching on

Atoms and light answer each other. With $x$ the excitation and $s$ the light, both against what threshold needs, and $r$ how many times over threshold the pump is,

```math
\dot x = \frac{r - x - Gs}{\tau},\qquad \dot s = \frac{(G - 1)\,s}{\tau_c},\qquad G = 1 + k\,(x - 1),
```

where $\tau_c$ is how long light stays in the cavity and $G$ the gain against that at threshold. For a crystal $k$ is $1 + 2\alpha_0l/ℒ$: 1 for a laser of four levels, and 13 for the Yb:YAG laser of the presets, which has to clear itself first. For a chip it is $g_0/g_\mathrm{th}$. When the pump comes on, atoms pile up before there is light, then a spike of light takes too many of them, and so on. Small swings about the end have

```math
\omega^2 = \frac{k(r - 1)}{\tau\tau_c} - \gamma^2,\qquad \gamma = \frac{1 + k(r - 1)}{2\tau},
```

where $\gamma$ is how fast they fade. That is some 500 kHz for the Nd:YAG laser of the presets and 3 GHz for the bare diode. The graph "Just after switching on" solves the equations as they are, for a pump that comes on at once.

## A giant pulse

A Q-switch holds the light back while the pump goes on. The gain then goes far above threshold, up to what the crystal can store in the lifetime $\tau$ of its atoms. When the gate opens, the light takes it down in so short a time that the pump adds nothing. With the gain $G$ against that at threshold, the two equations above become

```math
\frac{ds}{dG} = -\frac{\tau}{k\tau_c}\,\frac{G - 1}{G},\qquad\text{so}\qquad s = \frac{\tau}{k\tau_c}\left(G_0 - G - \ln\frac{G_0}{G}\right).
```

The light is highest where $G = 1$, and gone at the one $G_1 < 1$ at which the bracket is 0 again. The energy of the pulse goes as $\ln(G_0/G_1)$. Between two pulses the crystal fills up again, and the lab looks for the gain that comes back to itself from pulse to pulse. The gate is taken to open at once and to close when the pulse is over, and the light not to leak while it is shut.

Opened ten times a second or a hundred, it gives the same pulse, since the crystal forgets what it was given longer than $\tau$ ago. Opened a million times a second it gives the power of the steady laser. For a known example, Degnan's laser with 90 times the gain that its losses need, this gives his 5.6 ns and 8.9 MW.

With the strongest pulses the lab gives the energy on a square centimetre of the far mirror. Coatings stand a few joules on that for pulses of nanoseconds.

## Modes in step

A mode locker takes less from strong light than from weak. In time that favours one short pulse that goes to and fro, and in frequency it makes thousands of modes swing in step. The lab follows Haus. In one round trip four small things happen to a pulse $a(t)$:

- The gain, which is not endlessly wide, takes from the edges of the spectrum: $`D_g\,\ddot a`$, with $D_g = \frac{ℒ}{2\Omega^2}$ for a gain whose half width at half height is $\Omega$. A filter adds its own part.
- Dispersion sweeps its colours apart: $`\frac{i}{2}D_2\,\ddot a`$, with the group delay dispersion $D_2$ of a round trip.
- The locker spares its top: $`\frac q2\,|a|^2a`$, with the top of $|a|^2$ set to 1.
- The crystal's index goes up with the intensity, by $n_2$ for each watt on a square metre, and turns the phase of its top by $\varphi$: $`-i\varphi\,|a|^2a`$, with

```math
\varphi = \frac{2\pi n_2}{\lambda}\,\frac{2l}{\pi w^2}\,\hat P .
```

The pulse $a = \mathrm{sech}(t/T)^{1 + i\beta}$ comes out of all this as it was if

```math
\left(D_g + \frac i2D_2\right)\frac{(1 + i\beta)(2 + i\beta)}{T^2} = \frac q2 - i\varphi .
```

Its energy is the steady laser's power times the round trip, so its highest power is $\hat P = E/2T$, and one search over $T$ gives the rest. It is $`1.763\,T`$ long at half its height.

- **A soliton:** where $D_2 < 0$ and the crystal's push is strong, $T = 2|D_2|/\varphi_1E$, with $\varphi_1 = \varphi/\hat P$. Less dispersion makes it shorter.
- **The gain's limit:** without dispersion or push, $T = 2\sqrt{D_g/q}$. That is what holds for Nd:YAG, with some 10 ps.
- **A long pulse with a sweep:** with positive dispersion $\beta$ is large.

The spectrum of such a pulse is $\bigl(\cosh(\pi\omega T) + \cosh(\pi\beta)\bigr)^{-1}$, up to a factor.

Two limits are marked. A pulse whose spectrum loses more at the edges of the gain than the locker gives it cannot keep weak light beside it down, which needs $D_g(1 - \beta^2) - \beta D_2 > 0$. And all four changes have to be small. Where $\varphi$ is more than 1 rad the lab gives no pulse: real ones are known to split up then, or need more than this model. The shortest pulses from Ti:sapphire, of two or three swings of the light, are beyond it for that reason. Whether the locker starts by itself, and whether it lets the laser fall into bunches of pulses, is left out.

## The comb

Pulses that leave every $1/f_r$ have a spectrum of lines at

```math
f_n = nf_r + f_0 .
```

$f_r$ is the spacing of the modes, which a photodiode counts. $f_0$ is there because the waves run ahead of the pulse in glass: the light swings $L(n_g - n)/\lambda$ times more on the way through a length $L$ than the pulse is late for, with $`n_g - n = -\lambda\,dn/d\lambda`$. What that comes to beyond whole swings, as a share of $f_r$, is $f_0$. The lab takes fused silica for the wedge. At 800 nm a push of 29 µm, passed twice, moves the comb once round. Where it starts with no glass is an accident of the cavity, which the lab sets to 0.3.

To see $f_0$ takes light that reaches from some frequency to twice that. Doubled in a crystal, line $n$ at the red end becomes $2nf_r + 2f_0$, line $2n$ at the blue end is $2nf_r + f_0$, and they beat at $f_0$. No laser here is wide enough by itself, so the light goes through a fibre that widens it. That fibre is not worked out: the lab lets through 60% of the light, as in one published comb, and says that the octave is there. The two lines at $f_0$ and $f_r - f_0$ cannot be told apart by one look: push the glass and see which way they go.

## How narrow

An excited atom adds a photon with a phase of its own now and then. Such chance alone gives the light a Lorentzian line, first worked out by Schawlow and Townes. For a chip it is

```math
\Delta\nu = \frac{R_\mathrm{sp}\,(1 + \alpha^2)}{4\pi S\,F^2},\qquad R_\mathrm{sp} = n_\mathrm{sp}\,v_g\,g_\mathrm{th},
```

with $S$ the number of photons in the chip, $`n_\mathrm{sp} = 2`$ and $\alpha = 4$ unless you change it. The factor $1/F^2$ is what an outer cavity buys: 7 MHz for the bare diode, 3 kHz with the grating, 200 Hz with the filter in a cavity 70 mm long. For a crystal with the cavity width $\Delta\nu_c = 1/2\pi\tau_c$ it is

```math
\Delta\nu = \frac{\pi h\nu\,\Delta\nu_c^2}{P}\,\frac{T}{ℒ}\,n_\mathrm{sp},
```

with $T = -\ln R$ for the far mirror. This is far below a hertz, and no such laser on a table comes near it.

What is seen is nearly always something else: noise in the current, and sound and vibration that change the length. Both come from the settings under Advanced, 100 nA and 2 pm as standard deviations, times how much the frequency moves with each. They smear the line into a Gaussian, and the two together make a Voigt profile. 2 pm was chosen so that the ECDL gets a line of about 130 kHz, as such lasers have. So the wide line is a choice, and how it changes with the parts is a result. The slow wandering of the temperature shows on the strip and is not in the width.

## Amplifiers

**A tapered chip** at 780 nm follows a curve through what Voigt and others measured. For a seed $P_s$

```math
P = P_\mathrm{max}\frac{P_s}{P_s + 0.667\,\mathrm{mW}},\qquad P_\mathrm{max} = 0.45\,\tfrac{\mathrm W}{\mathrm A}\,(I - 0.37\,\mathrm A),
```

and its gain falls off as a parabola and is gone 10 nm away. The last is a rough choice.

**An ytterbium fibre** is pumped at 976 nm in its cladding. If photons are neither lost nor made on the way, the gain of every wavelength depends only on the mean share $\bar x$ of excited ions, whatever goes on along the fibre:

```math
\ln G(\lambda) = \Gamma\rho L\,\bigl[(\sigma_e + \sigma_a)\,\bar x - \sigma_a\bigr].
```

Every photon that the pump and the seed leave in the fibre has to come out again, as amplified light or as light in all directions with the ions' lifetime. This one equation fixes $\bar x$. Light that the fibre makes by itself is counted too, over 1,000 to 1,142 nm, in both directions and both polarisations, at the mean $\bar x$. With a seed of a milliwatt it is a watt each way. With 50 mW it no longer matters.

Light of one pure frequency has another limit: from some power on, sound waves in the glass throw it back. The lab gives the usual estimate, $`21A/(g_BL_\mathrm{eff})`$ with $g_B = 5\times10^{-11}$ m/W. It is good to a factor of two at best.

## Light of half the wavelength

A crystal behind the laser makes one photon out of two. Its poling, its indices and how well the two colours keep step are those of [the lab on photon pairs](spdc.md), which runs the same crystal backwards. For a beam focused into its middle, Boyd and Kleinman found that a small share

```math
\eta = \frac{16\pi^2d^2LP}{\varepsilon_0c\,n_1n_2\lambda^3}\,h(\xi, \sigma),\qquad h = \frac1{4\xi}\left|\int_{-\xi}^{\xi}\frac{e^{i\sigma\tau}}{1 + i\tau}\,d\tau\right|^2
```

is doubled, with $\xi = L/2z_R$, the length over twice the Rayleigh length in the crystal, and $`\sigma = (2k_1 - k_2 + 2\pi/\Lambda)\,z_R`$. The divisor is the beam getting weaker on both sides of its focus and turning its phase on the way through. For a wide beam $h$ is $\xi$ times the usual $\sin^2x/x^2$. At best it is 1.068, at $\xi = 2.84$ and $\sigma = 0.57$. So a focused beam wants the crystal a little out of step, which moves the best temperature by a degree or two.

Strong light is used up on the way. Each part of a round beam then gives $\tanh^2$ of its own strength, as [the coupled equations](spdc.md#how-many-pairs) have it, and all of them together

```math
\eta' = 1 - \frac{2\tanh s}s + \frac{2\ln\cosh s}{s^2},\qquad s^2 = 2\eta.
```

For a beam that keeps its width through the crystal that is right. For one that is focused hard and doubled well it is an estimate. For a pulse the lab takes the mean of $\eta'$ over the pulse.

A short pulse has one more enemy. The doubled light is slower, so what the slices make arrives one after the other. If the lag over the whole crystal is $q$ times $T$, the energy is that of pulses in step times

```math
2\int_0^1(1 - u)\,G(qu)\,du,\qquad G(x) = \frac{3(x\coth x - 1)}{\sinh^2x},
```

where $G$ is what two pulses $\mathrm{sech}^2$ have in common $x$ apart. With a sweep of colour $G$ is summed instead. This too holds as long as little is used up.

Half of 780 nm lies outside the wavelengths at which these two crystals were measured, so the lab has no doubling for its diodes at 780 nm.

**How to read the crystal's figures.** The oven graph illustrates the matching predicted by one material model, not a calibration of a particular crystal. Its absolute temperature can differ from measured values by tens of degrees even within the stated index-fit range. The graph's shape and the best temperature are model results, not measured uncertainty bounds. The conversion estimate also assumes an ideal lossless crystal; at high strength it can disagree substantially with experiments. There is no calibrated threshold for the onset of this discrepancy in the lab. Neither the oven reading nor the converted power is a specification of real equipment.

## Against real lasers

These were not fitted, but for what the last column says.

| | in the lab | measured | |
|---|---|---|---|
| ECDL, 780 nm: a nm more of the piezo | $-23.6$ MHz | $-25$ MHz | Saliba and others |
| the same, without a hop | 9.1 GHz | 8 GHz | |
| the same, coated front | 9.3 GHz | 16 GHz | |
| Gain chip, 1080 nm: threshold | 50.5 mA | 50 mA | Shin and others; $I_0$ set for it |
| a mA more | $-66$ MHz | $-67$ MHz | heating set for it |
| a K more | $-5.3$ GHz | $-5.4$ GHz | |
| without a hop | 4.2 GHz | 7.8 GHz | |
| power at 195 mA | 94 mW | 83 mW, after a fibre | |
| Bare diode: threshold | 31 mA | 30 to 35 mA | data sheets; $I_0$ set for it |
| a mA more | $-3.0$ GHz | $-3$ GHz | heating set for it |
| DFB diode: a mA more | $-1.2$ GHz | $-1.2$ GHz | heating set for it |
| Tapered chip: 2 and 4 mW in | 280 and 320 mW | 280 and 320 mW | curve through both |
| Poled KTP, 17.25 mm, 1342 nm: doubled at best | 1.16% per watt | 1.13% per watt | Eismann and others |
| its best temperature | 62 °C | 33 °C | |
| Poled KTP, 20 mm, 35 W at 1064 nm, 135 µm, with their $d$ | 2.1 W | 0.8 W | Ehret and others |

Eismann and others worked out 1.53% for a strength $`d_{33}`$ of 16.9 pm/V, and with that number the lab gives 1.55%. It takes 14.6, as [the other lab](spdc.md#the-crystals) does. Temperatures are off as they are there, because the formulas for the indices differ by that much. At 35 W the crystal did worse than its formula. The paper suspects that it absorbs some of so strong light, which the lab leaves out.

Real lasers go further without a hop. A mode that runs already holds the gain a little in its favour, and the lab leaves that out.

## Where the numbers come from

| Part | Source |
|---|---|
| Diode, 780 nm: 0.25 mm, ends of 85% and 2% or 0.01%, modes and gain with temperature and current, grating | S. D. Saliba, M. Junker, L. D. Turner and R. E. Scholten, *Applied Optics* **48**, 6692 (2009). Threshold and slope: data sheets of Sanyo DL7140-201S and Thorlabs L785P090 |
| Gain chip, 1080 nm: 3 mm, 10% and under 0.001%, cavity, grating, tuning | D. K. Shin and others, [arXiv:1610.05877](https://arxiv.org/abs/1610.05877) |
| Filter and cat's eye | X. Baillard and others, [arXiv:physics/0605046](https://arxiv.org/abs/physics/0605046); M. Gilowski and others, [arXiv:0706.2277](https://arxiv.org/abs/0706.2277) |
| DFB diode | [arXiv:physics/0410256](https://arxiv.org/abs/physics/0410256) |
| Tapered chip | D. Voigt and others, [arXiv:physics/0004043](https://arxiv.org/abs/physics/0004043); slope from [arXiv:2012.13737](https://arxiv.org/abs/2012.13737) |
| Ytterbium in glass: cross sections, 0.84 ms | J. R. Marciante and J. D. Zuegel, *Applied Optics* **45**, 6798 (2006). Fibre of 10 µm in 125 µm that takes 6.5 dB/m: [arXiv:2105.06699](https://arxiv.org/abs/2105.06699) |
| Yb:YAG: $2.3\times10^{-20}$ cm², 951 µs, 1.87/cm, 9.7 nm | J. Dong and P. Deng, *J. Phys. Chem. Solids* **64**, 1163 (2003), with 10% ytterbium and some chromium |
| Nd:YAG: $2.8\times10^{-19}$ cm², 0.6 nm, 0.3%/cm; 228 µs | data sheet of Castech; J. Dong and others, *Phys. Status Solidi A* **202**, 2565 (2005) |
| $n_2$ of sapphire: $3\times10^{-16}$ cm²/W | S. Yefet and A. Pe'er, [arXiv:1501.01158](https://arxiv.org/abs/1501.01158) |
| Ti:sapphire comb: 120 MHz, fibre with an octave, 60% through | [arXiv:1807.08683](https://arxiv.org/abs/1807.08683) |
| Doubling a focused beam | G. D. Boyd and D. A. Kleinman, *J. Appl. Phys.* **39**, 3597 (1968), as written in U. Eismann and others, [arXiv:1103.5841](https://arxiv.org/abs/1103.5841), and K. Ehret and others, [arXiv:0905.4159](https://arxiv.org/abs/0905.4159) |
| Q-switched lasers | J. J. Degnan, *IEEE J. Quantum Electron.* **25**, 214 (1989) |
| Fused silica | I. H. Malitson, *J. Opt. Soc. Am.* **55**, 1205 (1965) |
| Ti:sapphire: $3.0\times10^{-19}$ cm², 3.2 µs; 796 nm, 222 nm wide | *Lincoln Laboratory Journal* **3**, no. 3 (1990); H. Burton and others, *Optics Express* **25**, 6954 (2017) |

These are usual values or our choice, with no single source: $\alpha = 4$, $`n_\mathrm{sp} = 2`$, the 120 and 200 K, 90% for the filter's best, 50% for the light that finds back, $g_0$ and $\alpha_i$ of the diodes, how many photons an electron makes, the noise, $g_B$, $n_2 = 6\times10^{-16}$ cm²/W for YAG, the 2% that the locker spares a pulse, and the 95% of pumped atoms that end up in the upper level. The mean lifetime of an electron in a chip is taken as 2 ns.

## What is left out

- **Two modes at once in a chip**, and the pull that a running mode has on the gain. What the lab gives for the other modes is only light by chance.
- **Holes in the gain.** In a crystal the standing wave leaves gain unused in its dark places, so real ones run in several modes without a filter. The lab works out one and says how many could.
- **Heat** in a crystal, which bends light as a lens does and limits real ones.
- **Noise that an amplifier adds.** The line is given as that of the laser before it. [Amplify light](laser-amplifier.md) is about that noise.
- **How round the beam is.** Beams of chips are treated as round and as well-shaped as the couplings above say.
- **Thickness of the filter and the lens**, and that a grating's beam moves sideways as it turns.
- **What strong light does to a doubling crystal.** It heats it, and at some point cracks it. The lab shows how bright the brightest place is. That a laser runs in several modes at once, which helps the doubling, is left out too.
- **Pulses in an amplifier.** It is worked out for steady light, and so is the strip of atoms, but for the gate of the Q-switch. Scaling an input pulse by this average gain is an illustration, not a calculation of the amplified temporal envelope, peak power, spectrum or phase. The separate [amplifier lab](laser-amplifier.md) shows finite stored energy and fluctuations in a different model.

## What is checked

[In Lean](proofs.md#a-laser-made-of-parts): what a giant pulse leaves, the pulse that comes back to itself, the mirror made of two, $1/F$, the turned beam, the stability of two mirrors and the beam that returns, that a crystal and a fibre settle in exactly one way, the threshold, and the swings after switching on. [SymPy](../tests/symbolic/laser.py) derives the formulas again and compares them with what the lab gives, and [the Wolfram Language](../tests/symbolic/laser.wls) finds them by other routes. [The lab's tests](../tests/js/demos/laser.test.mjs) hold the strip of atoms against what a laser does below and above threshold. They hold the rest against the published lasers above, and its search for modes against a finer one. The width of the line by chance is taken from the literature. For the crystal Lean has [the integral and the round beam](proofs.md#photon-pairs-from-a-crystal), [SymPy](../tests/symbolic/laser-doubling.py) derives the formulas and sums the slices one by one, the same Wolfram file has them too, and [its own tests](../tests/js/demos/laser-doubling.test.mjs) have the published crystals.

## Use it elsewhere

```js
import { chipLaser } from "./demos/parts/laser.js";

const it = chipLaser({
  gain: "diode", current: 0.08, temp: 25, lens: true, end: "grating", filter: false,
  reflect: 0.2, tilt: 0, length: 0.015, piezo: 0, tune: 780.241, beam: 1.1e-3, couple: 0.5, lines: 1.8e6,
});
it.lambda;        // 7.803e-7 m
it.threshold;     // 0.0183 A
it.moves.current; // Hz for an ampere
```

The bench itself goes into any page or slide like every other lab: see [In your own page or slides](embed.md).
