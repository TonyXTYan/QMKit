# Units, errors and conventions

A formula takes plain numbers, in one convention, and believes them exactly. This page is about what stands around it: numbers that come in units, measurements that come with errors, and a book that puts its $2\pi$ somewhere else. None of it changes the formulas. What you have used so far works as it did.

```python
import math
import qmkit as qm

u, convert = qm.units, qm.units.convert
```

```js
import * as qm from "./qmkit.js";

const u = qm.units;
const { convert } = u;
```

```julia
import QMKit as qm

u = qm.Units
```

```wl
Needs["QMKit`"]
```

## Units

`units`

A unit system is a bundle of constants, made for one choice of what counts as 1. You pass its constants in, and results come out in its units.

| System | Set to 1 | Length, time, energy, mass |
|---|---|---|
| `NATURAL` | $\hbar$, $m$ | open: any length will do |
| `SI` | | m, s, J, kg |
| `EV_NM_FS` | | nm, fs, eV, eV fs²/nm² |
| `ATOMIC` | $\hbar$, $m_e$, $e$, $4\pi\varepsilon_0$ | Bohr radius, $\hbar/E_h$, hartree, electron mass |
| `LAB_ATOM` | | µm, ms, u µm²/ms², u, and temperatures in nK |
| `relativistic("MeV")` | $\hbar$, $c$, $k_B$ | $\hbar c/\text{MeV}$, $\hbar/\text{MeV}$, MeV, $\text{MeV}/c^2$ |
| `scaled(m, length)` | $\hbar$, $m$, $k_B$ | the length you give, $m\ell^2/\hbar$, $\hbar^2/m\ell^2$, $m$ |
| `recoil(m, k)` | $\hbar$, $k$, $E_r$, $k_B$ | $1/k$, $\hbar/E_r$, $E_r = \hbar^2k^2/2m$, $2m$ |

"Natural units" is not one system but a habit, and people mean different things by it. So each system says in `ones` what it has set to 1. In recoil units $\hbar = k = E_r = 1$ leaves no choice for the mass: it is ½, not 1.

`convert` takes a number, what kind of quantity it is, and the two sides. A side is a system, or a unit written out, such as `"nm"`, `"u um^2/ms^2"` or `"h kHz"`, where $h$ is Planck's constant.

```python
box = qm.wells.infinite(L=convert(1, "length", "nm", u.ATOMIC))    # an electron, where ħ = m_e = 1
convert(box.energy(1), "energy", u.ATOMIC, "eV")                   # 0.3760

rb = u.recoil(m=86.909, k=2 * math.pi / 0.780241, base=u.LAB_ATOM) # rubidium 87 and light of 780 nm
convert(1, "energy", rb, "h kHz")                                  # 3.771
convert(1, "time", rb, "us")                                       # 42.2
```

```js
const box = qm.wells.infinite({ L: convert(1, "length", "nm", u.ATOMIC) }); // an electron, where ħ = m_e = 1
convert(box.energy(1), "energy", u.ATOMIC, "eV");                           // 0.3760

const rb = u.recoil({ m: 86.909, k: 2 * Math.PI / 0.780241, base: u.LAB_ATOM }); // rubidium 87 and light of 780 nm
convert(1, "energy", rb, "h kHz");                                          // 3.771
convert(1, "time", rb, "us");                                               // 42.2
```

```julia
box = qm.Wells.infinite(L = u.convert(1, "length", "nm", u.ATOMIC))   # an electron, where ħ = m_e = 1
u.convert(qm.energy(box, 1), "energy", u.ATOMIC, "eV")                # 0.3760

rb = u.recoil(m = 86.909, k = 2π / 0.780241, base = u.LAB_ATOM)       # rubidium 87 and light of 780 nm
u.convert(1, "energy", rb, "h kHz")                                   # 3.771
u.convert(1, "time", rb, "us")                                        # 42.2
```

```wl
box = WellsInfinite[UnitsConvert[1, "length", "nm", UnitsAtomic]];    (* an electron, where hbar = m_e = 1 *)
UnitsConvert[box["energy", 1], "energy", UnitsAtomic, "eV"]           (* 0.3760 *)

rb = UnitsRecoil[86.909, 2 Pi/0.780241, UnitsLabAtom];                (* rubidium 87 and light of 780 nm *)
UnitsConvert[1, "energy", rb, "h kHz"]                                (* 3.771 *)
UnitsConvert[1, "time", rb, "us"]                                     (* 42.2 *)
```

### A run in $\hbar = m = 1$, in the laboratory

Most examples here leave `m` and `hbar` at 1. Such a run stands for every particle at once, and becomes one of them when you say what its mass is and what a length of 1 means. That is `scaled`. Take the packet of [Getting started](start.md#the-same-barrier-met-by-a-wave-packet), which ran for $t = 10$, and let it be a rubidium atom with lengths in micrometres:

```python
atom = u.scaled(m=86.909, length=1, base=u.LAB_ATOM)   # 1 is a micrometre
convert(10, "time", atom, "ms")                        # 13.68
convert(3, "velocity", atom, "mm/s")                   # 2.192
convert(6, "energy", atom, "k_B nK")                   # 33.49  the barrier's height, as a temperature
```

```js
const atom = u.scaled({ m: 86.909, length: 1, base: u.LAB_ATOM }); // 1 is a micrometre
convert(10, "time", atom, "ms");                       // 13.68
convert(3, "velocity", atom, "mm/s");                  // 2.192
convert(6, "energy", atom, "k_B nK");                  // 33.49  the barrier's height, as a temperature
```

```julia
atom = u.scaled(m = 86.909, length = 1, base = u.LAB_ATOM)   # 1 is a micrometre
u.convert(10, "time", atom, "ms")                      # 13.68
u.convert(3, "velocity", atom, "mm/s")                 # 2.192
u.convert(6, "energy", atom, "k_B nK")                 # 33.49  the barrier's height, as a temperature
```

```wl
atom = UnitsScaled[86.909, 1, UnitsLabAtom];           (* 1 is a micrometre *)
UnitsConvert[10, "time", atom, "ms"]                   (* 13.68 *)
UnitsConvert[3, "velocity", atom, "mm/s"]              (* 2.192 *)
UnitsConvert[6, "energy", atom, "k_B nK"]              (* 33.49  the barrier's height, as a temperature *)
```

`NATURAL` itself is refused by `convert`: with $\hbar = m = 1$ alone, a length of 1 has no size yet.

### Where $\hbar = c = 1$

With both set to 1, a length, a time, a mass and an energy are all powers of one unit, and a bare number no longer says which it is. That is why `convert` asks for the quantity. It also makes such a system a dictionary: name the same number as another quantity, and out comes its equivalent.

```python
MeV = u.relativistic("MeV")
convert(1, "length", MeV, "fm")                          # 197.327  that is ħc
convert(1 / 139.57, "length", MeV, "fm")                 # 1.4138  how far a pion of 139.57 MeV reaches
convert(1, "temperature", u.relativistic("eV"), "K")     # 11604.5  an electronvolt as a temperature
```

```js
const MeV = u.relativistic("MeV");
convert(1, "length", MeV, "fm");                         // 197.327  that is ħc
convert(1 / 139.57, "length", MeV, "fm");                // 1.4138  how far a pion of 139.57 MeV reaches
convert(1, "temperature", u.relativistic("eV"), "K");    // 11604.5  an electronvolt as a temperature
```

```julia
MeV = u.relativistic("MeV")
u.convert(1, "length", MeV, "fm")                        # 197.327  that is ħc
u.convert(1 / 139.57, "length", MeV, "fm")               # 1.4138  how far a pion of 139.57 MeV reaches
u.convert(1, "temperature", u.relativistic("eV"), "K")   # 11604.5  an electronvolt as a temperature
```

```wl
mev = UnitsRelativistic["MeV"];
N[UnitsConvert[1, "length", mev, "fm"]]                       (* 197.327  that is hbar c *)
N[UnitsConvert[1/139.57, "length", mev, "fm"]]                (* 1.4138  how far a pion of 139.57 MeV reaches *)
N[UnitsConvert[1, "temperature", UnitsRelativistic["eV"], "K"]]   (* 11604.5  an electronvolt as a temperature *)
```

Two things to know. No $2\pi$ is ever added: `"Hz"` is one per second, so an angular frequency stays one, and an energy in `"h kHz"` is $E/h$ where one in `"hbar kHz"` is $E/\hbar$. And charges, fields and magnetic moments are left out, because there "natural" splits once more, by where the $4\pi$ goes.

## Errors

`uncertainty`

You measured the height of a barrier and its width, each with an error. What is the error of the transmission? `propagate` takes any function, its inputs and their errors, and asks the function at a few places round about.

```python
T = lambda V0, a: qm.scatter.barrier(V0, a).T(1)

got = qm.uncertainty.propagate(T, [5, 2], [0.05, 0.01])
got["value"]                 # 3.124e-5
got["sigma"]                 # 3.02e-6
got["contributions"]         # [2.44e-6, 1.77e-6]  the height's error, and the width's
```

```js
const { propagate, covariance } = qm.uncertainty;
const T = (V0, a) => qm.scatter.barrier({ V0, a }).T(1);

const got = propagate(T, [5, 2], [0.05, 0.01]);
got.value;                   // 3.124e-5
got.sigma;                   // 3.02e-6
got.contributions;           // [2.44e-6, 1.77e-6]  the height's error, and the width's
```

```julia
propagate, covariance = qm.Uncertainty.propagate, qm.Uncertainty.covariance
T(V0, a) = qm.T(qm.Scatter.barrier(; V0, a), 1)

got = propagate(T, [5, 2], [0.05, 0.01])
got.value                    # 3.124e-5
got.sigma                    # 3.02e-6
got.contributions            # [2.44e-6, 1.77e-6]  the height's error, and the width's
```

```wl
t = ScatterBarrier[#1, #2]["T", 1] &;

got = UncertaintyPropagate[t, {5, 2}, {0.05, 0.01}];
got["value"]                 (* 3.124*^-5 *)
got["sigma"]                 (* 3.02*^-6 *)
got["contributions"]         (* {2.44*^-6, 1.77*^-6}  the height's error, and the width's *)
```

The usual rule stands behind this. Close to the measured values a function is nearly its tangent, so an error $\sigma_i$ of input $i$ changes the result by $`\sigma_i\,\partial f/\partial x_i`$, and independent errors add as squares:

```math
\sigma^2 = \sum_i \left(\frac{\partial f}{\partial x_i}\right)^2 \sigma_i^2
```

### When the tangent is not enough

Tunnelling falls off exponentially, and over a wide enough error an exponential is nothing like its tangent. Make both errors larger:

```python
line = qm.uncertainty.propagate(T, [5, 2], [0.2, 0.2], method="derivative")
[line["low"], line["high"]]  # [-5.43e-6, 6.79e-5]
line["linear"]               # False
line["nonlinearity"]         # 2.14

qm.uncertainty.propagate(T, [5, 2], [0.2, 0.2])["method"]    # "sampling"
```

```js
const line = propagate(T, [5, 2], [0.2, 0.2], { method: "derivative" });
[line.low, line.high];       // [-5.43e-6, 6.79e-5]
line.linear;                 // false
line.nonlinearity;           // 2.14

propagate(T, [5, 2], [0.2, 0.2]).method;                     // "sampling"
```

```julia
line = propagate(T, [5, 2], [0.2, 0.2]; method = :derivative)
[line.low, line.high]        # [-5.43e-6, 6.79e-5]
line.linear                  # false
line.nonlinearity            # 2.14

propagate(T, [5, 2], [0.2, 0.2]).method                      # :sampling
```

```wl
line = UncertaintyPropagate[t, {5, 2}, {0.2, 0.2}, "method" -> "derivative"];
{line["low"], line["high"]}  (* {-5.43*^-6, 6.79*^-5} *)
line["linear"]               (* False *)
line["nonlinearity"]         (* 2.14 *)

UncertaintyPropagate[t, {5, 2}, {0.2, 0.2}]["method"]        (* "sampling" *)
```

The derivatives alone would let a probability fall below zero. Left to itself, `propagate` notices and draws the inputs at random instead, 2000 times, from normal distributions of these widths. Now about two thirds of the results lie between $1.0\times10^{-5}$ and $1.0\times10^{-4}$, with $3.1\times10^{-5}$, the value at the measured inputs, far from the middle. So where `method` is `"sampling"`, quote `low` and `high`, not `value` ± `sigma`: a few lucky draws through a thin barrier make `sigma` large.

**How it decides.** `nonlinearity` is how far $f$ strays from its tangent over the errors, as a root mean square and as a share of `sigma`. If it is exact, neither `sigma` nor the mean of $f$ is off by more than that share, because the spread of a sum is never more than the sum of the spreads. Up to 0.1, the `tolerance`, the derivatives count as good enough. The number itself comes from five points along each direction of the errors and one point for each two directions together, which is exact as long as $f$ is of fourth order at most and mixes two inputs only as a product. Errors that [belong together](#errors-that-belong-together) mix the inputs themselves, so there it is exact up to second order and an estimate beyond.

**What it cannot see.** The function is asked at $1 + 8n + n(n-1)/2$ places for $n$ inputs. A resonance narrower than the errors, or a step, can fall between them. If you expect one, ask for `method="sampling"`.

**What it costs.** Sampling calls the function 2000 times. For a formula that is nothing, for a simulation it may be an hour: set `samples`, or stay with `method="derivative"` and look at `linear`. With 2000 samples `sigma` is known to 2 per cent at best, and `sigma_error` says how well.

**Every result** also has `mean`, and `covariance`, which for a function that gives a list is the matrix of all its numbers. If the function refuses a place within the errors, such as a barrier of negative height, the derivatives count as not good enough, and sampling passes the refusal on. A normal distribution was then the wrong description of that input. Often its logarithm is a better one.

### Errors that belong together

Two numbers from one fit, or from one ruler, are wrong together. Give their covariance matrix in place of the errors. `covariance` makes one from errors and correlations, and what a fit returns goes in as it is. Here the barrier was measured such that a height too large goes with a width too small, which hides most of the error:

```python
together = qm.uncertainty.covariance([0.05, 0.01], [[1, -0.9], [-0.9, 1]])
qm.uncertainty.propagate(T, [5, 2], together)["sigma"]       # 1.149e-6
```

```js
const together = covariance([0.05, 0.01], [[1, -0.9], [-0.9, 1]]);
propagate(T, [5, 2], together).sigma;                        // 1.149e-6
```

```julia
together = covariance([0.05, 0.01], [1 -0.9; -0.9 1])
propagate(T, [5, 2], together).sigma                         # 1.149e-6
```

```wl
together = UncertaintyCovariance[{0.05, 0.01}, {{1, -0.9}, {-0.9, 1}}];
UncertaintyPropagate[t, {5, 2}, together]["sigma"]           (* 1.149*^-6 *)
```

A change of units is a factor, so `convert` takes a `sigma` as it takes a value. The error here is that of a measurement. [The spread of a quantum state](../spec/conventions.md#6-spread) is another thing, though both are called $\sigma$.

## Conventions

`conventions`

The library keeps [one convention](../spec/conventions.md), so that its parts fit together. `conventions` translates to and from what a book has.

### One number for another

`convert` has the shape of the one for units: a value, what it describes, and the two conventions.

```python
translate = qm.conventions.convert
translate(2, "gaussian_width", "fwhm", "sigma")              # 0.8493  a detector's width, for free_gaussian
translate(3, "rabi", "half", "full")                         # 6  from H = ħΩσx, for qubit
translate(6.07, "decay", "linewidth", "lifetime")            # 0.02622  a line of 6.07 MHz, in µs
```

```js
const translate = qm.conventions.convert;
translate(2, "gaussian_width", "fwhm", "sigma");             // 0.8493  a detector's width, for freeGaussian
translate(3, "rabi", "half", "full");                        // 6  from H = ħΩσx, for qubit
translate(6.07, "decay", "linewidth", "lifetime");           // 0.02622  a line of 6.07 MHz, in µs
```

```julia
translate = qm.Conventions.convert
translate(2, "gaussian_width", "fwhm", "sigma")              # 0.8493  a detector's width, for free_gaussian
translate(3, "rabi", "half", "full")                         # 6  from H = ħΩσx, for Qubit
translate(6.07, "decay", "linewidth", "lifetime")            # 0.02622  a line of 6.07 MHz, in µs
```

```wl
N[ConventionsConvert[2, "gaussian_width", "fwhm", "sigma"]]  (* 0.8493  a detector's width, for PacketsFreeGaussian *)
ConventionsConvert[3, "rabi", "half", "full"]                (* 6  from H = hbar Omega sigma_x, for QubitRotate *)
ConventionsConvert[6.07, "decay", "linewidth", "lifetime"]   (* 0.02622  a line of 6.07 MHz, in microseconds *)
```

The first name of each quantity is the library's own.

| Quantity | Names |
|---|---|
| `gaussian_width` of $\lvert\psi\rvert^2$ | `sigma`, its standard deviation; `amplitude`, $b$ in $\psi \propto e^{-x^2/2b^2}$; `waist`, $w$ in $\psi \propto e^{-x^2/w^2}$; `fwhm`, the full width at half maximum of $\lvert\psi\rvert^2$; `exponent`, $\alpha$ in $\psi \propto e^{-\alpha x^2}$ |
| `size` | `width`; `half_width` |
| `frequency` | `angular`, $\omega$; `cycles`, $\nu = \omega/2\pi$; `period`, $2\pi/\omega$ |
| `rabi` | `full`, $\Omega$ in $H = \tfrac12\hbar\Omega\sigma_x$, so that $P = \sin^2(\Omega t/2)$; `half`, in $H = \hbar\Omega\sigma_x$, so that $P = \sin^2\Omega t$; `cycles`, full swings of $P$ per unit of time |
| `detuning` | `light_minus_atom`; `atom_minus_light` |
| `decay` | `population`, $\gamma$ in $e^{-\gamma t}$ for the chance; `amplitude`, the same for the amplitude; `lifetime`, $1/\gamma$; `half_life`; `linewidth`, $\gamma/2\pi$, the full width at half maximum of the line in cycles per unit of time |
| `lattice_depth` | `full`, $V$ in $V\sin^2 kx$; `cosine`, $U$ in $-U\cos 2kx$ |
| `measurement` of a place, or of any observable, all of whose record is seen | `jump`, $k$ in the jump $`\sqrt k\,\hat x`$, so that $\dot\rho = -\tfrac k2[\hat x, [\hat x, \rho]]$; `double_commutator`, $\kappa$ in $-\kappa[\hat x, [\hat x, \rho]]$; `record`, $\lambda$ in $`dR = x\,dt + dW/\sqrt\lambda`$; `noise`, the density $1/\lambda$ of that noise |

### Where the well is

Some books have the well at $0 < x < L$. Others have it about zero, with cosines and sines. Shifting $x$ is not enough: the second state then comes out as $-\sin$, where the book has $+\sin$, and every matrix element between neighbours changes its sign.

```python
well = qm.conventions.infinite_well(1, "centred")            # -½ < x < ½
well.psi(2, 0.25)                                            # 1.4142
qm.wells.infinite(1).psi(2, 0.75)                            # -1.4142  the same place, from the left wall
well.x_matrix(1, 2)                                          # 0.1801
qm.wells.infinite(1).x_matrix(1, 2)                          # -0.1801

shelf = qm.conventions.finite_well(10, 2, "centred", "bottom")   # 2 wide, with E = 0 at the bottom
shelf.energy(1)                                              # 0.8197
```

```js
const well = qm.conventions.infiniteWell({ size: 1, layout: "centred" }); // -½ < x < ½
well.psi(2, 0.25);                                           // 1.4142
qm.wells.infinite({ L: 1 }).psi(2, 0.75);                    // -1.4142  the same place, from the left wall
well.xMatrix(1, 2);                                          // 0.1801
qm.wells.infinite({ L: 1 }).xMatrix(1, 2);                   // -0.1801

const shelf = qm.conventions.finiteWell({ V0: 10, size: 2, layout: "centred", zero: "bottom" }); // 2 wide, with E = 0 at the bottom
shelf.energy(1);                                             // 0.8197
```

```julia
well = qm.Conventions.infinite_well(size = 1, layout = "centred")   # -½ < x < ½
qm.psi(well, 2, 0.25)                                        # 1.4142
qm.psi(qm.Wells.infinite(L = 1), 2, 0.75)                    # -1.4142  the same place, from the left wall
qm.x_matrix(well, 1, 2)                                      # 0.1801
qm.x_matrix(qm.Wells.infinite(L = 1), 1, 2)                  # -0.1801

shelf = qm.Conventions.finite_well(V0 = 10, size = 2, layout = "centred", zero = "bottom")   # 2 wide, with E = 0 at the bottom
qm.energy(shelf, 1)                                          # 0.8197
```

```wl
well = ConventionsInfiniteWell[1, "centred"];                (* -1/2 < x < 1/2 *)
well["psi", 2, 1/4]                                          (* Sqrt[2] *)
WellsInfinite[1]["psi", 2, 3/4]                              (* -Sqrt[2]  the same place, from the left wall *)
well["x_matrix", 1, 2]                                       (* 16/(9 Pi^2) *)
WellsInfinite[1]["x_matrix", 1, 2]                           (* -16/(9 Pi^2) *)

shelf = ConventionsFiniteWell[10, 2, "centred", "bottom"];   (* 2 wide, with E = 0 at the bottom *)
shelf["energy", 1]                                           (* 0.8197 *)
```

The layouts are `"from_zero"`, $0 < x < L$; `"centred"`, $-L/2 < x < L/2$; and `"half_width"`, $-a < x < a$, where the size you give is $a$.

### Where the $2\pi$ is

A transform is fixed by a factor $A$ in front and a scale $s$ in the exponent:

```math
\phi'(q) = A\int \psi(x)\,e^{-isqx}\,dx, \qquad \psi(x) = \frac{|s|}{2\pi A}\int \phi'(q)\,e^{+isqx}\,dq
```

| Name | $A$ | $s$ | The way back |
|---|---|---|---|
| `symmetric`, the library's | $1/\sqrt{2\pi}$ | 1 | $`\frac{1}{\sqrt{2\pi}}\int\phi\,e^{ikx}dk`$ |
| `one_sided` | 1 | 1 | $`\int\phi'\,e^{ikx}\frac{dk}{2\pi}`$ |
| `forward` | $1/2\pi$ | 1 | $`\int\phi'\,e^{ikx}dk`$ |
| `cycles` | 1 | $2\pi$ | $`\int\phi'\,e^{2\pi i\nu x}d\nu`$ |
| `momentum` | $1/\sqrt{2\pi\hbar}$ | $1/\hbar$ | $`\frac{1}{\sqrt{2\pi\hbar}}\int\phi'\,e^{ipx/\hbar}dp`$ |

`sign=1` puts $+i$ into the forward transform, and your own `factor` and `scale` make any other. `from_core` takes what the library gives, an axis $k$ and values $\phi$, and gives the book's axis and values; `to_core` goes back.

```python
packet = qm.packets.free_gaussian(sigma0=1, k0=2 * math.pi)  # one wave per unit of length
F = qm.conventions.fourier("cycles")
top = F.from_core(2 * math.pi, abs(packet.phi(2 * math.pi)))
top["q"]                                                     # 1
top["phi"]                                                   # 2.2390
```

```js
const packet = qm.packets.freeGaussian({ sigma0: 1, k0: 2 * Math.PI }); // one wave per unit of length
const F = qm.conventions.fourier({ name: "cycles" });
const top = F.fromCore(2 * Math.PI, packet.phi(2 * Math.PI).re);
top.q;                                                       // 1
top.phi;                                                     // 2.2390
```

```julia
packet = qm.Packets.free_gaussian(sigma0 = 1, k0 = 2π)       # one wave per unit of length
F = qm.Conventions.fourier(name = "cycles")
top = qm.from_core(F, 2π, abs(qm.phi(packet, 2π)))
top.q                                                        # 1
top.phi                                                      # 2.2390
```

```wl
packet = PacketsFreeGaussian[1, 0, 2 Pi];                    (* one wave per unit of length *)
f = ConventionsFourier["cycles"];
top = f["from_core", 2 Pi, packet["phi", 2 Pi]];
top["q"]                                                     (* 1 *)
N[top["phi"]]                                                (* 2.2390 *)
```

With another factor $\int|\phi'|^2dq$ is no longer 1. Multiply it by `weight`, $|s|/2\pi A^2$, and it is.

A book that writes $e^{+i\omega t}$ for a state of energy $\hbar\omega$, as engineers do, has the complex conjugate of everything here.
