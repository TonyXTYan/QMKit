# Getting started

Pick a language, then solve the same problem twice: a barrier in closed form, and a wave packet that runs into it. The two answers differ a little, and the reason is physics.

## Install

### Python

Python 3.10 or later. NumPy is the only dependency, and pip fetches it.

```sh
pip install "qmkit @ git+https://github.com/TonyXTYan/QMKit#subdirectory=python"
```

### JavaScript

There is nothing to install. [`js/qmkit.js`](../js/qmkit.js) is one ES module without dependencies, 220 kB or 63 kB compressed. Copy it beside your page and import it:

```js
import * as qm from "./qmkit.js";
```

Without modules, load the plain script [`dist/qmkit.js`](../dist/qmkit.js) and use `window.QMKit`.

### Rust

The crate is `qmkit-core`. It needs `rustfft` and Rust 1.85 or later.

```toml
[dependencies]
qmkit-core = { git = "https://github.com/TonyXTYan/QMKit" }
```

### Julia

Julia 1.10 or later. `FFTW` and `SpecialFunctions` come with it.

```julia
using Pkg
Pkg.add(url = "https://github.com/TonyXTYan/QMKit", subdir = "julia")
```

### Wolfram Language

A paclet without dependencies, for Mathematica or the Wolfram Engine. It has been tested on version 15.0.1. Clone the repository:

```sh
git clone https://github.com/TonyXTYan/QMKit
```

Then load the paclet from where you put it, once in each session:

```wl
PacletDirectoryLoad["QMKit/wolfram"];   (* where you cloned it to *)
Needs["QMKit`"]
```

QMKit does not need Wolfram for anything else. The paclet is an extra, and [its page](../wolfram/README.md#no-result-rests-on-wolfram-alone) says how its results are checked without it.

### More than one track

The Rust core also runs behind the Python and JavaScript names, as a second Python module and as WebAssembly. [Implementations](tracks.md) has both.

## A barrier, in closed form

A particle of energy $E$ meets a barrier of height $V_0 > E$ and width $a$. Under the barrier the wave does not travel, it falls off as $e^{-\beta x}$ with $\beta = \sqrt{2m(V_0 - E)}/\hbar$, and what is left at the far side goes on:

```math
T = \left[1 + \frac{V_0^2 \sinh^2 \beta a}{4E(V_0 - E)}\right]^{-1}
```

This formula is [proved in Lean](proofs.md#steps-barriers-and-wells).

```python
import qmkit as qm

barrier = qm.scatter.barrier(V0=6, a=0.5)
barrier.T(4.5)        # 0.4393
barrier.R(4.5)        # 0.5607
```

```js
import * as qm from "./qmkit.js";

const barrier = qm.scatter.barrier({ V0: 6, a: 0.5 });
barrier.T(4.5);       // 0.4393
barrier.R(4.5);       // 0.5607
```

```julia
import QMKit as qm

barrier = qm.Scatter.barrier(V0 = 6, a = 0.5)
qm.T(barrier, 4.5)    # 0.4393
qm.R(barrier, 4.5)    # 0.5607
```

```wl
Needs["QMKit`"]

barrier = ScatterBarrier[6, 1/2];
barrier["T", 4.5]     (* 0.4393 *)
barrier["R", 4.5]     (* 0.5607 *)
```

Units here are $\hbar = m = 1$, so a wavenumber $k = 3$ has the energy $k^2/2 = 4.5$.

## The same barrier, met by a wave packet

Now solve the time-dependent equation. Put a packet with $k_0 = 3$ to the left of the barrier, let it run for 10 units of time, and count what is on the right.

```python
grid = qm.Grid.periodic(n=1024, length=80)
packet = qm.packets.free_gaussian(sigma0=1, x0=-15, k0=3)
V = 6 * grid.coverage(0, 0.5)                         # the barrier, sampled on the grid

evolve = qm.evolve1d.split_step(grid, V, dt=0.005)
psi = evolve.step(packet.psi(grid.x), steps=2000)     # t = 10

grid.norm(psi)                                        # 1.0000
grid.integrate(abs(psi)**2 * (grid.x > 0.5))          # 0.4424
```

```js
const grid = qm.Grid.periodic({ n: 1024, length: 80 });
const packet = qm.packets.freeGaussian({ sigma0: 1, x0: -15, k0: 3 });
const V = grid.coverage(0, 0.5).map((c) => 6 * c);    // the barrier, sampled on the grid

const evolve = qm.evolve1d.splitStep({ grid, V, dt: 0.005 });
const psi = evolve.step(packet.psi(grid.x), 2000);    // t = 10

grid.norm(psi);                                       // 1.0000
const right = grid.x.map((x, i) => (x > 0.5 ? psi.re[i] ** 2 + psi.im[i] ** 2 : 0));
grid.integrate(right);                                // 0.4424
```

```julia
grid = qm.PeriodicGrid(n = 1024, length = 80)
packet = qm.Packets.free_gaussian(sigma0 = 1, x0 = -15, k0 = 3)
V = 6 .* qm.coverage(grid, 0, 0.5)                    # the barrier, sampled on the grid

stepper = qm.Evolve1D.split_step(grid, V, 0.005)
psi = qm.step(stepper, qm.psi.(packet, grid.x), 2000) # t = 10

qm.norm(grid, psi)                                    # 1.0000
qm.integrate(grid, abs2.(psi) .* (grid.x .> 0.5))     # 0.4424
```

```wl
grid = GridPeriodic[1024, 80];
packet = PacketsFreeGaussian[1, -15, 3];
v = 6 grid["coverage", 0, 0.5];                            (* the barrier, sampled on the grid *)

stepper = Evolve1DSplitStep[grid, v, 0.005];
psi = stepper["step", packet["psi", grid["x"]], 2000];     (* t = 10 *)

grid["norm", psi]                                          (* 1.0000 *)
grid["integrate", Abs[psi]^2 UnitStep[grid["x"] - 0.5]]    (* 0.4424 *)
```

![The packet before, during and after it meets the barrier. Before, one hump of width 1 at x = -15. During, ripples to the left of the barrier. After, two humps that move apart.](figures/packet.svg)

## Why the two differ

The closed form is for one energy. A packet of width $\sigma_0$ holds a spread of wavenumbers $\sigma_k = 1/2\sigma_0$, here $3 \pm 0.5$, and each passes with its own $T$. So the packet's chance is an average over its own momenta, which `packet.phi` gives:

```math
P = \int_0^\infty |\phi(k)|^2 \, T\!\left(\frac{\hbar^2k^2}{2m}\right) dk
```

```python
import numpy as np

k = np.linspace(0.001, 8, 4000)
weight = abs(packet.phi(k))**2 * (k[1] - k[0])
sum(w * barrier.T(q**2 / 2) for w, q in zip(weight, k))    # 0.4430
```

```js
let sum = 0;
for (let k = 0.001; k < 8; k += 0.002) {
  const { re, im } = packet.phi(k);
  sum += (re * re + im * im) * barrier.T((k * k) / 2) * 0.002;
}
sum;                                                       // 0.4430
```

```julia
k = range(0.001, 8, 4000)
sum(q -> abs2(qm.phi(packet, q)) * qm.T(barrier, q^2 / 2), k) * step(k)    # 0.4430
```

```wl
NIntegrate[Abs[packet["phi", k]]^2 barrier["T", k^2/2], {k, 0, 8}]    (* 0.4430 *)
```

That is the simulation's answer to about one part in a thousand. The rest is the grid: with 4096 points and a step of 0.001 it gives 0.4427, and at $t = 10$ the slowest part of the packet has not arrived yet.

This is a good habit for any simulation: find the limit in which you know the answer, and look there first.

## Units

Nothing in QMKit has a unit. You choose them by what you pass in, and `qm.units` holds the constants for the usual choices. For electrons, electronvolts, nanometres and femtoseconds are handy:

```python
u = qm.units.EV_NM_FS
box = qm.wells.infinite(L=1.0, m=u.m_e, hbar=u.hbar)       # an electron in a 1 nm box
box.energy(1)                                              # 0.3760  eV

tip = qm.scatter.barrier(V0=5, a=0.5, m=u.m_e, hbar=u.hbar)
closer = qm.scatter.barrier(V0=5, a=0.4, m=u.m_e, hbar=u.hbar)
closer.T(1) / tip.T(1)                                     # 7.76
```

```js
const u = qm.units.EV_NM_FS;
const box = qm.wells.infinite({ L: 1.0, m: u.mE, hbar: u.hbar });   // an electron in a 1 nm box
box.energy(1);                                             // 0.3760  eV

const tip = qm.scatter.barrier({ V0: 5, a: 0.5, m: u.mE, hbar: u.hbar });
const closer = qm.scatter.barrier({ V0: 5, a: 0.4, m: u.mE, hbar: u.hbar });
closer.T(1) / tip.T(1);                                    // 7.76
```

```julia
u = qm.Units.EV_NM_FS
box = qm.Wells.infinite(L = 1, m = u.m_e, hbar = u.hbar)   # an electron in a 1 nm box
qm.energy(box, 1)                                          # 0.3760  eV

tip = qm.Scatter.barrier(V0 = 5, a = 0.5, m = u.m_e, hbar = u.hbar)
closer = qm.Scatter.barrier(V0 = 5, a = 0.4, m = u.m_e, hbar = u.hbar)
qm.T(closer, 1) / qm.T(tip, 1)                             # 7.76
```

```wl
u = UnitsEVNMFS;
box = WellsInfinite[1, u["m_e"], u["hbar"]];               (* an electron in a 1 nm box *)
box["energy", 1]                                           (* 0.3760  eV *)

tip = ScatterBarrier[5, 0.5, u["m_e"], u["hbar"]];
closer = ScatterBarrier[5, 0.4, u["m_e"], u["hbar"]];
closer["T", 1]/tip["T", 1]                                 (* 7.76 *)
```

The last line is why a tunnelling microscope sees atoms: a gap that shrinks by 0.1 nm, less than half an atom, lets nearly eight times the current through.

There are more systems, for cold atoms and for $\hbar = c = 1$ among others, and a converter: see [Units, errors and conventions](units.md).

## From Python to JavaScript

One rule covers nearly everything.

| | Python | JavaScript |
|---|---|---|
| Names | `mean_energy`, `split_step` | `meanEnergy`, `splitStep` |
| Making something | `wells.infinite(L=1, m=1)` | `wells.infinite({ L: 1, m: 1 })` |
| Asking it | `well.psi(2, x)` | `well.psi(2, x)` |
| Real arrays | NumPy arrays | `Float64Array` |
| Complex numbers | `complex` | `{ re, im }` |
| Complex arrays | NumPy arrays | `{ re: Float64Array, im: Float64Array }` |
| 2D arrays | shape `(nx, ny)` | flat, element `i * ny + j` |
| Wrong input | `ValueError` | `RangeError` |

A few modules take their first argument by position in both languages, such as `slits.joint(x, …)`. The [API](../spec/api.md#naming) names them.

## From Python to Julia and the Wolfram Language

| | Python | Julia | Wolfram Language |
|---|---|---|---|
| A module's function | `bell.chsh(E)` | `Bell.chsh(E)` | `BellChsh[e]` |
| Making something | `wells.infinite(L=1)` | `Wells.infinite(L = 1)` | `WellsInfinite[1]` |
| Asking it | `well.energy(2)` | `energy(well, 2)` | `well["energy", 2]` |
| A setting by name | `hbar=2` | `hbar = 2` | `"hbar" -> 2` |
| Many places at once | `well.psi(2, x)` | `psi.(well, 2, x)` | `well["psi", 2, x]` |
| The first of a list | `x[0]` | `x[1]` | `x[[1]]` |
| Wrong input | `ValueError` | `ArgumentError` | a message and a `Failure` |

Two things are only there. In Julia the closed forms follow the type of the numbers they are given, so `BigFloat` in gives `BigFloat` out. In the Wolfram Language exact input gives an exact answer, and a symbol gives a formula. [Julia](../julia/README.md) and [Wolfram Language](../wolfram/README.md) have pages of their own.

## In a notebook

Functions take and return plain arrays, so plotting is ordinary Matplotlib, Plots.jl or `ListLinePlot`:

```python
import matplotlib.pyplot as plt

plt.plot(grid.x, abs(psi)**2)
plt.plot(grid.x, V / 40)
plt.xlabel("x")
```

```julia
using Plots

plot(grid.x, abs2.(psi), xlabel = "x")
plot!(grid.x, V ./ 40)
```

```wl
ListLinePlot[{Transpose[{grid["x"], Abs[psi]^2}], Transpose[{grid["x"], v/40}]}, PlotRange -> All, AxesLabel -> {"x"}]
```

A demo runs in a notebook as a frame. It needs the network, and nothing else:

```python
from IPython.display import IFrame

IFrame("https://tonyxtyan.github.io/QMKit/embed/tunnelling/?height=8", width="100%", height=420)
```

## In a page

This is a whole page. Save it next to `qmkit.js` and serve the folder, for example with `python3 -m http.server`, because browsers do not load modules from a file.

```html
<!DOCTYPE html>
<meta charset="utf-8">
<title>A packet and a barrier</title>
<canvas width="800" height="240"></canvas>
<script type="module">
  import * as qm from "./qmkit.js";

  const grid = qm.Grid.periodic({ n: 512, length: 80 });
  const V = grid.coverage(0, 0.5).map((c) => 6 * c);
  const evolve = qm.evolve1d.splitStep({ grid, V, dt: 0.01 });
  let psi = qm.packets.freeGaussian({ sigma0: 1, x0: -15, k0: 3 }).psi(grid.x);

  const c = document.querySelector("canvas").getContext("2d");
  function frame() {
    psi = evolve.step(psi, 5);
    c.clearRect(0, 0, 800, 240);
    c.beginPath();
    grid.x.forEach((x, i) => c.lineTo(400 + 10 * x, 230 - 500 * (psi.re[i] ** 2 + psi.im[i] ** 2)));
    c.moveTo(400, 230);
    c.lineTo(400, 0);
    c.stroke();
    requestAnimationFrame(frame);
  }
  frame();
</script>
```

The finished demos need less than that. With [`dist/qmkit-demos.js`](../dist/qmkit-demos.js) loaded, one line puts a demo into any element that has a size:

```js live
QMKitDemos.mount(element, "tunnelling", { params: { height: 8 }, caption: true });
```

[In your own page or slides](embed.md) starts from there: a frame, a page run by your code, a slide or a still, each ready to copy.
