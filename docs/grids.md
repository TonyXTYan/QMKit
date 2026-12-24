# Grids and transforms

A computer holds $\psi$ at $n$ points. This page derives what follows from that: which momenta exist, where the factors in a transform come from, and how to put a sharp wall on a coarse grid.

## A periodic grid

Take $n$ points a distance $dx = \ell/n$ apart, on a line of length $\ell$ whose ends are joined. The waves that fit are those that close on themselves, $e^{ik\ell} = 1$:

```math
k_m = m\,dk, \qquad dk = \frac{2\pi}{\ell}
```

There are only $n$ of them that the points can tell apart, because $k$ and $k + 2\pi/dx$ agree at every point. So the box sets the spacing in $k$, and the spacing in $x$ sets the reach in $k$:

```math
dk = \frac{2\pi}{\ell}, \qquad |k| \le \frac{\pi}{dx}
```

```python
import numpy as np
import qmkit as qm

grid = qm.Grid.periodic(n=512, length=80)
grid.dx, grid.dk                  # (0.15625, 0.07854)
grid.k[0], grid.k[256]            # (-20.106, 0.0)
grid.x[0], grid.x[-1]             # (-40.0, 39.84375)
```

```js
import * as qm from "./qmkit.js";

const grid = qm.Grid.periodic({ n: 512, length: 80 });
[grid.dx, grid.dk];               // [0.15625, 0.07854]
[grid.k[0], grid.k[256]];         // [-20.106, 0.0]
[grid.x[0], grid.x[511]];         // [-40.0, 39.84375]
```

```julia
import QMKit as qm

grid = qm.PeriodicGrid(n = 512, length = 80)
(grid.dx, grid.dk)                # (0.15625, 0.07854)
(grid.k[1], grid.k[257])          # (-20.106, 0.0)
(grid.x[1], grid.x[end])          # (-40.0, 39.84375)
```

```wl
Needs["QMKit`"]

grid = GridPeriodic[512, 80];
{grid["dx"], grid["dk"]}                   (* {0.15625, 0.07854} *)
grid["k"][[{1, 257}]]                      (* {-20.106, 0.0} *)
grid["x"][[{1, -1}]]                       (* {-40.0, 39.84375} *)
```

The last point is one step short of the far end, because the far end is the first point again.

**Choosing `n` and `length`.** The box has to hold everything the wave reaches in the time you simulate. The spacing has to resolve the fastest part of it: for a packet with mean $k_0$ and spread $\sigma_k$, keep $\pi/dx$ well above $|k_0| + 5\sigma_k$, and above $\sqrt{2m(E + V)}/\hbar$ where it falls into a well of depth $V$. A component past the end comes back in at the other side of the axis, as a wave that runs the wrong way.

**The axis has to be the transform's own.** It is tempting to write `linspace(-pi/dx, pi/dx, n)`. That has the right ends and the wrong spacing, too wide by $n/(n-1)$. With 100 points every momentum is 1% too large and every kinetic energy 2%, and nothing looks broken. `grid.k` cannot have that error.

## The transform and its measure

The convention is the symmetric one, with the minus sign on the way to $k$:

```math
\phi(k) = \frac{1}{\sqrt{2\pi}}\int \psi(x)\,e^{-ikx}\,dx, \qquad
\psi(x) = \frac{1}{\sqrt{2\pi}}\int \phi(k)\,e^{ikx}\,dk
```

On the grid the integral is a sum, $\phi_m = \frac{dx}{\sqrt{2\pi}}\sum_j \psi_j e^{-ik_m x_j}$. Square it, sum over $m$, and use $`\sum_m e^{ik_m(x_j - x_{j'})} = n\,\delta_{jj'}`$:

```math
\sum_m |\phi_m|^2\,dk = \frac{dx^2}{2\pi}\,n\,dk \sum_j|\psi_j|^2 = \sum_j |\psi_j|^2\,dx
\qquad\text{since}\qquad dx\,dk = \frac{2\pi}{n}
```

So the norm is the same on both sides, exactly and not only in the limit, provided each sum carries its own measure. `to_k` and `from_k` have the factors in them:

```python
packet = qm.packets.free_gaussian(sigma0=1, x0=-15, k0=3)
psi = packet.psi(grid.x)
phi = grid.to_k(psi)

np.sum(abs(psi)**2) * grid.dx              # 1.0000
np.sum(abs(phi)**2) * grid.dk              # 1.0000
np.max(abs(phi - packet.phi(grid.k))) < 1e-12   # True  it is the closed form, phase included
```

```js
const packet = qm.packets.freeGaussian({ sigma0: 1, x0: -15, k0: 3 });
const psi = packet.psi(grid.x);
const phi = grid.toK(psi);

const total = (z) => z.re.reduce((sum, re, i) => sum + re ** 2 + z.im[i] ** 2, 0);
total(psi) * grid.dx;                      // 1.0000
total(phi) * grid.dk;                      // 1.0000
```

```julia
packet = qm.Packets.free_gaussian(sigma0 = 1, x0 = -15, k0 = 3)
psi = qm.psi.(packet, grid.x)
phi = qm.to_k(grid, psi)

sum(abs2, psi) * grid.dx                   # 1.0000
sum(abs2, phi) * grid.dk                   # 1.0000
maximum(abs.(phi .- qm.phi.(packet, grid.k))) < 1e-12   # true  it is the closed form, phase included
```

```wl
packet = PacketsFreeGaussian[1, -15, 3];
psi = packet["psi", grid["x"]];
phi = grid["to_k", psi];

Total[Abs[psi]^2] grid["dx"]               (* 1.0000 *)
Total[Abs[phi]^2] grid["dk"]               (* 1.0000 *)
Max[Abs[phi - packet["phi", grid["k"]]]] < 10^-12    (* True  it is the closed form, phase included *)
```

Two more things a bare FFT leaves to you are done as well: `grid.k` runs upwards with 0 in the middle, and $\phi$ knows where the origin is, so a packet at $x_0$ has the phase $e^{-ikx_0}$.

For momentum $p = \hbar k$, the wavefunction is $\phi(p/\hbar)/\sqrt\hbar$.

## Means and spreads

`integrate`, `norm`, `normalize` and `overlap` are sums with $dx$. `moments` gives the norm, the mean and the standard deviation of $|\psi|^2$, and `moments_k` those of $|\phi|^2$. For the packet they are its $\sigma_0$ and $1/2\sigma_0$:

```python
in_x, in_k = grid.moments(psi), grid.moments_k(phi)
in_x["mean"], in_k["mean"]                 # (-15.0, 3.0)
in_x["sigma"] * in_k["sigma"]              # 0.5000  the least there is
```

```js
const [inX, inK] = [grid.moments(psi), grid.momentsK(phi)];
[inX.mean, inK.mean];                      // [-15.0, 3.0]
inX.sigma * inK.sigma;                     // 0.5000  the least there is
```

```julia
in_x, in_k = qm.moments(grid, psi), qm.moments_k(grid, phi)
(in_x.mean, in_k.mean)                     # (-15.0, 3.0)
in_x.sigma * in_k.sigma                    # 0.5000  the least there is
```

```wl
{inX, inK} = {grid["moments", psi], grid["moments_k", phi]};
{inX["mean"], inK["mean"]}                 (* {-15.0, 3.0} *)
inX["sigma"] inK["sigma"]                  (* 0.5000  the least there is *)
```

## Sharp walls on a coarse grid

A barrier from 0 to 0.5 has edges, and they rarely fall on grid points. If each point asks only whether it is inside, the barrier is wrong in width by up to a spacing, and a tunnelling chance depends on the width exponentially.

What matters is not the value at a point but the integral of $V$ times something smooth. So `coverage(a, b)` gives each point the weight that makes $`\sum_j c_j f(x_j)\,dx`$ equal to $`\int_a^b f\,dx`$. Start from weights $h_j$ that integrate the straight lines between the points exactly. On a curve they give too much by $\frac{1}{12}dx^2\int f''$, and taking a twelfth of the weights' second difference away removes that:

```math
c_j = h_j - \tfrac{1}{12}\left(h_{j-1} - 2h_j + h_{j+1}\right) = \tfrac{1}{12}\left(14h_j - h_{j-1} - h_{j+1}\right)
```

The weights overshoot 1 a little beside an edge, and that is right: it is what cancels the error.

```python
def through(V, grid):
    evolve = qm.evolve1d.split_step(grid, V, dt=0.005)
    psi = evolve.step(packet.psi(grid.x), 2000)
    return grid.integrate(abs(psi)**2 * (grid.x > 0.5))

inside = (grid.x >= 0) & (grid.x <= 0.5)
through(6.0 * inside, grid)                # 0.3184
through(6 * grid.coverage(0, 0.5), grid)   # 0.4409
```

```js
const through = (V) => {
  const out = qm.evolve1d.splitStep({ grid, V, dt: 0.005 }).step(psi, 2000);
  return grid.integrate(grid.x.map((x, i) => (x > 0.5 ? out.re[i] ** 2 + out.im[i] ** 2 : 0)));
};
through(grid.x.map((x) => (x >= 0 && x <= 0.5 ? 6 : 0)));   // 0.3184
through(grid.coverage(0, 0.5).map((c) => 6 * c));           // 0.4409
```

```julia
function through(V, grid)
    stepper = qm.Evolve1D.split_step(grid, V, 0.005)
    psi = qm.step(stepper, qm.psi.(packet, grid.x), 2000)
    return qm.integrate(grid, abs2.(psi) .* (grid.x .> 0.5))
end

inside = 0 .<= grid.x .<= 0.5
through(6.0 .* inside, grid)                    # 0.3184
through(6 .* qm.coverage(grid, 0, 0.5), grid)   # 0.4409
```

```wl
through[v_, grid_] := Module[{stepper = Evolve1DSplitStep[grid, v, 0.005], psi},
  psi = stepper["step", packet["psi", grid["x"]], 2000];
  grid["integrate", Abs[psi]^2 UnitStep[grid["x"] - 0.5]]]

inside = UnitStep[grid["x"]] UnitStep[0.5 - grid["x"]];
through[6 inside, grid]                    (* 0.3184 *)
through[6 grid["coverage", 0, 0.5], grid]  (* 0.4409 *)
```

The answer is 0.4427. The plain wall misses it by more than a quarter at a spacing at which `coverage` is off by less than half a per cent.

![Error of the transmitted share against the grid spacing, both axes logarithmic. With a plain wall the error falls slowly from 0.15 to 0.009. With coverage it falls from 0.01 to 0.0001.](figures/coverage.svg)

## A grid with walls

`Grid.dirichlet(n, x_min, x_max)` has hard walls at both ends, where $\psi = 0$. It stores the $n$ points between them, so $dx = (x_{max} - x_{min})/(n + 1)$. It is for eigenstates with `solve1d`, and has no transform.

## Two dimensions

`Grid2D` is the product of two periodic grids, `gx` and `gy`, with the measure $`dA = dx\,dy`$. `x` is the first axis: element `[i, j]` is the point $(x_i, y_j)$, in Julia and the Wolfram Language too, counted from 1, and in JavaScript and Rust it is element `i * ny + j` of a flat array.

```python
plane = qm.Grid2D.periodic(n=(128, 64), length=(32, 16))
psi2 = plane.product(qm.packets.free_gaussian(1, -4, 2).psi(plane.x),
                     qm.packets.free_gaussian(2).psi(plane.y))

psi2.shape                                 # (128, 64)
m = plane.moments(psi2)
m["mean_x"], m["sigma_x"], m["sigma_y"]    # (-4.0, 1.0, 1.999)
```

```js
const plane = qm.Grid2D.periodic({ n: [128, 64], length: [32, 16] });
const psi2 = plane.product(qm.packets.freeGaussian({ sigma0: 1, x0: -4, k0: 2 }).psi(plane.x),
                           qm.packets.freeGaussian({ sigma0: 2 }).psi(plane.y));

psi2.re.length;                            // 8192
const m = plane.moments(psi2);
[m.meanX, m.sigmaX, m.sigmaY];             // [-4.0, 1.0, 1.999]
```

```julia
plane = qm.Grid2D(n = (128, 64), length = (32, 16))
psi2 = qm.product(plane, qm.psi.(qm.Packets.free_gaussian(sigma0 = 1, x0 = -4, k0 = 2), plane.x),
                  qm.psi.(qm.Packets.free_gaussian(sigma0 = 2), plane.y))

size(psi2)                                 # (128, 64)
m = qm.moments(plane, psi2)
(m.mean_x, m.sigma_x, m.sigma_y)           # (-4.0, 1.0, 1.999)
```

```wl
plane = Grid2DPeriodic[{128, 64}, {32, 16}];
psi2 = plane["product", PacketsFreeGaussian[1, -4, 2]["psi", plane["x"]], PacketsFreeGaussian[2]["psi", plane["y"]]];

Dimensions[psi2]                           (* {128, 64} *)
m = plane["moments", psi2];
{m["mean_x"], m["sigma_x"], m["sigma_y"]}  (* {-4.0, 1.0, 1.999} *)
```

The last figure is 1.999 and not 2 because the packet's tails do not quite fit into 16 units. The moments are those of the wave on the grid, not of the one you had in mind.

`product` also makes walls: `plane.product(plane.gx.coverage(0, 1), 1 - plane.gy.coverage(-1, 1))` is a screen with a slit in it. [Evolving a wave](evolution.md#two-dimensions) sends a packet at two.
