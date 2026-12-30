# QMKit API: 1D teaching toolkit, 2D eigenstates and evolution, small systems, and the physics of the labs

This is the contract that every implementation meets: the 1D teaching toolkit, one particle on a 2D grid (`Grid2D`, `solve2d`, and `evolve2d` with a
vector potential), and the physics behind the labs (`phase_space`, `hydrogen`, `qubit`, `bell`, `eraser`, `ghost`, `paths`, `hom`,
`frames`, `lattice`, `grover`, `shor`, `ions`, `zeno`, `hbt`, `spin`, `condensate`, `fermi`, `teleport`, `bragg` and `cooling`), and small systems held in a matrix
(`matrix`, `levels`, `perturb`, `density`, `lindblad`, `feedback`, `fock`, `cavity` and `hubbard`), a flat quantum fluid (`fluid`), and a free field (`field`). Around the formulas stand `units`, `uncertainty` and `conventions`. N-D grids, `System`, `Hamiltonian` and
Bragg potentials on a grid are step 2 of [`docs/notes/design.md`](../docs/notes/design.md) and are not built yet.

Every implementation (Python `qmkit`, JavaScript `qmkit.js`, Rust through `qmkit_rs` and the wasm build, the Julia package `QMKit`, and the
Wolfram Language paclet)
exposes the names below and must reproduce [`oracle/oracle.csv`](../oracle/oracle.csv). Conventions (units, grids,
transforms, geometries) are in [`conventions.md`](conventions.md).

## Naming

One name per concept, spelled in each language's style: `snake_case` in Python and Rust, `camelCase` in
JavaScript. So `mean_energy` in Python is `meanEnergy` in JavaScript. Module paths are the same everywhere:
`qm.wells.infinite(...)` in both. Keyword arguments in Python become one options object in JavaScript:
`qm.wells.infinite(L=1, m=1)` is `qm.wells.infinite({ L: 1, m: 1 })`. The `qubit` functions take the state first and then one
options object, `rotate(v, { omega, delta, phase, t })`; the angles and the visibility of the `bell` functions stay positional,
and so do `x`, `y`, planes and objects in `eraser` and `ghost`: `slits.joint(x, { theta, phase, coherence })`, but `visibility(theta, coherence)`. In `paths`, `hom` and
`lattice`, places, delays, overlaps, wavenumbers, bands, forces, grids, counts and states are positional, and the rest is an options object. So are
distances in `hbt`, temperatures, flights and `polylog` in `condensate`, energies, temperatures, flights and `integral` in `fermi`, arrows, answers and qualities in `teleport`, the `j` and `s` of `spin.kernel`, the `j` of `spin.matrices`, and
states; `spin`'s other functions take an options object, and so does what follows `x, y` in `column`. The methods of a `bragg` pulse take places and times by position. What `matrix`,
`levels`, `perturb`, `density`, `lindblad`, `fock` and `hubbard` do is under [Small systems](#small-systems).

In Julia the names are Python's, a module has a capital (`qm.Wells`), and a member is a function that takes the object first:
`well.count` stays a field, and `well.energy(1)` is `qm.energy(well, 1)`. What a function works on goes by position, in the order it has here, and settings with a default are keyword arguments,
as is all that a constructor such as `Wells.infinite` or `Scatter.barrier` takes.
[`julia/README.md`](../julia/README.md) has the whole list.

In the Wolfram Language a module and a function make one symbol, `BellCorrelation[a, b]`, and what belongs to an object keeps its name here as a
string: `WellsInfinite[1]["mean_x", 1]`. Settings go in the order they have here, or by name: `WellsInfinite[1, "hbar" -> 2]`.
[`wolfram/README.md`](../wolfram/README.md) has the whole list.

Every physics constructor takes `m` and `hbar`, both defaulting to 1. Nothing reads a global unit system: pass
`m=u.m_e, hbar=u.hbar` from one of the unit systems.

## Complex values

* Python: Python `complex` for scalars, NumPy `complex128` arrays.
* Julia: `Complex`, and arrays of it.
* JavaScript: scalars are `{ re, im }`; arrays are `{ re: Float64Array, im: Float64Array }`. Every function that
  takes a wavefunction also accepts a plain real array.

## `units`

| Name | Length | Time | Energy | Temperature | `hbar` | `m_e` | Set to 1, `ones` |
|---|---|---|---|---|---|---|---|
| `NATURAL` | 1 | 1 | 1 | 1 | 1 | 1 | `hbar`, `m` |
| `SI` | m | s | J | K | 1.054571817…e-34 | 9.1093837139e-31 | |
| `EV_NM_FS` | nm | fs | eV | K | 0.6582119569… | 5.68563… (eV fs² / nm²) | |
| `ATOMIC` | `a0` | `hbar/Eh` | `Eh` | K | 1 | 1 | `hbar`, `m_e`, `e`, `4 pi eps0` |
| `LAB_ATOM` | µm | ms | u µm²/ms² | nK | 63.50779… | 5.48579…e-4 | |

| Function | Value |
|---|---|
| `relativistic(energy)` | $\hbar = c = k_B = 1$, with energies in `"eV"`, `"keV"`, `"MeV"`, `"GeV"` or `"TeV"` |
| `scaled(m, length, base=SI)` | $\hbar = m = k_B = 1$ for a particle of mass `m`, with `length` as the unit of length, both in the units of `base`. Its unit of time is $m\cdot\texttt{length}^2/\hbar$ |
| `recoil(m, k, base=SI)` | $\hbar = k = E_r = k_B = 1$, $E_r = \hbar^2k^2/2m$. So the mass is ½, and `m_e` and the rest are in units of `2m` |
| `convert(value, quantity, source, target)` | `value` (a number or a list) from the units of `source` into those of `target`. All four are positional. Each side is a unit system or a unit as text |

Each unit system also carries `h`, `c`, `k_B`, the atomic mass constant `m_u`, its unit labels (`length`, `time`, `energy`, `mass`, `temperature`), `ones`, and `scale`, the
sizes of its units of mass, length, time and temperature in kg, m, s and K. JavaScript spells `mE`, `kB` and `mU`. `NATURAL` leaves its sizes open: there `scale` and `m_u` are empty
(`None`, `null`, `nothing`), and `convert` and `base` refuse it. Its `c` and `m_e` are placeholders: with $\hbar = m = 1$ alone, `c` depends on the length. Values are CODATA 2022; `h`, `c`, `e` and `k_B` are exact, so `hbar` is too.

* **Quantities:** `mass`, `length`, `time`, `temperature`, `energy`, `momentum`, `velocity`, `acceleration`, `force`, `wavenumber`, `frequency`, `action`, or the exponents of mass, length,
  time and temperature as four numbers: `[1, 3, −2, 0]` for the `g` of a condensate on a line, `[0, −½, 0, 0]` for a wave there.
* **Units as text:** names with a space between them, `^` and a whole number for a power, and one `/` at most, with all that follows below it: `"eV fs^2/nm^2"`, `"1/um"`. The names are `kg`, `u`,
  `m_e`, `angstrom`, `a0`, `min`, `Eh`, the constants `h`, `hbar`, `c` and `k_B`, and `g`, `m`, `s`, `Hz`, `N`, `J`, `eV`, `K`, which take `f p n u m c k M G T` in front (`µ` for `u` too).
  A unit of another quantity is refused. `Hz` is `1/s`, and no $2\pi$ is ever added.

## `Grid` (1D)

| Constructor | Points | Use |
|---|---|---|
| `Grid.periodic(n, length, center=0)` | $`x_j = \texttt{center} - \texttt{length}/2 + j\,dx`$, $dx = \texttt{length}/n$ | transforms, split-step |
| `Grid.dirichlet(n, x_min, x_max)` | `n` interior points, $dx = (x_\text{max} - x_\text{min})/(n + 1)$ | eigenstates and shooting, walls at `x_min`, `x_max` |

Fields: `n`, `dx`, `x`, `kind` (`"periodic"` or `"dirichlet"`); periodic grids also have `k` (ascending, length
`n`, $`k_m = (m - \lfloor n/2\rfloor)\,dk`$) and $dk = 2\pi/\texttt{length}$.

Methods:

* `to_k(psi)` and `from_k(phi)`: the discrete version of the symmetric transform (conventions, section 3). Unitary
  with the measures: $`\sum|\phi|^2\,dk = \sum|\psi|^2\,dx`$ exactly, with no correction factor. Periodic grids only.
* `coverage(a, b)`: the indicator function of `[a, b]` sampled for walls and slits, so that $`\sum \texttt{coverage}\cdot f\,dx`$ is
  $`\int_a^b f\,dx`$ to third order in `dx` wherever the edges fall between grid points, if they are two points or more from the ends of the grid (a sharp or cell-averaged wall is only
  second order, which shifts a tunnelling probability by several per cent at a few points per wavelength). With
  $h_s$ the hat weight of cell $j + s$, it is $(14h_0 - h_{-1} - h_{+1})/12$. It is 1 inside, 0 outside, and overshoots by up to
  about 0.05 in a wide wall (0.09 in one only two cells wide) next to an edge. The interval must lie inside the grid.
* `integrate(f)`: $`\sum f\,dx`$ (exact for band-limited periodic functions; the trapezoid rule with zero ends on a
  Dirichlet grid). A real `f` gives a real number and a complex one a complex number. `f` needs one value for each
  grid point.
* `norm(psi)`, `normalize(psi)`, `overlap(a, b)` $`= \sum a^* b\,dx`$.
* `moments(psi)` and `moments_k(phi)`: `{norm, mean, sigma}` of $|\psi|^2$ on `x` and of $|\phi|^2$ on `k`. `sigma` is
  the standard deviation of the normalised density.

## `Grid2D`

`Grid2D.periodic(n, length, center=0)`: a periodic grid in `x` and `y`. Each argument is a pair, or one number for both
axes. The axes are ordinary 1D grids.

Layout: `x` is the first axis. Python arrays have shape `(nx, ny)`; JavaScript and Rust arrays are flat, with the value
at `(x_i, y_j)` in element `i·ny + j`. This is NumPy's order, so a later N-D grid can take these arrays unchanged.

Fields: `nx`, `ny`, `dx`, `dy`, `dA` $= dx\cdot dy$, `x`, `y`, `gx`, `gy` (the 1D grids), `kind` (`"periodic"`); `shape` in
Python and `size` in JavaScript.

| Method | Value |
|---|---|
| `product(fx, fy)` | $f(x)g(y)$ on the grid, for product states and walls; real if both factors are |
| `integrate(f)`, `norm(psi)`, `normalize(psi)`, `overlap(a, b)` | as in 1D, with the measure `dA` |
| `marginals(psi)` | `{x, y}`: the densities of `x` alone and of `y` alone |
| `moments(psi)` | `{norm, mean_x, sigma_x, mean_y, sigma_y}` |

## `wells`

`wells.infinite(L, m=1, hbar=1)`: $V = 0$ on $0 < x < L$.

| Member | Value |
|---|---|
| `energy(n)` | $n^2\pi^2\hbar^2/(2mL^2)$ |
| `k(n)` | $n\pi/L$ |
| `psi(n, x)` | $\sqrt{2/L} \sin(n\pi x/L)$ inside, 0 outside; `x` scalar or array |
| `mean_x(n)`, `sigma_x(n)` | $L/2$, $L \sqrt{1/12 - 1/(2n^2\pi^2)}$ |
| `sigma_p(n)` | $n\pi\hbar/L$ (and $\langle p\rangle = 0$) |
| `x_matrix(m, n)` | $`\int\psi_m x \psi_n\,dx`$: $L/2$ on the diagonal, $-8Lmn/(\pi^2(m^2-n^2)^2)$ for $m + n$ odd, 0 otherwise |

`wells.finite(V0, a, m=1, hbar=1)`: $V = -V_0$ on $-a < x < a$, 0 outside, so bound states have $-V_0 < E < 0$.

| Member | Value |
|---|---|
| `gamma0` | $(a/\hbar)\sqrt{2mV_0}$ |
| `count` | number of bound states, $\lceil 2\gamma_0/\pi\rceil$ (always at least 1) |
| `bound_states()` | list, lowest first, of `{n, parity, E, gamma, l, kappa}`: `n` from 1, `parity` `"even"` or `"odd"`, $\gamma = la$, $l = \sqrt{2m(E+V_0)}/\hbar$, $\kappa = \sqrt{-2mE}/\hbar$ |
| `psi(n, x)` | normalised real bound state `n` (even: $\cos lx$ inside; odd: $\sin lx$ inside; $e^{-\kappa\lvert x\rvert}$ tails) |

Even states solve $\tan\gamma = \sqrt{\gamma_0^2/\gamma^2 - 1}$, odd states $-\cot\gamma = \sqrt{\gamma_0^2/\gamma^2 - 1}$.

`wells.harmonic(omega, m=1, hbar=1)`: $V = \tfrac12 m\omega^2x^2$. Levels count from $n = 0$.

| Member | Value |
|---|---|
| `x0` | $\sqrt{\hbar/(m\omega)}$ |
| `energy(n)` | $\hbar\omega(n + \tfrac12)$ |
| `psi(n, x)` | $`(\pi x_0^2)^{-1/4}\, (2^n n!)^{-1/2}\, H_n(x/x_0)\, e^{-x^2/(2x_0^2)}`$ (physicists' Hermite, positive at large `x`), by the stable three-term recurrence |
| `mean_x(n)`, `sigma_x(n)` | 0, $x_0\sqrt{n + \tfrac12}$ |
| `sigma_p(n)` | $(\hbar/x_0)\sqrt{n + \tfrac12}$, so $\sigma_x\sigma_p = \hbar/2$ for $n = 0$ |
| `x_matrix(m, n)` | $x_0\sqrt{\max(m, n)/2}$ when $\lvert m - n\rvert = 1$, 0 otherwise |

Every basis has `n_min` (`nMin` in JavaScript): 1 for the two square wells, 0 for the oscillator.

## `scatter`

All take `m=1, hbar=1`. Incidence is from the left with unit amplitude. $T + R = 1$ for every real $E > 0$.

| Constructor | Geometry | Members |
|---|---|---|
| `scatter.barrier(V0, a)` | $V = +V_0$ on $0 < x < a$ | `T(E)`, `R(E)` (exact, for $E \lt V_0$, $E = V_0$ and $E \gt V_0$), `T_wide(E)` $`= 16E(V_0-E)/V_0^2\; e^{-2\beta a}`$ |
| `scatter.well(V0, a)` | $V = -V_0$ on $-a < x < a$ | `T(E)`, `R(E)` for $E > 0$ |
| `scatter.step(V0)` | $V = V_0$ for $x > 0$ | $T(E) = 4k_1k_2/(k_1+k_2)^2$ above the step (flux ratio included), 0 below; `R(E)` |
| `scatter.piecewise(edges, V)` | `V[j]` on region `j`; `len(V) = len(edges) + 1` | `solve(E)` returns `{r, t, T, R, psi(x)}` |

`piecewise` is the general transfer-matrix solver; the closed forms above are what the tests check it against.
$r$ is referred to the first edge and $t$ to the last: left of `edges[0]` the state is
$`e^{ik(x-e_0)} + r\, e^{-ik(x-e_0)}`$, right of `edges[-1]` it is $`t\, e^{ik'(x-e_N)}`$. $T = (k'/k)|t|^2$, which is 0
when $E$ is at or below the right-hand potential.

## `packets`

`packets.free_gaussian(sigma0, x0=0, k0=0, m=1, hbar=1)`: $\sigma_0$ is the standard deviation of $|\psi(x,0)|^2$ (so a
packet written $e^{-\alpha x^2}$ has $`\alpha = 1/(4\sigma_0^2)`$).

| Member | Value |
|---|---|
| `psi(x, t=0)` | complex closed form (conventions, section 5) |
| `density(x, t=0)` | $\lvert\psi\rvert^2$ |
| `phi(k, t=0)` | its symmetric transform |
| `sigma(t)` | $\sigma_0 \sqrt{1 + (\hbar t/(2m\sigma_0^2))^2}$ |
| `sigma_k` | $1/(2\sigma_0)$ |
| `mean_x(t)` | $x_0 + \hbar k_0t/m$ |

## `fourier`

`fourier.box(a)`: $\psi = 1/\sqrt{2a}$ on $-a < x < a$.

| Member | Value |
|---|---|
| `psi(x)` | the top hat |
| `phi(k)` | $\sin(ka)/(k\sqrt{\pi a})$, and $\sqrt{a/\pi}$ at $k = 0$ |
| `series_coeff(n, L)` | $c_n$ for the normalised basis $e^{i2\pi nx/L}/\sqrt{L}$ on $[-L/2, L/2]$ (needs $L \ge 2a$): $\sqrt{2\pi/L} \phi(2\pi n/L)$ |

## `superpose`

`superpose(basis, coeffs, normalize=True)`: `basis` is a well with `energy(n)` and `psi(n, x)`; `coeffs[j]` is
$c_{n_\text{min} + j}$ (real or complex), so $c_1, c_2, \dots$ for the square wells and $c_0, c_1, \dots$ for the oscillator. The
Rust track (wasm and `qmkit_rs`) accepts its own three wells as bases; the Python and JS tracks accept any object
with those members.

| Member | Value |
|---|---|
| `coeffs`, `probabilities` | the (normalised) $c_n$ and $\lvert c_n\rvert^2$ |
| `mean_energy`, `delta_energy` | $\sum\lvert c_n\rvert^2E_n$, $\sqrt{\langle E^2\rangle - \langle E\rangle^2}$, a mean and a spread if the $\lvert c_n\rvert^2$ add up to 1 |
| `psi(x, t=0)`, `density(x, t=0)` | $\sum c_n \psi_n(x) e^{-iE_nt/\hbar}$ and its modulus squared |
| `psi_map(x, t)` | $\Psi(x_i, t_r)$ for arrays of both, one row per time: shape `(len(t), len(x))` in Python, flat `{re, im}` with element `r·len(x) + i` in JavaScript |
| `mean_x(t)` | $\sum c_m^* c_n x_{mn} e^{i(E_m-E_n)t/\hbar}$ (needs `basis.x_matrix`) |
| `beat_period(m, n)` | $2\pi\hbar/\lvert E_m - E_n\rvert$ |

## `solve1d`

On a Dirichlet grid, with `V` sampled on `grid.x`:

* `solve1d.eigen(V, grid, m=1, hbar=1, count=5)`: the lowest `count` eigenpairs of the three-point
  finite-difference Hamiltonian. Returns `{energies, states}`; each state is real, $`\sum\psi^2\,dx = 1`$, and its first
  value larger than $10^{-6}$ of its maximum magnitude is positive. The states are orthogonal to each other, also where two levels agree to the last digit. (That matches $\sin(n\pi x/L)$ in the infinite well,
  but the oscillator's odd Hermite functions start negative on the left, so they come out with the opposite sign.)
* `solve1d.shoot(V, grid, E, m=1, hbar=1)`: Numerov integration from the left wall with $\psi(x_\text{min}) = 0$ and unit
  slope. Returns `{psi, mismatch}`: `psi` on `grid.x` and `mismatch` $= \psi(x_\text{max})$, which crosses zero at each
  eigenvalue.

On a periodic grid of at least 4 points:

* `solve1d.condensate(V, grid, g, m=1, hbar=1)`: the state of least energy of $E = \int \left(\frac{\hbar^2}{2m}|\psi'|^2 + V|\psi|^2 + \frac g2|\psi|^4\right)dx$ among those with $`\sum\psi^2\,dx = 1`$, which solves the
  Gross–Pitaevskii equation $-\frac{\hbar^2}{2m}\psi'' + V\psi + g\psi^3 = \mu\psi$. Returns `{psi, mu, energy, kinetic, potential, interaction}`: `psi` is real, with a positive sum; `kinetic`,
  `potential` and `interaction` are the three parts of `energy`, per atom, and `mu = energy + interaction`. `g` holds the number of atoms, may be negative or 0, and has the unit
  energy × length.
* $\psi''$ is taken with the transform, as in `evolve1d`, so with the same `g` a split step leaves the state as it is, up to the step's own error.
* The search is conjugate gradients on the unit sphere, from a state that is large where `V` is low. For $g > 0$ there is one lowest state. For $g < 0$ there may be several places
  where the atoms could gather; the start is at the lowest point of `V`, of equal ones at the one nearest the middle of the grid, and a deeper state elsewhere may be missed.
* The grid must resolve the healing length $\hbar/\sqrt{2mg|\psi|^2}$, or the size $2\hbar^2/(m|g|)$ of a cloud that holds itself together. Beside a step in `V` that it cannot resolve, `psi` may
  dip below 0 by a millionth of its height.

## `solve2d`

* `solve2d.eigen(V, grid, region=None, m=1, hbar=1, count=5)`: the lowest `count` eigenpairs of $-\frac{\hbar^2}{2m}\nabla^2 + V$ on a `Grid2D`, with the
  five-point stencil. Returns `{energies, states}`; each state is a real array on the grid, $`\sum\psi^2\,dA = 1`$, with the sign that `solve1d.eigen` gives it,
  its values taken in the order of the JavaScript array.
* `region`, if given, is a real array on the grid that says where the walls are: the particle is where it is positive. Between a point inside and a
  neighbour outside it counts as linear, which puts the wall at the share

  $`\displaystyle \theta = \frac{\texttt{region\_in}}{\texttt{region\_in} - \texttt{region\_out}}`$

  of the step, and the link to the wall weighs $\hbar^2/(2m\cdot dx^2)\cdot1/\theta$. That keeps the matrix symmetric and the energies second order in `dx`. $\theta$ counts as $10^{-4}$ at least. The distance to
  the wall, negative outside, is the natural choice; only its values next to the wall matter.
* The first point along each axis, where the periodic grid closes on itself, is always a wall. So without a `region` the box is the whole grid,
  `length` wide.
* Where the walls leave separate rooms, connected through neighbours along the axes, each state lives in one of them and is exactly 0 in the others.
  Of several states with one energy in one room, any mix is as good, and implementations differ.
* `V` outside the walls is not looked at. More states than points inside are refused.

## `evolve1d`

* `evolve1d.split_step(grid, V, dt, m=1, hbar=1, mask=None, g=0)`: Strang splitting (half potential, full kinetic, half
  potential) on a periodic grid. `step(psi, steps=1)` returns the evolved state (JavaScript: a new `{re, im}`).
  `mask`, if given, is a real array multiplied in after every step, for absorbing edges. `V`, `mask` and `psi` must each be
  one-dimensional with exactly one value per grid point (both real and imaginary parts in JavaScript).
* With `g` the potential is $V + g|\psi|^2$, with $\psi$ as it is at the start of each half step (Gross–Pitaevskii). $\psi$ is not normalised first.
* `evolve1d.coupled(grid, V, dt, g=0, m=1, hbar=1, mask=None)`: the same for one wave on each of a few levels,

  $`\displaystyle i\hbar\,\frac{\partial\psi_a}{\partial t} = -\frac{\hbar^2}{2m}\psi_a'' + \sum_b V_{ab}\psi_b + g\Big(\sum_b|\psi_b|^2\Big)\psi_a.`$

  `V` is a list of rows, and each entry is a number or one value per grid point; the matrix must be Hermitian at every point. Its half step is one exponential at each point.
  `step(psi, steps=1)` takes and gives one wave per level: an array of shape `(levels, n)` in Python, and a list of waves in JavaScript, Julia and the Wolfram Language.
* `evolve1d.absorbing_mask(grid, width)`: 1 in the interior and $\cos(\pi s/2)^{1/8}$ across a layer of `width` at each
  end, $s$ running from 0 at the inner edge to 1 at the boundary.

## `evolve2d`

* `evolve2d.split_step(grid, V, dt, m=1, hbar=1, mask=None, A=None, g=0)`: the same Strang splitting on a `Grid2D`, with `V`
  and `mask` sampled on the grid. Both axes need a power-of-two number of points. With `g` the potential is $V + g|\psi|^2$, for atoms that push on
  each other (Gross and Pitaevskii). In half a step of the potential $|\psi|^2$ stays as it is, so that factor is exact.
* `potential(V)`: a stepper for the same steps in another potential, which leaves the first as it is. It costs far less than a new one. In Rust
  `set_potential(&v)` changes the stepper itself.
* `A`, if given, is a pair of real arrays on the grid, the vector potential times the charge (`qA`, a momentum), and the
  Hamiltonian is $(p - A)^2/2m + V$. The two components of the kinetic energy no longer commute, so each step is
  $V/2,\ x/2,\ y,\ x/2,\ V/2$. Along one axis `A` is a pure gauge, so each of those factors is exact, and the step is unitary
  and gauge covariant. The phase between neighbouring points is the fourth-order rule

  $`\displaystyle \int A\,dx \approx \frac{dx}{24}\,\big(13(A_j + A_{j+1}) - A_{j-1} - A_{j+2}\big).`$

* `evolve2d.flux_tube(grid, flux, radius, center=0, hbar=1)`: such a pair for a straight tube of uniform field through
  `center`, in the symmetric gauge: $|A| = \hbar\cdot\texttt{flux}/r$ outside `radius` and $\hbar\cdot\texttt{flux}\cdot r/\texttt{radius}^2$ inside, running
  anticlockwise. `flux` is in units of $h/q$. Outside the tube the field is zero and $A = \hbar\cdot\texttt{flux}\cdot\nabla\theta$, so a wave packet
  that starts in a region without the tube is the free one times $e^{i\cdot\texttt{flux}\cdot\theta}$.
* `step(psi, steps=1, absorbed=None)` returns the evolved state. `absorbed`, if given, is a real array on the grid that
  gains $|\psi|^2(1 - \texttt{mask}^2)$ at every step: the density the mask removed, and where. So $`\texttt{norm}^2 + \int\texttt{absorbed}\,dA`$ stays at its
  starting value to round-off, and an absorbing layer works as a detector: $\texttt{absorbed}\cdot dA$ is the probability of a click in
  each cell.
* `evolve2d.absorbing_mask(grid, width)`: the product of the 1D masks of the two axes; `width` is a pair or one number.

### On the GPU: `js/qmkit-webgpu.js`

In JavaScript only, a module of its own that imports `./qmkit.js`. It applies the phases that `evolve2d` works out, through WebGPU, in single
precision. Python and Rust have no counterpart.

* `await splitStep(options, { device, moving })`: `options` as for `evolve2d.splitStep`, with the same errors, as a rejected promise. `device` is the
  `GPUDevice` to use; without it all steppers share one, and `null` keeps to JavaScript. JavaScript takes over too if there is no WebGPU, if an axis has fewer
  than 16 points or more than the device takes (2048 at least), or if the GPU refuses. `moving`, which is on wherever there is a `g`, is for a potential that changes.
* `await gpuDevice(gpu=navigator.gpu)`: a device with the largest limits its adapter gives, or `null`.

| Member of a stepper | |
|---|---|
| `on`, `why` | `"gpu"` or `"cpu"`, and the reason for `"cpu"` |
| `await step(psi, steps=1, absorbed=null)` | as in `evolve2d` |
| `load(psi)` | puts $\psi$ where the steps are taken, and empties what has been absorbed |
| `run(steps=1)` | takes steps on the $\psi$ that is there. On the GPU they are only queued |
| `await done()` | when the queue is empty |
| `await interleaved()` | $\psi$ as a `Float32Array`, real and imaginary parts in turn |
| `await absorbed()` | what `load` emptied and `run` has filled, a `Float32Array` |
| `setPotential(V)` | with `moving`: another potential from the next step on |
| `follow(loop, every=1)` | with `moving`: from here on a [`fluid`](#fluid) loop looks at the density every `every` steps, which have to take its `time`, and adds its potential to `V`. All of it happens on the GPU. `load` starts it afresh, and `null` ends it |
| `await answer()` | the potential that the loop gives now, a `Float32Array` |
| `destroy()` | frees the memory on the GPU |
| `device`, `wave`, `taken` | on the GPU only: the device, and the buffers of $\psi$ (`array<vec2f>`) and of what is absorbed (`array<f32>`), laid out like the grid. They are storage buffers, so a shader of the same device can read them |

## `phase_space`

* `phase_space.wigner(psi, grid, p, hbar=1)`: $`W(x, p) = \frac{1}{\pi\hbar}\int \psi^*(x+y)\,\psi(x-y)\,e^{2ipy/\hbar}\,dy`$ of a wavefunction on a
  periodic grid, at every grid point and every momentum in the array `p`: shape `(n, len(p))` in Python, flat with element
  `i·len(p) + j` in JavaScript. $\psi$ counts as zero outside the grid. The sum over $y = s\cdot dx$ repeats in `p` with period
  $\pi\hbar/dx$, so `|p|` must not exceed $\pi\hbar/(2dx)$.
* `phase_space.cat(alpha, phase=0, kappa=0, omega=1, m=1, hbar=1)`: the oscillator state
  $N(|\alpha\rangle + e^{i\varphi}|-\alpha\rangle)$, then left to lose energy into a bath at zero temperature, by the master equation
  $`\dot\rho = -i\omega[a^\dagger a, \rho] + \kappa(a\rho a^\dagger - \tfrac12 \{a^\dagger a, \rho\})`$. `alpha` is real or complex, with $\alpha = (x/x_0 + i x_0p/\hbar)/\sqrt{2}$ and $x_0 = \sqrt{\hbar/m\omega}$.
  Everything is a closed form:

| Member | Value |
|---|---|
| `x0` | $\sqrt{\hbar/(m\omega)}$ |
| `amplitude(t)` | $\beta = \alpha e^{-i\omega t - \kappa t/2}$ |
| `coherence(t)` | $f = \exp(-2\lvert\alpha\rvert^2(1 - e^{-\kappa t}))$: what is left of the interference between the two parts |
| `wigner(x, p, t=0)` | $W$ on the points `(x_i, p_j)`, laid out as above: $N^2/\pi\hbar$ times the Gaussians $e^{-\lvert\zeta\mp \sqrt{2}\beta\rvert^2}$ and $2f e^{-\lvert\zeta\rvert^2} \cos(\varphi + 2(\eta\xi_0 - \xi\eta_0))$, with $\zeta = \xi + i\eta = x/x_0 + i x_0p/\hbar$ and $\xi_0 + i\eta_0 = \sqrt{2}\beta$ |
| `density(x, t=0)` | $`\int W\,dp`$ |
| `mean_n(t)` | $\langle a^\dagger a\rangle = e^{-\kappa t}\lvert\alpha\rvert^2(1 - c \cos\varphi)/(1 + c \cos\varphi)$, $c = e^{-2\lvert\alpha\rvert^2}$ |
| `purity(t)` | $`\mathrm{Tr}\,\rho^2`$ |

## `hydrogen`

`hydrogen(Z=1, m=1, k=1, hbar=1)`: one electron and a fixed point charge, $V = -Zk/r$, with $k = e^2/4\pi\varepsilon_0$. The defaults are
atomic units: lengths in Bohr radii, energies in hartrees.

| Member | Value |
|---|---|
| `a` | $\hbar^2/(mkZ)$ |
| `energy(n)` | $-mk^2Z^2/(2\hbar^2n^2)$ |
| `radial(n, l, r)` | $R_{nl}(r)$, positive near the origin, with $`\int R^2r^2\,dr = 1`$ |
| `polar(l, m, u)` | the part of $Y_{lm}$ that depends on $u = \cos\theta$, normalisation and Condon–Shortley sign included, so $Y_{lm} = \texttt{polar}(l, m, \cos\theta) e^{im\varphi}$ |
| `psi(state, x, y, z)` | $R_{nl} Y_{lm}$ for `state = [n, l, m]` at points given by three numbers or three arrays of one shape |
| `mean_r(n, l)` | $a(3n^2 - l(l+1))/2$ |
| `r_matrix(n1, l1, n2, l2)` | $`\int R_1 r^3 R_2\,dr`$, by the trapezoid rule in `ln r`, which converges exponentially |
| `position_matrix(s1, s2)` | $\langle s_1\vert(x, y, z)\vert s_2\rangle$, three complex numbers |

## `qubit`

A spin-½ or any two-level system in the frame that turns with the drive, without decoherence:
$`H = \frac\hbar2\big(\Delta\sigma_z + \Omega(\cos\varphi\,\sigma_x + \sin\varphi\,\sigma_y)\big)`$. State 0 is the north pole of the Bloch sphere.

| Function | Value |
|---|---|
| `bloch(c0, c1)` | the Bloch vector `(x, y, z)` of a state, normalised first |
| `rotate(v, omega, delta, phase, t)` | `v` after a time `t`: an exact turn about $(\Omega\cos\varphi, \Omega\sin\varphi, \Delta)$ |
| `p1(v)` | the probability of state 1, $(1 - z)/2$ |
| `rabi(omega, delta, t)` | `p1` from state 0: $\Omega^2/W^2 \sin^2(Wt/2)$, $W = \sqrt{\Omega^2 + \Delta^2}$ |
| `ramsey(omega, delta, wait)` | `p1` from state 0 after two pulses of length $\tau = \pi/(2\Omega)$ about x, `wait` apart: $\frac{4\Omega^2}{W^2} \sin^2\frac{W\tau}{2} \left[\cos\frac{\Delta\cdot\texttt{wait}}{2} \cos\frac{W\tau}{2} - \frac{\Delta}{W} \sin\frac{\Delta\cdot\texttt{wait}}{2} \sin\frac{W\tau}{2}\right]^2$ |

## `bell`

Two spins in the singlet state, measured along directions at angles `a` and `b` in one plane. Outcomes are ±1.

| Function | Value |
|---|---|
| `probabilities(a, b, visibility=1)` | `{pp, pm, mp, mm}`: $(1 \pm E)/4$, for the singlet mixed with a share $1 - \texttt{visibility}$ of white noise |
| `correlation(a, b, visibility=1)` | $E = -\texttt{visibility}\cdot\cos(a - b)$ |
| `local_correlation(a, b)` | $-1 + 2\theta/\pi$, $\theta$ in $[0, \pi]$ the angle between the settings: the local model in which each pair shares a random direction in the plane and each side reports which half it lies in, with opposite signs |
| `chsh(E)` | $\lvert E_0 - E_1 + E_2 + E_3\rvert$ for the correlations at $(a, b), (a, b'), (a', b), (a', b')$ |
| `estimate(counts)` | from four rows of counts `[pp, pm, mp, mm]` in that order: `{E, sigma_E, S, sigma_S}`. `E` is $(\texttt{same} - \texttt{different})/N$, 0 where nothing was counted. `sigma_E` is the posterior spread under a uniform prior, $\sqrt{(1 - \tilde E^2)/(N + 3)}$ with $\tilde E = (\texttt{same} - \texttt{different})/(N + 2)$, which stays honest for few counts; the four add in quadrature to `sigma_S` |

## `eraser`

A particle (the signal) passes two slits, and a partner made with it carries a record of the path: $(|A\rangle|0\rangle + |B\rangle|1\rangle)/\sqrt{2}$, with
slit A at $+\texttt{separation}/2$. The signal lands on a screen at `distance`, far enough for Fraunhofer diffraction, at `x`. The partner
is measured in the basis $|+\rangle = \cos(\theta/2)|0\rangle + e^{i\varphi} \sin(\theta/2)|1\rangle$ and the state orthogonal to it: `theta = 0` reads the path,
`theta = π/2` erases it. `coherence` multiplies the off-diagonal terms between the two paths, so at 0 the pair shares only the
path, as two classical records would.

`eraser.slits(separation, width, wavelength=1, distance=1)`:

| Member | Value |
|---|---|
| `fringe` | $\Lambda = \lambda L/\texttt{separation}$ |
| `total(x)` | the signal's density whatever is done with the partner, $(a/\lambda L) \operatorname{sinc}^2(\pi ax/\lambda L)$; it integrates to 1 |
| `joint(x, theta, phase=0, coherence=1)` | `{plus, minus}`: the densities of the signal at `x` with the partner found in each state, $`\tfrac12\, \texttt{total}(x)\, \big(1 \pm \texttt{coherence}\cdot\sin\theta\cdot\cos(2\pi x/\Lambda - \varphi)\big)`$. They add up to `total(x)` for every setting, so the setting cannot be read off the screen |

| Function | Value |
|---|---|
| `visibility(theta, coherence=1)` | $V = \texttt{coherence}\cdot\lvert\sin\theta\rvert$, the contrast of the fringes among the signals with one answer |
| `distinguishability(theta)` | $D = \lvert\cos\theta\rvert$: the partner's answer names the slit correctly with probability $(1 + D)/2$. $V^2 + D^2 \le 1$, with equality at `coherence = 1` |

## `ghost`

Pairs of particles in two transverse dimensions, `x` and `y` alike, in one of two planes: `"position"`, an image of the source,
or `"momentum"`, its far field, where a place stands for a wavenumber. The first particle of a pair meets an object with a
detector behind it that only says whether something came through; the second goes to a camera and never meets the object.

`ghost.entangled(delta, spread)`, `ghost.classical(delta, spread)` and `ghost.thermal(delta, spread)`:

* entangled: the pure state $`\psi \propto e^{-(x_1-x_2)^2/4\delta^2}\, e^{-(x_1+x_2)^2/16s^2}`$, so `delta` is the standard deviation of $x_1 - x_2$ and
  `spread` that of $(x_1 + x_2)/2$ (a product state at $\delta = 2s$).
* classical: two separate minimum-uncertainty packets, each of variance $\delta^2/2$, round one centre drawn at random. Its joint density
  in the position plane is exactly that of the entangled state. Needs $\delta\le 2s$.
* thermal: two photons at a time from a chaotic beam of standard deviation `spread` and squared coherence
  $|g(x_1-x_2)|^2 = e^{-(x_1-x_2)^2/2\delta^2}$: $P \propto I(1)I(2)(1 + |g|^2)$, in the far field too, whose own coherence follows from the source's.

Each joint density is a sum of Gaussians, with the same variance on both sides and one covariance:

| Member | Value |
|---|---|
| `parts(plane)` | list of `{weight, var, cov}`, the weights adding up to 1. Pairs of a part with `cov = 0` are coincidences by chance |
| `joint(plane, first, second)` | the density of the pair at two points `(x, y)` |
| `beam(plane, x, y)` | the density of either particle alone at the points `(x_i, y_j)`, laid out as on a `Grid2D` |
| `click(plane, rects)` | the probability that the first particle passes an object made of openings `[x0, x1, y0, y1]`, which must not overlap |
| `image(plane, rects, x, y)` | the density of the second particle at `(x_i, y_j)` together with a click: the ghost image. Over all places it adds up to `click`, and the images of an object and of its complement add up to `beam` |
| `product` | $\Delta(x_1 - x_2)\cdot\Delta(k_1 + k_2)$: $\delta/2s$ for the entangled pairs and 1 for the classical ones. Pairs that are not entangled cannot go below 1 |

## `paths`

The path integral of a free particle in one dimension. Every path from $a$ to $b$ in a given time adds an arrow $e^{iS/\hbar}$.

`paths.free(t, m=1, hbar=1)`: one straight run, of duration `t`.

| Member | Value |
|---|---|
| `action(a, b)` | $m(b - a)^2/2t$ |
| `kernel(a, b)` | the exact propagator, $`\sqrt{m/2\pi i\hbar t}\; e^{iS/\hbar}`$ |

`paths.kinked(t1, t2, m=1, hbar=1)`: straight from $a$ to $y$ in `t1`, then straight to $b$ in `t2`.

| Member | Value |
|---|---|
| `whole` | `paths.free(t1 + t2, m, hbar)` |
| `straight(a, b)` | the $y$ that the unkinked path crosses, $(a t_2 + b t_1)/(t_1 + t_2)$ |
| `zone` | the shift of $y$ from there that costs an extra action $\pi\hbar$, so that the arrow points the other way: $`\sqrt{2\pi\hbar\, t_1t_2/(m(t_1 + t_2))}`$ |
| `action(a, y, b)` | the sum of the two actions |
| `arrow(a, y, b)` | what the kinks in `dy` add, per `dy`: the product of the two kernels |
| `opening(a, b, y0, y1)` | $`\int \texttt{arrow}\,dy`$ over an opening, exactly, by Fresnel integrals. Either end may be infinite; over all $y$ it is `whole.kernel(a, b)` |

Slits follow from `opening` with the motion towards them taken as uniform, so that `t1` and `t2` are the times to and from the slits.

| Function | Value |
|---|---|
| `action(x, dt, m=1, V=None)` | the action of the zigzag through `x` at equal steps `dt`: $\sum m(x_{j+1} - x_j)^2/2dt - dt(V_j + V_{j+1})/2$, with `V` the potential at the same points |
| `mean_arrow(kinks, spread)` | the mean of $e^{i(S - S_0)/\hbar}$, with $S_0$ the straight path's action, over zigzags of so many free kinks drawn with probability $\propto e^{-(S - S_0)/(\hbar\cdot\texttt{spread})}$: $(1 - i\cdot\texttt{spread})^{-\texttt{kinks}/2}$. Its size falls exponentially with the kinks, which is the sign problem of sampling paths |

## `hom`

Two particles meet at a beam splitter, one from each side, and slow detectors watch the outputs. `reflectivity` is $R$, with
$T = 1 - R$.

| Function | Value |
|---|---|
| `overlap(delay, sigma, detuning=0, angle=0, purity=1)` | how alike they are, $`\mathrm{Tr}\,\rho_1\rho_2`$, for Gaussian packets with a standard deviation `sigma` in frequency, their centres `detuning` apart, polarisations at `angle`, each of the given purity $P$ through jitter in arrival time: $`P \cos^2(\texttt{angle})\, e^{-P^2\sigma^2\cdot\texttt{delay}^2}\, e^{-\texttt{detuning}^2/4\sigma^2}`$ |
| `probabilities(overlap, reflectivity=1/2, statistics="bosons")` | `{coincidence, first, second}`: one in each output, $R^2 + T^2 \mp2RT\cdot\texttt{overlap}$, or both in the first or the second, $RT(1 \pm \texttt{overlap})$ each. The lower signs are for `"fermions"` |
| `visibility(overlap, reflectivity=1/2)` | the depth of the dip against distinguishable particles, $2RT\cdot\texttt{overlap}/(R^2 + T^2)$ |
| `classical(overlap, reflectivity=1/2)` | the same coincidences for two light pulses of equal mean energy with a random phase between them, against far-apart pulses: $1 - 2RT\cdot\texttt{overlap}$, so never below a half |

## `frames`

A quantum reference frame for positions on a line, after Giacomini, Castro-Ruiz and Brukner, *Nature Communications* 10, 494 (2019):
two particles A and B described from a laboratory C, or B and C described from A. Only position is taken along: a frame here has no
velocity, no orientation and no clock.

| Function | Value |
|---|---|
| `change(psi)` | $\psi(x_A, x_B)$ to $\psi'(q_B, q_C) = \psi(x_A = -q_C, x_B = q_B - q_C)$. It is unitary, and every distance between two of the three bodies is as likely as before. Applied again, it goes on to B's frame, and a third time back to C's |
| `purity(psi)` | of either particle alone, $`\mathrm{Tr}\,\rho_A^2 = \mathrm{Tr}\,\rho_B^2`$: 1 for a product state, and $1/\texttt{purity}$ counts the terms of the Schmidt sum |

`psi` is a square array with an even side `n`, laid out as on a `Grid2D` centred on 0 whose axes are alike. Positions wrap round at the
ends, so a state must stay clear of them: $|x_B - x_A|$ below half the length.

## `lattice`

`lattice.optical(depth, d=1, m=1, hbar=1)`: a particle in $V = \texttt{depth}\cdot\sin^2(\pi x/d)$, as in an optical lattice, solved in plane waves.
Bands count from 0. A wavenumber `k` may lie outside $-\pi/d \dots\pi/d$; it is folded back.

| Member | Value |
|---|---|
| `recoil` | $E_R = \pi^2\hbar^2/(2md^2)$ |
| `potential(x)` | $V$ |
| `energy(k, band=0)` | $E_n(k)$ |
| `velocity(k, band=0)` | $`\frac1\hbar\, dE_n/dk`$, from the state's mean momentum |
| `width`, `gap` | of the lowest band, $E_0(\pi/d) - E_0(0)$, and from it to the next one at $k = \pi/d$ |
| `bloch_period(force)` | $h/(\lvert\texttt{force}\rvert\cdot d)$ |
| `swing(force)` | $\texttt{width}/\lvert\texttt{force}\rvert$, how far a packet of the lowest band swings along the force |
| `zener(force)` | the Landau–Zener share that crosses to the next band on each pass of $k = \pi/d$, $e^{-\texttt{gap}^2\cdot m\cdot d/(4\hbar^2\lvert\texttt{force}\rvert)}$: both bands taken as straight lines that would cross there, as in a weak lattice |
| `packet(grid, x0=0, sigma=1, k0=0, band=0)` | a normalised packet within one band, with weight $e^{-\sigma^2(k-k_0)^2}$ over its $k$, so about `sigma` wide round `x0` |
| `populations(psi, grid, count=3)` | the share of `psi` in each of the lowest bands |

`packet` and `populations` need a periodic grid that holds a whole number of periods. A constant force is a term $-\texttt{force}\cdot x$ in the potential
given to `evolve1d`.

## `grover`

Searching `items` places, `marked` of which are right, after Grover. The state starts as the even sum over all places. A step has two
halves: the oracle turns the marked amplitudes over, and then every amplitude is reflected about the mean.

`grover.search(items, marked=1)`:

| Member | Value |
|---|---|
| `angle` | $\theta = \arcsin\sqrt{\texttt{marked}/\texttt{items}}$ |
| `best` | the number of whole steps that brings the state nearest the top of its first rise: $(2k + 1)\theta$ nearest $\pi/2$, the smaller $k$ of two that tie |
| `amplitudes(steps)` | `{marked, rest}`: the complex amplitude of one marked place and of one other. After $k$ whole steps $\sin((2k + 1)\theta)/\sqrt{\texttt{marked}}$ and $\cos((2k + 1)\theta)/\sqrt{\texttt{items} - \texttt{marked}}$. In between, the first half of a step is $e^{i\varphi P}$ with $P$ onto the marked places and the second $e^{-i\varphi(1 - \lvert s\rangle\langle s\rvert)}$ with $s$ the even sum, each with $\varphi$ going from 0 to $\pi$, so the state in between is a real one too |
| `success(steps)` | the chance that a look finds a marked place |
| `classical(looks)` | the chance to have found one after opening so many different places at random |

## `shor`

Shor's algorithm for small numbers, computed classically. `base` is $a$, `modulus` is $N$ (2 to 8192), and `qubits` is the length $t$ of the
register that holds the exponent, 1 to 26, with $\texttt{size} = 2^t$.

| Function | Value |
|---|---|
| `power(base, exponent, modulus)` | $a^x \bmod N$ |
| `order(base, modulus)` | the period $r$: the smallest $r \ge 1$ with $a^r = 1 \bmod N$, found by trying. It needs $\gcd(a, N) = 1$ |
| `qubits(modulus)` | the smallest $t$ with $2^t \ge N^2$ |
| `convergents(reading, qubits, modulus)` | the convergents `[p, q]` of the continued fraction of $\texttt{reading}/\texttt{size}$ with $q < N$, in order |
| `period(reading, qubits, base, modulus)` | the smallest of those $q$ with $a^q = 1 \bmod N$, or 0 where there is none |
| `factors(base, period, modulus)` | `[f, N/f]`, the smaller one first, from $\gcd(a^{\texttt{period}/2} \mp1, N)$; empty for a period that is odd or 0, or where both are trivial |
| `chance(base, modulus, qubits=…)` | the chance that one run, read as above and with no second try, gives factors |

`shor.register(period, qubits)`: the exponent's register once the values $a^x$ have been computed beside it. Finding one value leaves the comb
$\texttt{offset},\ \texttt{offset} + r,\ \texttt{offset} + 2r,\ \dots$, and the Fourier transform takes $|x\rangle$ to $\sum_c e^{2\pi ixc/\texttt{size}}|c\rangle/\sqrt{\texttt{size}}$.

| Member | Value |
|---|---|
| `size` | $2^t$ |
| `teeth(offset=0)` | how many teeth that comb has |
| `amplitude(reading, offset=0, teeth=all)` | of `reading` after the transform, for the comb's first `teeth` alone, normalised |
| `probability(reading)` | averaged over the offsets as they turn up |
| `probabilities()` | all of them |

## `ions`

The gate of Sørensen and Mølmer on two ions that share one mode of motion, in the Lamb–Dicke limit:
$`H = \hbar\cdot\texttt{coupling}\cdot J\, (a^\dagger e^{i\delta t} + a\, e^{-i\delta t})`$, with $J = (\sigma_{x1} + \sigma_{x2})/2$ and $\delta = \texttt{detuning}$, starting from both ions in 0. The part of the
state with $J = m$ is pushed round a circle in phase space, and picks up a phase that goes with the area.

`ions.gate(coupling, detuning, nbar=0, heating=0)`: the mode starts thermal with `nbar` quanta and gains `heating` quanta per unit of time from
a noisy field.

| Member | Value |
|---|---|
| `radius`, `loop_time` | of the circle for $m = 1$: $\texttt{coupling}/\lvert\delta\rvert$ and $2\pi/\lvert\delta\rvert$ |
| `displacement(t)` | $\alpha = -(\texttt{coupling}/\delta)(e^{i\delta t} - 1)$; the part $m$ sits at $m\alpha$ |
| `phase(t)` | $\Theta = \texttt{radius}^2(\delta t - \sin\delta t)$; the part $m$ has turned by $m^2\Theta$ |
| `blur(t)` | $\Gamma$: what the motion still knows of the spins. The coherence between $m$ and $m'$ is down by $e^{-\Gamma(m - m')^2}$, $`\Gamma = \lvert\alpha\rvert^2(\texttt{nbar} + \tfrac12) + \texttt{heating}\cdot\int\lvert\alpha(s) - \alpha(t)\rvert^2\,ds`$ |
| `populations(t)` | `{both0, odd, both1}` |
| `fidelity(t)` | with the entangled state that a closed loop with $\lvert\Theta\rvert = \pi/2$ makes, $(\lvert00\rangle + i\lvert11\rangle)/\sqrt{2}$ up to a phase for $\delta > 0$: $(3 + e^{-4\Gamma} + 4e^{-\Gamma} \sin\lvert\Theta\rvert)/8$. Above ½ the ions are entangled |

`ions.design(coupling, loops=1)`: `{detuning, time}` for a gate of so many loops, $\delta = 2\cdot\texttt{coupling}\cdot\sqrt{\texttt{loops}}$ and $2\pi\cdot\texttt{loops}/\delta$.

## `zeno`

A state that is looked at `n` times at equal intervals, each look asking only whether it is still there.

| Function | Value |
|---|---|
| `driven(n, angle=π)` | a two-level atom driven through `angle` in all: found in its first state at every look, $\cos^{2n}(\texttt{angle}/2n)$ |
| `population(n, angle=π)` | found there at the last look, whatever the others said: $(1 + \cos^n(\texttt{angle}/n))/2$, as in Itano and others, *Physical Review A* 41, 2295 (1990) |
| `decay(rate, width, detuning=0)` | a level that decays into a Lorentz-shaped band of half-width `width` whose centre lies `detuning` away, at `rate` where that band is wide and centred |

| Member of `decay` | Value |
|---|---|
| `amplitude(t)` | $e^{-\mu t/2}(\cosh(Dt/2) + (\mu/D) \sinh(Dt/2))$, $\mu = \texttt{width} - i\cdot\texttt{detuning}$, $D = \sqrt{\mu^2 - 2\cdot\texttt{rate}\cdot\texttt{width}}$; exact |
| `survival(t)` | its modulus squared, $`1 - (t/\texttt{zeno\_time})^2`$ at first |
| `zeno_time` | $\sqrt{2/(\texttt{rate}\cdot\texttt{width})}$ |
| `golden` | the golden-rule rate, $\texttt{rate}/(1 + (\texttt{detuning}/\texttt{width})^2)$ |
| `watched(t, n)` | still there at each of `n` looks up to `t`: $\texttt{survival}(t/n)^n$ |
| `watched_rate(interval)` | the decay rate that looks so far apart give, $-\ln(\texttt{survival}(\texttt{interval}))/\texttt{interval}$ |

## `hbt`

Atoms counted in pairs after they have flown from a small source, after Hanbury Brown and Twiss. The source is Gaussian and thermal, far
from condensing, and the flight long enough that the cloud has outgrown it many times.

| Function | Value |
|---|---|
| `length(size, t, m=1, hbar=1)` | how far apart two atoms still show their kind, $\hbar t/(m\cdot\texttt{size})$, with `size` the standard deviation of the source along that axis |
| `g2(distance, length, statistics="bosons", blur=0, axes=1)` | pairs at this distance against pairs of unrelated atoms: $1 \pm e^{-\texttt{distance}^2/\texttt{length}^2}$, plus for `"bosons"`, minus for `"fermions"`, and 1 for `"coherent"` atoms from a condensate. With each position off by a normal error `blur` along each of `axes` axes, $\texttt{length}^2$ in the exponent goes to $w^2 = \texttt{length}^2 + 4\cdot\texttt{blur}^2$ and the bump is $(\texttt{length}/w)^\texttt{axes}$ as high |
| `filling(density, length, axes=1)` | how full the fullest state is on average, $\texttt{density}\cdot(\sqrt{2\pi}\cdot\texttt{length})^\texttt{axes}$. For fermions it cannot exceed 1 |

## `spin`

A spin $j$, or $n = 2j$ spins of one half that act as one. States and matrices run from $m = j$ down to $-j$.

| Function | Value |
|---|---|
| `matrices(j)` | `{x, y, z}`, the matrices of $J_x$, $J_y$ and $J_z$ for $\hbar = 1$. In Python and Julia `x` and `z` are real arrays; in JavaScript each is `{ re, im }` |
| `rotation(j, angle)` | the real matrix $`\langle j\,m'\vert e^{-i\cdot\texttt{angle}\cdot J_y}\vert j\,m\rangle`$, rows $m'$; row by row in JavaScript. Its squares are the chances to find $m'$ along an axis tilted by `angle` |
| `kernel(j, s=0)` | $\Delta_m$, for which the picture on the sphere is $W(\theta, \varphi) = \sum_m \Delta_m p_m(\theta, \varphi)$, with $p_m$ the chance to find $m$ along that direction. $W$ averages to $1/(2j + 1)$ over the sphere, and $\sum\Delta_m = 1$. $s = 0$ is the Wigner function, $-1$ the Husimi function, for which only $\Delta_j = 1$ is left, and `1` the P function, for which they are $(-1)^{j-m}\cdot C(2j+1, j-m+1)$. More below |
| `twisted(n, angle)` | the state after $e^{-i\cdot\texttt{angle}\cdot J_z^2}$ on `n` spins that all point along x |
| `twist(n, angle)` | its moments, in closed form (Kitagawa and Ueda, *Physical Review A* 47, 5138 (1993)), below |

| Of `twist` | |
|---|---|
| `mean` | $\langle J_x\rangle/j = \cos^{n-1}(\texttt{angle})$ |
| `least`, `most` | the variances across x along the quietest and the noisiest direction, over $n/4$, that of independent spins |
| `tilt` | the angle of the noisiest direction from y towards z |
| `wineland` | $\texttt{least}/\texttt{mean}^2$: the squared error of an angle read from these spins, against $1/n$ for independent ones. Below 1 it beats the standard quantum limit. Infinite where $\texttt{mean}^2$ vanishes or is too small for a double; for two spins it is $1/(1+\lvert\sin(\texttt{angle})\rvert)$ right up to there |

| Function | Value |
|---|---|
| `evolve(state, t, field=(0, 0, 0), twist=0)` | the state after $e^{-iHt}$, $`H = \sum \texttt{field}_a J_a + \sum \texttt{twist}_{ab} J_a J_b`$ with $a$ and $b$ over `x, y, z` and `twist` a symmetric matrix of three rows. One-axis twisting has `twist_zz = 1` alone, two-axis twisting `twist_yz = twist_zy = 1`, for which spins along x get quieter along z and louder along y, their variances by $e^{\mp2nt}$ at first |
| `moments(state)` | `{arrow, spread}`: $\langle J\rangle/j$, and the covariances of $J_x$, $J_y$ and $J_z$ over $n/4$, as a matrix of three rows |
| `squeezing(state)` | what `twist` gives, for any state: `mean` is the length of the arrow, `least` and `most` are across it, and `tilt` is the angle from $\hat z \times \texttt{arrow}$ towards $\texttt{arrow} \times (\hat z \times \texttt{arrow})$, which for an arrow along x is from y towards z. Also `fisher`, the largest eigenvalue of `spread`: the quantum Fisher information of a pure state over `n`, so that the best measurement reads an angle with a squared error $1/(n\cdot\texttt{fisher})$. It is 1 for independent spins and at most `n`. Where `mean` is below 1e-9 the directions are those across x, and `wineland` is infinite |

In JavaScript the state comes first, then one options object: `evolve(state, { t, field, twist })`. States are normalised first in `moments` and
`squeezing`. A state is a list of 2 to 1001 numbers. `evolve` is a Taylor series in steps of at most 2 radians of the fastest part, good to about
$10^{-16}\cdot\sqrt{\texttt{steps}}$, and refuses more than 100000 radians in all.

The pictures on the sphere come from the multipoles of the state, $`W_s = \sum_k c_k^{-s}\, (\text{part of rank } k \text{ of } W_0)`$, with
$`c_k = \langle j\,j;\, k\,0\,|\,j\,j\rangle`$, $c_k^2 = \prod_{i=1}^{k} (2j+1-i)/(2j+1+i)$, the share that a sharp arrow has of its $k$-th multipole (Várilly and Gracia-Bondía,
*Annals of Physics* 190, 107 (1989); Koczor, Zeier and Glaser, *Physical Review A* 101, 022318 (2020)). Ranks above $2j$ are no part of the state: a P
function is only fixed up to them, and here they are zero. The finest rank is weighed by $c_{2j}^{-s} = C(4j+1, 2j)^{s/2}$, about $2^{2js}$, so that for $s > 0$ a picture
of many spins magnifies the last digits of the state by that much.

`j` goes up to 200, `n` from 2 to 1000, and `s` from −1 to 1.

## `condensate`

`condensate.slab_mode(height, coupling, density, k, profile="periodic", m=1, hbar=1)` gives the sound mode of a slab with thickness $H$ (`height`), contact strength $g$ in three dimensions (`coupling`), areal density $n$ (`density`) and signed in-plane wave number $k$. In JavaScript call `condensate.slabMode({ height, coupling, density, k, profile, m, hbar })`. Julia uses `Condensate.slab_mode` with keywords, Wolfram uses `CondensateSlabMode` and Rust takes `AxialProfile::Periodic` or `AxialProfile::Sine`. All numerical inputs must be finite. The thickness, density, mass and $\hbar$ must be positive. The coupling may be zero or positive.

| Result | Meaning |
|---|---|
| `overlap` | Integral of the fourth power of the normalised axial wave's magnitude. This is $1/H$ for `"periodic"` and $3/(2H)$ for `"sine"` |
| `planar`, `mu` | Effective planar coupling $g_2=g\cdot\texttt{overlap}$ and interaction energy $\mu=g_2 n$ |
| `speed`, `omega` | Long-wave sound speed $c=\sqrt{\mu/m}$ and angular frequency $\lvert k\rvert\sqrt{c^2+(\hbar k/(2m))^2}$ |

The periodic mode is uniform. Doubling $g$ and $H$ together preserves the whole dispersion at fixed areal density. The sine is the frozen hard-wall mode $\sqrt{2/H}\sin(\pi z/H)$. Interactions can change this profile when their energy approaches the axial level spacing. These are separate stationary slabs. A moving boundary can excite other modes.

`condensate.trap(atoms, axial, radial, a=0, m=1, hbar=1)`: bosons in a harmonic trap with the angular frequencies `axial` along one axis and
`radial` across it, for many atoms. `a` is the scattering length. With `a = 0` the gas is ideal. Otherwise the condensate has its
Thomas–Fermi shape and interactions act on the condensed share to first order; the thermal cloud keeps the shape of an ideal one.
Temperatures `t` are shares of the ideal gas's critical temperature.

| Member | Value |
|---|---|
| `omega`, `length` | $\bar\omega = (\texttt{axial}\cdot\texttt{radial}^2)^{1/3}$ and $\sqrt{\hbar/m\bar\omega}$ |
| `kTc` | $\hbar\bar\omega(\texttt{atoms}/\zeta(3))^{1/3}$ |
| `chemical(share)` | $\mu = \tfrac12 \hbar\bar\omega(15\cdot\texttt{share}\cdot\texttt{atoms}\cdot a/\texttt{length})^{2/5}$ |
| `eta` | $\texttt{chemical}(1)/\texttt{kTc}$ |
| `fraction(t)` | the condensed share $f$: $f = 1 - t^3 - (\zeta(2)/\zeta(3))\cdot\texttt{eta}\cdot t^2\cdot f^{2/5}$, and 0 from $t = 1$ |
| `fugacity(t)` | 1 up to $t = 1$, then $`\mathrm{Li}_3(z) = \zeta(3)/t^3`$ |
| `scales(flight)` | how many times the condensate has grown along the axis and across it since the trap went off: $\sqrt{1 + \omega^2\cdot\texttt{flight}^2}$ each when ideal, and otherwise $\ddot b_i = \omega_i^2/(b_i\cdot b_\text{axial}\cdot b_\text{radial}^2)$ (Castin and Dum, *Physical Review Letters* 77, 5315 (1996)) |
| `cloud(t, flight=0)` | the thermal cloud's two widths, $\sqrt{kT/m}\cdot\sqrt{1 + \omega^2\cdot\texttt{flight}^2}/\omega$ |
| `core(t, flight=0)` | the condensate's: Thomas–Fermi radii, or standard deviations when ideal |
| `column(x, y, t, flight=0)` | atoms per area seen from the side, `{thermal, core}`, with `x` along the axis: a row for each `x` |

`condensate.polylog(order, z)`: $`\mathrm{Li}_2`$, $`\mathrm{Li}_3`$ or $`\mathrm{Li}_4`$ for $0 \le z \le 1$.

## `fermi`

`fermi.trap(atoms, axial, radial, m=1, hbar=1)`: fermions of one spin state in the same trap, for many atoms. They do not interact, which cold fermions of one spin state hardly do.
Temperatures `t` are shares of the Fermi temperature, and may be 0. Below `t = 1e-9` the gas is taken at 0.

| Member | Value |
|---|---|
| `omega` | $\bar\omega = (\texttt{axial}\cdot\texttt{radial}^2)^{1/3}$ |
| `EF` | the Fermi energy, $\hbar\bar\omega(6\cdot\texttt{atoms})^{1/3}$, which is $kT_F$ |
| `chemical(t)` | $\mu$, from $6t^3F_3(\mu/kT) = 1$ |
| `occupation(E, t)` | the share of a level of the energy $E$ that is filled, $`1/(e^{(E-\mu)/kT} + 1)`$; at `t = 0` it is 1 below `EF`, 0 above it and ½ there |
| `energy(t)` | the mean energy of an atom, $3kT\cdot F_4(\mu/kT)/F_3(\mu/kT)$, and $\tfrac34\texttt{EF}$ at 0 |
| `edge(flight=0)` | the Fermi radii along the axis and across it, $`\sqrt{2\cdot\texttt{EF}/m}\cdot\sqrt{1 + \omega^2\cdot\texttt{flight}^2}/\omega`$ |
| `cloud(t, flight=0)` | the cloud's two widths as standard deviations, $`\sqrt{\texttt{energy}/3m}\cdot\sqrt{1 + \omega^2\cdot\texttt{flight}^2}/\omega`$ |
| `column(x, y, t, flight=0)` | atoms per area seen from the side, with `x` along the axis: a row for each `x` |

`fermi.integral(order, u)`: $`F_s(u) = \frac{1}{(s-1)!}\int_0^\infty \frac{x^{s-1}}{e^{x-u} + 1}dx = -\mathrm{Li}_s(-e^u)`$ for the orders 2, 3 and 4 and any $u$.

## `cooling`

`cooling.trap(detuning, saturation, gradient=0, waist=inf, moment=1, gamma=1, k=1, hbar=1)`: an atom in six beams of circular light along $x$, $y$ and $z$, and in a field.
`detuning` is the light's angular frequency less that of the atom's line, `saturation` the brightness of each beam in the middle against the saturation intensity, `waist` the
radius at which it has $1/e^2$ of that, and `gamma` the rate at which an excited atom decays. The atom has one state below and three above, $m = -1$, 0 and 1 along the field, which moves their lines by
`moment`$\cdot B/\hbar$ times $m$. `gradient` is that of the field along the coils' axis $z$: $B = \texttt{gradient}\cdot(-x/2, -y/2, z)$. [Laser cooling](../docs/laser-cooling.md) derives it all.

| Member | Value |
|---|---|
| `rates(position, velocity)` | the photons that it takes a unit of time from the beams that push along $+x$, $-x$, $+y$, $-y$, $+z$ and $-z$ |
| `force(position, velocity)` | $\hbar k$ times the difference of each pair of rates |
| `damping`, `stiffness` | $\alpha = -8\hbar k^2 s(\delta/\gamma)/(1 + 6s + 4\delta^2/\gamma^2)^2$ and $\kappa = \alpha\cdot\texttt{moment}\cdot\texttt{gradient}/\hbar k$: slow atoms near the middle feel $-\alpha v - \kappa z$ along $z$, and half of $\kappa$ along $x$ and $y$ |
| `kT` | where the kicks of single photons and the friction balance: $\hbar\gamma(1 + 6s + 4\delta^2/\gamma^2)/(8\lvert\delta\rvert/\gamma)$ below the line, and infinite on it or above |

A beam of the brightness $s$ that turns with the cosine $c$ to the field (its helicity is $+1$ along $z$ and $-1$ along $x$ and $y$; a point without a field counts as one with a field along $z$) is divided into the shares
$(1 + c)^2/4$, $(1 - c^2)/2$ and $(1 - c)^2/4$ for $m = 1$, 0 and $-1$. Each of the 18 parts is taken at the rate

```math
\frac{\gamma}{2}\,\frac{s_i}{1 + S_i + 4d_i^2},\qquad S_i = \sum_j\frac{s_j}{1 + 4(d_i - d_j)^2/(1 + S/2)},\qquad S = \sum_j s_j,
```

with $d_i$ its detuning in units of `gamma` as the atom sees it.

`cooling.coldest(saturation=0, gamma=1, hbar=1)`: the `detuning` at which `kT` is lowest, $-\frac\gamma2\sqrt{1 + 6s}$, and that `kT`, $\frac{\hbar\gamma}{2}\sqrt{1 + 6s}$.

## `teleport`

Alice holds a qubit with the arrow `v` and half of a pair in the state $(|00\rangle + |11\rangle)/\sqrt{2}$, mixed with white noise so that a share `quality` of
its correlation is left. She measures her two qubits together and gets one of four answers, each with chance ¼ whatever `v` is: 0 for
$|00\rangle + |11\rangle$, 1 for $|00\rangle - |11\rangle$, 2 for $|01\rangle + |10\rangle$, 3 for $|01\rangle - |10\rangle$.

| Function | Value |
|---|---|
| `arrows(v, quality=1)` | Bob's arrow after each answer, before he does anything: $\texttt{quality}\cdot v$, turned half round about nothing, z, x or y. They add up to zero, so without the answer his qubit says nothing |
| `fix(v, answer)` | the same half turn again, which is what Bob does when he hears the answer |
| `fidelity(quality=1)` | how well the state that arrives matches a pure one that was sent, $(1 + \texttt{quality})/2$. Measuring and telling reaches 2/3, so a pair is of use from `quality = 1/3` |
| `register(psi, answers)` | $n$ qubits sent one by one, each with a pair and an answer of its own: Bob's $2^n$ amplitudes before he does anything, up to a phase of the whole. `answers[0]` belongs to the first qubit, which is the first binary digit of an amplitude's number. $\sigma$ being 1, $\sigma_z$, $\sigma_x$ and $\sigma_y$ for the four answers, this is $(\sigma_{a_1}\otimes\sigma_{a_2}\otimes\ldots)\psi$, so the same call undoes it. `psi` need not be normalised, and may hold an entangled state |
| `intact(quality=1, qubits=1)` | the chance that so many pairs all do what perfect ones do, $((1 + 3\cdot\texttt{quality})/4)^\texttt{qubits}$. No state of a register arrives with a lower fidelity |
| `swap(first=1, second=1)` | entanglement swapping: two pairs of these qualities, and a measurement of one half of each together. A row for each answer with $\langle\sigma_x\sigma_x\rangle$, $\langle\sigma_y\sigma_y\rangle$ and $\langle\sigma_z\sigma_z\rangle$ of the other two halves. The rows add up to zero |

## `bragg`

Atoms in a lattice of light that is switched on for a moment. The lattice stands still and $k$ is half its wavenumber; momenta count in $\hbar k$,
rates in $\omega_r = \hbar k^2/2M$ and times in $1/\omega_r$. The state of momentum $m + \texttt{offset}$ has energy $(m + \texttt{offset})^2$, and the light couples $m$ to
$m \pm2$ with $\Omega(t)/2$, $\Omega$ being the two-photon Rabi frequency $\Omega_1\Omega_2/2\Delta$, as in Müller, Chiow and Chu, *Physical Review A* 77, 023609 (2008).
Every atom starts in $m = -\texttt{order}$, and $m = +\texttt{order}$ is where a Bragg pulse takes it.

`bragg.pulse(order, rabi, width, shape="gaussian", step=0.05, zeros=3, tones=[(1, 0, 0)])`: `rabi` is the peak of $\Omega$. With $t$ from the middle of the
pulse, $\Omega/\texttt{rabi}$ is

| `shape` | | from `start` to `end` |
|---|---|---|
| `gaussian` | $e^{-t^2/(2\cdot\texttt{width}^2)}$ | $\pm5\cdot\texttt{width}$ |
| `sine` | $\cos^2(\pi t/\texttt{width})$ | $\pm \texttt{width}/2$ |
| `square` | 1 | $\pm \texttt{width}/2$ |
| `sinc` | $\sin(x)/x$, $x = 2\pi\cdot\texttt{zeros}\cdot t/\texttt{width}$ | $\pm \texttt{width}/2$, with that many zeros to either side |
| `reburp` | $\sum a_n \cos(2\pi nt/\texttt{width})$, $n$ from 0 to 15, $a_n$ the sizes in arXiv:2411.09284 over their sum, 6.24 | $\pm \texttt{width}/2$ |

`tones` make one pulse out of several lattices that move past each other: each is `(share, rate, phase)`, and what takes $m$ to $m + 2$ is then
$\frac{\Omega(t)}{2} \cdot \sum \texttt{share}\cdot e^{-i(\texttt{rate}\cdot t + \texttt{phase})}$, with its conjugate for the way back. A tone's resonance is at $\texttt{offset} = \texttt{rate}/4$ for every order, and its phase
is that of a lattice $\cos(2kz - \texttt{rate}\cdot t - \texttt{phase})$. Two with half each at $\pm \texttt{rate}$ and $\pm \texttt{phase}$ are a pulse times $\cos(\texttt{rate}\cdot t + \texttt{phase})$.

| Member | Value |
|---|---|
| `start`, `end`, `area` | `area` is $`\int\Omega\,dt`$, for a Gaussian without its cut ends. For order 1 in a long pulse a mirror has $\pi$, or that much in each tone |
| `envelope(t)` | $\Omega(t)$, 0 outside the pulse, without the tones |
| `drive(t)` | $\Omega(t)$ with them, a complex number |
| `amplitudes(offset=0, t=end)` | of all the states kept: `orders`, from $-(N - 1)$ to $N - 1$ in steps of 2, and in Python `psi`, in JavaScript `re` and `im` |
| `transfer(offset=0)` | the share in `+order` at the end; an array of offsets gives an array |
| `trace(times, offset=0)` | `orders`, and `rows`: every state's share at each of the times, which must not go back |

The states reach 4 pairs past

```math
p = \sqrt{\texttt{rabi}\cdot\sum|\texttt{share}| + \texttt{order}^2} + \max(|\texttt{offset}|, |\texttt{rate}|/4),
```

with the largest `|rate|`: tones can hand an atom on
from one to the next. Between free phases, which are exact, the light acts at six points of every step, a
splitting of fourth order (Blanes and Moan, *Journal of Computational and Applied Mathematics* 142, 313, 2002). Steps are no longer than `step`, nor than
$\min(40\cdot\texttt{step}, 8)/(\texttt{rabi}\cdot\sum|\texttt{share}|)$, $\min(40\cdot\texttt{step}, 4)$ over the largest gap in energy between neighbours that matter, $4(p + 1)$,
a third of the width of a Gaussian, a twelfth of a sine, a twelfth of a sinc over the larger of `zeros` and 1, and a 180th of a reburp. With the default `step` shares are good to about 1e-7 for order 1, and to 1e-5 for order 5 at `rabi` 38.

| Function | Value |
|---|---|
| `effective_rabi(order, rabi)` | $`\texttt{rabi}^n / \big(8^{n-1}\, (n-1)!^2\big)`$, the lowest order in `rabi`, for a pulse much longer than $1/\omega_r$ |
| `two_level(order, rabi, time, offset=0)` | the share a square pulse transfers where only the two states matter: $w^2/s^2\cdot\sin^2(st/2)$, $w$ that rate and $s^2 = w^2 + (4\cdot\texttt{order}\cdot\texttt{offset})^2$ |

## Small systems

`matrix`, `levels`, `perturb`, `density`, `lindblad`, `fock` and `hubbard` work on states that are short lists and on matrices over them. They are made for up to about 60 states
with a density matrix and 200 with a state alone, and `hubbard` for up to 10 000.

* A state is a list of amplitudes and need not be normalised, except where it says so. A matrix is square: an `(n, n)` array in Python, a matrix in Julia and the Wolfram
  Language, and in JavaScript and Rust a flat list, row by row. In JavaScript that is `{ re, im }`, or a plain list where it is real.
* Of several systems side by side the index of the last runs fastest: $`|a\,b\,c\rangle`$ has the place $(a\cdot n_B + b)\cdot n_C + c$. That is the order of `kron`.
* `density.expect`, `lindblad.evolve` and `stepper.step` take a state in place of `rho`, and it stands for $|\psi\rangle\langle\psi|$. The others need the matrix, which `density.pure` makes
  of a state: in a flat list, four amplitudes and a matrix of two rows look the same. In those three a single number is a matrix.
* `H` must be Hermitian, to within 1e-10 of its largest entry.
* In JavaScript the state or matrix comes first and settings follow as one object: `density.reduce(psi, { dims, keep })`. `matrix.evolve`, all of `lindblad` and `levels`, and `hubbard.chain` take
  one object: `lindblad.evolve({ H, jumps, rho, times, hbar })`, `levels.follow({ H, values })`. `perturb.expand(H0, V, { level, order, within })`, `perturb.mixing(H0, V, { level })` and `series.at(strength, { order })` take the matrices and the strength first. A chain's members are positional, and so is `mu` in `hubbard.lobe(mu, { filling })`. `matrix.kron(A, B)`, `density.expect(rho, A)`, `fock.coherent(alpha, size)` and
  `fock.poisson(mean, n)` stay positional.
* Parts and jumps (`keep`, `jump`) count from 0, and from 1 in Julia and the Wolfram Language.
* One entry for each time comes back as an array with the time first, and in JavaScript as a list.
* In the Wolfram Language exact input gives exact answers, and a symbol stands for a real number.

## `matrix`

| Function | Value |
|---|---|
| `eigh(H)` | `{values, vectors}`: the eigenvalues, ascending, and the eigenvectors as columns, orthonormal. The first of the largest entries of each vector (to a part in 10⁶) is real and positive |
| `evolve(H, psi, t, hbar=1)` | $e^{-iHt/\hbar} \psi$ at one time or at each of several, which need no order. The norm stays what it was |
| `kron(A, B)` | the matrix of `A` on the first system and `B` on the second |

JavaScript and Rust, which have no matrices of their own, also have `multiply(A, B)`, `dagger(A)` for the conjugate transpose, and
`sum([[factor, A], …])`, in JavaScript with factors that may be `{ re, im }`.

## `levels`

A few levels whose matrix changes. `H` is a function that gives a Hermitian matrix, as `matrix.eigh` takes it.

| Function | Value |
|---|---|
| `evolve(H, psi, times, hbar=1, start=0, step=None)` | the state at each of the times, from `psi` at the time `start`, under `H(t)`. The times must not go back. Each step is one exponential, so the norm stays what it was |
| `follow(H, values)` | `{values, vectors}`: the eigenvalues at each of the `values` of a parameter, and the eigenvectors as columns, where a level keeps its place in the list all along and its state goes on smoothly. In JavaScript, Rust and Julia a list with one entry for each value |

`evolve` steps with Magnus' expansion to sixth order (Blanes, Casas, Oteo and Ros, *Physics Reports* 470, 151 (2009)), at three places in each step. The expansion to fourth order at
the same places says how far off a step is, and its length is chosen to keep that below 1e-10 of the state. The first step is a hundredth of the time from `start` to the last of
the times, and no later one is longer; `step` sets that length by hand, for an `H` that is still for long and then changes for a moment.
Steps are counted from one of the times to the next, so only what lies between them matters, however late or early the clock starts. `H` is still asked with the time on that clock, and a number near 1.7e9,
such as the seconds since 1970, tells apart only times 2.4e-7 from each other. For an `H` that changes faster, let the clock start near 0.

In `follow` the levels start in the order of their energies, with the phases of `matrix.eigh`. If some are equal there, they are what they become just after. At the next value each
line goes on in the state that holds most of the last one, with the phase that makes their product real and positive. Where that leaves a doubt, because a state holds less than ¾ of
the last one or two lines have changed places, `follow` looks halfway, and again halfway, until it is settled or no number lies between. So two lines cross only where the levels
meet, to within 1e-9 of the largest level. Lines that cross and cross back between two of the `values` end where they began, and `follow` does not notice. For a complex `H` the phase is
that of parallel transport from one of the `values` to the next, and gathers a geometric phase as the steps become small.

## `perturb`

Perturbation theory for $H_0 + \lambda V$, with two Hermitian matrices and a real strength $\lambda$. [Its page](../docs/perturbation.md) derives it.

| Function | Value |
|---|---|
| `expand(H0, V, level, order=2, within=0)` | a series about the level `level` of `H0`, counted from the lowest as 0 (as 1 in Julia and the Wolfram Language), up to the power `order` of the strength, 200 at most. Levels equal to it, to within 1e-9 of the distance between the lowest and the highest, are taken together with it, one after the other, and so are those at most `within` away |
| `mixing(H0, V, level)` | `{levels, amplitudes, parts}`: every other level, how much of its state the first order mixes in, $V_{kn}/(E_n - E_k)$, and what it adds to the second order of the energy, $\lvert V_{kn}\rvert^2/(E_n - E_k)$. An error if another level is equal |
| `radius(coefficients)` | `{radius, angle, error}`: the strength up to which a series with these coefficients, from order 0 on, works; the angle in the complex plane, from 0 to $\pi$, at which it meets what stops it; and how far the radius moves without the last sixth of the coefficients. An estimate, which needs the orders 0 to 8 at least and is better with 40. `Infinity` where the coefficients come to nothing. For levels taken together give it the entries of `h`, one at a time: in the sum of the energies parts that diverge can cancel |

| Member of a series | Value |
|---|---|
| `levels`, `order` | which levels are taken together, and the highest power |
| `energies` | the coefficients of the energy, `order + 1` of them. For levels taken together, of the sum of their energies |
| `h` | the coefficients of the matrix whose eigenvalues are the energies: one row for each of `levels`, Hermitian in every order |
| `states` | the coefficients of the states, as columns, at right angles and of length 1 in every order |
| `at(strength, order=None)` | `{values, vectors}`: the energies, ascending, and the states of the sum up to an order, all of them if none is given. Each state has length 1 and the phase of `matrix.eigh` |

For a single level the state's coefficient of its old self is real in every order. Among equal levels of `H0`, `h` and `states` are in the basis that `matrix.eigh(H0)` gives, and `at` does not depend on which that is.
`expand` goes by Bloch's recursion for a group of levels and then makes it Hermitian, as canonical perturbation theory (Schrieffer and Wolff) has it. `radius` fits the pattern that a square root leaves in the
coefficients, $c_k \sim k^{-3/2}\cos(k\varphi + \delta)/r^k$, and takes a series in the square of the strength as one.

## `density`

| Function | Value |
|---|---|
| `pure(psi)` | $\lvert\psi\rangle\langle\psi\rvert$ |
| `reduce(psi, dims, keep)` | the matrix of the parts `keep` of a system in the state $\psi$, the rest summed over. `dims` lists the number of states of each part, and `keep` is one part or several, in the order wanted |
| `partial_trace(rho, dims, keep)` | the same for a system that has a matrix |
| `expect(rho, A)` | $`\mathrm{Tr}\,\rho A`$, or $\langle\psi\vert A\vert\psi\rangle$ for a state; a complex number, not divided by the trace |
| `purity(rho)` | $`\mathrm{Tr}\,\rho^2/(\mathrm{Tr}\,\rho)^2`$: 1 for a state, $1/n$ for an even mixture |
| `entropy(rho, base=2)` | $`-\mathrm{Tr}\,\rho\log\rho`$ of $`\rho/\mathrm{Tr}\,\rho`$ |
| `concurrence(psi)` | for two qubits in a pure state, $2\lvert\psi_{00}\psi_{11} - \psi_{01}\psi_{10}\rvert/\langle\psi\vert\psi\rangle$ |

## `lindblad`

$`d\rho/dt = -\frac i\hbar[H, \rho] + \sum \big(L\rho L^\dagger - \tfrac12\{L^\dagger L, \rho\}\big)`$, with each of the `jumps` an $L$ that holds the root of its rate. An atom that decays at the rate
$\gamma$ has $`\sqrt\gamma\,\cdot`$ `fock.lower(2)`. Light that leaks out at the rate $\kappa$ has $\sqrt{\kappa}\cdot a$; surroundings that hold $\bar n$ quanta make it $\sqrt{\kappa(\bar n+1)}\cdot a$ and $\sqrt{\kappa\bar n}\cdot a^\dagger$.

| Function | Value |
|---|---|
| `evolve(H, jumps, rho, times, hbar=1)` | $\rho$ at each of the times, which start at 0 or later and must not go back. `rho` is at time 0. It may be any square matrix, such as the $A\rho$ that a correlation in time starts from |
| `stepper(H, jumps, dt, hbar=1)` | `.step(rho, steps=1)` gives $\rho$ a time $\texttt{steps}\cdot dt$ later |
| `steady(H, jumps, hbar=1)` | the state of trace 1 that everything tends to. It is an error if there are several. What settles more slowly than 1e-10 of the fastest rate counts as never settling |
| `trajectory(H, jumps, psi, times, random, hbar=1)` | one single run from $\psi$, whose mean over many runs is `evolve`: `{states, clicks}`, with the normalised state at each of the times, and `{t, jump}` for each click up to the last |
| `monitor(H, jumps, dt, efficiency=1, drives=[], hbar=1)` | steps of a system whose jumps are watched all the time: see below |

`random` is a function that gives a number from 0 up to but not 1. It is asked when the first click comes, then which jump that is, then when the next one comes, and so on:
a click comes when the chance that there was none has fallen to the number, and the jump is the first whose share, added to those before it, passes the number.
The same numbers give the same run in every implementation. A click at exactly one of the times is in that state.

A monitor follows

```math
d\rho = ℒ\rho\,dt + \sum \sqrt{\eta_j}\, \big(L_j\rho + \rho L_j^\dagger - \langle L_j + L_j^\dagger\rangle\rho\big)\, dW_j,
```

where $ℒ\rho$ is the right side of the equation above, and its record is $r_j = \sqrt{\eta_j}\langle L_j + L_j^\dagger\rangle + dW_j/dt$, the mean of
each step. `efficiency`, from 0 to 1, is one number for all jumps or one for each. The record of a jump with 0 is 0.
`drives` are Hermitian matrices $F_k$. A step has $H + \sum u_k F_k$ in place of `H`, with the `drive` `u`, which is all 0 if left out.

| Member | Value |
|---|---|
| `step(rho, noise, drive)` | `{state, record}` after a step in which `noise` holds one number from the standard normal distribution for each jump. In JavaScript `step(rho, { noise, drive })` |
| `follow(rho, record, drive)` | the state after a step with this record. In JavaScript `follow(rho, { record, drive })` |

A state $\psi$ in place of `rho` gives a state back if every `efficiency` is 1, with its phase, and a matrix otherwise. What comes out has norm or trace 1. The middle of a jump, $`\mathrm{tr}\,L_j/n`$, tells
nothing about the state and adds $`s_j = 2\sqrt{\eta_j} \mathrm{Re}\,\mathrm{tr}\,L_j/n`$ to its record. With $ℬ_j\rho = \sqrt{\eta_j}(L_j\rho + \rho L_j^\dagger) - s_j\rho$, $y_j = r_j - s_j$ and $D = ℒ - \tfrac12 \sum ℬ_j^2$, a step is $`e^{D\,dt/2}\, e^{ℬ_1 y_1\,dt/2} \cdots e^{ℬ_n y_n\,dt} \cdots e^{ℬ_1 y_1\,dt/2}\, e^{D\,dt/2}`$, brought to trace 1, over the jumps whose efficiency is not 0. So a density matrix stays positive
whatever `dt` is. The record that a step draws is $r_j = \langle c_j + \tfrac12dt\cdot ℒ^\dagger c_j\rangle + \big(\xi_j + \tfrac12dt \sum_k C_{jk} \xi_k\big)/\sqrt{dt}$, with $c_j = \sqrt{\eta_j}(L_j + L_j^\dagger)$, $H$ in $ℒ^\dagger$ with its drives, the noise $\xi$ and
$`C_{jk} = \tfrac12 \mathrm{Re}\,\langle c_jK_k + K_k^\dagger c_j + c_kK_j + K_j^\dagger c_k\rangle - \langle c_j\rangle\langle c_k\rangle`$, $K_j = \sqrt{\eta_j} L_j$. Averaged over the noise it is `evolve` to second order in `dt` if the watched jumps commute with one another, and to first if not.
In Python and Julia the noise, the record and the drive are arrays, and a single number will do for one jump or drive. The Wolfram paclet has no exact numbers here.

## `feedback`

`feedback.filtered_moments(omega, gain, bandwidth, noise, m=1)` gives the stationary second moments and energies of a **classical** mode driven by detector noise alone. In JavaScript call `feedback.filteredMoments({ omega, gain, bandwidth, noise, m })`. Julia uses `Feedback.filtered_moments` with keywords and Wolfram uses `FeedbackFilteredMoments`. All inputs must be finite. The angular frequency $\omega$, gain $\gamma$, bandwidth $B$ and mass $m$ must be positive. The two-sided white position noise intensity $S$ (`noise`) may be zero or positive.

The oscillator displacement $x$, velocity $v$ and filtered reading $z$ obey

```math
dx=v\,dt,\qquad dz=B(x-z)\,dt+B\sqrt{S}\,dW,\qquad dv=-\omega^2x\,dt-\gamma\,dz.
```

The same Wiener increment drives the velocity and the filter output with opposite signs. Solving the stationary moment equations gives the following numbers.

| Result | Meaning |
|---|---|
| `xx`, `xv`, `xz` | $\langle x^2\rangle=\gamma S/2$ and two zero cross moments |
| `vv`, `vz`, `zz` | $(\omega^2+\gamma B)\langle x^2\rangle$, $-\gamma BS/2$ and $BS/2$ |
| `potential`, `kinetic`, `total` | $m\omega^2\langle x^2\rangle/2$, $m\langle v^2\rangle/2$ and their sum |
| `inferred` | Twice the potential energy, the estimate from displacement alone under equal energy sharing |

For positive noise the ratio `total / inferred` is $1+\gamma B/(2\omega^2)$. Widening the filter raises the kinetic energy at fixed displacement variance. With no measurement noise both energies vanish. This calculation excludes other drives, delays and quantum back-action. It gives no quantum cooling limit.

`feedback.oscillator(strength, efficiency=1, heating=0, omega=1, m=1, hbar=1)`: a harmonic oscillator whose place is watched all the time, by the jump $\sqrt{\texttt{strength}}\cdot x$, with a force that answers.
$\langle p^2\rangle$ grows by $\hbar^2(\texttt{strength} + \texttt{heating})$ a unit of time, and the record is $x$ with white noise of density $1/(4\cdot\texttt{efficiency}\cdot\texttt{strength})$. `heating` leaves no record. A state is Gaussian:
`{x, p, xx, pp, xp}`, the means, the variances and the covariance $\tfrac12\langle xp + px\rangle - \langle x\rangle\langle p\rangle$.

| Member | Value |
|---|---|
| `variances` | `{xx, pp, xp}`, where they settle whatever the record says: $\texttt{xp} = \hbar^2K/(m\omega^2 + \sqrt{m^2\omega^4 + 4\eta k\hbar^2K})$, $\texttt{xx} = \sqrt{2\texttt{xp}/(4\eta km)}$, $\texttt{pp} = m\cdot\texttt{xx}(m\omega^2 + 4\eta k\cdot\texttt{xp})$, with $k$ the strength, $\eta$ the efficiency and $K = k + \texttt{heating}$ |
| `purity` | $\sqrt{\eta k/K}$, the $`\mathrm{Tr}\,\rho^2`$ that goes with them |
| `floor` | $m\omega^2\texttt{xx} + 2\eta k\cdot\texttt{xx}\cdot\texttt{xp} + \omega\cdot\texttt{xp}$, the least mean energy that a force through these estimates can hold, however hard |
| `thermal(nbar=0)` | the state of `nbar` quanta on average |
| `energy(state)` | $(p^2 + \texttt{pp})/2m + \tfrac12 m\omega^2(x^2 + \texttt{xx})$ |
| `stepper(dt)` | steps in which the force holds still, and whose record is the mean of `x` over the step with its noise. Exact for any `dt` |
| `control(gain, stiffness)` | the force $-\texttt{gain}\cdot p - m\cdot\texttt{stiffness}\cdot x$. Left out, `stiffness` is $\omega\cdot\texttt{gain}^2/(\sqrt{4\omega^2 + \texttt{gain}^2} + 2\omega)$, which with this `gain` is the best for some price on the force squared |

| Member of a stepper | Value |
|---|---|
| `step(state, noise, force=0)` | `{state, record}`, with one number from the standard normal distribution. In JavaScript `step(state, { noise, force })` |
| `follow(state, record, force=0)` | the state after a step with this record, which is a Kalman filter. In JavaScript `follow(state, { record, force })` |

| Member of a control | Value |
|---|---|
| `gain`, `stiffness` | as given, or as chosen |
| `force(state)` | the force for this state |
| `wander`, `spread` | `{xx, pp, xp}` in the long run: of the estimated place and momentum, and of the oscillator itself, which is that and `variances` |
| `energy` | the mean energy in the long run, always above `floor`. It tends to `floor` as `gain` grows if `stiffness` is left out. With a `stiffness` that stays the same it grows without end instead |

The force acts at once and is not limited.

## `field`

`field.scalar(mass=0, c=1, hbar=1)`: a free real field $\varphi$ on a line, with one value at each place and with $\partial_t^2\varphi = c^2\partial_x^2\varphi - \omega_0^2\varphi$. `pi` is $\partial_t\varphi$, and the energy density
is $`\tfrac12\big(\pi^2 + c^2(\partial_x\varphi)^2 + \omega_0^2\varphi^2\big)`$, so $\varphi^2$ is in units of $\hbar$ over a velocity. In JavaScript `field.scalar({ mass, c, hbar })`. There are no interactions.

| Member | Value |
|---|---|
| `gap` | $\omega_0 = mc^2/\hbar$, the angular frequency at which the whole field swings where nothing moves |
| `frequency(k)` | $\omega(k) = \sqrt{c^2k^2 + \omega_0^2}$ |
| `velocity(k)` | the group velocity $c^2k/\omega$, which is a particle's. 0 for a massless field at $k = 0$, where it has two |
| `evolve(phi, pi, grid, t)` | `{phi, pi}` a time `t` later |
| `energy(phi, pi, grid)` | the energy density at each point |
| `ripple(psi, grid, t=0)` | `{phi, pi}`, the mean field of the coherent state whose particles all have the wavefunction `psi`: $`\varphi = 2\,\mathrm{Re}\,u`$, where $`u(k) = \sqrt{\hbar/2\omega}\;\psi(k)\,e^{-i\omega t}`$. It holds $\sum\lvert\psi\rvert^2dx$ particles on average |
| `particle(psi, grid, t=0)` | `{psi, energy}` for exactly one particle, whose mean field is zero: its wavefunction at `t`, and the energy density above the vacuum's, $`\lvert\partial_tu\rvert^2 + c^2\lvert\partial_xu\rvert^2 + \omega_0^2\lvert u\rvert^2`$ with the same $u$ |
| `quanta(phi, pi, grid)` | the mean number of particles in each wave of `grid.k`, $\lvert\omega\varphi(k) + i\pi(k)\rvert^2dk/2\hbar\omega$ |
| `correlation(grid)` | $`\langle\varphi(x)\varphi(x + j\,dx)\rangle`$ in the vacuum for $j = 0 \dots n - 1$: $`\frac1L\sum_k\frac{\hbar}{2\omega}\cos(kj\,dx)`$ |
| `zero_point(grid)` | $\sum_k\tfrac12\hbar\omega$, which grows without end as the points get closer |
| `sample(normals, grid)` | what a measurement of the field at every point of the vacuum might find, from one standard normal number for each point |

All of it needs a periodic grid. Each wave of the grid turns at its true $\omega(k)$, so any `t` is exact and nothing on the grid runs slower than it should. A massless field has no lowest state at $k = 0$, where it can drift for nothing.
`ripple`, `particle`, `quanta`, `correlation` and `sample` leave that wave out, and `evolve` lets it drift.
So a massless field has no particle at rest: what `psi` has at $k = 0$ is lost, `particle` gives back the rest of it, not normalised again, and a ripple holds as many particles fewer.

`psi` is the wavefunction whose Fourier transform is the amplitude of each momentum (Newton and Wigner's). A particle's energy is not all where $\lvert\psi\rvert^2$ is: some lies within about $\hbar/mc$ around it.

## `fock`

| Function | Value |
|---|---|
| `lower(size)` | the matrix of $a$, $\langle n-1\vert a\vert n\rangle = \sqrt{n}$, on the first `size` number states. It is real, and $a^\dagger$ is its transpose |
| `poisson(mean, n)` | $`e^{-\texttt{mean}}\, \texttt{mean}^n/n!`$, for one `n` or several |
| `coherent(alpha, size)` | `{psi, lost}`: the amplitudes $`e^{-\lvert\alpha\rvert^2/2}\, \alpha^n/\sqrt{n!}`$ below `size`, not renormalised, and the chance of what lies above. In JavaScript `{ re, im, lost }` |
| `modes(sizes)` | the matrix of $a$ of each mode, on all of them together |
| `beat_weight(mean_a, mean_b, joint)` | Symmetrised beat `weight`, mean product of Wigner intensities `intensity` and their `offset` for two distinct bosonic modes |
| `beam_splitter(psi, sizes, theta, phase=0)` | `{psi, lost}` after $e^{-i\theta(e^{i\varphi}a^\dagger b + e^{-i\varphi}ab^\dagger)}$ on two modes $a$, $b$, of `sizes` states: $a^\dagger \to \cos\theta\cdot a^\dagger - i\cdot e^{-i\varphi}\sin\theta\cdot b^\dagger$ and $b^\dagger \to \cos\theta\cdot b^\dagger - i\cdot e^{i\varphi}\sin\theta\cdot a^\dagger$. $\theta = \pi/4$ splits evenly. Each total number is turned on its own, so what stays below `sizes` is exact; `lost` is the chance of the rest. The two hold at most 400 quanta together |
| `fermions(modes)` | the matrix of $c$ of each of up to 8 modes with room for one fermion, with the signs that make them anticommute (Jordan and Wigner) |

For `fock.beat_weight`, supply the mean occupations $\langle N_a\rangle$, $\langle N_b\rangle$ and the joint moment $\langle N_a N_b\rangle$.
All three must be finite and non-negative. An empty mode requires a zero joint moment. The modes commute with each other, but their occupations can be correlated.
With $B=a^\dagger b$ the `weight` is
$`\langle B^\dagger B + B B^\dagger\rangle/2 = \langle N_a N_b\rangle + (\langle N_a\rangle + \langle N_b\rangle)/2`$.
In the convention where the intensity of each mode represents its occupation plus a half, `intensity` gives
$\langle(N_a+1/2)(N_b+1/2)\rangle$. It exceeds the beat weight by `offset`, always $1/4$, returned separately even if both totals round to the same number.

Equal mixtures of $\lvert0,0\rangle$ with $\lvert1,1\rangle$ and of $\lvert1,0\rangle$ with $\lvert0,1\rangle$ both have mean occupations of a half.
Their joint moments are $1/2$ and zero, giving beat weights of $1$ and $1/2$ respectively. For a check with `modes`, leave a spare level above the occupied states
of each ladder for the intermediate creation. JavaScript uses `fock.beatWeight({ meanA, meanB, joint })`, Julia `Fock.beat_weight(mean_a, mean_b, joint)` and Wolfram `FockBeatWeight`.

## `cavity`

`cavity.jaynes_cummings(g, delta=0, hbar=1)`: a two-level atom and one mode of light, $H = \hbar g(a^\dagger\sigma_- + a\sigma_+)$, with `delta` the light's frequency less the atom's.

| Member | Value |
|---|---|
| `rabi(n)` | $\sqrt{4g^2(n+1) + \texttt{delta}^2}$: how fast an excited atom and $n$ photons swing |
| `levels(n)` | the energies of the pair $\lvert e, n\rangle$, $\lvert g, n+1\rangle$ from their middle, $\mp \hbar\cdot\texttt{rabi}(n)/2$ |
| `excited(amplitudes, t)` | the chance to find the atom excited, for one time or several, if it starts so and the light has these amplitudes of $n$ photons. They are taken as they are, so amplitudes that do not add up to 1 give that much less or more |

## `hubbard`

`hubbard.chain(atoms, sites, J=1, U=0, ring=False, hbar=1)`: bosons on a row of sites, or on a ring, $H = -J \sum(a_i^\dagger a_{i+1} + a_{i+1}^\dagger a_i) + (U/2) \sum n_i(n_i - 1)$. `J` is not
negative. A ring of two sites has one bond, not two.

| Member | Value |
|---|---|
| `states` | how many atoms are on each site, for each state, those with the most on the first site first: for two on two `[2, 0], [1, 1], [0, 2]`. States and amplitudes keep this order |
| `ground()` | `{energy, psi}`: the lowest energy and its state, real, normalised, with a positive sum. For $J = 0$, where several states can share it, the part of it that lies along the even sum of all states |
| `evolve(psi, t)` | the state a time `t` later, for one time or several, which need no order and may be negative. The norm stays what it was |
| `numbers(psi)`, `variance(psi)` | the mean number on each site, and its variance |
| `coherence(psi)` | the matrix of $\langle a_i^\dagger a_j\rangle$, with the mean numbers on its diagonal |
| `momentum(psi, k)` | $\frac{1}{\texttt{sites}} \sum_{ij} e^{ik(i-j)}\langle a_i^\dagger a_j\rangle$, for one `k` or several: how many atoms fly off with the phase `k` from one site to the next. Over the $k = 2\pi q/\texttt{sites}$ of a ring it adds up to `atoms` |

`numbers`, `variance`, `coherence` and `momentum` normalise the state first. There may be at most 200 sites and 10 000 states, $C(\texttt{atoms} + \texttt{sites} - 1, \texttt{atoms})$.

`hubbard.lobe(mu, filling=1)`: the largest $zJ/U$ at which a lattice with $z$ neighbours to each site is a Mott insulator with `filling` atoms on each site, in mean field:
$(n - \mu)(\mu - n + 1)/(1 + \mu)$ for the chemical potential $\mu$ in units of $U$, from $n - 1$ to $n$, and 0 outside.

## `fluid`

Atoms squeezed so flat that they move in a plane, all in one wave $\psi$ with $`i\hbar\,\partial\psi/\partial t = (-\hbar^2\nabla^2/2m + V + g|\psi|^2)\,\psi`$, which `evolve2d.split_step(..., g=g)` steps. This is what
goes around the steps: walls, vortices to start with, what the energy is made of, and a loop that calms or feeds the sound. The guide is [`quantum-fluid.md`](../docs/quantum-fluid.md).

* `fluid.flat(a, omega, m=1, hbar=1)`: what a trap with the angular frequency `omega` makes of atoms with the scattering length `a`: $\texttt{thickness} = \sqrt{\hbar/m\omega}$, $\texttt{strength} = \sqrt{8\pi}\cdot a/\texttt{thickness}$ and
  $g = \texttt{strength}\cdot\hbar^2/m$.
* `fluid.vortex_pair(x1, y1, x2, y2, circulation, t)` gives the positions of two distinct point vortices with the same signed circulation $\Gamma$ each, in the unbounded plane.
  With full separation $d$ their midpoint stays fixed. Each moves at speed $\lvert\Gamma\rvert/(2\pi d)$ on a circle of radius $d/2$. Positive circulation turns anticlockwise.
  The result `{x1, y1, x2, y2, distance, omega}` keeps the labels of the starting points and gives $d$ and the signed angular velocity $\Omega=\Gamma/(\pi d^2)$.
  For instance, starting at $(1,0)$ and $(-1,0)$ with $\Gamma=2\pi$, at $t=\pi$ the points reach $(0,1)$ and $(0,-1)$.
  All inputs must be finite and real. Negative time traces the orbit backwards and zero circulation leaves both points at rest. The separation, angular velocity,
  half-turn angle $\Omega t/2$ and positions must fit in the numerical range. The code computes the angle separately so it can survive rounding of a very small angular velocity to zero.
  After many turns, round-off in the inputs and angle can spoil the phase. This reference assumes ideal points with no walls, background flow, radiation or friction.
  JavaScript uses `fluid.vortexPair({ x1, y1, x2, y2, circulation, t })`, Julia uses `Fluid.vortex_pair` with keywords and Wolfram uses `FluidVortexPair`.
* `fluid.damped_mode(omega, rate, q, p, dt, steps)` advances one small wave with constant angular frequency $\omega$ and damping rate $\Gamma$, both non-negative. Its two real coordinates obey
  $\dot q = \omega p$ and $\dot p = -\omega q - 2\Gamma p$. For a displacement $x$, take $q=\omega x$ and $p=\dot x$. At zero frequency the first coordinate stays fixed. Returns `{q, p, loss}` after `steps` implicit midpoint steps of length `dt`.
  `loss` sums $`2\Gamma\,dt\,p_{\rm mid}^2`$ with $p_{\rm mid}$ the mean of the two endpoint values. Energy is $(q^2+p^2)/2$. Use finite inputs, `dt` positive and `steps` a whole number from 0 to 1,000,000.
  The computation refuses a non-finite step coefficient or result. Choose units that keep the products representable. For instance, if `rate*dt` rounds to zero, `loss` can vanish.
  The method is [second order in time](../docs/quantum-fluid.md#one-damped-wave) for a continuously damped mode.
  In JavaScript use `fluid.dampedMode({ omega, rate, q, p, dt, steps })`. Julia uses `Fluid.damped_mode` with keyword arguments and Wolfram uses `FluidDampedMode`.
* `fluid.box(grid, side, height, edge=1)`: walls around the middle of the grid,

  $`\displaystyle \frac{\texttt{height}}{2}\left(1 + \tanh\frac{\max(|x|, |y|) - \texttt{side}/2}{\texttt{edge}}\right).`$

* `fluid.likeness(vortices)`: the share of vortices whose nearest neighbour turns the same way, and ½ for fewer than two.
* `fluid.next_gap(short, long, prefer_long)` chooses one interval between observations. Give remaining counts of one-unit and two-unit gaps
  as integers between 0 and $2^{32}-1$ inclusive and a Boolean preference. With both available, `True` chooses two units and `False` one.
  With just one kind left, the rule uses it. The result `{gap, short, long}` gives the chosen length and the counts **after** this choice.
  With both counts zero all three fields are zero. In JavaScript use `nextGap(short, long, preferLong)`, in Julia `qm.Fluid.next_gap(short, long, prefer_long)`,
  in Wolfram `FluidNextGap[short, long, preferLong]` and in Rust `fluid::next_gap(short, long, prefer_long)`.
* `fluid.link(before, after, reach, period=None)` compares two lists from `vortices`. Candidates have the same sign and are at most `reach` apart. The result gives the candidate counts in each list (`before`, `after`) and
  `links` in order of the first list. A link `{i, j, dx, dy}` joins entry `i` of the first list to entry `j` of the second only when each is the other's sole candidate. Indices start at 1 in Julia and Wolfram and 0 elsewhere.
  The displacement is from the first point to the second, by the shortest route if `period=[Lx, Ly]`. Without `period` the edges are separate. Coordinates, lengths and `reach` must be finite, signs $\pm 1$ and
  `reach` positive. Each period must exceed twice `reach`. In JavaScript use `link(before, after, { reach, period })`, in Julia `qm.Fluid.link(before, after, reach; period)` and in Wolfram `FluidLink[before, after, reach, period]`.
* `fluid.nearest(before, after, reach, period=None)` takes the same inputs as `fluid.link` and returns the same fields. Each vortex must be the other's unique nearest candidate.
  A tie for shortest distance at either end rules out a link. Both ends consider all candidates, even those already ruled out at the other end. The counts include all of them.
  Both rules admit a candidate when the square root of the computed sum of squared displacements is at most `reach`. Thus a reach supplied as the rounded square root includes the boundary.
  `nearest` ranks the sums of squares before taking that root. For instance, $(47,28)$ and $(52,17)$ tie at $2993$ from the origin.
  To avoid underflow or overflow of a binary64 sum, scale both displacements by the same power of two ($2^{600}$ for tiny values, $2^{-600}$ for large ones)
  and account for the scale in both comparisons. There is no tolerance for ties. Roundoff can still affect close decisions.
  Neither rule can tell from two pictures whether a vortex survived between them.
  In JavaScript use `nearest(before, after, { reach, period })`, in Julia `qm.Fluid.nearest(before, after, reach; period)`, in Wolfram `FluidNearest[before, after, reach, period]`
  and in Rust `fluid::nearest(&before, &after, reach, period)`.
* `fluid.worldlines(phases, shape, periodic=False)` follows the winding through a stack of phase images. In JavaScript use `worldlines(phases, shape, { periodic })`, in Julia
  `qm.Fluid.worldlines(phases, shape; periodic)`, in Wolfram `FluidWorldlines[phases, shape, periodic]` and in Rust `fluid::worldlines(&phases, [nx, ny, nt], periodic)`.
  * `shape` gives the three integer sample counts `[nx, ny, nt]`, each at least two. The flat list `phases` holds radians from $-\pi$ to $\pi$ at offsets `x + nx*(y + ny*t)` from zero.
    Mark a missing phase with NaN (`Indeterminate` in Wolfram). A true `periodic` joins both spatial edges to their opposites and requires at least three samples along each. Time stays open.
  * The result has `paths`, `ambiguous` and `masked`. Every point is a triple $(x,y,t)$ in grid steps from zero in **all** languages. Reduce a periodic coordinate modulo its sample count.
    The last two lists give the lower corners of omitted cells in order of increasing offset. First exclude cells touching a vertex with a missing phase as `masked`.
  * Traverse each face anticlockwise as seen from outside. For each directed edge with raw phase change $d$, count $+1$ if $d < -\pi$, $-1$ if $d > \pi$, and zero otherwise.
    The sum gives the winding. Mark a cell `ambiguous` if any edge is within $10^{-12}$ radians of a half turn, inclusive, or if more than two faces have nonzero winding.
  * In each remaining occupied cell draw a segment from the centre of the face with winding $-1$ to the centre of the face with winding $+1$. Join segments at shared centres.
    A positive vortex runs towards later times. Emit open paths first, in cell order of the segment with no predecessor. Then take each loop from its earliest remaining segment in cell order,
    repeating the starting point at the end. A gap or a turn in time alone cannot establish what happened between samples.
* `fluid.gas(grid, g=1, density=1, m=1, hbar=1)`: a fluid with $|\psi|^2 = \texttt{density}$ where nothing is in the way, on a `Grid2D` with a power of two from 4 of points along each axis.
  All sums over waves take the grid as closed on itself, and the wave that is its own opposite has no slope.

| Member | Value |
|---|---|
| `mu`, `healing`, `speed` | $g\cdot\texttt{density}$, $\hbar/\sqrt{m\cdot\texttt{mu}}$ and $\sqrt{\texttt{mu}/m}$ |
| `longest_step` | the `dt` with $\hbar(\pi^2/dx^2 + \pi^2/dy^2)dt/2m + 2\cdot\arctan(\texttt{mu}\cdot dt/\hbar) = \pi$. With longer steps a fluid at rest boils |
| `frequency(k)` | of sound: $\sqrt{\varepsilon(\varepsilon + 2\texttt{mu})}/\hbar$ with $\varepsilon = \hbar^2k^2/2m$ |
| `bogoliubov(k)` | `{u, v, structure}` for a uniform gas at zero temperature. For each finite wavenumber $k > 0$, $S = \varepsilon/(\hbar\omega)$ is the static structure factor per particle, $u = (1 + S)/(2\sqrt S)$ and $v = (1 - S)/(2\sqrt S)$. The mode has amplitudes $(u,-v)$. A list gives one list per field, or use `qm.bogoliubov.(gas, ks)` in Julia for a list of modes |
| `fastest_fading(k, time)` | the $\Gamma$ up to which a loop that looks every `time`, and holds its answer until the next look, calms a wave: $\cos\theta\cdot\omega^2\cdot\texttt{time}/(2(1 - \cos\theta))$ with $\theta = \omega\cdot\texttt{time}$, and 0 from $\theta = \pi/2$ on |
| `energy(psi, V=None)` | $\int \hbar^2\lvert\nabla\psi\rvert^2/2m + g(\lvert\psi\rvert^2 - \texttt{density})^2/2 + V\lvert\psi\rvert^2$, which is 0 for the fluid at rest |
| `motion(psi)` | Total `mass` $M = m\int\lvert\psi\rvert^2$, momentum `px`, `py` from $P = \hbar\int\mathrm{Im}(\psi^*\nabla\psi)$, and centre-of-mass velocity `vx`, `vy` from $P/M$. The laboratory kinetic energy `kinetic` is the sum of `bulk` $= P^2/(2M)$ and `internal`, the kinetic energy in the centre-of-mass frame. Requires finite positive $M$ and assumes no vector potential |
| `spectra(psi, inside=None)` | `{k, vortical, sound, pressure, squeezed}`: energy per unit of $k$ in rings `dk` wide, the larger of the two axes'. $\sqrt{n}\cdot v$, the flow, falls into a part across $k$, which is that of vortices, and one along it. `pressure` is that of $\hbar\lvert\nabla\sqrt{n}\rvert$, and `squeezed` that of $g(n - \texttt{density})^2/2$, with $n - \texttt{density}$ times `inside` first. A finite-grid diagnostic, not an exact Hamiltonian decomposition for every field: the outer ring cutoff, zero Nyquist slopes, exact-node phase quotient convention and spatial mask can omit contributions. For total grid energy use `energy` |
| `spectra_at(psi, k, inside=None)` | the same at the wavenumbers $k$, a number or a list, each above 0: smooth curves with no rings, for fields with nothing beyond the grid, which is not closed on itself here. $`\varepsilon(k) = \frac{k\hbar^2}{4\pi m} \int J_0(kr)\, C(x)\, d^2x`$ with $C$ the correlation of a field with itself, and for the parts of the flow $\tfrac12 (C \pm \dots)$ with $J_2$ as well ([A. S. Bradley and others](https://arxiv.org/abs/2112.04012)). In JavaScript `spectraAt(psi, k, { inside })` |
| `vortices(psi, inside=None)` | a list of `{x, y, sign}`: the squares of four points that the phase runs around once, `sign` 1 if anticlockwise. Of a square with a corner where `inside` is not above 0 nothing is said. The place is where the plane through the four values is 0 |
| `flux(psi, scales, V=None, loop=None)` | `{held, up, pressure, beams, loop}`, each one number for each of the `scales`. For a $K$, density and momentum are smoothed with $e^{-k^2/2K^2}$ to $\bar n$, $\bar j$; `held` is the energy $\int\bar j^2/2m\bar n$ of the smooth motion, and the other four add up to its rate of change: what smaller scales hand `up` through the stresses, the `pressure` where the smooth flow spreads, and the forces of the potentials `V` (`beams`) and `loop` |
| `loop(rate, time, most=∞, delay=0)` | a loop: see below |
| `imprint(psi, vortices, side)` | $\psi$ with vortices put in, each with its flow between four walls `side` apart and a hole of the right slope in the middle |
| `settle(psi, V, time)` | $\psi$ after about that long in imaginary time, in steps of about $0.2\hbar/\texttt{mu}$, which takes out what does not belong. Vortices stay for a while |

A loop has one member, `look(density)`, for every `time`: it gives the potential to add from then until the next look. That is, for each wave, $2m\Gamma(k)/(\texttt{density}\cdot k^2)$ times the change since the last look over
`time`, and then no deeper than `most`, either way. The sound then fades as $e^{-\Gamma t}$, and grows where `rate`, the function $\Gamma(k)$ or a number, is below 0. A wave gets at most half its `fastest_fading`, whatever `rate` says.
The first look gives no potential, and with a `delay` each comes that many looks late. In the Wolfram Language `loop["look", density]` gives `{potential, loop}`, with the loop to go on with.

## Around a formula

### `uncertainty`

`uncertainty.propagate(f, values, errors, method="auto", tolerance=0.1, samples=2000, random)`: what the errors of `values` make of `f(*values)`. The first three are positional.

* `f` takes the values one by one and gives a real number or a list of them, as many each time.
* `errors` holds one standard deviation for each value, or is their covariance matrix (in JavaScript a list of rows). For a single input `values` and `errors` may be plain numbers.
* `method` is `"derivative"`, `"sampling"`, or `"auto"`: derivatives if `linear`, and otherwise sampling.
* `random` gives numbers from 0 up to but not 1, by default the language's own. Pairs `u, v` of them become the normal numbers $\sqrt{-2 \ln(1-u)}\cdot\cos2\pi v$ and $\dots\cdot\sin2\pi v$, which go to the inputs in turn,
  so the same numbers give the same result in every implementation.

| Field | By derivatives | By sampling |
|---|---|---|
| `value` | `f` at `values` | the same |
| `method` | `"derivative"` | `"sampling"` |
| `sigma` | $\sqrt{g^TCg}$, $g$ the gradient and $C$ the covariance matrix | the standard deviation of the samples |
| `low`, `high` | $\texttt{value} \mp \texttt{sigma}$ | where 15.87 % and 84.13 % of the samples lie below |
| `mean` | `value` | the mean of the samples |
| `sigma_error` | $\texttt{nonlinearity}\cdot\texttt{sigma}$ | the standard error of `sigma`, $\sigma\sqrt{(m_4/m_2^2 - 1)/4N}$ |
| `covariance` | of the outputs, $JCJ^T$ | of the outputs |
| `nonlinearity` | the root mean square of `f` less its tangent over the errors, over `sigma`; infinite where `f` refuses a place it needs | the same, and empty if `method="sampling"` was asked for, as are the two below |
| `linear` | whether $\texttt{nonlinearity} \le \texttt{tolerance}$, for all outputs | |
| `contributions` | $\lvert\partial f/\partial x_i\rvert\cdot\sigma_i$ for each input. With a covariance matrix they do not add up as squares | |

If `f` gives a list, the fields are lists, `contributions` has a row for each input and `covariance` is a matrix.

* The derivative is $(8(f_1 - f_{-1}) - (f_2 - f_{-2}))/12h$ with $h = 0.1\sigma_i$, each difference over the distance that rounding leaves between its two places. An error so small beside its value that $h$ vanishes is
  refused.
* With $C = LL^T$ and $L$ lower triangular, `f` is asked at $\texttt{values} + z\cdot L_j$ for the five Gauss–Hermite points $z = 0, \pm \sqrt{5\mp \sqrt{10}}$, and at $\texttt{values} + \sqrt{5-\sqrt{10}}\cdot (L_j + L_k)$ for every two columns, which gives
  their product term. With independent errors that makes `nonlinearity` exact for a polynomial of fourth order at most in which two inputs meet only as a product. A covariance matrix mixes the
  inputs, and then it is exact up to second order and an estimate beyond. $|\sigma_\text{true} - \texttt{sigma}|$ and $|\texttt{mean} - \texttt{value}|$ are at most `sigma_error` where it is exact. Where `f` does no
  more than rounding does (`sigma_error` below $10^{-15}$ and `sigma` below $10^{-14}$ of the largest value of `f`), `nonlinearity` is 0.
* What `f` raises about its input there counts as not linear. Anywhere else, and any other kind of error, it comes out as it is.

`uncertainty.covariance(errors, correlation)`: the matrix $\rho_{ij} \sigma_i \sigma_j$. One that no errors can have is refused, one that leaves a direction without spread is not.

### `conventions`

`conventions.convert(value, quantity, source, target)`: a number or a list from one convention into another, all positional. The library's own name comes first.

| Quantity | Names, for the library's $v$ |
|---|---|
| `gaussian_width` | `sigma` = $v$, `amplitude` = $`\sqrt2\,v`$, `waist` = $2v$, `fwhm` = $`2\sqrt{2 \ln 2}\,v`$, `exponent` = $1/(4v^2)$ |
| `size` | `width` = $v$, `half_width` = $v/2$ |
| `frequency` | `angular` = $v$, `cycles` = $v/2\pi$, `period` = $2\pi/v$ |
| `rabi` | `full` = $v$ ($H = \tfrac12 \hbar v\sigma_x$), `half` = $v/2$, `cycles` = $v/2\pi$ |
| `detuning` | `light_minus_atom` = $v$, `atom_minus_light` = $-v$ |
| `decay` | `population` = $v$, `amplitude` = $v/2$, `lifetime` = $1/v$, `half_life` = $\ln 2/v$, `linewidth` = $v/2\pi$ |
| `lattice_depth` | `full` = $v$ ($V\sin^2$), `cosine` = $v/2$ |
| `measurement` | `jump` = $v$ ($L = \sqrt{v}\cdot x$), `double_commutator` = $v/2$ ($-(v/2)[x, [x, \rho]]$), `record` = $4v$ ($`dR = x\,dt + dW/\sqrt{4v}`$), `noise` = $1/(4v)$, the last two where nothing is missed |

`conventions.fourier(name="symmetric", sign=-1, hbar=1, factor, scale)`: the transform $`\phi'(q) = \texttt{factor} \int\psi\, e^{-i\cdot\texttt{scale}\cdot q\cdot x}\,dx`$. The names are `symmetric`, `one_sided`, `forward`, `cycles` and
`momentum`, the last with `hbar`; a `factor` or `scale` takes the place of the named one's, and `sign` is that of $i$ in the forward transform.

| Member | Value |
|---|---|
| `factor`, `scale` | as they stand in the formula, `scale` with its sign |
| `inverse` | $\lvert\texttt{scale}\rvert/(2\pi\cdot\texttt{factor})$, in front of the transform back |
| `weight` | $\texttt{inverse}/\texttt{factor}$: $`\texttt{weight}\cdot\int\lvert\phi'\rvert^2\,dq = \int\lvert\psi\rvert^2\,dx`$ |
| `from_core(k, phi)` | `{q, phi}`: $q = k/\texttt{scale}$ and $\phi' = \texttt{factor}\cdot\sqrt{2\pi}\cdot\phi$, for one number or a list, in the order given |
| `to_core(q, phi)` | `{k, phi}`, the way back |

`conventions.infinite_well(size, layout="from_zero", m=1, hbar=1)` has the members of `wells.infinite`, and `conventions.finite_well(V0, size, layout="half_width", zero="rim", m=1, hbar=1)` the `count`,
`energy` and `psi` of `wells.finite`.

* `layout` is `"from_zero"` ($0 < x < \texttt{size}$), `"centred"` ($-\texttt{size}/2 < x < \texttt{size}/2$) or `"half_width"` ($-\texttt{size} < x < \texttt{size}$).
* About zero the infinite well's states are $\sqrt{2/L} \cos(n\pi x/L)$ for odd $n$ and $+\sqrt{2/L} \sin(n\pi x/L)$ for even $n$, and `x_matrix` has the signs that go with that.
* `zero="bottom"` counts the energy from the bottom of the finite well.
* Both also have `left`, `right`, the library's well as `core`, and `shift` and `lift`: $x_\text{core} = x + \texttt{shift}$ and $E = E_\text{core} + \texttt{lift}$.
* They serve `superpose` as a basis, but not in the Rust track, which takes its own three wells.

## Errors

Invalid input raises (`ValueError` in Python, `RangeError` in JavaScript, `ArgumentError` in Julia, a message and a `Failure` in the Wolfram Language): a non-positive width, mass, `hbar`,
`omega` or `V0`; an empty interval in `coverage`; no `tones`, or one that is not three finite numbers; an array of the wrong shape; a 2D split-step whose axes are not powers
of two; a momentum past $\pi\hbar/(2dx)$ in `wigner`; a negative `kappa`; hydrogen numbers outside $n \ge 1$, $0 \le l < n$,
$|m| \le l$; a `visibility` or `coherence` outside `[0, 1]`; slits wider than their separation; an object with no openings or an empty one;
an unknown plane; `classical` pairs with `delta > 2 spread`; an `overlap`, `purity` or `reflectivity` outside its range; unknown
`statistics`; an opening with `y0 ≥ y1`; a path of fewer than two points; a `psi` that is not square with an even side in `frames`; a negative lattice `depth`, a zero force,
a band outside 0 to 12 or a grid with a broken period in `lattice`; more marked places than items, negative steps or looks in `grover`; a number outside its range, or a `base`
that shares a factor with the modulus where an order is asked for, in `shor`; a zero `detuning` or a negative `nbar` or `heating` in `ions`; `n < 1` looks in `zeno`; a negative `blur` in `hbt`; a `j` that is not a whole number of halves, sizes past their limits, an `s` outside $[-1, 1]$, a `twist` that is not symmetric, a time that is too long, or the zero state in `spin`; a temperature of 0 or a negative flight or `a` in `condensate`; an arrow longer than 1, a `quality` outside `[0, 1]` or an unknown answer in `teleport`; a `saturation` or `waist` that is not positive, a position or velocity without three finite parts, or a negative `saturation` of `coldest` in `cooling`; an `order` below 1, a negative `rabi`, an unknown `shape` or times that go back in `bragg`; a matrix that is not square or not finite, an `H` that is not Hermitian, `dims` that do not make up the system or a `keep` that is not among them, a state of zeros, a trace that is not positive in `purity` and `entropy`, times that go back, a `random` outside `[0, 1)`, more than one steady state, an `efficiency` outside `[0, 1]` or a monitor's step that is too long for what is measured or driven in `lindblad`; a `strength`, `dt` or `gain` that is not positive, an `efficiency` of 0, a negative `heating`, a `stiffness` of $-\omega^2$ or below, or variances that no state has in `feedback`; a negative `mean`, a `size` below 1 or more than 8 modes of fermions in `fock`; a `g` that is not finite, or fewer than 4 points, in `condensate`; rows of `V` that do not make a Hermitian matrix in `coupled`; no `values`, or a `step` that is not positive or too short to change the time from the start to the last of the times when added to it, in `levels`; a `V` of another size than `H0`, a `level` that is not there, an `order` outside 0 to 200, a negative `within`, coefficients that are too large for numbers, an equal level in `mixing`, or fewer than 9 coefficients in `perturb`; no atoms or sites, a negative `J` or too many states in `hubbard`; `NATURAL` in `convert`, a unit that is unknown or of another quantity in `units`; no `values`, a negative error, a covariance matrix that no errors can have, fewer than 10 `samples`, or an `f` that gives no real and finite number in `uncertainty`; an unknown name, a `scale` of 0, or a number that is not positive where a power is taken in `conventions`; negative counts; `n < 1` in the square wells or $n < 0$ in the oscillator; a transform on a Dirichlet grid; `series_coeff` with
$L < 2a$; `superpose` with all-zero coefficients; `T` of the finite well at $E \le 0$.
