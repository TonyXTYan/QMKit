# QMKit API: 1D teaching toolkit, 2D eigenstates and evolution, small systems, and the demo physics

This is the contract that every implementation meets: the 1D teaching toolkit, one particle on a 2D grid (`Grid2D`, `solve2d`, and `evolve2d` with a
vector potential), and the physics behind the demos (`phase_space`, `hydrogen`, `qubit`, `bell`, `eraser`, `ghost`, `paths`, `hom`,
`frames`, `lattice`, `grover`, `shor`, `ions`, `zeno`, `hbt`, `spin`, `condensate`, `teleport` and `bragg`), and small systems held in a matrix
(`matrix`, `levels`, `density`, `lindblad`, `feedback`, `fock`, `cavity` and `hubbard`), and a flat quantum fluid (`fluid`). Around the formulas stand `units`, `uncertainty` and `conventions`. N-D grids, `System`, `Hamiltonian` and
Bragg potentials on a grid are step 2 of [`docs/design.md`](../docs/design.md) and are not built yet.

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
distances in `hbt`, temperatures, flights and `polylog` in `condensate`, arrows, answers and qualities in `teleport`, the `j` and `s` of `spin.kernel`, the `j` of `spin.matrices`, and
states; `spin`'s other functions take an options object, and so does what follows `x, y` in `column`. The methods of a `bragg` pulse take places and times by position. What `matrix`,
`levels`, `density`, `lindblad`, `fock` and `hubbard` do is under [Small systems](#small-systems).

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
| `relativistic(energy)` | `ħ = c = k_B = 1`, with energies in `"eV"`, `"keV"`, `"MeV"`, `"GeV"` or `"TeV"` |
| `scaled(m, length, base=SI)` | `ħ = m = k_B = 1` for a particle of mass `m`, with `length` as the unit of length, both in the units of `base`. Its unit of time is `m·length²/ħ` |
| `recoil(m, k, base=SI)` | `ħ = k = E_r = k_B = 1`, `E_r = ħ²k²/2m`. So the mass is ½, and `m_e` and the rest are in units of `2m` |
| `convert(value, quantity, source, target)` | `value` (a number or a list) from the units of `source` into those of `target`. All four are positional. Each side is a unit system or a unit as text |

Each unit system also carries `h`, `c`, `k_B`, the atomic mass constant `m_u`, its unit labels (`length`, `time`, `energy`, `mass`, `temperature`), `ones`, and `scale`, the
sizes of its units of mass, length, time and temperature in kg, m, s and K. JavaScript spells `mE`, `kB` and `mU`. `NATURAL` leaves its sizes open: there `scale` and `m_u` are empty
(`None`, `null`, `nothing`), and `convert` and `base` refuse it. Its `c` and `m_e` are placeholders: with `ħ = m = 1` alone, `c` depends on the length. Values are CODATA 2022; `h`, `c`, `e` and `k_B` are exact, so `hbar` is too.

* **Quantities:** `mass`, `length`, `time`, `temperature`, `energy`, `momentum`, `velocity`, `acceleration`, `force`, `wavenumber`, `frequency`, `action`, or the exponents of mass, length,
  time and temperature as four numbers: `[1, 3, −2, 0]` for the `g` of a condensate on a line, `[0, −½, 0, 0]` for a wave there.
* **Units as text:** names with a space between them, `^` and a whole number for a power, and one `/` at most, with all that follows below it: `"eV fs^2/nm^2"`, `"1/um"`. The names are `kg`, `u`,
  `m_e`, `angstrom`, `a0`, `min`, `Eh`, the constants `h`, `hbar`, `c` and `k_B`, and `g`, `m`, `s`, `Hz`, `N`, `J`, `eV`, `K`, which take `f p n u m c k M G T` in front (`µ` for `u` too).
  A unit of another quantity is refused. `Hz` is `1/s`, and no `2π` is ever added.

## `Grid` (1D)

| Constructor | Points | Use |
|---|---|---|
| `Grid.periodic(n, length, center=0)` | `x_j = center - length/2 + j dx`, `dx = length/n` | transforms, split-step |
| `Grid.dirichlet(n, x_min, x_max)` | `n` interior points, `dx = (x_max - x_min)/(n + 1)` | eigenstates and shooting, walls at `x_min`, `x_max` |

Fields: `n`, `dx`, `x`, `kind` (`"periodic"` or `"dirichlet"`); periodic grids also have `k` (ascending, length
`n`, `k_m = (m - floor(n/2)) dk`) and `dk = 2π/length`.

Methods:

* `to_k(psi)` and `from_k(phi)`: the discrete version of the symmetric transform (conventions, section 3). Unitary
  with the measures: `Σ|φ|² dk = Σ|ψ|² dx` exactly, with no correction factor. Periodic grids only.
* `coverage(a, b)`: the indicator function of `[a, b]` sampled for walls and slits, so that `Σ coverage·f dx` is
  `∫_a^b f dx` to third order in `dx` wherever the edges fall between grid points (a sharp or cell-averaged wall is only
  second order, which shifts a tunnelling probability by several per cent at a few points per wavelength). With
  `h_s = hat weight of cell j + s`, it is `(14h₀ − h₋₁ − h₊₁)/12`. It is 1 inside, 0 outside, and overshoots by up to
  about 0.05 in a wide wall (0.09 in one only two cells wide) next to an edge. The interval must lie inside the grid.
* `integrate(f)`: `Σ f dx` (exact for band-limited periodic functions; the trapezoid rule with zero ends on a
  Dirichlet grid). A real `f` gives a real number and a complex one a complex number. `f` needs one value for each
  grid point.
* `norm(psi)`, `normalize(psi)`, `overlap(a, b) = Σ conj(a) b dx`.
* `moments(psi)` and `moments_k(phi)`: `{norm, mean, sigma}` of `|ψ|²` on `x` and of `|φ|²` on `k`. `sigma` is
  the standard deviation of the normalised density.

## `Grid2D`

`Grid2D.periodic(n, length, center=0)`: a periodic grid in `x` and `y`. Each argument is a pair, or one number for both
axes. The axes are ordinary 1D grids.

Layout: `x` is the first axis. Python arrays have shape `(nx, ny)`; JavaScript and Rust arrays are flat, with the value
at `(x_i, y_j)` in element `i·ny + j`. This is NumPy's order, so a later N-D grid can take these arrays unchanged.

Fields: `nx`, `ny`, `dx`, `dy`, `dA = dx·dy`, `x`, `y`, `gx`, `gy` (the 1D grids), `kind` (`"periodic"`); `shape` in
Python and `size` in JavaScript.

| Method | Value |
|---|---|
| `product(fx, fy)` | `f(x)g(y)` on the grid, for product states and walls; real if both factors are |
| `integrate(f)`, `norm(psi)`, `normalize(psi)`, `overlap(a, b)` | as in 1D, with the measure `dA` |
| `marginals(psi)` | `{x, y}`: the densities of `x` alone and of `y` alone |
| `moments(psi)` | `{norm, mean_x, sigma_x, mean_y, sigma_y}` |

## `wells`

`wells.infinite(L, m=1, hbar=1)`: `V = 0` on `0 < x < L`.

| Member | Value |
|---|---|
| `energy(n)` | `n²π²ħ²/(2mL²)` |
| `k(n)` | `nπ/L` |
| `psi(n, x)` | `√(2/L) sin(nπx/L)` inside, 0 outside; `x` scalar or array |
| `mean_x(n)`, `sigma_x(n)` | `L/2`, `L √(1/12 − 1/(2n²π²))` |
| `sigma_p(n)` | `nπħ/L` (and `⟨p⟩ = 0`) |
| `x_matrix(m, n)` | `∫ ψ_m x ψ_n dx`: `L/2` on the diagonal, `−8Lmn/(π²(m²−n²)²)` for `m + n` odd, 0 otherwise |

`wells.finite(V0, a, m=1, hbar=1)`: `V = −V0` on `−a < x < a`, 0 outside, so bound states have `−V0 < E < 0`.

| Member | Value |
|---|---|
| `gamma0` | `(a/ħ)√(2mV0)` |
| `count` | number of bound states, `ceil(2γ₀/π)` (always at least 1) |
| `bound_states()` | list, lowest first, of `{n, parity, E, gamma, l, kappa}`: `n` from 1, `parity` `"even"` or `"odd"`, `γ = la`, `l = √(2m(E+V0))/ħ`, `κ = √(−2mE)/ħ` |
| `psi(n, x)` | normalised real bound state `n` (even: `cos lx` inside; odd: `sin lx` inside; `e^{−κ\|x\|}` tails) |

Even states solve `tan γ = √(γ₀²/γ² − 1)`, odd states `−cot γ = √(γ₀²/γ² − 1)`.

`wells.harmonic(omega, m=1, hbar=1)`: `V = ½mω²x²`. Levels count from `n = 0`.

| Member | Value |
|---|---|
| `x0` | `√(ħ/(mω))` |
| `energy(n)` | `ħω(n + ½)` |
| `psi(n, x)` | `(πx₀²)^{−1/4} (2ⁿn!)^{−1/2} H_n(x/x₀) e^{−x²/(2x₀²)}` (physicists' Hermite, positive at large `x`), by the stable three-term recurrence |
| `mean_x(n)`, `sigma_x(n)` | 0, `x₀√(n + ½)` |
| `sigma_p(n)` | `(ħ/x₀)√(n + ½)`, so `σxσp = ħ/2` for `n = 0` |
| `x_matrix(m, n)` | `x₀√(max(m, n)/2)` when `\|m − n\| = 1`, 0 otherwise |

Every basis has `n_min` (`nMin` in JavaScript): 1 for the two square wells, 0 for the oscillator.

## `scatter`

All take `m=1, hbar=1`. Incidence is from the left with unit amplitude. `T + R = 1` for every real `E > 0`.

| Constructor | Geometry | Members |
|---|---|---|
| `scatter.barrier(V0, a)` | `V = +V0` on `0 < x < a` | `T(E)`, `R(E)` (exact, for `E <`, `=` and `> V0`), `T_wide(E) = 16E(V0−E)/V0² e^{−2βa}` |
| `scatter.well(V0, a)` | `V = −V0` on `−a < x < a` | `T(E)`, `R(E)` for `E > 0` |
| `scatter.step(V0)` | `V = V0` for `x > 0` | `T(E) = 4k₁k₂/(k₁+k₂)²` above the step (flux ratio included), 0 below; `R(E)` |
| `scatter.piecewise(edges, V)` | `V[j]` on region `j`; `len(V) = len(edges) + 1` | `solve(E)` returns `{r, t, T, R, psi(x)}` |

`piecewise` is the general transfer-matrix solver; the closed forms above are what the tests check it against.
`r` is referred to the first edge and `t` to the last: left of `edges[0]` the state is
`e^{ik(x−e₀)} + r e^{−ik(x−e₀)}`, right of `edges[-1]` it is `t e^{ik'(x−e_N)}`. `T = (k'/k)|t|²`, which is 0
when `E` is at or below the right-hand potential.

## `packets`

`packets.free_gaussian(sigma0, x0=0, k0=0, m=1, hbar=1)`: `σ₀` is the standard deviation of `|ψ(x,0)|²` (so a
packet written `e^{−αx²}` has `α = 1/(4σ₀²)`).

| Member | Value |
|---|---|
| `psi(x, t=0)` | complex closed form (conventions, section 5) |
| `density(x, t=0)` | `\|ψ\|²` |
| `phi(k, t=0)` | its symmetric transform |
| `sigma(t)` | `σ₀ √(1 + (ħt/(2mσ₀²))²)` |
| `sigma_k` | `1/(2σ₀)` |
| `mean_x(t)` | `x0 + ħk₀t/m` |

## `fourier`

`fourier.box(a)`: `ψ = 1/√(2a)` on `−a < x < a`.

| Member | Value |
|---|---|
| `psi(x)` | the top hat |
| `phi(k)` | `sin(ka)/(k√(πa))`, and `√(a/π)` at `k = 0` |
| `series_coeff(n, L)` | `c_n` for the normalised basis `e^{i2πnx/L}/√L` on `[−L/2, L/2]` (needs `L ≥ 2a`): `√(2π/L) φ(2πn/L)` |

## `superpose`

`superpose(basis, coeffs, normalize=True)`: `basis` is a well with `energy(n)` and `psi(n, x)`; `coeffs[j]` is
`c_{n_min + j}` (real or complex), so `c_1, c_2, …` for the square wells and `c_0, c_1, …` for the oscillator. The
Rust track (wasm and `qmkit_rs`) accepts its own three wells as bases; the Python and JS tracks accept any object
with those members.

| Member | Value |
|---|---|
| `coeffs`, `probabilities` | the (normalised) `c_n` and `\|c_n\|²` |
| `mean_energy`, `delta_energy` | `Σ\|c_n\|²E_n`, `√(⟨E²⟩ − ⟨E⟩²)` |
| `psi(x, t=0)`, `density(x, t=0)` | `Σ c_n ψ_n(x) e^{−iE_nt/ħ}` and its modulus squared |
| `psi_map(x, t)` | `Ψ(x_i, t_r)` for arrays of both, one row per time: shape `(len(t), len(x))` in Python, flat `{re, im}` with element `r·len(x) + i` in JavaScript |
| `mean_x(t)` | `Σ c_m* c_n x_mn e^{i(E_m−E_n)t/ħ}` (needs `basis.x_matrix`) |
| `beat_period(m, n)` | `2πħ/\|E_m − E_n\|` |

## `solve1d`

On a Dirichlet grid, with `V` sampled on `grid.x`:

* `solve1d.eigen(V, grid, m=1, hbar=1, count=5)`: the lowest `count` eigenpairs of the three-point
  finite-difference Hamiltonian. Returns `{energies, states}`; each state is real, `Σψ²dx = 1`, and its first
  value larger than `10⁻⁶` of its maximum magnitude is positive. (That matches `sin(nπx/L)` in the infinite well,
  but the oscillator's odd Hermite functions start negative on the left, so they come out with the opposite sign.)
* `solve1d.shoot(V, grid, E, m=1, hbar=1)`: Numerov integration from the left wall with `ψ(x_min) = 0` and unit
  slope. Returns `{psi, mismatch}`: `psi` on `grid.x` and `mismatch = ψ(x_max)`, which crosses zero at each
  eigenvalue.

On a periodic grid of at least 4 points:

* `solve1d.condensate(V, grid, g, m=1, hbar=1)`: the state of least energy of `E = ∫ (ħ²/2m)|ψ′|² + V|ψ|² + (g/2)|ψ|⁴ dx` among those with `Σψ²dx = 1`, which solves the
  Gross–Pitaevskii equation `−(ħ²/2m)ψ″ + Vψ + gψ³ = μψ`. Returns `{psi, mu, energy, kinetic, potential, interaction}`: `psi` is real, with a positive sum; `kinetic`,
  `potential` and `interaction` are the three parts of `energy`, per atom, and `mu = energy + interaction`. `g` holds the number of atoms, may be negative or 0, and has the unit
  energy × length.
* `ψ″` is taken with the transform, as in `evolve1d`, so with the same `g` a split step leaves the state as it is, up to the step's own error.
* The search is conjugate gradients on the unit sphere, from a state that is large where `V` is low. For `g > 0` there is one lowest state. For `g < 0` there may be several places
  where the atoms could gather; the start is at the lowest point of `V`, of equal ones at the one nearest the middle of the grid, and a deeper state elsewhere may be missed.
* The grid must resolve the healing length `ħ/√(2mg|ψ|²)`, or the size `2ħ²/(m|g|)` of a cloud that holds itself together. Beside a step in `V` that it cannot resolve, `psi` may
  dip below 0 by a millionth of its height.

## `solve2d`

* `solve2d.eigen(V, grid, region=None, m=1, hbar=1, count=5)`: the lowest `count` eigenpairs of `−(ħ²/2m)∇² + V` on a `Grid2D`, with the
  five-point stencil. Returns `{energies, states}`; each state is a real array on the grid, `Σψ²dA = 1`, with the sign that `solve1d.eigen` gives it,
  its values taken in the order of the JavaScript array.
* `region`, if given, is a real array on the grid that says where the walls are: the particle is where it is positive. Between a point inside and a
  neighbour outside it counts as linear, which puts the wall at the share `θ = region_in/(region_in − region_out)` of the step, and the link to the
  wall weighs `ħ²/(2m·dx²)·1/θ`. That keeps the matrix symmetric and the energies second order in `dx`. `θ` counts as `10⁻⁴` at least. The distance to
  the wall, negative outside, is the natural choice; only its values next to the wall matter.
* The first point along each axis, where the periodic grid closes on itself, is always a wall. So without a `region` the box is the whole grid,
  `length` wide.
* Where the walls leave separate rooms, connected through neighbours along the axes, each state lives in one of them and is exactly 0 in the others.
  Of several states with one energy in one room, any mix is as good, and implementations differ.
* `V` outside the walls is not looked at. More states than points inside are refused.

## `evolve1d`

* `evolve1d.split_step(grid, V, dt, m=1, hbar=1, mask=None, g=0)`: Strang splitting (half potential, full kinetic, half
  potential) on a periodic grid. `step(psi, steps=1)` returns the evolved state (JavaScript: a new `{re, im}`).
  `mask`, if given, is a real array multiplied in after every step, for absorbing edges.
* With `g` the potential is `V + g|ψ|²`, with `ψ` as it is at the start of each half step (Gross–Pitaevskii). `ψ` is not normalised first.
* `evolve1d.coupled(grid, V, dt, g=0, m=1, hbar=1, mask=None)`: the same for one wave on each of a few levels, `iħ ∂ψ_a/∂t = −(ħ²/2m)ψ_a″ + Σ_b V_ab ψ_b + g(Σ_b|ψ_b|²)ψ_a`.
  `V` is a list of rows, and each entry is a number or one value per grid point; the matrix must be Hermitian at every point. Its half step is one exponential at each point.
  `step(psi, steps=1)` takes and gives one wave per level: an array of shape `(levels, n)` in Python, and a list of waves in JavaScript, Julia and the Wolfram Language.
* `evolve1d.absorbing_mask(grid, width)`: 1 in the interior and `cos(πs/2)^{1/8}` across a layer of `width` at each
  end, `s` running from 0 at the inner edge to 1 at the boundary.

## `evolve2d`

* `evolve2d.split_step(grid, V, dt, m=1, hbar=1, mask=None, A=None, g=0)`: the same Strang splitting on a `Grid2D`, with `V`
  and `mask` sampled on the grid. Both axes need a power-of-two number of points. With `g` the potential is `V + g|ψ|²`, for atoms that push on
  each other (Gross and Pitaevskii). In half a step of the potential `|ψ|²` stays as it is, so that factor is exact.
* `potential(V)`: a stepper for the same steps in another potential, which leaves the first as it is. It costs far less than a new one. In Rust
  `set_potential(&v)` changes the stepper itself.
* `A`, if given, is a pair of real arrays on the grid, the vector potential times the charge (`qA`, a momentum), and the
  Hamiltonian is `(p − A)²/2m + V`. The two components of the kinetic energy no longer commute, so each step is
  `V/2, x/2, y, x/2, V/2`. Along one axis `A` is a pure gauge, so each of those factors is exact, and the step is unitary
  and gauge covariant. The phase between neighbouring points is the fourth-order rule
  `∫A dx ≈ dx (13(A_j + A_{j+1}) − A_{j−1} − A_{j+2})/24`.
* `evolve2d.flux_tube(grid, flux, radius, center=0, hbar=1)`: such a pair for a straight tube of uniform field through
  `center`, in the symmetric gauge: `|A| = ħ·flux/r` outside `radius` and `ħ·flux·r/radius²` inside, running
  anticlockwise. `flux` is in units of `h/q`. Outside the tube the field is zero and `A = ħ·flux·∇θ`, so a wave packet
  that starts in a region without the tube is the free one times `e^{i·flux·θ}`.
* `step(psi, steps=1, absorbed=None)` returns the evolved state. `absorbed`, if given, is a real array on the grid that
  gains `|ψ|²(1 − mask²)` at every step: the density the mask removed, and where. So `norm² + ∫absorbed dA` stays at its
  starting value to round-off, and an absorbing layer works as a detector: `absorbed·dA` is the probability of a click in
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
| `load(psi)` | puts ψ where the steps are taken, and empties what has been absorbed |
| `run(steps=1)` | takes steps on the ψ that is there. On the GPU they are only queued |
| `await done()` | when the queue is empty |
| `await interleaved()` | ψ as a `Float32Array`, real and imaginary parts in turn |
| `await absorbed()` | what `load` emptied and `run` has filled, a `Float32Array` |
| `setPotential(V)` | with `moving`: another potential from the next step on |
| `follow(loop, every=1)` | with `moving`: from here on a [`fluid`](#fluid) loop looks at the density every `every` steps, which have to take its `time`, and adds its potential to `V`. All of it happens on the GPU. `load` starts it afresh, and `null` ends it |
| `await answer()` | the potential that the loop gives now, a `Float32Array` |
| `destroy()` | frees the memory on the GPU |
| `device`, `wave`, `taken` | on the GPU only: the device, and the buffers of ψ (`array<vec2f>`) and of what is absorbed (`array<f32>`), laid out like the grid. They are storage buffers, so a shader of the same device can read them |

## `phase_space`

* `phase_space.wigner(psi, grid, p, hbar=1)`: `W(x, p) = (1/πħ) ∫ ψ*(x+y) ψ(x−y) e^{2ipy/ħ} dy` of a wavefunction on a
  periodic grid, at every grid point and every momentum in the array `p`: shape `(n, len(p))` in Python, flat with element
  `i·len(p) + j` in JavaScript. ψ counts as zero outside the grid. The sum over `y = s·dx` repeats in `p` with period
  `πħ/dx`, so `|p|` must not exceed `πħ/(2dx)`.
* `phase_space.cat(alpha, phase=0, kappa=0, omega=1, m=1, hbar=1)`: the oscillator state
  `N(|α⟩ + e^{iφ}|−α⟩)`, then left to lose energy into a bath at zero temperature, by the master equation
  `ρ̇ = −iω[a†a, ρ] + κ(aρa† − ½{a†a, ρ})`. `alpha` is real or complex, with `α = (x/x₀ + i x₀p/ħ)/√2` and `x₀ = √(ħ/mω)`.
  Everything is a closed form:

| Member | Value |
|---|---|
| `x0` | `√(ħ/(mω))` |
| `amplitude(t)` | `β = α e^{−iωt − κt/2}` |
| `coherence(t)` | `f = exp(−2\|α\|²(1 − e^{−κt}))`: what is left of the interference between the two parts |
| `wigner(x, p, t=0)` | `W` on the points `(x_i, p_j)`, laid out as above: `N²/πħ` times the Gaussians `e^{−\|ζ∓√2β\|²}` and `2f e^{−\|ζ\|²} cos(φ + 2(ηξ₀ − ξη₀))`, with `ζ = ξ + iη = x/x₀ + i x₀p/ħ` and `ξ₀ + iη₀ = √2β` |
| `density(x, t=0)` | `∫W dp` |
| `mean_n(t)` | `⟨a†a⟩ = e^{−κt}\|α\|²(1 − c cos φ)/(1 + c cos φ)`, `c = e^{−2\|α\|²}` |
| `purity(t)` | `Tr ρ²` |

## `hydrogen`

`hydrogen(Z=1, m=1, k=1, hbar=1)`: one electron and a fixed point charge, `V = −Zk/r`, with `k = e²/4πε₀`. The defaults are
atomic units: lengths in Bohr radii, energies in hartrees.

| Member | Value |
|---|---|
| `a` | `ħ²/(mkZ)` |
| `energy(n)` | `−mk²Z²/(2ħ²n²)` |
| `radial(n, l, r)` | `R_nl(r)`, positive near the origin, with `∫R²r²dr = 1` |
| `polar(l, m, u)` | the part of `Y_lm` that depends on `u = cos θ`, normalisation and Condon–Shortley sign included, so `Y_lm = polar(l, m, cos θ) e^{imφ}` |
| `psi(state, x, y, z)` | `R_nl Y_lm` for `state = [n, l, m]` at points given by three numbers or three arrays of one shape |
| `mean_r(n, l)` | `a(3n² − l(l+1))/2` |
| `r_matrix(n1, l1, n2, l2)` | `∫ R₁ r³ R₂ dr`, by the trapezoid rule in `ln r`, which converges exponentially |
| `position_matrix(s1, s2)` | `⟨s1\|(x, y, z)\|s2⟩`, three complex numbers |

## `qubit`

A spin-½ or any two-level system in the frame that turns with the drive, without decoherence:
`H = (ħ/2)(Δσ_z + Ω(cos φ σ_x + sin φ σ_y))`. State 0 is the north pole of the Bloch sphere.

| Function | Value |
|---|---|
| `bloch(c0, c1)` | the Bloch vector `(x, y, z)` of a state, normalised first |
| `rotate(v, omega, delta, phase, t)` | `v` after a time `t`: an exact turn about `(Ω cos φ, Ω sin φ, Δ)` |
| `p1(v)` | the probability of state 1, `(1 − z)/2` |
| `rabi(omega, delta, t)` | `p1` from state 0: `Ω²/W² sin²(Wt/2)`, `W = √(Ω² + Δ²)` |
| `ramsey(omega, delta, wait)` | `p1` from state 0 after two pulses of length `τ = π/(2Ω)` about x, `wait` apart: `(4Ω²/W²) sin²(Wτ/2) [cos(Δ·wait/2) cos(Wτ/2) − (Δ/W) sin(Δ·wait/2) sin(Wτ/2)]²` |

## `bell`

Two spins in the singlet state, measured along directions at angles `a` and `b` in one plane. Outcomes are ±1.

| Function | Value |
|---|---|
| `probabilities(a, b, visibility=1)` | `{pp, pm, mp, mm}`: `(1 ± E)/4`, for the singlet mixed with a share `1 − visibility` of white noise |
| `correlation(a, b, visibility=1)` | `E = −visibility·cos(a − b)` |
| `local_correlation(a, b)` | `−1 + 2θ/π`, `θ` in `[0, π]` the angle between the settings: the local model in which each pair shares a random direction in the plane and each side reports which half it lies in, with opposite signs |
| `chsh(E)` | `\|E₀ − E₁ + E₂ + E₃\|` for the correlations at `(a, b), (a, b′), (a′, b), (a′, b′)` |
| `estimate(counts)` | from four rows of counts `[pp, pm, mp, mm]` in that order: `{E, sigma_E, S, sigma_S}`. `E` is `(same − different)/N`, 0 where nothing was counted. `sigma_E` is the posterior spread under a uniform prior, `√((1 − Ẽ²)/(N + 3))` with `Ẽ = (same − different)/(N + 2)`, which stays honest for few counts; the four add in quadrature to `sigma_S` |

## `eraser`

A particle (the signal) passes two slits, and a partner made with it carries a record of the path: `(|A⟩|0⟩ + |B⟩|1⟩)/√2`, with
slit A at `+separation/2`. The signal lands on a screen at `distance`, far enough for Fraunhofer diffraction, at `x`. The partner
is measured in the basis `|+⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩` and the state orthogonal to it: `theta = 0` reads the path,
`theta = π/2` erases it. `coherence` multiplies the off-diagonal terms between the two paths, so at 0 the pair shares only the
path, as two classical records would.

`eraser.slits(separation, width, wavelength=1, distance=1)`:

| Member | Value |
|---|---|
| `fringe` | `Λ = λL/separation` |
| `total(x)` | the signal's density whatever is done with the partner, `(a/λL) sinc²(πax/λL)`; it integrates to 1 |
| `joint(x, theta, phase=0, coherence=1)` | `{plus, minus}`: the densities of the signal at `x` with the partner found in each state, `½ total(x) (1 ± coherence·sin θ·cos(2πx/Λ − φ))`. They add up to `total(x)` for every setting, so the setting cannot be read off the screen |

| Function | Value |
|---|---|
| `visibility(theta, coherence=1)` | `V = coherence·\|sin θ\|`, the contrast of the fringes among the signals with one answer |
| `distinguishability(theta)` | `D = \|cos θ\|`: the partner's answer names the slit correctly with probability `(1 + D)/2`. `V² + D² ≤ 1`, with equality at `coherence = 1` |

## `ghost`

Pairs of particles in two transverse dimensions, `x` and `y` alike, in one of two planes: `"position"`, an image of the source,
or `"momentum"`, its far field, where a place stands for a wavenumber. The first particle of a pair meets an object with a
detector behind it that only says whether something came through; the second goes to a camera and never meets the object.

`ghost.entangled(delta, spread)`, `ghost.classical(delta, spread)` and `ghost.thermal(delta, spread)`:

* entangled: the pure state `ψ ∝ e^{−(x₁−x₂)²/4δ²} e^{−(x₁+x₂)²/16s²}`, so `delta` is the standard deviation of `x₁ − x₂` and
  `spread` that of `(x₁ + x₂)/2` (a product state at `δ = 2s`).
* classical: two separate minimum-uncertainty packets, each of variance `δ²/2`, round one centre drawn at random. Its joint density
  in the position plane is exactly that of the entangled state. Needs `δ ≤ 2s`.
* thermal: two photons at a time from a chaotic beam of standard deviation `spread` and squared coherence
  `|g(x₁−x₂)|² = e^{−(x₁−x₂)²/2δ²}`: `P ∝ I(1)I(2)(1 + |g|²)`, in the far field too, whose own coherence follows from the source's.

Each joint density is a sum of Gaussians, with the same variance on both sides and one covariance:

| Member | Value |
|---|---|
| `parts(plane)` | list of `{weight, var, cov}`, the weights adding up to 1. Pairs of a part with `cov = 0` are coincidences by chance |
| `joint(plane, first, second)` | the density of the pair at two points `(x, y)` |
| `beam(plane, x, y)` | the density of either particle alone at the points `(x_i, y_j)`, laid out as on a `Grid2D` |
| `click(plane, rects)` | the probability that the first particle passes an object made of openings `[x0, x1, y0, y1]`, which must not overlap |
| `image(plane, rects, x, y)` | the density of the second particle at `(x_i, y_j)` together with a click: the ghost image. Over all places it adds up to `click`, and the images of an object and of its complement add up to `beam` |
| `product` | `Δ(x₁ − x₂)·Δ(k₁ + k₂)`: `δ/2s` for the entangled pairs and 1 for the classical ones. Pairs that are not entangled cannot go below 1 |

## `paths`

The path integral of a free particle in one dimension. Every path from `a` to `b` in a given time adds an arrow `e^{iS/ħ}`.

`paths.free(t, m=1, hbar=1)`: one straight run, of duration `t`.

| Member | Value |
|---|---|
| `action(a, b)` | `m(b − a)²/2t` |
| `kernel(a, b)` | the exact propagator, `√(m/2πiħt) e^{iS/ħ}` |

`paths.kinked(t1, t2, m=1, hbar=1)`: straight from `a` to `y` in `t1`, then straight to `b` in `t2`.

| Member | Value |
|---|---|
| `whole` | `paths.free(t1 + t2, m, hbar)` |
| `straight(a, b)` | the `y` that the unkinked path crosses, `(a t2 + b t1)/(t1 + t2)` |
| `zone` | the shift of `y` from there that costs an extra action `πħ`, so that the arrow points the other way: `√(2πħ t1t2/(m(t1 + t2)))` |
| `action(a, y, b)` | the sum of the two actions |
| `arrow(a, y, b)` | what the kinks in `dy` add, per `dy`: the product of the two kernels |
| `opening(a, b, y0, y1)` | `∫ arrow dy` over an opening, exactly, by Fresnel integrals. Either end may be infinite; over all `y` it is `whole.kernel(a, b)` |

Slits follow from `opening` with the motion towards them taken as uniform, so that `t1` and `t2` are the times to and from the slits.

| Function | Value |
|---|---|
| `action(x, dt, m=1, V=None)` | the action of the zigzag through `x` at equal steps `dt`: `Σ m(x_{j+1} − x_j)²/2dt − dt(V_j + V_{j+1})/2`, with `V` the potential at the same points |
| `mean_arrow(kinks, spread)` | the mean of `e^{i(S − S₀)/ħ}`, with `S₀` the straight path's action, over zigzags of so many free kinks drawn with probability `∝ e^{−(S − S₀)/(ħ·spread)}`: `(1 − i·spread)^{−kinks/2}`. Its size falls exponentially with the kinks, which is the sign problem of sampling paths |

## `hom`

Two particles meet at a beam splitter, one from each side, and slow detectors watch the outputs. `reflectivity` is `R`, with
`T = 1 − R`.

| Function | Value |
|---|---|
| `overlap(delay, sigma, detuning=0, angle=0, purity=1)` | how alike they are, `Tr ρ₁ρ₂`, for Gaussian packets with a standard deviation `sigma` in frequency, their centres `detuning` apart, polarisations at `angle`, each of the given purity `P` through jitter in arrival time: `P cos²(angle) e^{−P²σ²·delay²} e^{−detuning²/4σ²}` |
| `probabilities(overlap, reflectivity=1/2, statistics="bosons")` | `{coincidence, first, second}`: one in each output, `R² + T² ∓ 2RT·overlap`, or both in the first or the second, `RT(1 ± overlap)` each. The lower signs are for `"fermions"` |
| `visibility(overlap, reflectivity=1/2)` | the depth of the dip against distinguishable particles, `2RT·overlap/(R² + T²)` |
| `classical(overlap, reflectivity=1/2)` | the same coincidences for two light pulses of equal mean energy with a random phase between them, against far-apart pulses: `1 − 2RT·overlap`, so never below a half |

## `frames`

A quantum reference frame for positions on a line, after Giacomini, Castro-Ruiz and Brukner, *Nature Communications* 10, 494 (2019):
two particles A and B described from a laboratory C, or B and C described from A. Only position is taken along: a frame here has no
velocity, no orientation and no clock.

| Function | Value |
|---|---|
| `change(psi)` | `ψ(x_A, x_B)` to `ψ′(q_B, q_C) = ψ(x_A = −q_C, x_B = q_B − q_C)`. It is unitary, and every distance between two of the three bodies is as likely as before. Applied again, it goes on to B's frame, and a third time back to C's |
| `purity(psi)` | of either particle alone, `Tr ρ_A² = Tr ρ_B²`: 1 for a product state, and `1/purity` counts the terms of the Schmidt sum |

`psi` is a square array with an even side `n`, laid out as on a `Grid2D` centred on 0 whose axes are alike. Positions wrap round at the
ends, so a state must stay clear of them: `|x_B − x_A|` below half the length.

## `lattice`

`lattice.optical(depth, d=1, m=1, hbar=1)`: a particle in `V = depth·sin²(πx/d)`, as in an optical lattice, solved in plane waves.
Bands count from 0. A wavenumber `k` may lie outside `−π/d … π/d`; it is folded back.

| Member | Value |
|---|---|
| `recoil` | `E_R = π²ħ²/(2md²)` |
| `potential(x)` | `V` |
| `energy(k, band=0)` | `E_n(k)` |
| `velocity(k, band=0)` | `(1/ħ) dE_n/dk`, from the state's mean momentum |
| `width`, `gap` | of the lowest band, `E₀(π/d) − E₀(0)`, and from it to the next one at `k = π/d` |
| `bloch_period(force)` | `h/(\|force\|·d)` |
| `swing(force)` | `width/\|force\|`, how far a packet of the lowest band swings along the force |
| `zener(force)` | the Landau–Zener share that crosses to the next band on each pass of `k = π/d`, `e^{−gap²·m·d/(4ħ²\|force\|)}`: both bands taken as straight lines that would cross there, as in a weak lattice |
| `packet(grid, x0=0, sigma=1, k0=0, band=0)` | a normalised packet within one band, with weight `e^{−σ²(k−k₀)²}` over its `k`, so about `sigma` wide round `x0` |
| `populations(psi, grid, count=3)` | the share of `psi` in each of the lowest bands |

`packet` and `populations` need a periodic grid that holds a whole number of periods. A constant force is a term `−force·x` in the potential
given to `evolve1d`.

## `grover`

Searching `items` places, `marked` of which are right, after Grover. The state starts as the even sum over all places. A step has two
halves: the oracle turns the marked amplitudes over, and then every amplitude is reflected about the mean.

`grover.search(items, marked=1)`:

| Member | Value |
|---|---|
| `angle` | `θ = asin √(marked/items)` |
| `best` | the number of whole steps that brings the state nearest the top of its first rise: `(2k + 1)θ` nearest `π/2`, the smaller `k` of two that tie |
| `amplitudes(steps)` | `{marked, rest}`: the complex amplitude of one marked place and of one other. After `k` whole steps `sin((2k + 1)θ)/√marked` and `cos((2k + 1)θ)/√(items − marked)`. In between, the first half of a step is `e^{iφP}` with `P` onto the marked places and the second `e^{−iφ(1 − \|s⟩⟨s\|)}` with `s` the even sum, each with `φ` going from 0 to `π`, so the state in between is a real one too |
| `success(steps)` | the chance that a look finds a marked place |
| `classical(looks)` | the chance to have found one after opening so many different places at random |

## `shor`

Shor's algorithm for small numbers, computed classically. `base` is `a`, `modulus` is `N` (2 to 8192), and `qubits` is the length `t` of the
register that holds the exponent, 1 to 26, with `size = 2^t`.

| Function | Value |
|---|---|
| `power(base, exponent, modulus)` | `aˣ mod N` |
| `order(base, modulus)` | the period `r`: the smallest `r ≥ 1` with `a^r = 1 mod N`, found by trying. It needs `gcd(a, N) = 1` |
| `qubits(modulus)` | the smallest `t` with `2^t ≥ N²` |
| `convergents(reading, qubits, modulus)` | the convergents `[p, q]` of the continued fraction of `reading/size` with `q < N`, in order |
| `period(reading, qubits, base, modulus)` | the smallest of those `q` with `a^q = 1 mod N`, or 0 where there is none |
| `factors(base, period, modulus)` | `[f, N/f]`, the smaller one first, from `gcd(a^{period/2} ∓ 1, N)`; empty for a period that is odd or 0, or where both are trivial |
| `chance(base, modulus, qubits=…)` | the chance that one run, read as above and with no second try, gives factors |

`shor.register(period, qubits)`: the exponent's register once the values `aˣ` have been computed beside it. Finding one value leaves the comb
`offset, offset + r, offset + 2r, …`, and the Fourier transform takes `\|x⟩` to `Σ_c e^{2πixc/size}\|c⟩/√size`.

| Member | Value |
|---|---|
| `size` | `2^t` |
| `teeth(offset=0)` | how many teeth that comb has |
| `amplitude(reading, offset=0, teeth=all)` | of `reading` after the transform, for the comb's first `teeth` alone, normalised |
| `probability(reading)` | averaged over the offsets as they turn up |
| `probabilities()` | all of them |

## `ions`

The gate of Sørensen and Mølmer on two ions that share one mode of motion, in the Lamb–Dicke limit:
`H = ħ·coupling·J (a† e^{iδt} + a e^{−iδt})`, with `J = (σx₁ + σx₂)/2` and `δ = detuning`, starting from both ions in 0. The part of the
state with `J = m` is pushed round a circle in phase space, and picks up a phase that goes with the area.

`ions.gate(coupling, detuning, nbar=0, heating=0)`: the mode starts thermal with `nbar` quanta and gains `heating` quanta per unit of time from
a noisy field.

| Member | Value |
|---|---|
| `radius`, `loop_time` | of the circle for `m = 1`: `coupling/\|δ\|` and `2π/\|δ\|` |
| `displacement(t)` | `α = −(coupling/δ)(e^{iδt} − 1)`; the part `m` sits at `mα` |
| `phase(t)` | `Θ = radius²(δt − sin δt)`; the part `m` has turned by `m²Θ` |
| `blur(t)` | `Γ`: what the motion still knows of the spins. The coherence between `m` and `m′` is down by `e^{−Γ(m − m′)²}`, `Γ = \|α\|²(nbar + ½) + heating·∫\|α(s) − α(t)\|² ds` |
| `populations(t)` | `{both0, odd, both1}` |
| `fidelity(t)` | with the entangled state that a closed loop with `\|Θ\| = π/2` makes, `(\|00⟩ + i\|11⟩)/√2` up to a phase for `δ > 0`: `(3 + e^{−4Γ} + 4e^{−Γ} sin\|Θ\|)/8`. Above ½ the ions are entangled |

`ions.design(coupling, loops=1)`: `{detuning, time}` for a gate of so many loops, `δ = 2·coupling·√loops` and `2π·loops/δ`.

## `zeno`

A state that is looked at `n` times at equal intervals, each look asking only whether it is still there.

| Function | Value |
|---|---|
| `driven(n, angle=π)` | a two-level atom driven through `angle` in all: found in its first state at every look, `cos^{2n}(angle/2n)` |
| `population(n, angle=π)` | found there at the last look, whatever the others said: `(1 + cosⁿ(angle/n))/2`, as in Itano and others, *Physical Review A* 41, 2295 (1990) |
| `decay(rate, width, detuning=0)` | a level that decays into a Lorentz-shaped band of half-width `width` whose centre lies `detuning` away, at `rate` where that band is wide and centred |

| Member of `decay` | Value |
|---|---|
| `amplitude(t)` | `e^{−μt/2}(cosh(Dt/2) + (μ/D) sinh(Dt/2))`, `μ = width − i·detuning`, `D = √(μ² − 2·rate·width)`; exact |
| `survival(t)` | its modulus squared, `1 − (t/zeno_time)²` at first |
| `zeno_time` | `√(2/(rate·width))` |
| `golden` | the golden-rule rate, `rate/(1 + (detuning/width)²)` |
| `watched(t, n)` | still there at each of `n` looks up to `t`: `survival(t/n)ⁿ` |
| `watched_rate(interval)` | the decay rate that looks so far apart give, `−ln(survival(interval))/interval` |

## `hbt`

Atoms counted in pairs after they have flown from a small source, after Hanbury Brown and Twiss. The source is Gaussian and thermal, far
from condensing, and the flight long enough that the cloud has outgrown it many times.

| Function | Value |
|---|---|
| `length(size, t, m=1, hbar=1)` | how far apart two atoms still show their kind, `ħt/(m·size)`, with `size` the standard deviation of the source along that axis |
| `g2(distance, length, statistics="bosons", blur=0, axes=1)` | pairs at this distance against pairs of unrelated atoms: `1 ± e^{−distance²/length²}`, plus for `"bosons"`, minus for `"fermions"`, and 1 for `"coherent"` atoms from a condensate. With each position off by a normal error `blur` along each of `axes` axes, `length²` in the exponent goes to `w² = length² + 4·blur²` and the bump is `(length/w)^axes` as high |
| `filling(density, length, axes=1)` | how full the fullest state is on average, `density·(√(2π)·length)^axes`. For fermions it cannot exceed 1 |

## `spin`

A spin `j`, or `n = 2j` spins of one half that act as one. States and matrices run from `m = j` down to `−j`.

| Function | Value |
|---|---|
| `matrices(j)` | `{x, y, z}`, the matrices of `J_x`, `J_y` and `J_z` for `ħ = 1`. In Python and Julia `x` and `z` are real arrays; in JavaScript each is `{ re, im }` |
| `rotation(j, angle)` | the real matrix `⟨j m′\|e^{−i·angle·J_y}\|j m⟩`, rows `m′`; row by row in JavaScript. Its squares are the chances to find `m′` along an axis tilted by `angle` |
| `kernel(j, s=0)` | `Δ_m`, for which the picture on the sphere is `W(θ, φ) = Σ_m Δ_m p_m(θ, φ)`, with `p_m` the chance to find `m` along that direction. `W` averages to `1/(2j + 1)` over the sphere, and `Σ Δ_m = 1`. `s = 0` is the Wigner function, `−1` the Husimi function, for which only `Δ_j = 1` is left, and `1` the P function, for which they are `(−1)^{j−m}·C(2j+1, j−m+1)`. More below |
| `twisted(n, angle)` | the state after `e^{−i·angle·J_z²}` on `n` spins that all point along x |
| `twist(n, angle)` | its moments, in closed form (Kitagawa and Ueda, *Physical Review A* 47, 5138 (1993)), below |

| Of `twist` | |
|---|---|
| `mean` | `⟨J_x⟩/j = cos^{n−1}(angle)` |
| `least`, `most` | the variances across x along the quietest and the noisiest direction, over `n/4`, that of independent spins |
| `tilt` | the angle of the noisiest direction from y towards z |
| `wineland` | `least/mean²`: the squared error of an angle read from these spins, against `1/n` for independent ones. Below 1 it beats the standard quantum limit. Infinite where `mean²` vanishes or is too small for a double; for two spins it is `1/(1+\|sin(angle)\|)` right up to there |

| Function | Value |
|---|---|
| `evolve(state, t, field=(0, 0, 0), twist=0)` | the state after `e^{−iHt}`, `H = Σ field_a J_a + Σ twist_ab J_a J_b` with `a` and `b` over `x, y, z` and `twist` a symmetric matrix of three rows. One-axis twisting has `twist_zz = 1` alone, two-axis twisting `twist_yz = twist_zy = 1`, for which spins along x get quieter along z and louder along y, their variances by `e^{∓2nt}` at first |
| `moments(state)` | `{arrow, spread}`: `⟨J⟩/j`, and the covariances of `J_x`, `J_y` and `J_z` over `n/4`, as a matrix of three rows |
| `squeezing(state)` | what `twist` gives, for any state: `mean` is the length of the arrow, `least` and `most` are across it, and `tilt` is the angle from `ẑ × arrow` towards `arrow × (ẑ × arrow)`, which for an arrow along x is from y towards z. Also `fisher`, the largest eigenvalue of `spread`: the quantum Fisher information of a pure state over `n`, so that the best measurement reads an angle with a squared error `1/(n·fisher)`. It is 1 for independent spins and at most `n`. Where `mean` is below 1e-9 the directions are those across x, and `wineland` is infinite |

In JavaScript the state comes first, then one options object: `evolve(state, { t, field, twist })`. States are normalised first in `moments` and
`squeezing`. A state is a list of 2 to 1001 numbers. `evolve` is a Taylor series in steps of at most 2 radians of the fastest part, good to about
`1e-16·√steps`, and refuses more than 100000 radians in all.

The pictures on the sphere come from the multipoles of the state, `W_s = Σ_k c_k^{−s} (part of rank k of W_0)`, with
`c_k = ⟨j j; k 0|j j⟩`, `c_k² = Π_{i=1}^{k} (2j+1−i)/(2j+1+i)`, the share that a sharp arrow has of its `k`-th multipole (Várilly and Gracia-Bondía,
*Annals of Physics* 190, 107 (1989); Koczor, Zeier and Glaser, *Physical Review A* 101, 022318 (2020)). Ranks above `2j` are no part of the state: a P
function is only fixed up to them, and here they are zero. The finest rank is weighed by `c_{2j}^{−s} = C(4j+1, 2j)^{s/2}`, about `2^{2js}`, so that for `s > 0` a picture
of many spins magnifies the last digits of the state by that much.

`j` goes up to 200, `n` from 2 to 1000, and `s` from −1 to 1.

## `condensate`

`condensate.trap(atoms, axial, radial, a=0, m=1, hbar=1)`: bosons in a harmonic trap with the angular frequencies `axial` along one axis and
`radial` across it, for many atoms. `a` is the scattering length. With `a = 0` the gas is ideal. Otherwise the condensate has its
Thomas–Fermi shape and interactions act on the condensed share to first order; the thermal cloud keeps the shape of an ideal one.
Temperatures `t` are shares of the ideal gas's critical temperature.

| Member | Value |
|---|---|
| `omega`, `length` | `ω̄ = (axial·radial²)^{1/3}` and `√(ħ/mω̄)` |
| `kTc` | `ħω̄(atoms/ζ(3))^{1/3}` |
| `chemical(share)` | `μ = ½ħω̄(15·share·atoms·a/length)^{2/5}` |
| `eta` | `chemical(1)/kTc` |
| `fraction(t)` | the condensed share `f`: `f = 1 − t³ − (ζ(2)/ζ(3))·eta·t²·f^{2/5}`, and 0 from `t = 1` |
| `fugacity(t)` | 1 up to `t = 1`, then `Li₃(z) = ζ(3)/t³` |
| `scales(flight)` | how many times the condensate has grown along the axis and across it since the trap went off: `√(1 + ω²·flight²)` each when ideal, and otherwise `b̈ᵢ = ωᵢ²/(bᵢ·b_axial·b_radial²)` (Castin and Dum, *Physical Review Letters* 77, 5315 (1996)) |
| `cloud(t, flight=0)` | the thermal cloud's two widths, `√(kT/m)·√(1 + ω²·flight²)/ω` |
| `core(t, flight=0)` | the condensate's: Thomas–Fermi radii, or standard deviations when ideal |
| `column(x, y, t, flight=0)` | atoms per area seen from the side, `{thermal, core}`, with `x` along the axis: a row for each `x` |

`condensate.polylog(order, z)`: `Li₂` or `Li₃` for `0 ≤ z ≤ 1`.

## `teleport`

Alice holds a qubit with the arrow `v` and half of a pair in the state `(|00⟩ + |11⟩)/√2`, mixed with white noise so that a share `quality` of
its correlation is left. She measures her two qubits together and gets one of four answers, each with chance ¼ whatever `v` is: 0 for
`|00⟩ + |11⟩`, 1 for `|00⟩ − |11⟩`, 2 for `|01⟩ + |10⟩`, 3 for `|01⟩ − |10⟩`.

| Function | Value |
|---|---|
| `arrows(v, quality=1)` | Bob's arrow after each answer, before he does anything: `quality·v`, turned half round about nothing, z, x or y. They add up to zero, so without the answer his qubit says nothing |
| `fix(v, answer)` | the same half turn again, which is what Bob does when he hears the answer |
| `fidelity(quality=1)` | how well the state that arrives matches a pure one that was sent, `(1 + quality)/2`. Measuring and telling reaches 2/3, so a pair is of use from `quality = 1/3` |

## `bragg`

Atoms in a lattice of light that is switched on for a moment. The lattice stands still and `k` is half its wavenumber; momenta count in `ħk`,
rates in `ω_r = ħk²/2M` and times in `1/ω_r`. The state of momentum `m + offset` has energy `(m + offset)²`, and the light couples `m` to
`m ± 2` with `Ω(t)/2`, `Ω` being the two-photon Rabi frequency `Ω₁Ω₂/2Δ`, as in Müller, Chiow and Chu, *Physical Review A* 77, 023609 (2008).
Every atom starts in `m = −order`, and `m = +order` is where a Bragg pulse takes it.

`bragg.pulse(order, rabi, width, shape="gaussian", step=0.05, zeros=3, tones=[(1, 0, 0)])`: `rabi` is the peak of `Ω`. With `t` from the middle of the
pulse, `Ω/rabi` is

| `shape` | | from `start` to `end` |
|---|---|---|
| `gaussian` | `e^{−t²/2·width²}` | `±5·width` |
| `sine` | `cos²(πt/width)` | `±width/2` |
| `square` | 1 | `±width/2` |
| `sinc` | `sin(x)/x`, `x = 2π·zeros·t/width` | `±width/2`, with that many zeros to either side |
| `reburp` | `Σ aₙ cos(2πnt/width)`, `n` from 0 to 15, `aₙ` the sizes in arXiv:2411.09284 over their sum, 6.24 | `±width/2` |

`tones` make one pulse out of several lattices that move past each other: each is `(share, rate, phase)`, and what takes `m` to `m + 2` is then
`Ω(t)/2 · Σ share·e^{−i(rate·t + phase)}`, with its conjugate for the way back. A tone's resonance is at `offset = rate/4` for every order, and its phase
is that of a lattice `cos(2kz − rate·t − phase)`. Two with half each at `±rate` and `±phase` are a pulse times `cos(rate·t + phase)`.

| Member | Value |
|---|---|
| `start`, `end`, `area` | `area` is `∫Ω dt`, for a Gaussian without its cut ends. For order 1 in a long pulse a mirror has `π`, or that much in each tone |
| `envelope(t)` | `Ω(t)`, 0 outside the pulse, without the tones |
| `drive(t)` | `Ω(t)` with them, a complex number |
| `amplitudes(offset=0, t=end)` | of all the states kept: `orders`, from `−(N − 1)` to `N − 1` in steps of 2, and in Python `psi`, in JavaScript `re` and `im` |
| `transfer(offset=0)` | the share in `+order` at the end; an array of offsets gives an array |
| `trace(times, offset=0)` | `orders`, and `rows`: every state's share at each of the times, which must not go back |

The states reach 4 pairs past `p = √(rabi·Σ|share| + order²) + max(|offset|, |rate|/4)`, with the largest `|rate|`: tones can hand an atom on
from one to the next. Between free phases, which are exact, the light acts at six points of every step, a
splitting of fourth order (Blanes and Moan, *Journal of Computational and Applied Mathematics* 142, 313, 2002). Steps are no longer than `step`, nor than
`min(40·step, 8)/(rabi·Σ|share|)`, `min(40·step, 4)` over the largest gap in energy between neighbours that matter, `4(p + 1)`,
a third of the width of a Gaussian, a twelfth of a sine, a twelfth of a sinc over the larger of `zeros` and 1, and a 180th of a reburp. With the default `step` shares are good to about 1e-7 for order 1, and to 1e-5 for order 5 at `rabi` 38.

| Function | Value |
|---|---|
| `effective_rabi(order, rabi)` | `rabi^n / (8^{n−1} (n−1)!²)`, the lowest order in `rabi`, for a pulse much longer than `1/ω_r` |
| `two_level(order, rabi, time, offset=0)` | the share a square pulse transfers where only the two states matter: `w²/s²·sin²(st/2)`, `w` that rate and `s² = w² + (4·order·offset)²` |

## Small systems

`matrix`, `levels`, `density`, `lindblad`, `fock` and `hubbard` work on states that are short lists and on matrices over them. They are made for up to about 60 states
with a density matrix and 200 with a state alone, and `hubbard` for up to 10 000.

* A state is a list of amplitudes and need not be normalised, except where it says so. A matrix is square: an `(n, n)` array in Python, a matrix in Julia and the Wolfram
  Language, and in JavaScript and Rust a flat list, row by row. In JavaScript that is `{ re, im }`, or a plain list where it is real.
* Of several systems side by side the index of the last runs fastest: `|a b c⟩` has the place `(a·n_B + b)·n_C + c`. That is the order of `kron`.
* `density.expect`, `lindblad.evolve` and `stepper.step` take a state in place of `rho`, and it stands for `|ψ⟩⟨ψ|`. The others need the matrix, which `density.pure` makes
  of a state: in a flat list, four amplitudes and a matrix of two rows look the same. In those three a single number is a matrix.
* `H` must be Hermitian, to within 1e-10 of its largest entry.
* In JavaScript the state or matrix comes first and settings follow as one object: `density.reduce(psi, { dims, keep })`. `matrix.evolve`, all of `lindblad` and `levels`, and `hubbard.chain` take
  one object: `lindblad.evolve({ H, jumps, rho, times, hbar })`, `levels.follow({ H, values })`. A chain's members are positional, and so is `mu` in `hubbard.lobe(mu, { filling })`. `matrix.kron(A, B)`, `density.expect(rho, A)`, `fock.coherent(alpha, size)` and
  `fock.poisson(mean, n)` stay positional.
* Parts and jumps (`keep`, `jump`) count from 0, and from 1 in Julia and the Wolfram Language.
* One entry for each time comes back as an array with the time first, and in JavaScript as a list.
* In the Wolfram Language exact input gives exact answers, and a symbol stands for a real number.

## `matrix`

| Function | Value |
|---|---|
| `eigh(H)` | `{values, vectors}`: the eigenvalues, ascending, and the eigenvectors as columns, orthonormal. The first of the largest entries of each vector (to a part in 10⁶) is real and positive |
| `evolve(H, psi, t, hbar=1)` | `e^{−iHt/ħ} ψ` at one time or at each of several, which need no order. The norm stays what it was |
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

In `follow` the levels start in the order of their energies, with the phases of `matrix.eigh`. If some are equal there, they are what they become just after. At the next value each
line goes on in the state that holds most of the last one, with the phase that makes their product real and positive. Where that leaves a doubt, because a state holds less than ¾ of
the last one or two lines have changed places, `follow` looks halfway, and again halfway, until it is settled or no number lies between. So two lines cross only where the levels
meet, to within 1e-9 of the largest level. Lines that cross and cross back between two of the `values` end where they began, and `follow` does not notice. For a complex `H` the phase is
that of parallel transport from one of the `values` to the next, and gathers a geometric phase as the steps become small.

## `density`

| Function | Value |
|---|---|
| `pure(psi)` | `\|ψ⟩⟨ψ\|` |
| `reduce(psi, dims, keep)` | the matrix of the parts `keep` of a system in the state `ψ`, the rest summed over. `dims` lists the number of states of each part, and `keep` is one part or several, in the order wanted |
| `partial_trace(rho, dims, keep)` | the same for a system that has a matrix |
| `expect(rho, A)` | `Tr ρA`, or `⟨ψ\|A\|ψ⟩` for a state; a complex number, not divided by the trace |
| `purity(rho)` | `Tr ρ²/(Tr ρ)²`: 1 for a state, `1/n` for an even mixture |
| `entropy(rho, base=2)` | `−Tr ρ log ρ` of `ρ/Tr ρ` |
| `concurrence(psi)` | for two qubits in a pure state, `2\|ψ₀₀ψ₁₁ − ψ₀₁ψ₁₀\|/⟨ψ\|ψ⟩` |

## `lindblad`

`dρ/dt = −(i/ħ)[H, ρ] + Σ (LρL† − ½{L†L, ρ})`, with each of the `jumps` an `L` that holds the root of its rate. An atom that decays at the rate
`γ` has `√γ·fock.lower(2)`. Light that leaks out at the rate `κ` has `√κ·a`; surroundings that hold `n̄` quanta make it `√(κ(n̄+1))·a` and `√(κn̄)·a†`.

| Function | Value |
|---|---|
| `evolve(H, jumps, rho, times, hbar=1)` | `ρ` at each of the times, which start at 0 or later and must not go back. `rho` is at time 0. It may be any square matrix, such as the `Aρ` that a correlation in time starts from |
| `stepper(H, jumps, dt, hbar=1)` | `.step(rho, steps=1)` gives `ρ` a time `steps·dt` later |
| `steady(H, jumps, hbar=1)` | the state of trace 1 that everything tends to. It is an error if there are several. What settles more slowly than 1e-10 of the fastest rate counts as never settling |
| `trajectory(H, jumps, psi, times, random, hbar=1)` | one single run from `ψ`, whose mean over many runs is `evolve`: `{states, clicks}`, with the normalised state at each of the times, and `{t, jump}` for each click up to the last |
| `monitor(H, jumps, dt, efficiency=1, drives=[], hbar=1)` | steps of a system whose jumps are watched all the time: see below |

`random` is a function that gives a number from 0 up to but not 1. It is asked when the first click comes, then which jump that is, then when the next one comes, and so on:
a click comes when the chance that there was none has fallen to the number, and the jump is the first whose share, added to those before it, passes the number.
The same numbers give the same run in every implementation. A click at exactly one of the times is in that state.

A monitor follows `dρ = 𝓛ρ dt + Σ √η_j (L_jρ + ρL_j† − ⟨L_j + L_j†⟩ρ) dW_j`, where `𝓛ρ` is the right side of the equation above, and its record is `r_j = √η_j⟨L_j + L_j†⟩ + dW_j/dt`, the mean of
each step. `efficiency`, from 0 to 1, is one number for all jumps or one for each. The record of a jump with 0 is 0.
`drives` are Hermitian matrices `F_k`. A step has `H + Σ u_k F_k` in place of `H`, with the `drive` `u`, which is all 0 if left out.

| Member | Value |
|---|---|
| `step(rho, noise, drive)` | `{state, record}` after a step in which `noise` holds one number from the standard normal distribution for each jump. In JavaScript `step(rho, { noise, drive })` |
| `follow(rho, record, drive)` | the state after a step with this record. In JavaScript `follow(rho, { record, drive })` |

A state `ψ` in place of `rho` gives a state back if every `efficiency` is 1, with its phase, and a matrix otherwise. What comes out has norm or trace 1. The middle of a jump, `tr L_j/n`, tells
nothing about the state and adds `s_j = 2√η_j Re tr L_j/n` to its record. With `𝓑_jρ = √η_j(L_jρ + ρL_j†) − s_jρ`, `y_j = r_j − s_j` and `D = 𝓛 − ½Σ𝓑_j²`, a step is `e^{D dt/2} e^{𝓑_1 y_1 dt/2} … e^{𝓑_n y_n dt} … e^{𝓑_1 y_1 dt/2} e^{D dt/2}`, brought to trace 1, over the jumps whose efficiency is not 0. So a density matrix stays positive
whatever `dt` is. The record that a step draws is `r_j = ⟨c_j + ½dt·𝓛†c_j⟩ + (ξ_j + ½dt Σ_k C_jk ξ_k)/√dt`, with `c_j = √η_j(L_j + L_j†)`, `H` in `𝓛†` with its drives, the noise `ξ` and
`C_jk = ½ Re⟨c_jK_k + K_k†c_j + c_kK_j + K_j†c_k⟩ − ⟨c_j⟩⟨c_k⟩`, `K_j = √η_j L_j`. Averaged over the noise it is `evolve` to second order in `dt` if the watched jumps commute with one another, and to first if not.
In Python and Julia the noise, the record and the drive are arrays, and a single number will do for one jump or drive. The Wolfram paclet has no exact numbers here.

## `feedback`

`feedback.oscillator(strength, efficiency=1, heating=0, omega=1, m=1, hbar=1)`: a harmonic oscillator whose place is watched all the time, by the jump `√strength·x`, with a force that answers.
`⟨p²⟩` grows by `ħ²(strength + heating)` a unit of time, and the record is `x` with white noise of density `1/(4·efficiency·strength)`. `heating` leaves no record. A state is Gaussian:
`{x, p, xx, pp, xp}`, the means, the variances and the covariance `½⟨xp + px⟩ − ⟨x⟩⟨p⟩`.

| Member | Value |
|---|---|
| `variances` | `{xx, pp, xp}`, where they settle whatever the record says: `xp = ħ²K/(mω² + √(m²ω⁴ + 4ηkħ²K))`, `xx = √(2xp/(4ηkm))`, `pp = m·xx(mω² + 4ηk·xp)`, with `k` the strength, `η` the efficiency and `K = k + heating` |
| `purity` | `√(ηk/K)`, the `Tr ρ²` that goes with them |
| `floor` | `mω²xx + 2ηk·xx·xp + ω·xp`, the least mean energy that a force through these estimates can hold, however hard |
| `thermal(nbar=0)` | the state of `nbar` quanta on average |
| `energy(state)` | `(p² + pp)/2m + ½mω²(x² + xx)` |
| `stepper(dt)` | steps in which the force holds still, and whose record is the mean of `x` over the step with its noise. Exact for any `dt` |
| `control(gain, stiffness)` | the force `−gain·p − m·stiffness·x`. Left out, `stiffness` is `ω·gain²/(√(4ω² + gain²) + 2ω)`, which with this `gain` is the best for some price on the force squared |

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

## `fock`

| Function | Value |
|---|---|
| `lower(size)` | the matrix of `a`, `⟨n−1\|a\|n⟩ = √n`, on the first `size` number states. It is real, and `a†` is its transpose |
| `poisson(mean, n)` | `e^{−mean} meanⁿ/n!`, for one `n` or several |
| `coherent(alpha, size)` | `{psi, lost}`: the amplitudes `e^{−\|α\|²/2} αⁿ/√n!` below `size`, not renormalised, and the chance of what lies above. In JavaScript `{ re, im, lost }` |
| `modes(sizes)` | the matrix of `a` of each mode, on all of them together |
| `beam_splitter(psi, sizes, theta, phase=0)` | `{psi, lost}` after `e^{−iθ(e^{iφ}a†b + e^{−iφ}ab†)}` on two modes `a`, `b`, of `sizes` states: `a† → cosθ·a† − i·e^{−iφ}sinθ·b†` and `b† → cosθ·b† − i·e^{iφ}sinθ·a†`. `θ = π/4` splits evenly. Each total number is turned on its own, so what stays below `sizes` is exact; `lost` is the chance of the rest. The two hold at most 400 quanta together |
| `fermions(modes)` | the matrix of `c` of each of up to 8 modes with room for one fermion, with the signs that make them anticommute (Jordan and Wigner) |

## `cavity`

`cavity.jaynes_cummings(g, delta=0, hbar=1)`: a two-level atom and one mode of light, `H = ħg(a†σ₋ + aσ₊)`, with `delta` the light's frequency less the atom's.

| Member | Value |
|---|---|
| `rabi(n)` | `√(4g²(n+1) + delta²)`: how fast an excited atom and `n` photons swing |
| `levels(n)` | the energies of the pair `\|e, n⟩`, `\|g, n+1⟩` from their middle, `∓ħ·rabi(n)/2` |
| `excited(amplitudes, t)` | the chance to find the atom excited, for one time or several, if it starts so and the light has these amplitudes of `n` photons. They are taken as they are, so amplitudes that do not add up to 1 give that much less or more |

## `hubbard`

`hubbard.chain(atoms, sites, J=1, U=0, ring=False, hbar=1)`: bosons on a row of sites, or on a ring, `H = −J Σ(a_i†a_{i+1} + a_{i+1}†a_i) + (U/2) Σ n_i(n_i − 1)`. `J` is not
negative. A ring of two sites has one bond, not two.

| Member | Value |
|---|---|
| `states` | how many atoms are on each site, for each state, those with the most on the first site first: for two on two `[2, 0], [1, 1], [0, 2]`. States and amplitudes keep this order |
| `ground()` | `{energy, psi}`: the lowest energy and its state, real, normalised, with a positive sum. For `J = 0`, where several states can share it, the part of it that lies along the even sum of all states |
| `evolve(psi, t)` | the state a time `t` later, for one time or several, which need no order and may be negative. The norm stays what it was |
| `numbers(psi)`, `variance(psi)` | the mean number on each site, and its variance |
| `coherence(psi)` | the matrix of `⟨a_i†a_j⟩`, with the mean numbers on its diagonal |
| `momentum(psi, k)` | `(1/sites) Σ_ij e^{ik(i−j)}⟨a_i†a_j⟩`, for one `k` or several: how many atoms fly off with the phase `k` from one site to the next. Over the `k = 2πq/sites` of a ring it adds up to `atoms` |

`numbers`, `variance`, `coherence` and `momentum` normalise the state first. There may be at most 200 sites and 10 000 states, `C(atoms + sites − 1, atoms)`.

`hubbard.lobe(mu, filling=1)`: the largest `zJ/U` at which a lattice with `z` neighbours to each site is a Mott insulator with `filling` atoms on each site, in mean field:
`(n − μ)(μ − n + 1)/(1 + μ)` for the chemical potential `μ` in units of `U`, from `n − 1` to `n`, and 0 outside.

## `fluid`

Atoms squeezed so flat that they move in a plane, all in one wave `ψ` with `iħ ∂ψ/∂t = (−ħ²∇²/2m + V + g|ψ|²) ψ`, which `evolve2d.split_step(..., g=g)` steps. This is what
goes around the steps: walls, vortices to start with, what the energy is made of, and a loop that calms or feeds the sound. The guide is [`quantum-fluid.md`](../docs/quantum-fluid.md).

* `fluid.flat(a, omega, m=1, hbar=1)`: what a trap with the angular frequency `omega` makes of atoms with the scattering length `a`: `thickness = √(ħ/mω)`, `strength = √(8π)·a/thickness` and
  `g = strength·ħ²/m`.
* `fluid.box(grid, side, height, edge=1)`: walls `height·(1 + tanh((max(|x|, |y|) − side/2)/edge))/2` around the middle of the grid.
* `fluid.likeness(vortices)`: the share of vortices whose nearest neighbour turns the same way, and ½ for fewer than two.
* `fluid.gas(grid, g=1, density=1, m=1, hbar=1)`: a fluid with `|ψ|² = density` where nothing is in the way, on a `Grid2D` with a power of two from 4 of points along each axis.
  All sums over waves take the grid as closed on itself, and the wave that is its own opposite has no slope.

| Member | Value |
|---|---|
| `mu`, `healing`, `speed` | `g·density`, `ħ/√(m·mu)` and `√(mu/m)` |
| `longest_step` | the `dt` with `ħ(π²/dx² + π²/dy²)dt/2m + 2·arctan(mu·dt/ħ) = π`. With longer steps a fluid at rest boils |
| `frequency(k)` | of sound: `√(ε(ε + 2mu))/ħ` with `ε = ħ²k²/2m` |
| `fastest_fading(k, time)` | the `Γ` up to which a loop that looks every `time`, and holds its answer until the next look, calms a wave: `cos θ·ω²·time/(2(1 − cos θ))` with `θ = ω·time`, and 0 from `θ = π/2` on |
| `energy(psi, V=None)` | `∫ ħ²\|∇ψ\|²/2m + g(\|ψ\|² − density)²/2 + V\|ψ\|²`, which is 0 for the fluid at rest |
| `spectra(psi, inside=None)` | `{k, vortical, sound, pressure, squeezed}`: energy per unit of `k` in rings `dk` wide, the larger of the two axes'. `√n·v`, the flow, falls into a part across `k`, which is that of vortices, and one along it. `pressure` is that of `ħ\|∇√n\|`, and `squeezed` that of `g(n − density)²/2`, with `n − density` times `inside` first |
| `spectra_at(psi, k, inside=None)` | the same at the wavenumbers `k`, a number or a list, each above 0: smooth curves with no rings, for fields with nothing beyond the grid, which is not closed on itself here. `ε(k) = (kħ²/4πm) ∫ J₀(kr) C(x) d²x` with `C` the correlation of a field with itself, and for the parts of the flow `½(C ± …)` with `J₂` as well ([A. S. Bradley and others](https://arxiv.org/abs/2112.04012)). In JavaScript `spectraAt(psi, k, { inside })` |
| `vortices(psi, inside=None)` | a list of `{x, y, sign}`: the squares of four points that the phase runs around once, `sign` 1 if anticlockwise. Of a square with a corner where `inside` is not above 0 nothing is said. The place is where the plane through the four values is 0 |
| `flux(psi, scales, V=None, loop=None)` | `{held, up, pressure, beams, loop}`, each one number for each of the `scales`. For a `K`, density and momentum are smoothed with `e^{−k²/2K²}` to `n̄`, `j̄`; `held` is the energy `∫ j̄²/2mn̄` of the smooth motion, and the other four add up to its rate of change: what smaller scales hand `up` through the stresses, the `pressure` where the smooth flow spreads, and the forces of the potentials `V` (`beams`) and `loop` |
| `loop(rate, time, most=∞, delay=0)` | a loop: see below |
| `imprint(psi, vortices, side)` | `ψ` with vortices put in, each with its flow between four walls `side` apart and a hole of the right slope in the middle |
| `settle(psi, V, time)` | `ψ` after about that long in imaginary time, in steps of `0.2ħ/mu`, which takes out what does not belong. Vortices stay for a while |

A loop has one member, `look(density)`, for every `time`: it gives the potential to add from then until the next look. That is, for each wave, `2mΓ(k)/(density·k²)` times the change since the last look over
`time`, and then no deeper than `most`, either way. The sound then fades as `e^{−Γt}`, and grows where `rate`, the function `Γ(k)` or a number, is below 0. A wave gets at most half its `fastest_fading`, whatever `rate` says.
The first look gives no potential, and with a `delay` each comes that many looks late. In the Wolfram Language `loop["look", density]` gives `{potential, loop}`, with the loop to go on with.

## Around a formula

### `uncertainty`

`uncertainty.propagate(f, values, errors, method="auto", tolerance=0.1, samples=2000, random)`: what the errors of `values` make of `f(*values)`. The first three are positional.

* `f` takes the values one by one and gives a real number or a list of them, as many each time.
* `errors` holds one standard deviation for each value, or is their covariance matrix (in JavaScript a list of rows). For a single input `values` and `errors` may be plain numbers.
* `method` is `"derivative"`, `"sampling"`, or `"auto"`: derivatives if `linear`, and otherwise sampling.
* `random` gives numbers from 0 up to but not 1, by default the language's own. Pairs `u, v` of them become the normal numbers `√(−2 ln(1−u))·cos 2πv` and `…·sin 2πv`, which go to the inputs in turn,
  so the same numbers give the same result in every implementation.

| Field | By derivatives | By sampling |
|---|---|---|
| `value` | `f` at `values` | the same |
| `method` | `"derivative"` | `"sampling"` |
| `sigma` | `√(gᵀCg)`, `g` the gradient and `C` the covariance matrix | the standard deviation of the samples |
| `low`, `high` | `value ∓ sigma` | where 15.87 % and 84.13 % of the samples lie below |
| `mean` | `value` | the mean of the samples |
| `sigma_error` | `nonlinearity·sigma` | the standard error of `sigma`, `σ√((m₄/m₂² − 1)/4N)` |
| `covariance` | of the outputs, `JCJᵀ` | of the outputs |
| `nonlinearity` | the root mean square of `f` less its tangent over the errors, over `sigma`; infinite where `f` refuses a place it needs | the same, and empty if `method="sampling"` was asked for, as are the two below |
| `linear` | whether `nonlinearity ≤ tolerance`, for all outputs | |
| `contributions` | `\|∂f/∂x_i\|·σ_i` for each input. With a covariance matrix they do not add up as squares | |

If `f` gives a list, the fields are lists, `contributions` has a row for each input and `covariance` is a matrix.

* The derivative is `(8(f₁ − f₋₁) − (f₂ − f₋₂))/12h` with `h = 0.1σ_i`, each difference over the distance that rounding leaves between its two places. An error so small beside its value that `h` vanishes is
  refused.
* With `C = LLᵀ` and `L` lower triangular, `f` is asked at `values + z·L_j` for the five Gauss–Hermite points `z = 0, ±√(5∓√10)`, and at `values + √(5−√10)·(L_j + L_k)` for every two columns, which gives
  their product term. With independent errors that makes `nonlinearity` exact for a polynomial of fourth order at most in which two inputs meet only as a product. A covariance matrix mixes the
  inputs, and then it is exact up to second order and an estimate beyond. `|σ_true − sigma|` and `|mean − value|` are at most `sigma_error` where it is exact. Where `f` does no
  more than rounding does (`sigma_error` below `10⁻¹⁵` and `sigma` below `10⁻¹⁴` of the largest value of `f`), `nonlinearity` is 0.
* What `f` raises about its input there counts as not linear. Anywhere else, and any other kind of error, it comes out as it is.

`uncertainty.covariance(errors, correlation)`: the matrix `ρ_ij σ_i σ_j`. One that no errors can have is refused, one that leaves a direction without spread is not.

### `conventions`

`conventions.convert(value, quantity, source, target)`: a number or a list from one convention into another, all positional. The library's own name comes first.

| Quantity | Names, for the library's `v` |
|---|---|
| `gaussian_width` | `sigma` = `v`, `amplitude` = `√2 v`, `waist` = `2v`, `fwhm` = `2√(2 ln 2) v`, `exponent` = `1/(4v²)` |
| `size` | `width` = `v`, `half_width` = `v/2` |
| `frequency` | `angular` = `v`, `cycles` = `v/2π`, `period` = `2π/v` |
| `rabi` | `full` = `v` (`H = ½ħvσ_x`), `half` = `v/2`, `cycles` = `v/2π` |
| `detuning` | `light_minus_atom` = `v`, `atom_minus_light` = `−v` |
| `decay` | `population` = `v`, `amplitude` = `v/2`, `lifetime` = `1/v`, `half_life` = `ln 2/v`, `linewidth` = `v/2π` |
| `lattice_depth` | `full` = `v` (`V sin²`), `cosine` = `v/2` |
| `measurement` | `jump` = `v` (`L = √v·x`), `double_commutator` = `v/2` (`−(v/2)[x, [x, ρ]]`), `record` = `4v` (`dR = x dt + dW/√(4v)`), `noise` = `1/(4v)`, the last two where nothing is missed |

`conventions.fourier(name="symmetric", sign=-1, hbar=1, factor, scale)`: the transform `φ'(q) = factor ∫ψ e^{−i·scale·q·x} dx`. The names are `symmetric`, `one_sided`, `forward`, `cycles` and
`momentum`, the last with `hbar`; a `factor` or `scale` takes the place of the named one's, and `sign` is that of `i` in the forward transform.

| Member | Value |
|---|---|
| `factor`, `scale` | as they stand in the formula, `scale` with its sign |
| `inverse` | `\|scale\|/(2π·factor)`, in front of the transform back |
| `weight` | `inverse/factor`: `weight·∫\|φ'\|²dq = ∫\|ψ\|²dx` |
| `from_core(k, phi)` | `{q, phi}`: `q = k/scale` and `φ' = factor·√(2π)·φ`, for one number or a list, in the order given |
| `to_core(q, phi)` | `{k, phi}`, the way back |

`conventions.infinite_well(size, layout="from_zero", m=1, hbar=1)` has the members of `wells.infinite`, and `conventions.finite_well(V0, size, layout="half_width", zero="rim", m=1, hbar=1)` the `count`,
`energy` and `psi` of `wells.finite`.

* `layout` is `"from_zero"` (`0 < x < size`), `"centred"` (`−size/2 < x < size/2`) or `"half_width"` (`−size < x < size`).
* About zero the infinite well's states are `√(2/L) cos(nπx/L)` for odd `n` and `+√(2/L) sin(nπx/L)` for even `n`, and `x_matrix` has the signs that go with that.
* `zero="bottom"` counts the energy from the bottom of the finite well.
* Both also have `left`, `right`, the library's well as `core`, and `shift` and `lift`: `x_core = x + shift` and `E = E_core + lift`.
* They serve `superpose` as a basis, but not in the Rust track, which takes its own three wells.

## Errors

Invalid input raises (`ValueError` in Python, `RangeError` in JavaScript, `ArgumentError` in Julia, a message and a `Failure` in the Wolfram Language): a non-positive width, mass, `hbar`,
`omega` or `V0`; an empty interval in `coverage`; no `tones`, or one that is not three finite numbers; an array of the wrong shape; a 2D split-step whose axes are not powers
of two; a momentum past `πħ/(2dx)` in `wigner`; a negative `kappa`; hydrogen numbers outside `n ≥ 1`, `0 ≤ l < n`,
`|m| ≤ l`; a `visibility` or `coherence` outside `[0, 1]`; slits wider than their separation; an object with no openings or an empty one;
an unknown plane; `classical` pairs with `delta > 2 spread`; an `overlap`, `purity` or `reflectivity` outside its range; unknown
`statistics`; an opening with `y0 ≥ y1`; a path of fewer than two points; a `psi` that is not square with an even side in `frames`; a negative lattice `depth`, a zero force,
a band outside 0 to 12 or a grid with a broken period in `lattice`; more marked places than items, negative steps or looks in `grover`; a number outside its range, or a `base`
that shares a factor with the modulus where an order is asked for, in `shor`; a zero `detuning` or a negative `nbar` or `heating` in `ions`; `n < 1` looks in `zeno`; a negative `blur` in `hbt`; a `j` that is not a whole number of halves, sizes past their limits, an `s` outside `[−1, 1]`, a `twist` that is not symmetric, a time that is too long, or the zero state in `spin`; a temperature of 0 or a negative flight or `a` in `condensate`; an arrow longer than 1, a `quality` outside `[0, 1]` or an unknown answer in `teleport`; an `order` below 1, a negative `rabi`, an unknown `shape` or times that go back in `bragg`; a matrix that is not square or not finite, an `H` that is not Hermitian, `dims` that do not make up the system or a `keep` that is not among them, a state of zeros, a trace that is not positive in `purity` and `entropy`, times that go back, a `random` outside `[0, 1)`, more than one steady state, an `efficiency` outside `[0, 1]` or a monitor's step that is too long for what is measured or driven in `lindblad`; a `strength`, `dt` or `gain` that is not positive, an `efficiency` of 0, a negative `heating`, a `stiffness` of `−ω²` or below, or variances that no state has in `feedback`; a negative `mean`, a `size` below 1 or more than 8 modes of fermions in `fock`; a `g` that is not finite, or fewer than 4 points, in `condensate`; rows of `V` that do not make a Hermitian matrix in `coupled`; no `values`, or a `step` that is not positive, in `levels`; no atoms or sites, a negative `J` or too many states in `hubbard`; `NATURAL` in `convert`, a unit that is unknown or of another quantity in `units`; no `values`, a negative error, a covariance matrix that no errors can have, fewer than 10 `samples`, or an `f` that gives no real and finite number in `uncertainty`; an unknown name, a `scale` of 0, or a number that is not positive where a power is taken in `conventions`; negative counts; `n < 1` in the square wells or `n < 0` in the oscillator; a transform on a Dirichlet grid; `series_coeff` with
`L < 2a`; `superpose` with all-zero coefficients; `T` of the finite well at `E ≤ 0`.
