# QMKit API: 1D teaching toolkit and 2D evolution

Status: contract for step 1 of the order of work in [`docs/design.md`](../docs/design.md), narrowed to what the
interactive course needs in its first six weeks, plus one particle on a 2D grid (`Grid2D`, `evolve2d`), added for the
demo gallery. Nothing here comes from the halo simulations yet: N-D grids, `System`, `Hamiltonian`, Bragg potentials and
the lab-atom unit system wait for step 2.

Every implementation (Python `qmkit`, JavaScript `qmkit.js`, Rust through `qmkit_rs` and the wasm build) exposes
the names below and must reproduce [`oracle/oracle.csv`](../oracle/oracle.csv). Conventions (units, grids,
transforms, geometries) are in [`conventions.md`](conventions.md).

## Naming

One name per concept, spelled in each language's style: `snake_case` in Python and Rust, `camelCase` in
JavaScript. So `mean_energy` in Python is `meanEnergy` in JavaScript. Module paths are the same everywhere:
`qm.wells.infinite(...)` in both. Keyword arguments in Python become one options object in JavaScript:
`qm.wells.infinite(L=1, m=1)` is `qm.wells.infinite({ L: 1, m: 1 })`.

Every physics constructor takes `m` and `hbar`, both defaulting to 1. Nothing reads a global unit system: pass
`m=u.m_e, hbar=u.hbar` from one of the unit systems.

## Complex values

* Python: Python `complex` for scalars, NumPy `complex128` arrays.
* JavaScript: scalars are `{ re, im }`; arrays are `{ re: Float64Array, im: Float64Array }`. Every function that
  takes a wavefunction also accepts a plain real array.

## `units`

| Name | Length | Time | Energy | `hbar` | `m_e` |
|---|---|---|---|---|---|
| `NATURAL` | 1 | 1 | 1 | 1 | 1 |
| `SI` | m | s | J | 1.054571817…e-34 | 9.1093837139e-31 |
| `EV_NM_FS` | nm | fs | eV | 0.6582119569… | 5.68563… (eV fs² / nm²) |

Each unit system also carries `h`, `c` and its unit labels (`length`, `time`, `energy`, `mass`). Values are CODATA
2022; `h`, `c` and `e` are exact, so `hbar` is too.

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
  Dirichlet grid).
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
| `psi(n, x)` | normalised real bound state `n` (even: `cos lx` inside; odd: `sin lx` inside; `e^{−κ|x|}` tails) |

Even states solve `tan γ = √(γ₀²/γ² − 1)`, odd states `−cot γ = √(γ₀²/γ² − 1)`.

`wells.harmonic(omega, m=1, hbar=1)`: `V = ½mω²x²`. Levels count from `n = 0`, as the course does.

| Member | Value |
|---|---|
| `x0` | `√(ħ/(mω))` |
| `energy(n)` | `ħω(n + ½)` |
| `psi(n, x)` | `(πx₀²)^{−1/4} (2ⁿn!)^{−1/2} H_n(x/x₀) e^{−x²/(2x₀²)}` (physicists' Hermite, positive at large `x`), by the stable three-term recurrence |
| `mean_x(n)`, `sigma_x(n)` | 0, `x₀√(n + ½)` |
| `sigma_p(n)` | `(ħ/x₀)√(n + ½)`, so `σxσp = ħ/2` for `n = 0` |
| `x_matrix(m, n)` | `x₀√(max(m, n)/2)` when `|m − n| = 1`, 0 otherwise |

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

`packets.free_gaussian(sigma0, x0=0, k0=0, m=1, hbar=1)`: `σ₀` is the standard deviation of `|ψ(x,0)|²` (so the
workshop's `α` is `1/(4σ₀²)`).

| Member | Value |
|---|---|
| `psi(x, t=0)` | complex closed form (conventions, section 5) |
| `density(x, t=0)` | `|ψ|²` |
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
| `coeffs`, `probabilities` | the (normalised) `c_n` and `|c_n|²` |
| `mean_energy`, `delta_energy` | `Σ|c_n|²E_n`, `√(⟨E²⟩ − ⟨E⟩²)` |
| `psi(x, t=0)`, `density(x, t=0)` | `Σ c_n ψ_n(x) e^{−iE_nt/ħ}` and its modulus squared |
| `psi_map(x, t)` | `Ψ(x_i, t_r)` for arrays of both, one row per time: shape `(len(t), len(x))` in Python, flat `{re, im}` with element `r·len(x) + i` in JavaScript |
| `mean_x(t)` | `Σ c_m* c_n x_mn e^{i(E_m−E_n)t/ħ}` (needs `basis.x_matrix`) |
| `beat_period(m, n)` | `2πħ/|E_m − E_n|` |

## `solve1d`

On a Dirichlet grid, with `V` sampled on `grid.x`:

* `solve1d.eigen(V, grid, m=1, hbar=1, count=5)`: the lowest `count` eigenpairs of the three-point
  finite-difference Hamiltonian. Returns `{energies, states}`; each state is real, `Σψ²dx = 1`, and its first
  value larger than `10⁻⁶` of its maximum magnitude is positive. (That matches `sin(nπx/L)` in the infinite well,
  but the oscillator's odd Hermite functions start negative on the left, so they come out with the opposite sign.)
* `solve1d.shoot(V, grid, E, m=1, hbar=1)`: Numerov integration from the left wall with `ψ(x_min) = 0` and unit
  slope. Returns `{psi, mismatch}`: `psi` on `grid.x` and `mismatch = ψ(x_max)`, which crosses zero at each
  eigenvalue.

## `evolve1d`

* `evolve1d.split_step(grid, V, dt, m=1, hbar=1, mask=None)`: Strang splitting (half potential, full kinetic, half
  potential) on a periodic grid. `step(psi, steps=1)` returns the evolved state (JavaScript: a new `{re, im}`).
  `mask`, if given, is a real array multiplied in after every step, for absorbing edges.
* `evolve1d.absorbing_mask(grid, width)`: 1 in the interior and `cos(πs/2)^{1/8}` across a layer of `width` at each
  end, `s` running from 0 at the inner edge to 1 at the boundary.

## `evolve2d`

* `evolve2d.split_step(grid, V, dt, m=1, hbar=1, mask=None)`: the same Strang splitting on a `Grid2D`, with `V` and
  `mask` sampled on the grid. Both axes need a power-of-two number of points.
* `step(psi, steps=1, absorbed=None)` returns the evolved state. `absorbed`, if given, is a real array on the grid that
  gains `|ψ|²(1 − mask²)` at every step: the density the mask removed, and where. So `norm² + ∫absorbed dA` stays at its
  starting value to round-off, and an absorbing layer works as a detector: `absorbed·dA` is the probability of a click in
  each cell.
* `evolve2d.absorbing_mask(grid, width)`: the product of the 1D masks of the two axes; `width` is a pair or one number.

## Errors

Invalid input raises (`ValueError` in Python, `RangeError` in JavaScript): a non-positive width, mass, `hbar`,
`omega` or `V0`; an empty interval in `coverage`; an array of the wrong shape; a 2D split-step whose axes are not powers
of two; `n < 1` in the square wells or `n < 0` in the oscillator; a transform on a Dirichlet grid; `series_coeff` with
`L < 2a`; `superpose` with all-zero coefficients; `T` of the finite well at `E ≤ 0`.
