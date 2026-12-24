# QMKit in Julia

Everything in the [QMKit API](../spec/api.md), in plain Julia: `LinearAlgebra`, `FFTW` and `SpecialFunctions` are all it needs. It reproduces the same
[reference table](../oracle/oracle.csv) as the other implementations. Julia 1.10 or later.

```julia
using Pkg
Pkg.add(url = "https://github.com/TonyXTYan/QMKit", subdir = "julia")
```

```julia
import QMKit as qm

qm.energy(qm.Wells.infinite(L = 1), 1)                    # 4.9348, in units where ħ = m = 1
qm.T(qm.Scatter.barrier(V0 = 6, a = 0.5), 4.5)            # 0.4393

# the same barrier, met by a wavepacket
grid = qm.PeriodicGrid(n = 512, length = 80)
packet = qm.Packets.free_gaussian(sigma0 = 1, x0 = -15, k0 = 3)
stepper = qm.Evolve1D.split_step(grid, 6 .* qm.coverage(grid, 0, 0.5), 0.005)
psi = qm.step(stepper, qm.psi.(packet, grid.x), 2000)
qm.integrate(grid, abs2.(psi) .* (grid.x .> 0.5))         # 0.4409 gets through
```

## From the API to Julia

| In the API | In Julia |
|---|---|
| a module, `wells`, `evolve2d`, `phase_space` | a module with a capital: `qm.Wells`, `qm.Evolve2D`, `qm.PhaseSpace` |
| something that belongs to an object, `well.energy(1)` | a function that takes the object first: `qm.energy(well, 1)` |
| a value that belongs to an object, `well.count` | the same: `well.count` |
| what a constructor takes, and settings that have a default | keyword arguments: `qm.Scatter.barrier(V0 = 6, a = 0.5)` |
| what a function works on, also where JavaScript takes it in an object | by position: `qm.Lindblad.steady(H, jumps)` |
| `Grid.periodic`, `Grid.dirichlet`, `Grid2D.periodic` | `qm.PeriodicGrid`, `qm.DirichletGrid`, `qm.Grid2D` |
| arrays of places or times | a dot: `qm.psi.(well, 1, xs)` |
| a map over two axes: `psi_map`, `wigner`, `beam`, `image`, `column` | two vectors in, a matrix out: `qm.wigner(cat, xs, ps)` |

- **Counting:** arrays start at 1, so the band 0 of `populations` is its first entry, and Alice's answer 0 the first row of `arrows`. The parts of a system (`keep`)
  and the jumps of `Lindblad` count from 1 too. Numbers with a
  meaning of their own (levels, bands, readings, answers) stay as in the API.
- **Names:** nothing is exported, because names like `T`, `R`, `step` and `norm` would collide with others. `import QMKit as qm` is the way in.
- **Choices** such as a plane or a kind of particle are symbols, `:bosons`; strings work too.
- **Errors** are `ArgumentError`, and a `MethodError` where the type itself is wrong, such as a level that is not a whole number.

## What Julia adds

- **In place:** `qm.step!(psi, stepper, steps)` overwrites `psi` instead of making a new array.
- **Other numbers:** the closed forms follow the type of what they are given: `Float32`, `BigFloat`, or the dual numbers of automatic differentiation.
  Those that rest on a matrix or on `erf` go as far as those do.
- **Other arrays:** `split_step` makes its phases, its transforms and its states of the kind of array that `V` is. So a `CuArray` should evolve on
  the card, and `Float32` values halve the memory; the mask, the vector potential and the first state may be ordinary arrays. No graphics card
  has tried this yet. The tests run it with an array type that stands for a card's.
- **Threads:** `FFTW.set_num_threads(n)` before making the stepper.

## Tests

```sh
julia --project=julia -e 'using Pkg; Pkg.test()'
```

[`tools/check_all.sh`](../tools/check_all.sh) runs them where there is a `julia`. A module that this package leaves out on purpose is named in
`LEFT_OUT` in [`test/oracle.jl`](test/oracle.jl); a new one in the reference table that is not there fails the test.
