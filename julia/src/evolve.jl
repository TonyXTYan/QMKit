# The split-step scheme, once for both grids and for any kind of array: whatever array `V` is, the phases, the plans and the states are of
# that kind too, so a potential on a graphics card evolves there.

"`e^{−iħk²dt/2m}` between two transforms."
struct Free{A,F,B}
    turn::A
    forward::F
    back::B
end

"`e^{−i dt (p − A)²/2mħ}` along one axis: undo the gauge, turn every wavenumber, put the gauge back."
struct Along{A,F,B}
    gauge::A
    turn::A
    forward::F
    back::B
end

function kinetic!(psi, f::Free)
    f.forward * psi                                      # these plans work in place
    psi .*= f.turn
    f.back * psi
    return psi
end

function kinetic!(psi, a::Along)
    psi .*= conj.(a.gauge)
    a.forward * psi
    psi .*= a.turn
    a.back * psi
    psi .*= a.gauge
    return psi
end

kinetic!(psi, axes::Tuple) = foldl(kinetic!, axes; init = psi)

struct SplitStep{G,A,K,M,T} <: Model
    grid::G
    half::A
    kinetic::K
    mask::M
    dt::T
    m::T
    hbar::T
    g::T
end

Base.show(io::IO, s::SplitStep) = print(io, "split_step on ", s.grid, " with dt = ", s.dt, isnothing(s.mask) ? "" : ", absorbing")

"An array like `like`, wherever that lives, with these values."
place(like, values) = copyto!(similar(like, size(values)), convert(Array{eltype(like)}, values))

"A copy of a state as an array like `like`: at once if it lives there already, and otherwise by way of `place`, since a device takes no other type."
bring(like, psi) = Base.typename(typeof(psi)) === Base.typename(typeof(like)) ? similar(like) .= psi : place(like, psi)

wavenumbers(g::PeriodicGrid) = 2 * oftype(g.dx, π) * AbstractFFTs.fftfreq(g.n, 1 / g.dx)
free_turn(g::PeriodicGrid, dt, m, hbar) = cis.(-hbar * dt / (2m) .* wavenumbers(g) .^ 2)
free_turn(g::Grid2D, dt, m, hbar) = free_turn(g.gx, dt, m, hbar) .* transpose(free_turn(g.gy, dt, m, hbar))

plans(like, dims) = (work = similar(like); (AbstractFFTs.plan_fft!(work, dims), AbstractFFTs.plan_ifft!(work, dims)))

function along(half, g::PeriodicGrid, A, axis, dt, m, hbar)
    axis == 2 && (A = permutedims(A))
    next(j) = circshift(A, (-j, 0))
    link = g.dx .* (13 .* (A .+ next(1)) .- next(-1) .- next(2)) ./ 24
    mean = sum(link; dims = 1) ./ g.length
    # The gauge has to be periodic, so it is the running integral of A less its mean, and the mean shifts the momentum.
    gauge = cis.((cumsum(link; dims = 1) .- link .- (0:g.n-1) .* g.dx .* mean) ./ hbar)
    turn = cis.(-dt / (2 * m * hbar) .* (hbar .* wavenumbers(g) .- mean) .^ 2)
    back(M) = place(half, axis == 2 ? permutedims(M) : M)
    return Along(back(gauge), back(turn), plans(half, axis)...)
end

half_turn(grid, V, dt, hbar) = cis.(-dt / (2 * hbar) .* typeof(dt).(fits(grid, V)))

function split_step(grid, V, dt; m, hbar, mask, A = nothing, g = 0)
    @positive m hbar
    isfinite(g) || invalid("g must be finite, got $g")
    T = float(real(eltype(V)))
    dt, m, hbar = T(dt), T(m), T(hbar)
    half = half_turn(grid, V, dt, hbar)
    if isnothing(A)
        kinetic = Free(place(half, free_turn(grid, dt, m, hbar)), plans(half, 1:ndims(half))...)
    else
        length(A) == 2 || invalid("A is a pair of arrays")
        Ax, Ay = map(a -> Array(fits(grid, a)), Tuple(A))
        x, y = along(half, grid.gx, Ax, 1, dt / 2, m, hbar), along(half, grid.gy, Ay, 2, dt, m, hbar)
        kinetic = (x, y, x)
    end
    isnothing(mask) || (mask = place(real.(half), Array(fits(grid, mask))))
    return SplitStep(grid, half, kinetic, mask, dt, m, hbar, T(g))
end

"The same steps in another potential, one value for each point of the grid."
potential(s::SplitStep, V) = SplitStep(s.grid, bring(s.half, half_turn(s.grid, V, s.dt, s.hbar)), s.kinetic, s.mask, s.dt, s.m, s.hbar, s.g)

"Half a step of `V + g|ψ|²`. It turns phases only, so `|ψ|²` is the same all along it."
function half!(psi, s::SplitStep)
    psi .*= s.half
    iszero(s.g) || (psi .*= cis.(-s.g * s.dt / (2 * s.hbar) .* abs2.(psi)))
    return psi
end

"""
    step!(psi, stepper, steps = 1; absorbed = nothing)

Evolve `psi` in place. See [`step`](@ref).
"""
function step!(psi, s::SplitStep, steps::Integer = 1; absorbed = nothing)
    @positive steps
    fits(s.grid, psi)
    isnothing(absorbed) || fits(s.grid, absorbed)
    for _ in 1:steps
        half!(psi, s)
        kinetic!(psi, s.kinetic)
        half!(psi, s)
        isnothing(s.mask) && continue
        isnothing(absorbed) || (absorbed .+= abs2.(psi) .* (1 .- s.mask .^ 2))
        psi .*= s.mask
    end
    return psi
end

"""
    step(stepper, psi, steps = 1; absorbed = nothing)

The state so many steps on; [`step!`](@ref) overwrites the one it is given instead. `absorbed`, a real array on the grid, gains what the mask
takes out at every step, `|ψ|²(1 − mask²)`.
"""
step(s::SplitStep, psi, steps::Integer = 1; absorbed = nothing) = step!(bring(s.half, fits(s.grid, psi)), s, steps; absorbed)

"Split-step evolution on a [`PeriodicGrid`](@ref)."
module Evolve1D

import LinearAlgebra: Diagonal, eigen
import ..QMKit: Model, PeriodicGrid, QMKit, invalid, kinetic!, step, @positive
import ..QMKit.Matrix: hermitian

"""
    split_step(grid, V, dt; m = 1, hbar = 1, mask = nothing, g = 0)

Strang splitting: half the potential, all of the kinetic energy, half the potential. `mask`, if given, is multiplied in after every step.
With `g` the potential is `V + g|ψ|²`, as in a condensate.
Evolve with [`step`](@ref QMKit.step) or [`step!`](@ref QMKit.step!), and go on in another potential with `qm.potential(stepper, V)`.

The type of `V` decides where and how it runs: a `CuArray` runs on that card, and `Float32` values make the states `ComplexF32`.
"""
split_step(grid::PeriodicGrid, V, dt; m = 1, hbar = 1, mask = nothing, g = 0) = QMKit.split_step(grid, V, dt; m, hbar, mask, g)

struct Coupled{S,A} <: Model
    free::S
    half::A          # e^{−iV dt/2ħ}: level, level, place
end

Base.show(io::IO, c::Coupled) = print(io, "coupled(", size(c.half, 1), " levels) on ", c.free.grid)

"""
    coupled(grid, V, dt; g = 0, m = 1, hbar = 1, mask = nothing)

One wave for each of a few levels, which `V` mixes at every place. `V` is a vector of rows, and each entry a number or a vector with one
value per grid point: `[[x ./ 2, 1], [1, -x ./ 2]]`. `g` weighs the density of all the levels together.
`step(stepper, waves, steps)` takes and gives a vector of waves.
"""
function coupled(grid::PeriodicGrid, V, dt; g = 0, m = 1, hbar = 1, mask = nothing)
    free = split_step(grid, zeros(grid.n), dt; m, hbar, mask, g)
    levels = length(V)
    levels > 0 && all(row -> length(row) == levels, V) || invalid("V must have as many entries in each row as it has rows")
    all(v -> v isa Number || length(v) == grid.n, Iterators.flatten(V)) || invalid("each entry of V must be a number or one value per grid point ($(grid.n))")
    half = zeros(ComplexF64, levels, levels, grid.n)
    for j in 1:grid.n
        w, u = eigen(hermitian([complex(v isa Number ? v : v[j]) for v in (V[a][b] for a in 1:levels, b in 1:levels)], "V"))
        half[:, :, j] = u * Diagonal(cis.(-dt / (2hbar) .* w)) * u'
    end
    return Coupled(free, half)
end

function half!(psi, c::Coupled)
    s = c.free
    for j in axes(psi, 1)
        all = sum(abs2, view(psi, j, :))
        psi[j, :] = c.half[:, :, j] * psi[j, :] .* cis(-s.g * s.dt / (2 * s.hbar) * all)
    end
    return psi
end

function step(c::Coupled, waves, steps::Integer = 1)
    @positive steps
    n, levels = c.free.grid.n, size(c.half, 1)
    length(waves) == levels && all(w -> length(w) == n, waves) || invalid("psi must hold $levels waves of $n values")
    psi = reduce(hcat, [ComplexF64.(w) for w in waves])
    for _ in 1:steps
        half!(psi, c)
        foreach(a -> (psi[:, a] = kinetic!(psi[:, a], c.free.kinetic)), 1:levels)
        half!(psi, c)
        isnothing(c.free.mask) || (psi .*= c.free.mask)
    end
    return [psi[:, a] for a in 1:levels]
end

"1 inside, and `cos(πs/2)^{1/8}` across a layer of this `width` at each end, with `s` from 0 at its inner edge to 1 at the end."
function absorbing_mask(grid::PeriodicGrid, width::Real)
    @positive width
    left, right = first(grid.x), first(grid.x) + grid.length
    return [cospi(clamp(1 - min(x - left, right - x) / width, 0, 1) / 2)^(one(x) / 8) for x in grid.x]
end

end

"Split-step evolution on a [`Grid2D`](@ref)."
module Evolve2D

import ..QMKit: Evolve1D, Grid2D, QMKit, both, invalid, @positive

"""
    split_step(grid, V, dt; m = 1, hbar = 1, mask = nothing, A = nothing, g = 0)

As in one dimension, with the push `g|ψ|²` too. `A`, a pair of real arrays on the grid, is the vector potential times the charge: the Hamiltonian is `(p − A)²/2m + V`.
Both axes need a power-of-two number of points.
"""
function split_step(grid::Grid2D, V, dt; m = 1, hbar = 1, mask = nothing, A = nothing, g = 0)
    all(n -> n >= 2 && ispow2(n), size(grid)) || invalid("Evolve2D needs a power of two along each axis, got $(size(grid))")
    return QMKit.split_step(grid, V, dt; m, hbar, mask, A, g)
end

"The vector potential of a straight tube of `flux` (in units of `h/q`) through `center`: a pair for `A`."
function flux_tube(grid::Grid2D, flux::Real, radius::Real; center = 0, hbar = 1)
    @positive radius hbar
    cx, cy = both(center)
    x, y = grid.x .- cx, transpose(grid.y .- cy)
    w = hbar .* flux ./ max.(x .^ 2 .+ y .^ 2, radius^2)
    return (-w .* y, w .* x)
end

"The product of the masks of the two axes; `width` is a pair or one number."
function absorbing_mask(grid::Grid2D, width)
    wx, wy = both(width)
    return Evolve1D.absorbing_mask(grid.gx, wx) .* transpose(Evolve1D.absorbing_mask(grid.gy, wy))
end

end
