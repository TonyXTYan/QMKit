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

function split_step(grid, V, dt; m, hbar, mask, A = nothing)
    @positive m hbar
    T = float(real(eltype(V)))
    dt, m, hbar = T(dt), T(m), T(hbar)
    half = cis.(-dt / (2 * hbar) .* T.(fits(grid, V)))
    if isnothing(A)
        kinetic = Free(place(half, free_turn(grid, dt, m, hbar)), plans(half, 1:ndims(half))...)
    else
        length(A) == 2 || invalid("A is a pair of arrays")
        Ax, Ay = map(a -> Array(fits(grid, a)), Tuple(A))
        x, y = along(half, grid.gx, Ax, 1, dt / 2, m, hbar), along(half, grid.gy, Ay, 2, dt, m, hbar)
        kinetic = (x, y, x)
    end
    isnothing(mask) || (mask = place(real.(half), Array(fits(grid, mask))))
    return SplitStep(grid, half, kinetic, mask, dt, m, hbar)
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
        psi .*= s.half
        kinetic!(psi, s.kinetic)
        psi .*= s.half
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

import ..QMKit: PeriodicGrid, QMKit, @positive

"""
    split_step(grid, V, dt; m = 1, hbar = 1, mask = nothing)

Strang splitting: half the potential, all of the kinetic energy, half the potential. `mask`, if given, is multiplied in after every step.
Evolve with [`step`](@ref QMKit.step) or [`step!`](@ref QMKit.step!).

The type of `V` decides where and how it runs: a `CuArray` runs on that card, and `Float32` values make the states `ComplexF32`.
"""
split_step(grid::PeriodicGrid, V, dt; m = 1, hbar = 1, mask = nothing) = QMKit.split_step(grid, V, dt; m, hbar, mask)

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
    split_step(grid, V, dt; m = 1, hbar = 1, mask = nothing, A = nothing)

As in one dimension. `A`, a pair of real arrays on the grid, is the vector potential times the charge: the Hamiltonian is `(p − A)²/2m + V`.
Both axes need a power-of-two number of points.
"""
function split_step(grid::Grid2D, V, dt; m = 1, hbar = 1, mask = nothing, A = nothing)
    all(n -> n >= 2 && ispow2(n), size(grid)) || invalid("Evolve2D needs a power of two along each axis, got $(size(grid))")
    return QMKit.split_step(grid, V, dt; m, hbar, mask, A)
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
