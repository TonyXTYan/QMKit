"Eigenstates of any potential on a [`DirichletGrid`](@ref)."
module Solve1D

import LinearAlgebra
import ..QMKit: DirichletGrid, fits, invalid, @positive

"""
    eigen(V, grid; m = 1, hbar = 1, count = 5)

The lowest `count` eigenpairs `(energies, states)` of `−(ħ²/2m) d²/dx² + V` with the three-point stencil. The states are real and normalised,
and their first value above `10⁻⁶` of the largest is positive.
"""
function eigen(V, grid::DirichletGrid; m = 1, hbar = 1, count = 5)
    @positive m hbar count
    fits(grid, V)
    count <= grid.n || invalid("count is larger than the number of grid points")
    t = hbar^2 / (2 * m * grid.dx^2)
    middle = collect(V .+ 2t)
    found = LinearAlgebra.eigen(LinearAlgebra.SymTridiagonal(middle, fill(oftype(middle[1], -t), grid.n - 1)), 1:count)
    states = map(eachcol(found.vectors)) do v
        lead = v[findfirst(>(1e-6 * maximum(abs, v)), abs.(v))]
        v .* (sign(lead) / sqrt(sum(abs2, v) * grid.dx))
    end
    return (energies = found.values, states = states)
end

"""
    shoot(V, grid, E; m = 1, hbar = 1)

Numerov from the left wall with `ψ = 0` and unit slope: `(psi, mismatch)`, with `mismatch` the value at the right wall, which is zero at an
eigenvalue. `V` at a wall is taken as its nearest value inside.
"""
function shoot(V, grid::DirichletGrid, E::Real; m = 1, hbar = 1)
    @positive m hbar
    fits(grid, V)
    g = [2 * m * (v - E) / hbar^2 * grid.dx^2 / 12 for v in [first(V); V; last(V)]]
    psi = zeros(eltype(g), grid.n + 2)
    psi[2] = grid.dx
    for j in 2:grid.n+1
        psi[j+1] = (2 * (1 + 5 * g[j]) * psi[j] - (1 - g[j-1]) * psi[j-1]) / (1 - g[j+1])
    end
    return (psi = psi[2:end-1], mismatch = psi[end])
end

end
