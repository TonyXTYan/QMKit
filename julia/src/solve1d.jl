"Eigenstates of any potential on a [`DirichletGrid`](@ref), and a condensate's ground state on a [`PeriodicGrid`](@ref)."
module Solve1D

import AbstractFFTs
import LinearAlgebra
import ..QMKit: DirichletGrid, PeriodicGrid, bisect, fits, invalid, wavenumbers, @positive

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

const FLOOR = 1e-26      # the energy still to be gained, as a share of all there is, at which the search ends

"""
    condensate(V, grid, g; m = 1, hbar = 1)

The state of least energy with `g|ψ|²` added to `V`, on a [`PeriodicGrid`](@ref): `(psi, mu, energy, kinetic, potential, interaction)`.
`psi` is real and positive, with `∫ψ²dx = 1`, so `g` holds the number of atoms.
"""
function condensate(V, grid::PeriodicGrid, g::Real; m = 1, hbar = 1)
    @positive m hbar
    fits(grid, V)
    n, dx = grid.n, grid.dx
    n >= 4 || invalid("condensate needs at least 4 points")
    all(isfinite, V) && isfinite(g) || invalid("V and g must be finite")
    dot(a, b) = sum(a .* b) * dx
    unit(f) = f ./ sqrt(dot(f, f))
    W = V .- minimum(V)
    # The kinetic energy as a matrix: its columns are one column, moved along.
    row = real(AbstractFFTs.ifft(complex(hbar^2 / 2m .* wavenumbers(grid) .^ 2)))
    K = [row[mod(i - j, n)+1] for i in 1:n, j in 1:n]
    H = K + LinearAlgebra.Diagonal(W)
    smallest = hbar^2 / (2 * m * grid.length^2)
    # The start is what an even push everywhere makes of the empty system: it is large where a particle likes to be.
    psi = (H + smallest * LinearAlgebra.I) \ ones(n)
    if g < 0                                              # drawn together at one place, or an even spread would never break up
        middle = argmin(i -> (W[i], abs(i - 1 - n ÷ 2)), 1:n)
        far = abs.(grid.x .- grid.x[middle])
        far = min.(far, grid.length .- far)
        psi .*= (1 .- far ./ 4grid.length) ./ cosh.(min.(m * abs(g) / 2hbar^2 .* far, 300)) # the first factor breaks a tie also where g is tiny
    end
    psi = unit(abs.(psi))
    # Conjugate gradients on the unit sphere, each step led by the energy's own curvature.
    before, least, waited = nothing, Inf, 0
    while true
        h, rho = H * psi, psi .^ 2
        a, q0 = dot(psi, h), dot(rho, rho)
        mu = a + g * q0
        r = h .+ (g .* rho .- mu) .* psi
        r .-= dot(psi, r) .* psi
        scale = smallest + a + abs(g) * q0
        shift = max(sqrt(dot(r, r)), 1e-12 * scale)
        factor() = LinearAlgebra.cholesky(LinearAlgebra.Symmetric(H + LinearAlgebra.Diagonal((g > 0 ? 3g : g) .* rho .- mu .+ shift)); check = false)
        M = factor()
        while !LinearAlgebra.issuccess(M)
            shift *= 4
            M = factor()
        end
        y, z = M \ psi, M \ r
        z .-= dot(psi, z) / dot(psi, y) .* y
        z .-= dot(psi, z) .* psi
        gain = dot(r, z)
        waited = gain < least / 2 ? 0 : waited + 1
        least = min(least, gain)
        (gain <= FLOOR * scale || waited >= 20 && gain <= 1e-16 * scale) && break
        waited < 500 || invalid("no state of least energy was found")
        d = -z
        if !isnothing(before)
            old, was, way = before
            d = d .+ max(0, (gain - dot(old, z)) / was) .* way
            d .-= dot(psi, d) .* psi
            dot(d, r) >= 0 && (d = -z)
        end
        before, u = (r, gain, d), unit(d)
        # The energy along the great circle ψ cos θ + u sin θ, and the lowest place on it.
        e, first_slope = dot(u, H * u), dot(u, r)
        q1, q2, q3, q4 = (dot(psi .^ (4 - j), u .^ j) for j in 1:4)
        function slope(angle)
            s, c = sincos(angle)
            return (e - a) * c * s + first_slope * (c^2 - s^2) +
                   g * (q1 * s^2 * (1 - 4c^2) + c * s * (3 * q2 * (c^2 - s^2) - q0 * c^2 + q4 * s^2) + q3 * s^2 * (3c^2 - s^2))
        end
        bend = e - a + g * (3 * q2 - q0)
        lo, hi = 0.0, bend > 0 ? min(-2 * first_slope / bend, 1.0) : 0.1
        while slope(hi) < 0 && hi < π
            lo, hi = hi, 2hi
        end
        s, c = sincos(bisect(slope, lo, hi))
        psi = unit(c .* psi .+ s .* u)
    end
    sum(psi) < 0 && (psi = -psi)
    kinetic, potential, interaction = dot(psi, K * psi), dot(V, psi .^ 2), g / 2 * dot(psi .^ 2, psi .^ 2)
    return (; psi, mu = kinetic + potential + 2interaction, energy = kinetic + potential + interaction, kinetic, potential, interaction)
end

end
