"A particle in a sine-squared lattice: its bands, and what a constant force does."
module Lattice

import LinearAlgebra
import ..QMKit: Model, PeriodicGrid, bloch_period, energy, floats, from_k, invalid, normalize, packet, populations, potential, swing, to_k, velocity, zener,
                @nonnegative, @positive, @within

const WAVES = 12                                         # plane waves k + 2πj/d with |j| up to this

struct Optical{T} <: Model
    depth::T
    d::T
    m::T
    hbar::T
    recoil::T
    width::T
    gap::T
end

"`V = depth·sin²(πx/d)`. Bands count from 0."
function optical(; depth, d = 1, m = 1, hbar = 1)
    @nonnegative depth
    @positive d m hbar
    depth, d, m, hbar = floats(depth, d, m, hbar)
    recoil = (oftype(d, π) * hbar / d)^2 / (2 * m)
    bare = Optical(depth, d, m, hbar, recoil, zero(d), zero(d))
    middle, edge = energy(bare, 0), energy(bare, π / d)
    return Optical(promote(depth, d, m, hbar, recoil, edge - middle, energy(bare, π / d, 1) - edge)...)
end

potential(l::Optical, x::Real) = l.depth * sin(oftype(l.d, π) * x / l.d)^2

# As a share of the zone: rounding must not put −π/d at the other edge, where its plane waves are numbered one further on. In single precision,
# so that it makes no Float64 of a Float32, and large enough for that.
const EDGE = 1f-6

"The wavenumber `k` brought back to `−π/d ≤ k < π/d`."
fold(l::Optical, k) = (G = 2 * oftype(l.d, π) / l.d; k - G * floor((2k / G + 1) / 2 + EDGE))

"The lowest `count` levels at one crystal momentum: the wavenumbers of the plane waves, the energies, and the amplitudes in columns."
function bands(l::Optical, k, count)
    q = fold(l, k) .+ 2 * oftype(l.d, π) / l.d .* (-WAVES:WAVES)
    middle = (l.hbar .* q) .^ 2 ./ (2 * l.m) .+ l.depth / 2
    found = LinearAlgebra.eigen(LinearAlgebra.SymTridiagonal(middle, fill(oftype(middle[1], -l.depth / 4), 2 * WAVES)), 1:count)
    return q, found.values, found.vectors
end

energy(l::Optical, k::Real, band::Integer = 0) = (@within 0 <= band <= WAVES; bands(l, k, band + 1)[2][band+1])

"`(1/ħ) dE/dk`, from the state's mean momentum."
function velocity(l::Optical, k::Real, band::Integer = 0)
    @within 0 <= band <= WAVES
    q, _, c = bands(l, k, band + 1)
    return l.hbar / l.m * sum(q .* view(c, :, band + 1) .^ 2)
end

pull(force) = force != 0 ? abs(force) : invalid("force must not be zero")
bloch_period(l::Optical, force::Real) = 2 * oftype(l.d, π) * l.hbar / (pull(force) * l.d)
swing(l::Optical, force::Real) = l.width / pull(force)
zener(l::Optical, force::Real) = exp(-l.gap^2 * l.m * l.d / (4 * l.hbar^2 * pull(force)))

"Every crystal momentum on a grid, as pairs of its wavenumber and the places of its plane waves on `grid.k` (0 for one past the end)."
function cells(l::Optical, grid::PeriodicGrid)
    M = round(Int, grid.length / l.d)
    M >= 1 && abs(grid.length / l.d - M) <= 1e-9 * M || invalid("the grid must hold a whole number of lattice periods")
    place(at) = 1 <= at <= grid.n ? at : 0
    return ((r * grid.dk, place.(r + grid.n ÷ 2 + 1 .+ M .* (-WAVES:WAVES))) for r in -(M ÷ 2):M-M÷2-1)
end
cells(::Optical, grid) = invalid("lattice states need a periodic grid")

"A normalised packet within one band, about `sigma` wide round `x0`."
function packet(l::Optical, grid; x0 = 0, sigma = 1, k0 = 0, band = 0)
    @positive sigma
    @within 0 <= band <= WAVES
    phi = zeros(complex(float(eltype(grid.x))), grid.n)
    for (k, places) in cells(l, grid)
        c = bands(l, k, band + 1)[3][:, band+1]
        lead = c[findfirst(>(1e-6 * maximum(abs, c)), abs.(c))]
        for (at, amplitude) in zip(places, c)
            at > 0 && (phi[at] = sign(lead) * amplitude * exp(-(sigma * fold(l, k - k0))^2) * cis(-k * x0))
        end
    end
    return normalize(grid, from_k(grid, phi))
end

"The share of `psi` in each of the lowest `count` bands."
function populations(l::Optical, psi::AbstractVector, grid; count = 3)
    @within 1 <= count <= WAVES + 1
    phi = to_k(grid, psi)
    return grid.dk .* sum(cells(l, grid)) do (k, places)
        c = bands(l, k, count)[3]
        [abs2(sum(c[i, n] * phi[at] for (i, at) in enumerate(places) if at > 0; init = zero(eltype(phi)))) for n in 1:count]
    end
end

end
