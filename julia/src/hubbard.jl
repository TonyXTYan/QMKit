"Bosons that hop between a few sites and repel each other there."
module Hubbard

import LinearAlgebra: SymTridiagonal, dot, eigen, norm
import ..QMKit: Model, coherence, evolve, ground, invalid, momentum, numbers, variance, @nonnegative, @positive
import ..Lindblad: REACH, series
import ..Matrix: state

const MOST = 10_000         # states
const LONGEST = 200         # sites

struct Chain <: Model
    atoms::Int
    sites::Int
    J::Float64
    U::Float64
    ring::Bool
    hbar::Float64
    states::Vector{Vector{Int}}
    place::Dict{Vector{Int},Int}
    levels::Vector{Float64}
    hops::Vector{Tuple{Int,Int,Float64}}
end

Base.show(io::IO, c::Chain) = print(io, "chain(", c.atoms, " atoms, ", c.sites, " sites, J = ", c.J, ", U = ", c.U, c.ring ? ", ring)" : ")")

"All ways to put the atoms on the sites, those with the most on the first site first."
occupations(atoms, sites) = sites == 1 ? [[atoms]] : [[n; rest] for n in atoms:-1:0 for rest in occupations(atoms - n, sites - 1)]

"`a_i†a_j` for two different sites: which state comes of which, and by how much."
function hop(states, place, i, j)
    return map(filter(from -> states[from][j] > 0, eachindex(states))) do from
        after = copy(states[from])
        after[j] -= 1
        after[i] += 1
        (place[after], from, sqrt(states[from][j] * after[i]))
    end
end

"""
    chain(; atoms, sites, J = 1, U = 0, ring = false, hbar = 1)

Bosons on a row of sites, or on a ring: `H = −J Σ a_i†a_j + U/2 Σ n_i(n_i − 1)`. `chain.states` lists how many atoms are on each site in each
of the states. Ask it for its [`ground`](@ref) state, [`evolve`](@ref) one, or look at one with [`numbers`](@ref), [`variance`](@ref),
[`coherence`](@ref) and [`momentum`](@ref).
"""
function chain(; atoms::Integer, sites::Integer, J = 1, U = 0, ring = false, hbar = 1)
    @positive atoms sites hbar
    @nonnegative J
    isfinite(J) && isfinite(U) || invalid("J and U must be finite")
    sites <= LONGEST || invalid("at most $LONGEST sites, got $sites")
    binomial(big(atoms + sites - 1), min(atoms, sites - 1)) <= MOST || invalid("more than $MOST states")
    states = occupations(Int(atoms), Int(sites))
    place = Dict(zip(states, eachindex(states)))
    levels = [U / 2 * sum(n -> n * (n - 1), s) for s in states]
    bonds = [(i, i + 1) for i in 1:sites-1]
    ring && sites > 2 && push!(bonds, (sites, 1))
    hops = [(to, from, J * by) for (a, b) in bonds for (i, j) in ((a, b), (b, a)) for (to, from, by) in hop(states, place, i, j)]
    return Chain(atoms, sites, J, U, ring, hbar, states, place, levels, hops)
end

function act(c::Chain, psi, levels)
    out = levels .* psi
    for (to, from, by) in c.hops
        out[to] -= by * psi[from]
    end
    return out
end

"The ground state: `(energy, psi)`. By Lanczos, from the even sum of all states: with `J > 0` it is positive everywhere, so that sum has something of it."
function ground(c::Chain)
    size = length(c.states)
    basis, along, beside = [fill(1 / sqrt(size), size)], Float64[], Float64[]
    reach = maximum(abs, c.levels) + 4 * c.J * c.atoms
    while true
        w = act(c, basis[end], c.levels)
        push!(along, dot(w, basis[end]))
        for _ in 1:2, v in basis
            w .-= dot(v, w) .* v
        end
        rest = norm(w)
        values, vectors = eigen(SymTridiagonal(along, beside))
        if rest * abs(vectors[end, 1]) <= 1e-15 * reach || length(basis) == size
            psi = sum(vectors[k, 1] .* v for (k, v) in enumerate(basis))
            return (energy = values[1], psi = psi ./ (norm(psi) * sign(sum(psi))))
        end
        push!(beside, rest)
        push!(basis, w ./ rest)
    end
end

fitting(c::Chain, psi) = state(psi, "psi", length(c.states))

"The state a time `t` after `psi`, or after each of a vector of times."
function evolve(c::Chain, psi, t)
    at = complex(float(fitting(c, psi)))
    times = t isa Number ? [t] : t
    all(isfinite, times) || invalid("t must be finite")
    middle = sum(extrema(c.levels)) / 2
    levels = c.levels .- middle
    sums = abs.(levels)
    foreach(((to, _, by),) -> sums[to] += by, c.hops)
    rate = maximum(sums) / c.hbar
    out, now = Vector{typeof(at)}(undef, length(times)), 0.0
    for i in sortperm(times)
        parts = ceil(Int, rate * abs(times[i] - now) / REACH)
        for _ in 1:parts
            at = series(v -> -im / c.hbar .* act(c, v, levels), at, (times[i] - now) / parts)[2]
        end
        now = float(times[i])
        out[i] = at .* cis(-middle * now / c.hbar)
    end
    return t isa Number ? only(out) : out
end

weights(c::Chain, psi) = (w = abs2.(fitting(c, psi)); w ./ sum(w))

"The mean number of atoms on each site."
numbers(c::Chain, psi) = sum(weights(c, psi) .* c.states)

"The variance of the number of atoms on each site."
variance(c::Chain, psi) = (mean = numbers(c, psi); sum(w .* (n .- mean) .^ 2 for (w, n) in zip(weights(c, psi), c.states)))

"The matrix of `⟨a_i†a_j⟩`."
function coherence(c::Chain, psi)
    all = sum(abs2, fitting(c, psi))
    out = complex(zeros(c.sites, c.sites))
    for (i, n) in enumerate(numbers(c, psi))
        out[i, i] = n
        for j in 1:i-1
            out[i, j] = sum(conj(psi[to]) * by * psi[from] for (to, from, by) in hop(c.states, c.place, i, j)) / all
            out[j, i] = conj(out[i, j])
        end
    end
    return out
end

"The atoms with a phase of `k` from one site to the next."
momentum(c::Chain, psi, k) = real(sum(cis(k * (i[1] - i[2])) * v for (i, v) in pairs(coherence(c, psi)))) / c.sites

"The largest `zJ/U` at which a lattice is a Mott insulator with `filling` atoms on each site, in mean field, for `mu` in units of `U`."
function lobe(mu; filling::Integer = 1)
    @positive filling
    return filling - 1 <= mu <= filling ? (filling - mu) * (mu - filling + 1) / (1 + mu) : zero(float(mu))
end

end
