"Eigenstates of one particle on a [`Grid2D`](@ref), between walls of any shape."
module Solve2D

import LinearAlgebra
import ..QMKit: Grid2D, fits, invalid, @positive

"A point counts as at least this share of a step away from a wall."
const NEAR_WALL = 1e-4

"The points inside, one list for each connected piece."
function pieces(inside)
    left, out = copy(inside), Vector{CartesianIndex{2}}[]
    ways = CartesianIndex.(((-1, 0), (1, 0), (0, -1), (0, 1)))
    for first in CartesianIndices(inside)
        left[first] || continue
        left[first] = false
        points = [first]
        for at in points, way in ways       # the list grows while it is gone through
            to = at + way
            checkbounds(Bool, left, to) && left[to] || continue
            left[to] = false
            push!(points, to)
        end
        push!(out, points)
    end
    return out
end

"""
The matrix less `shift` of one piece, row by row of the grid, and what is left of each row's block once the rows before it are eliminated,
inverted. `rows` are the places of a row's points in the list, and `links` pair those of them that lie next to each other in two rows.
"""
struct Inverse{T}
    far::T
    rows::Vector{Vector{Int}}
    links::Vector{Tuple{Vector{Int},Vector{Int}}}
    blocks::Vector{Matrix{T}}
end

function Inverse(i, j, diagonal::Vector{T}, shift, far, near) where {T}
    it = Inverse{T}(far, [], [], [])
    for row in minimum(i):maximum(i)
        at = findall(==(row), i)
        block = T[a == b ? diagonal[a] - shift : abs(j[a] - j[b]) == 1 ? -near : 0 for a in at, b in at]
        if !isempty(it.rows)
            both = intersect(j[at], j[last(it.rows)])
            here, before = indexin(both, j[at]), indexin(both, j[last(it.rows)])
            block[here, here] .-= far^2 .* last(it.blocks)[before, before]
            push!(it.links, (here, before))
        end
        push!(it.rows, at)
        push!(it.blocks, inv(LinearAlgebra.Symmetric(block)))
    end
    return it
end

function solve((; far, rows, links, blocks)::Inverse, B)
    X = copy(B)
    for (k, (here, before)) in enumerate(links)
        X[rows[k+1][here], :] .+= far .* (blocks[k][before, :] * X[rows[k], :])
    end
    for k in reverse(eachindex(rows))
        if k <= Base.length(links)
            here, before = links[k]
            X[rows[k][before], :] .+= far .* X[rows[k+1][here], :]
        end
        X[rows[k], :] = blocks[k] * X[rows[k], :]
    end
    return X
end

"`Q` and `R` with orthonormal columns in `Q`, which has as many as `A`."
function straighten(A)
    f = LinearAlgebra.qr(A)
    return Matrix(f.Q)[:, axes(A, 2)], Matrix(f.R)
end

"The lowest eigenpairs of one piece: of its whole matrix if it is small, or else by Lanczos on the inverse, four vectors at a time."
function lowest(points, diagonal::Vector{T}, (tx, ty), shift, count) where {T}
    i, j, n = getindex.(points, 1), getindex.(points, 2), Base.length(points)
    if maximum(j) - minimum(j) > maximum(i) - minimum(i)
        i, j, tx, ty = j, i, ty, tx
    end
    if n <= max(200, 4 * count)
        link(a, b) = (abs(i[a] - i[b]), abs(j[a] - j[b])) == (1, 0) ? -tx : (abs(i[a] - i[b]), abs(j[a] - j[b])) == (0, 1) ? -ty : zero(T)
        H = T[a == b ? diagonal[a] : link(a, b) for a in 1:n, b in 1:n]
        found = LinearAlgebra.eigen(LinearAlgebra.Symmetric(H))
        return found.values[1:count], found.vectors[:, 1:count]
    end
    inverse = Inverse(i, j, diagonal, shift, tx, ty)
    # Any start will do that has something of every state in it.
    Q = [first(straighten(T[1 + sin((T(0.7) + c) * p + T(0.3) * c * p^2 / n + c) for p in 1:n, c in 1:4]))]
    middle, below = Matrix{T}[], Matrix{T}[]
    while true
        W = solve(inverse, last(Q))
        push!(middle, last(Q)' * W)
        basis = reduce(hcat, Q)
        for _ in 1:2                        # twice for the sake of rounding
            W -= basis * (basis' * W)
        end
        after, on = straighten(W)
        blocks, m = Base.length(Q), 4 * Base.length(Q)
        done = m + 8 > n
        if done || (m >= 2 * count + 16 && iseven(blocks))
            A = zeros(T, m, m)              # the inverse on the basis
            for k in 1:blocks
                at = 4k-3:4k
                A[at, at] = (middle[k] + middle[k]') / 2
                k == blocks && break
                A[at.+4, at] = below[k]
                A[at, at.+4] = below[k]'
            end
            found = LinearAlgebra.eigen(LinearAlgebra.Symmetric(A))
            pick = m:-1:m-count+1
            w, s = found.values[pick], found.vectors[:, pick]
            miss = vec(sqrt.(sum(abs2, on * s[m-3:m, :]; dims = 1)))    # what the last block hands on to the next
            if done || all(miss .< max(T(1e-9), 100 * eps(T)) .* w)
                return shift .+ 1 ./ w, basis * s
            end
        end
        push!(Q, after)
        push!(below, on)
    end
end

"""
    eigen(V, grid, region = nothing; m = 1, hbar = 1, count = 5)

The lowest `count` eigenpairs `(energies, states)` of `−(ħ²/2m)∇² + V` with the five-point stencil, where the array `region` is positive. It
is taken as linear between two points, so the walls stand where it is 0. Without one the walls are the ends of the grid, whose first point along
each axis is one in any case. The states are real and normalised, and their first value above `10⁻⁶` of the largest is positive.
"""
function eigen(V, grid::Grid2D, region = nothing; m = 1, hbar = 1, count = 5)
    @positive m hbar count
    fits(grid, V)
    isnothing(region) || fits(grid, region)
    inside = isnothing(region) ? trues(size(grid)) : region .> 0
    inside[1, :] .= false
    inside[:, 1] .= false
    count <= sum(inside) || invalid("count is larger than the number of grid points inside")
    t = hbar^2 / (2 * m * grid.dx^2), hbar^2 / (2 * m * grid.dy^2)
    T = float(promote_type(eltype(V), typeof.(t)...))
    diagonal = T.(V)
    for (axis, bond) in enumerate(t), way in (1, -1)
        share = ones(T, size(grid))
        if !isnothing(region)
            there = circshift(region, axis == 1 ? (way, 0) : (0, way))      # past its last point the grid closes on its first
            for q in eachindex(share)
                inside[q] && !(there[q] > 0) && (share[q] = max(region[q] / (region[q] - there[q]), NEAR_WALL))
            end
        end
        diagonal .+= bond ./ share
    end
    found = mapreduce(vcat, pieces(inside)) do points
        w, v = lowest(points, diagonal[points], T.(t), minimum(V[points]), min(count, Base.length(points)))
        [(w[k], points, v[:, k]) for k in eachindex(w)]
    end
    sort!(found; by = first)
    states = map(found[1:count]) do (_, points, v)
        psi = zeros(T, size(grid))
        psi[points] = v
        flat = vec(permutedims(psi))        # in the order of the other implementations, y first
        lead = flat[findfirst(>(1e-6 * maximum(abs, v)), abs.(flat))]
        psi .* (sign(lead) / sqrt(sum(abs2, v) * grid.dA))
    end
    return (energies = T[it[1] for it in found[1:count]], states = states)
end

end
