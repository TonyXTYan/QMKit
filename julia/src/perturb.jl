"Perturbation theory to any order for a small Hermitian matrix `H0 + strength V`."
module Perturb

import LinearAlgebra: Diagonal, I, eigen, norm, tr
import ..QMKit: Model, at, invalid, @within
import ..Matrix: eigh, fix_phase!, hermitian

const SAME = 1e-9       # levels closer than this share of the largest distance between two count as equal
const MOST = 200        # the highest order
const LEAST = 8         # and the lowest that says how far a series reaches

"The levels of `H0`, lowest first, its states, `V` between them, and how far apart equal levels may be."
function between(H0, V, level)
    a, b = hermitian(H0, "H0"), hermitian(V, "V")
    n = size(a, 1)
    size(b, 1) == n || invalid("V must have $n rows, got $(size(b, 1))")
    @within 1 <= level <= n
    values, u = eigh(a)
    return values, u, u' * b * u, SAME * (values[end] - values[1])
end

"The coefficients of a product of two series of matrices, as far as both go. Entry `k` of a list belongs to the order `k - 1`."
product(a, b) = [sum(a[j] * b[k-j+1] for j in 1:k) for k in eachindex(a)]

"What `expand` gives: the numbers of its `levels`, the `order`, the coefficients `energies`, and for each order a matrix `h` and one of `states`."
struct Series{T} <: Model
    levels::Vector{Int}
    order::Int
    energies::Vector{Float64}
    h::Vector{Matrix{T}}
    states::Vector{Matrix{T}}
end

"""
    expand(H0, V, level; order = 2, within = 0)

The series of a level of `H0`, counted from 1, in the strength of `V`, taken together with the levels that equal it or are no further away than
`within`. The powers of the strength have the matrices `h` among those levels, and the `states`. `at(series, strength)` sums them.
"""
function expand(H0, V, level; order = 2, within = 0)
    e, u, v, same = between(H0, V, level)
    @within 0 <= order <= MOST
    within >= 0 || invalid("within must not be negative, got $within")
    n, first, last = length(e), level, level
    while first > 1 && (e[level] - e[first-1] <= within || e[first] - e[first-1] <= same)
        first -= 1
    end
    while last < n && (e[last+1] - e[level] <= within || e[last+1] - e[last] <= same)
        last += 1
    end
    own, rest = first:last, [1:first-1; last+1:n]
    T = eltype(v)
    one = Matrix{T}(I, length(own), length(own))
    # Bloch's way: (H0 + sV)Ω = Ωa, where Ω is 1 among the levels themselves. What Ω has of the others goes order by order.
    omega, a = [Matrix{T}(I, n, n)[:, own]], [Matrix{T}(Diagonal(e[own]))]
    for k in 1:order
        pushed = v * omega[k]
        push!(a, pushed[own, :])
        for j in 1:k-1
            pushed -= omega[j+1] * a[k-j+1]
        end
        wave = zeros(T, n, length(own))
        wave[rest, :] = pushed[rest, :] ./ (e[own]' .- e[rest])
        push!(omega, wave)
    end
    # Ω†Ω = x² with x Hermitian. Then Ωx⁻¹ has orthonormal columns, and x a x⁻¹ is Hermitian, in every order.
    overlap = product(adjoint.(omega), omega)
    x, y = [one], [one]
    for k in 1:order
        push!(x, (overlap[k+1] - sum((x[j+1] * x[k-j+1] for j in 1:k-1); init = zero(one))) / 2)
        push!(y, -sum(x[j+1] * y[k-j+1] for j in 1:k))
    end
    h = [Matrix((m + m') / 2) for m in product(product(x, a), y)]
    states = [u * w for w in product(omega, y)]
    all(m -> all(isfinite, m), [h; states]) || invalid("the coefficients are too large for numbers: take a lower order or a smaller V")
    return Series{T}(collect(own), order, [real(tr(m)) for m in h], h, states)
end

"""
    at(series, strength; order = series.order)

`(values, vectors)`: the sums up to an order at one strength. The energies, lowest first, and the states as columns, each of the length 1 and
with the phase of `Matrix.eigh`.
"""
function at(series::Series, strength; order = series.order)
    @within 0 <= order <= series.order
    isfinite(strength) || invalid("strength must be finite")
    h, states = series.h[order+1], series.states[order+1]
    for k in order:-1:1
        h, states = series.h[k] + strength * h, series.states[k] + strength * states
    end
    values, turn = eigen(hermitian(h, "the sum"))
    vectors = states * turn
    for v in eachcol(vectors)
        v ./= norm(v)
    end
    return (; values, vectors = fix_phase!(vectors))
end

"""
    mixing(H0, V, level)

`(levels, amplitudes, parts)`: the numbers of the other levels, how much of the state of each comes in to first order, and the part of each in
the energy of second order, whose sum that energy is.
"""
function mixing(H0, V, level)
    e, _, v, same = between(H0, V, level)
    levels = [i for i in eachindex(e) if i != level]
    gap = e[level] .- e[levels]
    all(>(same), abs.(gap)) || invalid("another level has the same energy: expand takes them together")
    return (; levels, amplitudes = v[levels, level] ./ gap, parts = abs2.(v[levels, level]) ./ gap)
end

"""
The nearest singular points, `r e^{±iφ}`, of a series whose coefficients c_k go as k^(-3/2) cos(kφ + …) / r^k, as they do near a square root.
Then a_k = c_k k^(3/2) has a_k = s a_(k-1) - q a_(k-2), and s and q come from the last orders by least squares.
"""
function nearest(c)
    last = length(c) - 1
    h = max(3, last ÷ 4)
    coefficient(k) = c[k+1]
    before = maximum(abs ∘ coefficient, last-2h+1:last-h)
    after = maximum(abs ∘ coefficient, last-h+1:last)
    iszero(after) && return Inf, 0.0
    grows = before > 0 ? (log(after) - log(before)) / h : 0.0    # the power goes out first, so that the numbers left are of one size
    a = [max(k, 1)^1.5 * (coefficient(k) / after) * exp(-grows * (k - last)) for k in last-2h:last]
    now, one, two = a[3:end], a[2:end-1], -a[1:end-2]
    dot(p, q) = sum(p .* q)
    aa, ab, bb, ay, by = dot(one, one), dot(one, two), dot(two, two), dot(one, now), dot(two, now)
    det = aa * bb - ab^2
    s, q = det > 1e-12 * (aa + bb)^2 ? ((ay * bb - by * ab) / det, (aa * by - ab * ay) / det) : (aa > 0 ? ay / aa : 0.0, 0.0)
    under = s^2 / 4 - q
    root, angle = under < 0 ? (sqrt(q), atan(sqrt(-under), s / 2)) : (abs(s) / 2 + sqrt(under), s >= 0 ? 0.0 : Float64(pi))
    return root > 0 ? exp(-grows) / root : Inf, angle
end

"""
    radius(coefficients)

`(radius, angle, error)`: how far a series in the strength reaches, from its coefficients: the size of the nearest strength, a complex one, at
which its level meets another, and the angle of that strength in the complex plane. An estimate, and `error` is how far it moves when the last sixth
of the coefficients is left out.
"""
function radius(coefficients)
    c = float.(collect(coefficients))
    length(c) > LEAST && all(isfinite, c) || invalid("coefficients must be a list of finite numbers, those of the orders 0 to $LEAST at least")
    top = maximum(abs, c[2:end])
    # A series in the square of the strength: two pairs of points, so take the square for the variable.
    even = length(c) > 2LEAST && all(v -> abs(v) <= 1e-12 * top, c[2:2:end])
    part(list) = even ? list[1:2:end] : list
    (r, angle), (other, _) = nearest(part(c)), nearest(part(c[1:end-length(c)÷6]))
    if even
        r, other, angle = sqrt(r), sqrt(other), angle / 2
    end
    return (; radius = r, angle, error = r == other ? 0.0 : abs(r - other))
end

end
