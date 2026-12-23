"A spin of any size: turning it, squeezing it, and its picture on a sphere. States run from `m = j` down to `−j`."
module Spin

import LinearAlgebra: dot, norm
import ..QMKit: invalid, @within

const MOST = 200

"The number of halves in `j`."
halves(j) = isinteger(2j) && 0 <= j <= MOST ? Int(2j) : invalid("j must be 0, 1/2, 1, … up to $MOST, got $j")

"The matrix for a spin one half larger: a spin of k halves is k spins of one half, symmetrised, and this adds one more."
function grow(d, c, s)
    k = size(d, 1)
    up, down = sqrt.(k:-1:1), sqrt.(1:k)                  # √(j + m) and √(j − m), for the states with a parent that has this half up or down
    next = zeros(eltype(d), k + 1, k + 1)
    next[1:k, 1:k] .+= c .* up .* up' .* d
    next[2:end, 1:k] .+= s .* down .* up' .* d
    next[1:k, 2:end] .-= s .* up .* down' .* d
    next[2:end, 2:end] .+= c .* down .* down' .* d
    return next ./ k
end

"The real matrix `⟨j m′|e^{−i·angle·J_y}|j m⟩`, rows `m′`."
function rotation(j, angle)
    s, c = sincos(angle / 2)
    return foldl((d, _) -> grow(d, c, s), 1:halves(j); init = ones(typeof(c), 1, 1))
end

"The weights `Δ_m` that turn the chances of `m` along a direction into the Wigner function there."
function kernel(j)
    n = halves(j)
    m = n / 2 .- (0:n)
    p = [fill(1 / sqrt(n + 1), n + 1)]
    # The polynomials in m that are orthonormal over its values, each made from the one before and cleaned twice.
    for _ in 1:n
        v = m .* p[end]
        for _ in 1:2, q in p
            v .-= dot(q, v) .* q
        end
        push!(p, v ./ norm(v))
    end
    return sum(sqrt((2k + 1) / (n + 1)) .* p[k+1] for k in 0:n)
end

"The state after `e^{−i·angle·J_z²}` on `n` spins of one half that all point along x."
function twisted(n::Integer, angle)
    @within 2 <= n <= 1000
    size = accumulate((v, k) -> v * sqrt((n - k + 1) / k), 1:n; init = 2.0^(-n / 2))
    return [2.0^(-n / 2); size] .* cis.(-angle .* (n / 2 .- (0:n)) .^ 2)
end

"The moments of [`twisted`](@ref): `(mean, least, most, tilt, wineland)`."
function twist(n::Integer, angle)
    @within 2 <= n <= 1000
    a, b = 1 - cos(2 * angle)^(n - 2), 4 * sin(angle) * cos(angle)^(n - 2)
    root, q, mean = hypot(a, b), (n - 1) / 4, cos(angle)^(n - 1)
    # 1 + q(a − root), written so that nothing is lost where the two nearly cancel. For two spins it is 1 − |sin|, which vanishes
    # along with the mean.
    least = n == 2 ? mean^2 / (1 + abs(sin(angle))) : a + root > 0 ? 1 - q * b^2 / (a + root) : one(mean)
    return (mean = mean, least = least, most = 1 + q * (a + root), tilt = root > 0 ? atan(b, a) / 2 : π / 4,
            wineland = mean^2 > 0 ? least / mean^2 : Inf)
end

end
