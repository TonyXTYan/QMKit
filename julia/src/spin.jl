"A spin of any size: turning it, squeezing it, and its picture on a sphere. States run from `m = j` down to `−j`."
module Spin

import LinearAlgebra: Symmetric, cross, diagm, dot, eigmax, norm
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

"The matrices of `J_x`, `J_y` and `J_z`: `(x, y, z)`."
function matrices(j)
    n = halves(j)
    beside = sqrt.((1:n) .* (n:-1:1)) ./ 2               # half of √(j(j+1) − m(m+1))
    up, down = diagm(n + 1, n + 1, 1 => beside), diagm(n + 1, n + 1, -1 => beside)
    return (x = up + down, y = im * (down - up), z = diagm(n / 2 .- (0:n)))
end

"The real matrix `⟨j m′|e^{−i·angle·J_y}|j m⟩`, rows `m′`."
function rotation(j, angle)
    s, c = sincos(angle / 2)
    return foldl((d, _) -> grow(d, c, s), 1:halves(j); init = ones(typeof(c), 1, 1))
end

"""
The weights `Δ_m` that turn the chances of `m` along a direction into a picture on the sphere: the Wigner function for `s = 0`, the
Husimi function for `s = -1` and the P function for `s = 1`.
"""
function kernel(j, s = 0)
    n = halves(j)
    @within -1 <= s <= 1
    out = zeros(n + 1)
    t = zeros(n ÷ 2 + 1)                                  # from the top down to the middle; the rest follows by symmetry
    share = 1.0                                           # ⟨j j; k 0 | j j⟩, how much of its k-th multipole a sharp arrow has
    for k in 0:n
        # The k-th multipole along the axis, from its own difference equation in m. From the top inwards it loses no digits.
        size = sqrt((2k + 1) / (n + 1))
        t[1] = share * size
        for i in 0:length(t)-2
            down, back = (n - i) * (i + 1), i * (n - i + 1)
            t[i+2] = ((down + back - k * (k + 1)) * t[i+1] - (i > 0 ? back * t[i] : 0.0)) / down
        end
        weight = size * share^(-s)
        for i in 0:length(t)-1
            out[i+1] += weight * t[i+1]
            n - i >= length(t) && (out[n-i+1] += (isodd(k) ? -weight : weight) * t[i+1])
        end
        share *= sqrt((n - k) / (n + k + 2))
    end
    return out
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

function places(state)
    2 <= length(state) <= 1001 || invalid("a state is a list of 2 to 1001 numbers, got $(length(state))")
    return length(state) - 1
end

"What J₊ makes of the states below the top, from the top down."
raising(n) = [sqrt(k * (n - k + 1)) for k in 1:n]

"The state after `e^{−iHt}` with `H = Σ field_a J_a + Σ twist_ab J_a J_b`."
function evolve(state::AbstractVector, t; field = (0, 0, 0), twist = zeros(3, 3))
    n = places(state)
    length(field) == 3 && size(twist) == (3, 3) && all(isfinite, field) && all(isfinite, twist) && isfinite(t) ||
        invalid("field is three finite numbers, twist three rows of three, and t a finite time")
    twist == transpose(twist) || invalid("twist must be symmetric")
    m, r = n / 2 .- (0:n), raising(n)
    # H joins a state to its next two neighbours at most.
    flat = @. twist[3, 3] * m^2 + (twist[1, 1] + twist[2, 2]) / 2 * (n / 2 * (n / 2 + 1) - m^2) + field[3] * m
    one = @. r * (complex(field[1], -field[2]) + complex(twist[1, 3], -twist[2, 3]) * (2 * m[2:end] + 1)) / 2
    two = r[1:end-1] .* r[2:end] .* (complex(twist[1, 1] - twist[2, 2], -2 * twist[1, 2]) / 4)
    middle = (maximum(flat) + minimum(flat)) / 2
    flat = flat .- middle
    reach = abs.(flat)
    for (step, line) in ((1, one), (2, two)), k in eachindex(line)
        reach[k] += abs(line[k])
        reach[k+step] += abs(line[k])
    end
    phase = maximum(reach) * abs(t)
    phase <= 1e5 || invalid("t is too long: over 100000 radians for the fastest part of the state")
    steps = max(1, ceil(Int, phase / 2))
    dt = t / steps
    psi = complex.(float.(state))
    next = similar(psi)
    for _ in 1:steps
        term, whole = copy(psi), norm(psi)
        for order in 1:59
            next .= flat .* term
            for k in eachindex(one)
                next[k] += one[k] * term[k+1]
                next[k+1] += conj(one[k]) * term[k]
            end
            for k in eachindex(two)
                next[k] += two[k] * term[k+2]
                next[k+2] += conj(two[k]) * term[k]
            end
            next .*= -im * dt / order
            term, next = next, term
            psi .+= term
            norm(term) <= 1e-17 * whole && break
        end
    end
    return psi .* cis(-middle * t)
end

"`(arrow, spread)`: the mean of the spin over `j`, and its 3 × 3 covariances over `n/4`."
function moments(state::AbstractVector)
    n = places(state)
    whole = norm(state)
    0 < whole < Inf || invalid("the zero state has no moments")
    psi = state ./ whole
    r = raising(n)
    up, down = [r .* psi[2:end]; 0], [0; r .* psi[1:end-1]]
    turned = ((up .+ down) ./ 2, (up .- down) ./ 2im, (n / 2 .- (0:n)) .* psi)
    arrow = [real(dot(psi, v)) for v in turned]
    # What is left of J ψ across ψ: its products are the covariances, with nothing large to cancel.
    rest = [turned[a] .- arrow[a] .* psi for a in 1:3]
    return (arrow = arrow ./ (n / 2), spread = [real(dot(rest[min(a, b)], rest[max(a, b)])) / (n / 4) for a in 1:3, b in 1:3])
end

"The figures of [`twist`](@ref) for any state, and `fisher`: `(mean, least, most, tilt, wineland, fisher)`."
function squeezing(state::AbstractVector)
    arrow, v = moments(state)
    mean = norm(arrow)
    u = mean > 1e-9 ? arrow ./ mean : [1.0, 0, 0]
    round = hypot(u[1], u[2])
    a = round > 1e-9 ? [-u[2], u[1], 0] ./ round : [0, 1.0, 0]
    b = cross(u, a)
    aa, bb, ab = dot(a, v, a), dot(b, v, b), dot(a, v, b)
    root = hypot((aa - bb) / 2, ab)
    least = max((aa + bb) / 2 - root, 0.0)
    return (mean = mean, least = least, most = (aa + bb) / 2 + root, tilt = atan(2ab, aa - bb) / 2,
            wineland = mean > 1e-9 ? least / mean^2 : Inf, fisher = eigmax(Symmetric(v)))
end

end
