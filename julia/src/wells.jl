"Square wells and the oscillator, in closed form."
module Wells

import ..QMKit: Model, bisect, bound_states, energy, floats, invalid, k, mean_x, n_min, psi, sigma_p, sigma_x, tame, x_matrix, @nonnegative, @positive

struct Infinite{T} <: Model
    L::T
    m::T
    hbar::T
end

"`V = 0` on `0 < x < L`, infinite outside. Levels count from 1."
function infinite(; L, m = 1, hbar = 1)
    @positive L m hbar
    return Infinite(floats(L, m, hbar)...)
end

function k(w::Infinite, n::Integer)
    @positive n
    return n * oftype(w.L, π) / w.L
end
energy(w::Infinite, n::Integer) = (w.hbar * k(w, n))^2 / (2 * w.m)
psi(w::Infinite, n::Integer, x::Real) = (q = k(w, n); 0 < x < w.L ? sqrt(2 / w.L) * sin(q * x) : zero(q * x))
mean_x(w::Infinite, n::Integer) = (@positive n; w.L / 2)
sigma_p(w::Infinite, n::Integer) = w.hbar * k(w, n)

function sigma_x(w::Infinite{T}, n::Integer) where {T}
    @positive n
    return w.L * sqrt(one(T) / 12 - 1 / (2 * (n * T(π))^2))
end

function x_matrix(w::Infinite{T}, i::Integer, j::Integer) where {T}
    @positive i j
    i == j && return w.L / 2
    return iseven(i + j) ? zero(T) : -8 * w.L * i * j / (T(π)^2 * (i^2 - j^2)^2)
end

const State{T} = @NamedTuple{n::Int, parity::Symbol, E::T, gamma::T, l::T, kappa::T}

struct Finite{T} <: Model
    V0::T
    a::T
    m::T
    hbar::T
    gamma0::T
    count::Int
    states::Vector{State{T}}
end

"`V = −V0` on `−a < x < a`, 0 outside, so bound states have `−V0 < E < 0`. They count from 1."
function finite(; V0, a, m = 1, hbar = 1)
    @positive V0 a m hbar
    V0, a, m, hbar = floats(V0, a, m, hbar)
    gamma0 = a * sqrt(2 * m * V0) / hbar
    half = oftype(a, π) / 2
    wall(g) = sqrt(max(gamma0^2 / g^2 - 1, zero(g)))
    states = State{typeof(a)}[]
    # One root in every quarter turn that starts below γ₀: tan γ for the even states, −cot γ for the odd ones.
    while length(states) * half < gamma0
        n = length(states) + 1
        side = isodd(n) ? tan : g -> -cot(g)
        gamma = bisect(g -> side(g) - wall(g), (n - 1) * half, min(n * half, gamma0))
        l = gamma / a
        E = (hbar * l)^2 / (2 * m) - V0
        kappa = sqrt(max(-2 * m * E, zero(E))) / hbar
        if kappa < l    # near the top of the well E is what is left of two numbers that nearly cancel: the slope at the wall says it to all digits
            kappa = abs(l * side(gamma))
            E = -(hbar * kappa)^2 / (2 * m)
        end
        push!(states, (; n, parity = isodd(n) ? :even : :odd, E, gamma, l, kappa))
    end
    return Finite(V0, a, m, hbar, gamma0, length(states), states)
end

Base.show(io::IO, w::Finite) = print(io, "Wells.finite(V0 = ", w.V0, ", a = ", w.a, ", m = ", w.m, ", hbar = ", w.hbar, ") with ", w.count, " bound states")

"The bound states, lowest first: `(n, parity, E, gamma, l, kappa)` each."
bound_states(w::Finite) = copy(w.states)

function state(w::Finite, n)
    1 <= n <= w.count || invalid("the well has $(w.count) bound states, asked for n = $n")
    return w.states[n]
end

energy(w::Finite, n::Integer) = state(w, n).E

function psi(w::Finite, n::Integer, x::Real)
    s, a = state(w, n), w.a
    even = s.parity === :even
    inside, edge = even ? (cos(s.l * x), cos(s.l * a)) : (sin(s.l * x), sin(s.l * a))
    swing = sin(2 * s.l * a) / (2 * s.l)
    size = 1 / sqrt(a + (even ? swing : -swing) + edge^2 / s.kappa)
    return size * (abs(x) < a ? inside : (even ? one(x) : sign(x)) * edge * exp(-s.kappa * (abs(x) - a)))
end

struct Harmonic{T} <: Model
    omega::T
    m::T
    hbar::T
    x0::T
end

"`V = ½mω²x²`. Levels count from 0."
function harmonic(; omega, m = 1, hbar = 1)
    @positive omega m hbar
    omega, m, hbar = floats(omega, m, hbar)
    return Harmonic(omega, m, hbar, sqrt(hbar / (m * omega)))
end

n_min(::Harmonic) = 0
energy(w::Harmonic, n::Integer) = (@nonnegative n; w.hbar * w.omega * (2n + 1) / 2)

function psi(w::Harmonic{T}, n::Integer, x::Real) where {T}
    @nonnegative n
    xi = x / w.x0
    before, now, power = zero(xi), one(xi), -xi^2 / 2
    for j in 1:n
        before, now, power = tame(now, sqrt(T(2) / j) * xi * now - (j > 1 ? sqrt(T(j - 1) / j) * before : before), power)
    end
    return now * exp(power) / sqrt(sqrt(T(π)) * w.x0)
end

mean_x(w::Harmonic, n::Integer) = (@nonnegative n; zero(w.x0))
sigma_x(w::Harmonic, n::Integer) = (@nonnegative n; w.x0 * sqrt(oftype(w.x0, 2n + 1) / 2))
sigma_p(w::Harmonic, n::Integer) = (@nonnegative n; w.hbar / w.x0 * sqrt(oftype(w.x0, 2n + 1) / 2))
x_matrix(w::Harmonic, i::Integer, j::Integer) = (@nonnegative i j; abs(i - j) == 1 ? w.x0 * sqrt(oftype(w.x0, max(i, j)) / 2) : zero(w.x0))

end
