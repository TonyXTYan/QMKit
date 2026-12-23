"Transmission and reflection in one dimension, for a wave of unit amplitude from the left."
module Scatter

import ..QMKit: Model, R, T, T_wide, floats, invalid, psi, solve, @positive

abstract type Shape <: Model end

"The share reflected, `1 − T`."
R(s::Shape, E::Real) = 1 - T(s, E)

struct Barrier{F} <: Shape
    V0::F
    a::F
    m::F
    hbar::F
end

"`V = +V0` on `0 < x < a`."
function barrier(; V0, a, m = 1, hbar = 1)
    @positive V0 a m hbar
    return Barrier(floats(V0, a, m, hbar)...)
end

function T(b::Barrier, E::Real)
    @positive E
    over = E - b.V0
    over == 0 && return 1 / (1 + b.m * b.V0 * b.a^2 / (2 * b.hbar^2))
    s = (over < 0 ? sinh : sin)(sqrt(2 * b.m * abs(over)) / b.hbar * b.a)
    return 1 / (1 + b.V0^2 * s^2 / (4 * E * abs(over)))
end

"The estimate for a wide barrier, `16E(V0 − E)/V0² e^{−2βa}`."
function T_wide(b::Barrier, E::Real)
    @positive E
    E < b.V0 || invalid("T_wide needs E < V0")
    return 16 * E * (b.V0 - E) / b.V0^2 * exp(-2 * sqrt(2 * b.m * (b.V0 - E)) / b.hbar * b.a)
end

struct Well{F} <: Shape
    V0::F
    a::F
    m::F
    hbar::F
end

"`V = −V0` on `−a < x < a`, for `E > 0`."
function well(; V0, a, m = 1, hbar = 1)
    @positive V0 a m hbar
    return Well(floats(V0, a, m, hbar)...)
end

function T(w::Well, E::Real)
    @positive E
    s = sin(2 * w.a * sqrt(2 * w.m * (E + w.V0)) / w.hbar)
    return 1 / (1 + w.V0^2 * s^2 / (4 * E * (E + w.V0)))
end

struct Step{F} <: Shape
    V0::F
    m::F
    hbar::F
end

"`V = V0` for `x > 0`; a negative `V0` is a step down."
function step(; V0, m = 1, hbar = 1)
    @positive m hbar
    return Step(floats(V0, m, hbar)...)
end

function T(s::Step, E::Real)
    @positive E
    E > s.V0 || return zero(E / s.V0)
    k1, k2 = sqrt(E), sqrt(E - s.V0)                     # the common factor √(2m)/ħ cancels
    return 4 * k1 * k2 / (k1 + k2)^2
end

struct Piecewise{F} <: Model
    edges::Vector{F}
    V::Vector{F}
    m::F
    hbar::F
end

"`V[j]` on region `j`, the regions parted by the ascending `edges`, so `V` has one value more than `edges`."
function piecewise(; edges, V, m = 1, hbar = 1)
    @positive m hbar
    !isempty(edges) && length(V) == length(edges) + 1 || invalid("need at least one edge and length(V) == length(edges) + 1")
    issorted(edges; lt = <=) || invalid("edges must be strictly increasing")
    edges, V, (m, hbar) = float.(edges), float.(V), floats(m, hbar)
    F = promote_type(typeof(m), eltype(edges), eltype(V))
    return Piecewise{F}(edges, V, m, hbar)
end

struct Solution{F} <: Model
    r::Complex{F}
    t::Complex{F}
    T::F
    R::F
    edges::Vector{F}
    q::Vector{Complex{F}}
    starts::Vector{NTuple{2,Complex{F}}}
end

"`sin(qd)/q`, smooth through `q = 0`."
sin_over(q, d) = (z = q * d; abs(z) < 1e-4 ? d * (1 - z^2 / 6 + z^4 / 120) : sin(z) / q)

"The value and the slope a distance `d` on, in a region with the wavenumber `q`."
carry(q, d, (value, slope)) = (c = cos(q * d); s = sin_over(q, d); (c * value + s * slope, -q^2 * s * value + c * slope))

"The state at the energy `E`: `(r, t, T, R)`, with `r` referred to the first edge and `t` to the last, and [`psi`](@ref) of it."
function solve(p::Piecewise, E::Real)
    E > first(p.V) || invalid("E must be above the potential on the incident (left) side")
    q = [sqrt(complex(2 * p.m * (E - v))) / p.hbar for v in p.V]
    F = real(eltype(q))
    widths = diff(p.edges)
    # The solutions that start at the first edge with value 1 and slope 0, and with value 0 and slope 1.
    one_, slope_ = (complex(one(F)), zero(Complex{F})), (zero(Complex{F}), complex(one(F)))
    for (qj, d) in zip(q[2:end-1], widths)
        one_, slope_ = carry(qj, d, one_), carry(qj, d, slope_)
    end
    k, out = real(q[1]), q[end]
    den = im * out * one_[1] + out * k * slope_[1] - one_[2] + im * k * slope_[2]
    r = (one_[2] + im * k * slope_[2] - im * out * one_[1] + out * k * slope_[1]) / den
    starts = [(1 + r, im * k * (1 - r))]
    for (qj, d) in zip(q[2:end-1], widths)
        push!(starts, carry(qj, d, starts[end]))
    end
    # t straight from the matching conditions (the determinant is 1), not from the state carried through, whose growing and
    # decaying parts cancel under a barrier and would leave t accurate only to absolute round-off.
    t = 2im * k / den
    through = E > last(p.V) ? real(out) / k * abs2(t) : zero(F)
    return Solution{F}(r, t, through, abs2(r), p.edges, q, starts)
end

function psi(s::Solution, x::Real)
    e = s.edges
    x < e[1] && return cis(real(s.q[1]) * (x - e[1])) + s.r * cis(-real(s.q[1]) * (x - e[1]))
    x >= e[end] && return s.t * exp(im * s.q[end] * (x - e[end]))
    j = searchsortedlast(e, x)                              # region j + 1 lies in [e[j], e[j+1])
    return carry(s.q[j+1], x - e[j], s.starts[j])[1]
end

end
