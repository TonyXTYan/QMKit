"The path integral of a free particle, one kink or many."
module Paths

import SpecialFunctions: erf
import ..QMKit: Model, action, arrow, floats, invalid, kernel, opening, straight, @nonnegative, @positive

struct Free{T} <: Model
    t::T
    m::T
    hbar::T
end

"One straight run of duration `t`."
function free(; t, m = 1, hbar = 1)
    @positive t m hbar
    return Free(floats(t, m, hbar)...)
end

action(f::Free, a, b) = f.m * (b - a)^2 / (2 * f.t)
kernel(f::Free{T}, a, b) where {T} = sqrt(f.m / (2 * T(π) * f.hbar * f.t)) * cis(action(f, a, b) / f.hbar - T(π) / 4)

struct Kinked{T} <: Model
    first::Free{T}
    second::Free{T}
    whole::Free{T}
    zone::T
end

"Straight from `a` to `y` in `t1`, then straight to `b` in `t2`."
function kinked(; t1, t2, m = 1, hbar = 1)
    @positive t1 t2 m hbar
    t1, t2, m, hbar = floats(t1, t2, m, hbar)
    zone = sqrt(2 * oftype(m, π) * hbar * t1 * t2 / (m * (t1 + t2)))
    return Kinked(Free(t1, m, hbar), Free(t2, m, hbar), Free(t1 + t2, m, hbar), zone)
end

"Where the path without a kink crosses."
straight(k::Kinked, a, b) = (a * k.second.t + b * k.first.t) / k.whole.t
action(k::Kinked, a, y, b) = action(k.first, a, y) + action(k.second, y, b)

"What the kinks in `dy` add, per `dy`: the product of the two kernels."
arrow(k::Kinked, a, y, b) = kernel(k.first, a, y) * kernel(k.second, y, b)

"`∫ arrow dy` over an opening from `y0` to `y1`, either of which may be infinite."
function opening(k::Kinked{T}, a, b, y0, y1) where {T}
    y0 < y1 || invalid("an opening needs y0 < y1")
    at = straight(k, a, b)
    # The Fresnel integral: ∫₀ˣ e^{iπu²} du · 2e^{−iπ/4} is the error function along the diagonal.
    share(y) = isinf(y) ? complex(sign(T(y))) : erf(sqrt(T(π)) * cispi(-one(T) / 4) * (y - at) / k.zone)
    return kernel(k.whole, a, b) * (share(y1) - share(y0)) / 2
end

"""
    action(x, dt; m = 1, V = nothing)

The action of the zigzag through the places `x` at equal steps `dt`, with `V` the potential at the same points.
"""
function action(x::AbstractVector, dt::Real; m = 1, V = nothing)
    @positive dt m
    length(x) >= 2 || invalid("a path needs at least two points")
    moving = m / (2 * dt) * sum(abs2, diff(x))
    isnothing(V) && return moving
    length(V) == length(x) || invalid("V must have one value per point of the path ($(length(x)))")
    return moving - dt * (sum(V) - (first(V) + last(V)) / 2)
end

"The mean arrow of zigzags with so many free kinks, against the straight path's: `(1 − i·spread)^{−kinks/2}`."
function mean_arrow(kinks::Integer, spread)
    @nonnegative kinks
    @positive spread
    spread = float(spread)
    return complex(1, -spread)^(-oftype(spread, kinks) / 2)
end

end
