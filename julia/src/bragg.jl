"Atoms that take photons from one beam and give them to the other: Bragg diffraction."
module Bragg

import LinearAlgebra
import ..QMKit: Model, amplitudes, envelope, floats, invalid, trace, transfer, @nonnegative, @positive

const CUT = 5                                            # a Gaussian pulse is followed this many widths to either side
# Six stages of fourth order (Blanes and Moan 2002): shares of a step for the free phases and, between them, for the light.
const A = (0.0792036964311957, 0.353172906049774, -0.0420650803577195)
const B = (0.209515106613362, -0.143851773179818)
const FREE = (A..., 1 - 2 * sum(A), reverse(A)...)
const LIGHT = (B..., 1 / 2 - sum(B), 1 / 2 - sum(B), reverse(B)...)

struct Pulse{T} <: Model
    order::Int
    rabi::T
    width::T
    shape::Symbol
    step::T
    start::T
    end_::T
    area::T
    smooth::T
end
Base.getproperty(p::Pulse, name::Symbol) = getfield(p, name === :end ? :end_ : name)
Base.propertynames(::Pulse) = (:order, :rabi, :width, :shape, :step, :start, :end, :area)

"A pulse of light that takes atoms from the momentum `−order` to `+order`; `rabi` is its peak. Its `shape` is `:gaussian`, `:sine` or `:square`."
function pulse(; order::Integer, rabi, width, shape = :gaussian, step = 0.05)
    @positive order width step
    @nonnegative rabi
    rabi, width, step = floats(rabi, width, step)
    shapes = (gaussian = (CUT * width, sqrt(2 * oftype(width, π)) * width, width / 3), sine = (width / 2, width / 2, width / 12), square = (width / 2, width, oftype(width, Inf)))
    haskey(shapes, Symbol(shape)) || invalid("shape must be gaussian, sine or square, got $shape")
    half, area, smooth = shapes[Symbol(shape)]
    return Pulse(Int(order), rabi, width, Symbol(shape), step, -half, half, rabi * area, smooth)
end

function envelope(p::Pulse, t::Real)
    abs(t) <= p.end || return zero(p.rabi)
    return p.rabi * (p.shape === :gaussian ? exp(-(t / p.width)^2 / 2) : p.shape === :sine ? cospi(t / p.width)^2 : one(p.rabi))
end

"About the largest momentum that the light gives."
reach(p::Pulse, offset) = sqrt(p.rabi + p.order^2) + abs(offset)

"The longest step: shorter for strong light, for neighbours far apart in energy, whose phase must not come round within one, and for short pulses."
longest(p::Pulse, offset) = min(p.step, min(40 * p.step, 8) / p.rabi, min(40 * p.step, 4) / (4 * (reach(p, offset) + 1)), p.smooth)

"The states, enough of them that none of the edge is ever reached, with every atom in `−order`; and the light's own states and values."
function start(p::Pulse, offset)
    more = 4 + ceil(Int, max(reach(p, offset) - p.order, 0) / 2)
    m = range(-2 * more - p.order; step = 2, length = 2 * more + p.order + 1)
    light = LinearAlgebra.eigen(LinearAlgebra.SymTridiagonal(zeros(length(m)), fill(1 / 2, length(m) - 1)))
    return m, complex(float.(m .== -p.order)), light
end

"The amplitudes `c` taken from `t0` to `t1`, in equal steps."
function carry(p::Pulse, offset, m, c, light, t0, t1)
    t1 > t0 || return c
    steps = max(1, ceil(Int, (t1 - t0) / longest(p, offset) - 1e-9))
    dt = (t1 - t0) / steps
    turns = [cis.(-a * dt .* (m .+ offset) .^ 2) for a in FREE]
    for k in 0:steps-1
        t = t0 + k * dt
        for s in eachindex(LIGHT)
            t += FREE[s] * dt
            c = light.vectors' * (turns[s] .* c)                 # among the light's own states each only turns, however strong the light
            c = light.vectors * (cis.(-envelope(p, t) * LIGHT[s] * dt .* light.values) .* c)
        end
        c = turns[end] .* c
    end
    return c
end

"`(orders, psi)`: the amplitudes of all the states kept, at the time `t`, which is the end unless it says otherwise."
function amplitudes(p::Pulse, offset::Real = 0, t::Real = p.end)
    m, c, light = start(p, offset)
    return (orders = m, psi = carry(p, offset, m, c, light, p.start, min(t, p.end)))
end

"The share in `+order` at the end."
function transfer(p::Pulse, offset::Real = 0)
    m, psi = amplitudes(p, offset)
    return abs2(psi[findfirst(==(p.order), m)])
end

"`(orders, rows)`: every state's share at each of the times, which must not go back, one row for each."
function trace(p::Pulse, times::AbstractVector, offset::Real = 0)
    issorted(times) || invalid("times must not go back")
    stops = clamp.(times, p.start, p.end)
    m, c, light = start(p, offset)
    rows, at = zeros(length(times), length(m)), p.start
    for (row, stop) in enumerate(stops)
        c, at = carry(p, offset, m, c, light, at, stop), stop
        rows[row, :] .= abs2.(c)
    end
    return (orders = m, rows = rows)
end

"`rabi^n/(8^{n−1} (n−1)!²)`: how fast a long pulse drives an order, to the lowest order in `rabi`."
effective_rabi(order::Integer, rabi) = (@positive order; prod(j -> rabi / (8 * j^2), 1:order-1; init = float(rabi)))

"The share that a square pulse transfers where only the two states matter."
function two_level(order::Integer, rabi, time; offset = 0)
    w = effective_rabi(order, rabi)
    all = hypot(w, 4 * order * offset)
    return all > 0 ? (w / all * sin(all * time / 2))^2 : zero(all)
end

end
