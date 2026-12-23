"Ghost imaging with pairs of particles: entangled, sharing a place only, or thermal light."
module Ghost

import SpecialFunctions: erf
import ..QMKit: Model, beam, click, floats, image, invalid, joint, parts, @positive

"A Gaussian part of the pair's density, the same along `x` and `y`: its weight, the variance on either side and the covariance."
const Part{T} = @NamedTuple{weight::T, var::T, cov::T}

struct Source{T} <: Model
    position::Vector{Part{T}}
    momentum::Vector{Part{T}}
    product::T
end

function source(position::Vector{Part{T}}, momentum::Vector{Part{T}}) where {T}
    minus, plus = sum(p -> 2 * p.weight * (p.var - p.cov), position), sum(p -> 2 * p.weight * (p.var + p.cov), momentum)
    return Source{T}(position, momentum, sqrt(minus * plus))
end

part(weight, var, cov) = NamedTuple{(:weight, :var, :cov)}(promote(weight, var, cov))

"The Gaussian parts of the pair's density in a plane, `:position` or `:momentum`."
function parts(s::Source, plane)
    Symbol(plane) === :position && return s.position
    Symbol(plane) === :momentum && return s.momentum
    return invalid("plane must be position or momentum, got $plane")
end

"The pure state with the standard deviations `delta` of `x₁ − x₂` and `spread` of `(x₁ + x₂)/2`."
function entangled(; delta, spread)
    @positive delta spread
    d, s = floats(delta^2, spread^2)
    return source([part(1, s + d / 4, s - d / 4)], [part(1, 1 / 16s + 1 / 4d, 1 / 16s - 1 / 4d)])
end

"Two separate packets round one centre drawn at random, with the same density in the position plane."
function classical(; delta, spread)
    @positive delta spread
    delta <= 2 * spread || invalid("classical pairs need delta <= 2 spread")
    d, s = floats(delta^2, spread^2)
    return source([part(1, s + d / 4, s - d / 4)], [part(1, 1 / 2d, 0)])
end

"Two photons at a time from a chaotic beam."
function thermal(; delta, spread)
    @positive delta spread
    d, var = floats(delta^2, spread^2)
    function bunched(var, grain)
        minus, plus = 2 * var * grain / (2 * var + grain), var / 2       # of the bunched pairs: x₁ − x₂ and (x₁ + x₂)/2
        r = minus / (2 * var)
        return [part(1 / (1 + r), var, 0), part(r / (1 + r), plus + minus / 4, plus - minus / 4)]
    end
    far = 1 / 4var + 1 / 2d
    return source(bunched(var, d), bunched(far, d * far / var))
end

gauss(x, var) = exp(-x^2 / (2 * var)) / sqrt(2 * oftype(var, π) * var)

"What is left of the second particle's spread once the first is known, and how its middle follows the first."
given(p) = (left = p.var - p.cov^2 / p.var, slope = p.cov / p.var)

"The density of the pair at two points `(x, y)`."
function joint(s::Source, plane, first, second)
    length(first) == length(second) == 2 || invalid("each point is a pair (x, y)")
    return sum(parts(s, plane)) do p
        left, slope = given(p)
        p.weight * prod(gauss(a, p.var) * gauss(b - slope * a, left) for (a, b) in zip(first, second))
    end
end

"The density of either particle alone at `(x[i], y[j])`."
beam(s::Source, plane, x::AbstractVector, y::AbstractVector) = sum(p -> p.weight .* gauss.(x, p.var) .* transpose(gauss.(y, p.var)), parts(s, plane))

function openings(rects)
    !isempty(rects) && all(r -> length(r) == 4 && r[1] < r[2] && r[3] < r[4], rects) ||
        invalid("an object is a list of rectangles [x0, x1, y0, y1] with x0 < x1 and y0 < y1")
    return rects
end

"The probability that the first particle passes an object made of openings `[x0, x1, y0, y1]`."
function click(s::Source, plane, rects)
    openings(rects)
    return sum(parts(s, plane)) do p
        within(lo, hi) = (erf(hi / sqrt(2 * p.var)) - erf(lo / sqrt(2 * p.var))) / 2
        p.weight * sum(within(x0, x1) * within(y0, y1) for (x0, x1, y0, y1) in rects)
    end
end

"The ghost image: the density of the second particle at `(x[i], y[j])` together with a click."
function image(s::Source, plane, rects, x::AbstractVector, y::AbstractVector)
    openings(rects)
    return sum(parts(s, plane)) do p
        left, slope = given(p)
        side(q, lo, hi) = gauss(q, p.var) * (erf((hi - slope * q) / sqrt(2 * left)) - erf((lo - slope * q) / sqrt(2 * left))) / 2
        across, along = [side(q, r[1], r[2]) for q in x, r in rects], [side(q, r[3], r[4]) for r in rects, q in y]
        p.weight .* (across * along)
    end
end

end
