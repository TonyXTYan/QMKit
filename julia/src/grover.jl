"Grover's search, step by step and between the steps."
module Grover

import ..QMKit: Model, amplitudes, classical, success, @nonnegative, @within

struct Search <: Model
    items::Int
    marked::Int
    angle::Float64
    best::Int
end

"Searching `items` places, `marked` of which are right."
function search(items::Integer; marked::Integer = 1)
    @within 1 <= items <= typemax(Int)
    @within 1 <= marked <= items
    angle = asin(sqrt(marked / items))
    # The nearest whole step to the top of the first rise; of two that tie, the earlier.
    return Search(items, marked, angle, max(0, ceil(Int, π / (4 * angle) - 1 - 1e-9)))
end

"`(marked, rest)`: the amplitude of one marked place and of one other, after so many steps, whole or not."
function amplitudes(s::Search, steps::Real)
    @nonnegative steps
    part = steps - floor(steps)
    a = (2 * floor(steps) + 1) * s.angle
    # Along the even sum of the marked places, and along that of the others.
    along, across = sin(s.angle), cos(s.angle)
    marked, rest = sin(a) * cispi(2 * min(part, 1 / 2)), complex(cos(a))
    if part > 1 / 2
        even = across * rest + along * marked
        turn = cispi(-2 * (part - 1 / 2))
        marked, rest = even * along + turn * (marked - even * along), even * across + turn * (rest - even * across)
    end
    others = s.items - s.marked
    return (marked = marked / sqrt(s.marked), rest = others > 0 ? rest / sqrt(others) : zero(rest))
end

"The chance that a look finds a marked place."
success(s::Search, steps::Real) = s.marked * abs2(amplitudes(s, steps).marked)

"The chance to have found one after opening so many different places at random."
function classical(s::Search, looks::Integer)
    @nonnegative looks
    return 1 - prod(i -> max(s.items - s.marked - i, 0) / (s.items - i), 0:min(looks, s.items)-1; init = 1.0)
end

end
