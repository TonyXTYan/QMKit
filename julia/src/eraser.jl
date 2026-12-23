"A quantum eraser: a double slit whose partner particle carries a record of the path."
module Eraser

import ..QMKit: Model, floats, invalid, joint, total, @positive, @share

"The contrast of the fringes among the signals with one answer."
visibility(theta, coherence = 1) = (@share coherence; coherence * abs(sin(theta)))

"The partner's answer names the slit correctly with probability `(1 + D)/2`."
distinguishability(theta) = abs(cos(theta))

struct Slits{T} <: Model
    separation::T
    width::T
    wavelength::T
    distance::T
    fringe::T
end

"Two slits `width` wide with their middles `separation` apart, and a screen at `distance`."
function slits(; separation, width, wavelength = 1, distance = 1)
    @positive separation width wavelength distance
    width <= separation || invalid("the slits overlap: width must not exceed separation")
    separation, width, wavelength, distance = floats(separation, width, wavelength, distance)
    return Slits(separation, width, wavelength, distance, wavelength * distance / separation)
end

"The signal's density at `x`, whatever is done with the partner."
total(s::Slits, x::Real) = (scale = s.width / (s.wavelength * s.distance); scale * sinc(scale * x)^2)

"`(plus, minus)`: the density at `x` with the partner found in each of the two states set by `theta` and `phase`."
function joint(s::Slits, x::Real; theta, phase = 0, coherence = 1)
    @share coherence
    half = total(s, x) / 2
    wave = half * coherence * sin(theta) * cos(2 * oftype(half, π) * x / s.fringe - phase)
    return (plus = half + wave, minus = half - wave)
end

end
