"Atoms in six beams of light and a quadrupole field: the push of the light, and what it cools to."
module Cooling

import ..QMKit: Model, floats, force, invalid, rates, @positive

"Six beams along x, y and z, and a field `moment·gradient·(−x/2, −y/2, z)`. The atom has one state below and three above."
struct LightTrap{T} <: Model
    detuning::T
    saturation::T
    gradient::T
    waist::T
    moment::T
    gamma::T
    k::T
    hbar::T
    damping::T
    stiffness::T
    kT::T
end

"The light and the field that slow atoms and hold them: `detuning` is the light's frequency less the atoms', `saturation` how strong each beam is."
function trap(; detuning, saturation, gradient = 0, waist = Inf, moment = 1, gamma = 1, k = 1, hbar = 1)
    @positive saturation waist gamma k hbar
    all(isfinite, (detuning, saturation, gradient, moment)) || invalid("detuning, saturation, gradient and moment must be finite numbers")
    detuning, saturation, gradient, waist, moment, gamma, k, hbar = floats(detuning, saturation, gradient, waist, moment, gamma, k, hbar)
    d = detuning / gamma
    full = 1 + 6 * saturation + 4 * d^2
    damping = -8 * hbar * k^2 * saturation * d / full^2
    kT = d < 0 ? hbar * gamma * full / (-8 * d) : oftype(d, Inf)
    return LightTrap(detuning, saturation, gradient, waist, moment, gamma, k, hbar, damping, damping * moment * gradient / (hbar * k), kT)
end

three(name, v) = length(v) == 3 && all(isfinite, v) ? (v[1], v[2], v[3]) : invalid("$name must have three parts, all finite numbers, got $v")

"The photons a unit of time that an atom takes from the beams that push along +x, −x, +y, −y, +z and −z."
function rates(t::LightTrap, position, velocity)
    at, v = three("position", position), three("velocity", velocity)
    shift = t.moment * t.gradient / (t.hbar * t.gamma)
    field = (-shift * at[1] / 2, -shift * at[2] / 2, shift * at[3])
    size = hypot(field...)
    parts = Tuple{Int,Float64,Float64}[]                     # the beam, how much light, and its detuning in linewidths
    for axis in 1:3
        off = sum(at[i]^2 for i in 1:3 if i != axis)
        bright = t.saturation * exp(-2 * off / t.waist^2)
        along = size > 0 ? field[axis] / size : float(axis == 3)
        turn = axis == 3 ? along : -along                    # the light on the axis of the coils turns the other way
        for (side, sign) in enumerate((1, -1))
            seen = (t.detuning - sign * t.k * v[axis]) / t.gamma
            for (q, share) in ((1, (1 + sign * turn)^2 / 4), (0, (1 - along^2) / 2), (-1, (1 - sign * turn)^2 / 4))
                push!(parts, (2 * axis - 2 + side, bright * share, seen - q * size))
            end
        end
    end
    wide = 1 + sum(p -> p[2], parts) / 2
    out = zeros(6)
    for (beam, s, d) in parts
        full = sum(p -> p[2] / (1 + 4 * (d - p[3])^2 / wide), parts)
        out[beam] += t.gamma / 2 * s / (1 + full + 4 * d^2)
    end
    return out
end

"The push of all six beams on an atom at `position` with `velocity`."
force(t::LightTrap, position, velocity) = (r = rates(t, position, velocity); [t.hbar * t.k * (r[2i-1] - r[2i]) for i in 1:3])

"The detuning at which `kT` is lowest for this `saturation`, and that lowest value."
function coldest(; saturation = 0, gamma = 1, hbar = 1)
    @positive gamma hbar
    0 <= saturation < Inf || invalid("saturation must be a finite number from 0, got $saturation")
    wide = sqrt(1 + 6 * float(saturation))
    return (detuning = -gamma * wide / 2, kT = hbar * gamma * wide / 2)
end

end
