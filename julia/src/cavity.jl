"An atom of two levels in a cavity, after Jaynes and Cummings."
module Cavity

import ..QMKit: Model, excited, invalid, levels, rabi, @positive
import ..Matrix: state

struct JaynesCummings{T} <: Model
    g::T
    delta::T
    hbar::T
end

"An atom coupled to one mode with strength `g`, with the light `delta` above the atom."
function jaynes_cummings(; g, delta = 0, hbar = 1)
    @positive g hbar
    return JaynesCummings(float.(promote(g, delta, hbar))...)
end

"The rate at which the atom and `n + 1` photons trade a quantum."
rabi(c::JaynesCummings, n::Integer) = n >= 0 ? hypot(c.delta, 2 * c.g * sqrt(n + 1)) : invalid("n must be a whole number from 0, got $n")

"The two levels that an excited atom with `n` photons and an atom at rest with `n + 1` make, from the middle between those two."
levels(c::JaynesCummings, n::Integer) = (half = c.hbar * rabi(c, n) / 2; (-half, half))

"The chance to find the atom excited at `t`, if it started so with light of these `amplitudes`."
function excited(c::JaynesCummings, amplitudes, t)
    return sum(enumerate(state(amplitudes, "amplitudes"))) do (n, a)
        rate = rabi(c, n - 1)
        abs2(a) * (1 - 4 * c.g^2 * n * (sin(rate * t / 2) / rate)^2)
    end
end

end
