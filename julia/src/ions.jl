"Two trapped ions entangled through the motion they share, after Mølmer and Sørensen."
module Ions

import ..QMKit: Model, blur, displacement, fidelity, floats, invalid, phase, populations, @nonnegative, @positive

struct Gate{T} <: Model
    coupling::T
    detuning::T
    nbar::T
    heating::T
    radius::T
    loop_time::T
end

"The gate with a mode that starts with `nbar` quanta and gains `heating` of them per unit of time."
function gate(; coupling, detuning, nbar = 0, heating = 0)
    @positive coupling
    detuning != 0 || invalid("detuning must not be zero")
    @nonnegative nbar heating
    coupling, detuning, nbar, heating = floats(coupling, detuning, nbar, heating)
    return Gate(coupling, detuning, nbar, heating, coupling / abs(detuning), 2 * oftype(coupling, π) / abs(detuning))
end

displacement(g::Gate, t::Real) = -g.coupling / g.detuning * (cis(g.detuning * t) - 1)
phase(g::Gate, t::Real) = g.radius^2 * (g.detuning * t - sin(g.detuning * t))

"What the motion still knows of the spins."
blur(g::Gate, t::Real) = (2 * g.radius * sin(g.detuning * t / 2))^2 * (2 * g.nbar + 1) / 2 + 2 * g.heating * g.radius^2 * (t - sin(g.detuning * t) / g.detuning)

"`(both0, odd, both1)`."
function populations(g::Gate, t::Real)
    b = blur(g, t)
    even, lean = (3 + exp(-4b)) / 8, exp(-b) * cos(phase(g, t)) / 2
    return (both0 = even + lean, odd = (1 - exp(-4b)) / 4, both1 = even - lean)
end

"With the entangled state that a whole loop makes. Above ½ the ions are entangled."
fidelity(g::Gate, t::Real) = (b = blur(g, t); (3 + exp(-4b) + 4 * exp(-b) * sin(abs(phase(g, t)))) / 8)

"`(detuning, time)` for a gate of so many loops."
function design(coupling; loops::Integer = 1)
    @positive coupling loops
    detuning = 2 * coupling * sqrt(oftype(float(coupling), loops))
    return (detuning = detuning, time = 2 * oftype(detuning, π) * loops / detuning)
end

end
