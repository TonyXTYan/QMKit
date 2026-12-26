"A trapped Fermi gas of one spin state, at any temperature, and how it looks after a flight."
module Fermi

import ..QMKit: Model, bisect, chemical, cloud, column, edge, energy, floats, invalid, occupation, @nonnegative, @positive
import ..Condensate: ZETA2, polylog

const COLD = 1e-9  # Below this share of the Fermi temperature the gas is drawn at absolute zero: the difference is of the order t².

"`−Li_s(−z)` for `z` from 0 to 1. The odd terms of `Li_s` keep their sign and the even ones change it."
below(order, z) = polylog(order, z) - 2.0^(1 - order) * polylog(order, z^2)

"The Fermi–Dirac integral `∫ xˢ⁻¹/(e^{x−u} + 1) dx` over `(s − 1)!`, from 0 on, which is `−Li_s(−eᵘ)`, for the orders 2, 3 and 4."
function integral(order::Integer, u::Real)
    order in (2, 3, 4) || invalid("order must be 2, 3 or 4, got $order")
    isfinite(u) || invalid("u must be a number, got $u")
    u <= 0 && return below(order, exp(u))
    rest = below(order, exp(-u))
    order == 2 && return ZETA2 + u^2 / 2 - rest
    order == 3 && return u * (ZETA2 + u^2 / 6) + rest
    return 7 / 10 * ZETA2^2 + u^2 / 2 * (ZETA2 + u^2 / 12) - rest
end

struct Trap{T} <: Model
    atoms::T
    axial::T
    radial::T
    m::T
    hbar::T
    omega::T
    EF::T
end

"Fermions of one spin state in a harmonic trap with the frequencies `axial` along one axis and `radial` across it."
function trap(; atoms, axial, radial, m = 1, hbar = 1)
    @positive atoms axial radial m hbar
    atoms, axial, radial, m, hbar = floats(atoms, axial, radial, m, hbar)
    omega = cbrt(axial * radial^2)
    return Trap(promote(atoms, axial, radial, m, hbar, omega, hbar * omega * cbrt(6 * atoms))...)
end

"The chemical potential over the Fermi energy. It lies between that of a classical gas and 1."
function level(t::Real)
    @nonnegative t
    isfinite(t) || invalid("t must be a number, got $t")
    t < COLD && return one(float(t))
    cube = 6 * float(t)^3
    return bisect(x -> cube * integral(3, x / t) - 1, -t * log(cube), one(cube))
end

"The chemical potential at the temperature `t`, a share of the Fermi temperature."
chemical(c::Trap, t::Real) = c.EF * level(t)

"The share of a level of the energy `E` that is filled."
function occupation(c::Trap, E::Real, t::Real)
    above = E / c.EF - level(t)
    return (1 - (t == 0 ? sign(above) : tanh(above / 2t))) / 2
end

"The mean energy of an atom, half of it in the trap's pull."
energy(c::Trap, t::Real) = (x = level(t); c.EF * (t < COLD ? 3 / 4 : 18 * t^4 * integral(4, x / t)))

function grown(c::Trap, flight)
    @nonnegative flight
    rates = (c.axial, c.radial)
    return hypot.(1, rates .* flight) ./ rates
end

"The Fermi radii, where the cloud ends at `t = 0`."
edge(c::Trap, flight::Real = 0) = sqrt(2 * c.EF / c.m) .* grown(c, flight)

"The cloud's two widths, as standard deviations."
cloud(c::Trap, t::Real, flight::Real = 0) = sqrt(energy(c, t) / 3c.m) .* grown(c, flight)

"Atoms per area seen from the side at `(x[i], y[j])`, with `x` along the axis."
function column(c::Trap, x::AbstractVector, y::AbstractVector, t::Real, flight::Real = 0)
    top, (a, b) = level(t), edge(c, flight)
    r2 = (x ./ a) .^ 2 .+ transpose(y ./ b) .^ 2
    most = 3 * c.atoms / (π * a * b)
    return t < COLD ? most .* max.(1 .- r2, 0) .^ 2 : 2 * t^2 * most .* integral.(2, (top .- r2) ./ t)
end

end
