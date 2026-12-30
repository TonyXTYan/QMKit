"A trapped Bose gas that condenses, and how it looks after a flight."
module Condensate

import ..QMKit: Model, bisect, chemical, cloud, column, core, floats, fraction, fugacity, invalid, scaled_product, scales, @nonnegative, @positive, @share

"Projection of a contact interaction onto one axial mode, with density per unit area."
function slab_mode(; height, coupling, density, k, profile = :periodic, m = 1, hbar = 1)
    periodic = profile in (:periodic, "periodic")
    periodic || profile in (:sine, "sine") || invalid("profile must be periodic or sine")
    @positive height density m hbar
    @nonnegative coupling
    height, coupling, density, k, m, hbar = floats(height, coupling, density, k, m, hbar)
    all(isfinite, (height, coupling, density, k, m, hbar)) || invalid("slab_mode needs finite numbers")
    shape = periodic ? one(height) : oftype(height, 1.5)
    overlap = shape / height
    planar = scaled_product((shape, coupling), (height,))
    interaction = (density, coupling, shape)
    mu = scaled_product(interaction, (height,))
    # Take the square root before applying the full scale, even if mu rounded to zero.
    speed = scaled_product(interaction, (height, m); root = true)
    # Scale both terms so a subnormal frequency rounds only after hypot.
    function frequency(unit)
        sound = scaled_product((interaction..., k, k), (height, m, unit, unit); root = true)
        recoil = scaled_product((hbar, k, k), (oftype(m, 2), m, unit))
        return hypot(sound, recoil)
    end
    omega = frequency(one(k))
    if omega isa Base.IEEEFloat && !iszero(k) && omega < floatmin(typeof(omega))
        unit = eps(typeof(omega))
        omega = frequency(unit) * unit
    end
    all(isfinite, (overlap, planar, mu, speed, omega)) || invalid("slab_mode result is outside the finite range")
    return (; overlap, planar, mu, speed, omega)
end

const ZETA2 = π^2 / 6
const ZETA3 = 1.2020569031595942
const ZETA4 = π^4 / 90
# ζ(0), ζ(−1), ζ(−3), … over the factorials that go with them, by power of ln z.
const LI2 = (2 => -1 / 4, 3 => -1 / 72, 5 => 1 / 14400, 7 => -1 / 1270080, 9 => 1 / 87091200, 11 => -1 / 5269017600, 13 => 691 / 32760 / 6227020800)
const LI3 = (3 => -1 / 12, 4 => -1 / 288, 6 => 1 / 86400, 8 => -1 / 10160640, 10 => 1 / 870912000, 12 => -1 / 63228211200)
const LI4 = (4 => -1 / 48, 5 => -1 / 1440, 7 => 1 / 604800, 9 => -1 / 91445760, 11 => 1 / 9580032000, 13 => -1 / 821966745600)

"`Li₂`, `Li₃` or `Li₄` of `z` from 0 to 1."
function polylog(order::Integer, z::Real)
    order in (2, 3, 4) || invalid("order must be 2, 3 or 4, got $order")
    @share z
    z < 1 / 2 && return sum(k -> z^k / k^order, 60:-1:1)
    u = log(z)
    u == 0 && return (ZETA2, ZETA3, ZETA4)[order-1]
    order == 2 && return ZETA2 + u * (1 - log(-u)) + sum(((k, c),) -> c * u^k, LI2)
    order == 3 && return ZETA3 + ZETA2 * u + u^2 / 2 * (3 / 2 - log(-u)) + sum(((k, c),) -> c * u^k, LI3)
    return ZETA4 + ZETA3 * u + ZETA2 * u^2 / 2 + u^3 / 6 * (11 / 6 - log(-u)) + sum(((k, c),) -> c * u^k, LI4)
end

struct Trap{T} <: Model
    atoms::T
    axial::T
    radial::T
    a::T
    m::T
    hbar::T
    omega::T
    length::T
    kTc::T
    eta::T
end

"Bosons in a harmonic trap with the frequencies `axial` along one axis and `radial` across it; `a` is the scattering length."
function trap(; atoms, axial, radial, a = 0, m = 1, hbar = 1)
    @positive atoms axial radial m hbar
    @nonnegative a
    atoms, axial, radial, a, m, hbar = floats(atoms, axial, radial, a, m, hbar)
    omega = cbrt(axial * radial^2)
    length = sqrt(hbar / (m * omega))
    kTc = hbar * omega * cbrt(atoms / oftype(m, ZETA3))
    eta = hbar * omega / 2 * (15 * atoms * a / length)^(2 / oftype(m, 5)) / kTc
    return Trap(promote(atoms, axial, radial, a, m, hbar, omega, length, kTc, eta)...)
end

"The Thomas–Fermi chemical potential with this share of the atoms condensed."
chemical(c::Trap, share::Real) = c.hbar * c.omega / 2 * (15 * share * c.atoms * c.a / c.length)^(2 / oftype(c.m, 5))

"The condensed share at the temperature `t`, a share of the ideal gas's critical one."
function fraction(c::Trap, t::Real)
    @positive t
    t >= 1 && return zero(c.eta * t)
    ideal, pull = 1 - t^3, ZETA2 / ZETA3 * c.eta * t^2
    return pull > 0 ? bisect(f -> f + pull * f^(2 / 5) - ideal, zero(pull), oftype(pull, ideal)) : oftype(pull, ideal)
end

function fugacity(::Trap, t::Real)
    @positive t
    return t <= 1 ? one(float(t)) : bisect(z -> polylog(3, z) - ZETA3 / t^3, 0.0, 1.0)
end

"How many times the condensate has grown along the axis and across it since the trap went off, after Castin and Dum."
function scales(c::Trap, flight::Real)
    @nonnegative flight
    rates = (c.axial, c.radial)
    c.a == 0 && return hypot.(1, rates .* flight)
    pull(b) = rates .^ 2 ./ (b .* (b[1] * b[2]^2))
    steps = max(1, ceil(Int, 50 * maximum(rates) * flight))
    h = flight / steps
    b, v = (1.0, 1.0), (0.0, 0.0)
    for _ in 1:steps                                       # fourth-order Runge–Kutta for a second-order equation
        k1 = pull(b)
        k2 = pull(b .+ h / 2 .* v)
        k3 = pull(b .+ h / 2 .* v .+ h^2 / 4 .* k1)
        k4 = pull(b .+ h .* v .+ h^2 / 2 .* k2)
        b = b .+ h .* v .+ h^2 / 6 .* (k1 .+ k2 .+ k3)
        v = v .+ h / 6 .* (k1 .+ 2 .* k2 .+ 2 .* k3 .+ k4)
    end
    return b
end

"The thermal cloud's two widths."
function cloud(c::Trap, t::Real, flight::Real = 0)
    @positive t
    @nonnegative flight
    rates = (c.axial, c.radial)
    return sqrt(t * c.kTc / c.m) ./ rates .* hypot.(1, rates .* flight)
end

"The condensate's two sizes: Thomas–Fermi radii, or standard deviations where the gas is ideal."
function core(c::Trap, t::Real, flight::Real = 0)
    share, grown, rates = fraction(c, t), scales(c, flight), (c.axial, c.radial)
    c.a == 0 && return sqrt.(c.hbar ./ (2 * c.m .* rates)) .* grown
    return sqrt(2 * chemical(c, share) / c.m) ./ rates .* grown
end

"Atoms per area seen from the side at `(x[i], y[j])`, with `x` along the axis: `(thermal, core)`."
function column(c::Trap, x::AbstractVector, y::AbstractVector, t::Real, flight::Real = 0)
    share, z = fraction(c, t), fugacity(c, t)
    away((a, b)) = (x ./ a) .^ 2 .+ transpose(y ./ b) .^ 2
    sizes = cloud(c, t, flight)
    thermal = (1 - share) * c.atoms / (2π * prod(sizes) * polylog(3, z)) .* polylog.(2, z .* exp.(-away(sizes) ./ 2))
    share == 0 && return (thermal = thermal, core = zero(thermal))
    sizes = core(c, t, flight)
    peak, r2 = share * c.atoms / (2π * prod(sizes)), away(sizes)
    return (thermal = thermal, core = c.a == 0 ? peak .* exp.(-r2 ./ 2) : 5 * peak .* max.(1 .- r2, 0) .^ 1.5)
end

end
