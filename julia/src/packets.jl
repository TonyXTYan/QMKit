"The free Gaussian packet in closed form."
module Packets

import ..QMKit: Model, density, floats, mean_x, phi, psi, sigma, @positive

struct FreeGaussian{T} <: Model
    sigma0::T
    x0::T
    k0::T
    m::T
    hbar::T
    sigma_k::T
end

"A free packet whose density has the standard deviation `sigma0` at `t = 0`, round `x0`, with the mean wavenumber `k0`."
function free_gaussian(; sigma0, x0 = 0, k0 = 0, m = 1, hbar = 1)
    @positive sigma0 m hbar
    sigma0, x0, k0, m, hbar = floats(sigma0, x0, k0, m, hbar)
    return FreeGaussian(sigma0, x0, k0, m, hbar, 1 / (2 * sigma0))
end

function psi(g::FreeGaussian{T}, x::Real, t::Real = 0) where {T}
    s2 = g.sigma0^2 + im * g.hbar * t / (2 * g.m)
    turn = g.k0 * (x - g.x0) - g.hbar * g.k0^2 * t / (2 * g.m)
    return sqrt(g.sigma0) / sqrt(sqrt(2 * T(π))) / sqrt(s2) * exp(im * turn - (x - mean_x(g, t))^2 / (4 * s2))
end

density(g::FreeGaussian, x::Real, t::Real = 0) = abs2(psi(g, x, t))

phi(g::FreeGaussian{T}, k::Real, t::Real = 0) where {T} =
    sqrt(sqrt(2 * g.sigma0^2 / T(π))) * exp(-(g.sigma0 * (k - g.k0))^2 - im * (k * g.x0 + g.hbar * k^2 * t / (2 * g.m)))

sigma(g::FreeGaussian, t::Real = 0) = g.sigma0 * hypot(1, g.hbar * t / (2 * g.m * g.sigma0^2))
mean_x(g::FreeGaussian, t::Real = 0) = g.x0 + g.hbar * g.k0 * t / g.m

end
