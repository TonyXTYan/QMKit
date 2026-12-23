"Wigner functions, and an oscillator's cat state losing energy."
module PhaseSpace

import ..QMKit: Model, PeriodicGrid, amplitude, coherence, density, fits, floats, invalid, mean_n, purity, wigner, @nonnegative, @positive

"""
    wigner(psi, grid, p; hbar = 1)

`W(x[i], p[j])` of a wavefunction at every point of the grid and every momentum in `p`, none of them past `πħ/(2dx)`.
"""
function wigner(psi::AbstractVector, grid::PeriodicGrid, p::AbstractVector; hbar = 1)
    @positive hbar
    fits(grid, psi)
    reach = π * hbar / (2 * grid.dx)
    all(v -> abs(v) <= reach * (1 + 1e-12), p) || invalid("|p| must not exceed pi hbar / (2 dx)")
    n, half = grid.n, (grid.n - 1) ÷ 2
    waves = [cis(2 * v * s * grid.dx / hbar) for v in p, s in 0:half]
    out = Matrix{float(real(promote_type(eltype(waves), eltype(psi))))}(undef, n, length(p))
    for i in 1:n
        far = min(i - 1, n - i)
        pairs = [conj(psi[i+s]) * psi[i-s] * (s == 0 ? 1 : 2) for s in 0:far]      # the sum over −s is the conjugate
        out[i, :] .= real.(view(waves, :, 1:far+1) * pairs) .* (grid.dx / (π * hbar))
    end
    return out
end

struct Cat{T} <: Model
    alpha::Complex{T}
    phase::T
    kappa::T
    omega::T
    m::T
    hbar::T
    x0::T
    cross::T
end

"`N(|α⟩ + e^{iφ}|−α⟩)` in an oscillator that then loses energy at the rate `kappa` to a bath at zero temperature."
function cat(alpha; phase = 0, kappa = 0, omega = 1, m = 1, hbar = 1)
    @positive omega m hbar
    @nonnegative kappa
    re, im_, phase, kappa, omega, m, hbar = floats(real(alpha), imag(alpha), phase, kappa, omega, m, hbar)
    a = complex(re, im_)
    cross = exp(-2 * abs2(a)) * cos(phase)
    1 + cross > 0 || invalid("an odd cat needs a non-zero alpha")
    return Cat(a, phase, kappa, omega, m, hbar, sqrt(hbar / (m * omega)), cross)
end

amplitude(c::Cat, t::Real = 0) = c.alpha * exp(complex(-c.kappa / 2, -c.omega) * t)
coherence(c::Cat, t::Real = 0) = exp(2 * abs2(c.alpha) * expm1(-c.kappa * t))
mean_n(c::Cat, t::Real = 0) = exp(-c.kappa * t) * abs2(c.alpha) * (1 - c.cross) / (1 + c.cross)

function purity(c::Cat, t::Real = 0)
    s, g = exp(-2 * abs2(amplitude(c, t))), coherence(c, t) * cis(c.phase)
    return (real((1 + g * s)^2) + abs2(s + g)) / (2 * (1 + c.cross)^2)
end

"`W(x, p)` at one point, or `W(x[i], p[j])` for two axes."
function wigner(c::Cat{T}, x::Real, p::Real, t::Real = 0) where {T}
    xi, eta = x / c.x0, p * c.x0 / c.hbar
    a, b = reim(sqrt(T(2)) * amplitude(c, t))
    lumps = exp(-(xi - a)^2 - (eta - b)^2) + exp(-(xi + a)^2 - (eta + b)^2)
    between = exp(-xi^2 - eta^2) * cos(c.phase + 2 * (eta * a - xi * b))
    return (lumps + 2 * coherence(c, t) * between) / (2 * (1 + c.cross) * T(π) * c.hbar)
end
wigner(c::Cat, x::AbstractVector, p::AbstractVector, t::Real = 0) = wigner.(c, x, transpose(p), t)

"`∫W dp`."
function density(c::Cat{T}, x::Real, t::Real = 0) where {T}
    xi = x / c.x0
    a, b = reim(sqrt(T(2)) * amplitude(c, t))
    fringes = 2 * coherence(c, t) * exp(-xi^2 - a^2) * cos(c.phase - 2 * xi * b)
    return (exp(-(xi - a)^2) + exp(-(xi + a)^2) + fringes) / (2 * (1 + c.cross) * sqrt(T(π)) * c.x0)
end

end
