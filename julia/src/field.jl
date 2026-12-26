"A free real scalar field on a line: its waves, its particles and its vacuum."
module Field

import FFTW
import ..QMKit: Model, Grid, PeriodicGrid, fits, floats, from_k, invalid, to_k, correlation, energy, evolve, frequency, particle, quanta, ripple, sample, velocity,
                zero_point, @positive

struct Scalar{T} <: Model
    mass::T
    c::T
    hbar::T
    gap::T
end

"The field of particles with this mass, zero for those that travel at `c`. `gap = mc²/ħ` is how fast it swings where a particle is at rest."
function scalar(mass = 0; c = 1, hbar = 1)
    @positive c hbar
    0 <= mass < Inf || invalid("mass must be zero or positive, got $mass")
    mass, c, hbar = floats(mass, c, hbar)
    return Scalar(mass, c, hbar, mass * c^2 / hbar)
end

frequency(f::Scalar, k::Real) = hypot(f.c * k, f.gap)

"The group velocity `c²k/ω`, and 0 for a massless field at `k = 0`, where it has two."
velocity(f::Scalar, k::Real) = (w = frequency(f, k); w > 0 ? f.c^2 * k / w : zero(w))

# √(ħ/2ω) for a wave. A massless field has none at k = 0, and that one is left out.
root(f::Scalar, k) = (w = frequency(f, k); w > 0 ? sqrt(f.hbar / 2w) : zero(w))
periodic(g::Grid) = g isa PeriodicGrid ? g : invalid("a field needs a periodic grid")
waves(g, f) = to_k(periodic(g), complex(float(fits(g, f))))

"`φ` and `π = ∂φ/∂t` a time `t` later, exactly: every wave turns at its own `ω`."
function evolve(f::Scalar, phi, pi, g::Grid, t::Real)
    a, b = waves(g, phi), waves(g, pi)
    w = frequency.(f, g.k)
    s, c = sin.(w .* t), cos.(w .* t)
    over = [v > 0 ? q / v : oftype(q, t) for (q, v) in zip(s, w)]
    return (phi = real(from_k(g, a .* c .+ b .* over)), pi = real(from_k(g, b .* c .- a .* w .* s)))
end

"The energy density `½(π² + c²(∂φ/∂x)² + ω₀²φ²)`."
function energy(f::Scalar, phi, pi, g::Grid)
    slope = from_k(g, im .* g.k .* waves(g, phi))
    return (abs2.(fits(g, pi)) .+ f.c^2 .* abs2.(slope) .+ f.gap^2 .* abs2.(phi)) ./ 2
end

# A massless field has no particles without a momentum.
turned(f, psi, g, t) = waves(g, psi) .* (w -> (w > 0) * cis(-w * t)).(frequency.(f, g.k))

"The mean field of the coherent state whose particles all have the wavefunction `psi`, `Σ|ψ|² dx` of them on average."
function ripple(f::Scalar, psi, g::Grid, t::Real = 0)
    u = root.(f, periodic(g).k) .* turned(f, psi, g, t)
    return (phi = 2 * real(from_k(g, u)), pi = 2 * imag(from_k(g, frequency.(f, g.k) .* u)))
end

"One particle: its wavefunction at `t`, and the energy density above that of the vacuum."
function particle(f::Scalar, psi, g::Grid, t::Real = 0)
    a = turned(f, psi, periodic(g), t)
    u = root.(f, g.k) .* a
    share(by) = abs2.(from_k(g, by .* u))
    return (psi = from_k(g, a), energy = share(frequency.(f, g.k)) .+ share(f.c .* g.k) .+ share(f.gap))
end

"The mean number of particles in each wave of `g.k`."
quanta(f::Scalar, phi, pi, g::Grid) = abs2.((frequency.(f, periodic(g).k) .* waves(g, phi) .+ im .* waves(g, pi)) .* root.(f, g.k) ./ f.hbar) .* g.dk

"`⟨φ(x)φ(x + j dx)⟩` in the vacuum, for each `j` from 0."
correlation(f::Scalar{T}, g::Grid) where {T} = real(from_k(g, root.(f, periodic(g).k) .^ 2 .* cis.(-first(g.x) .* g.k))) ./ sqrt(2 * T(π))

"`Σ ½ħω` over the waves of the grid."
zero_point(f::Scalar, g::Grid) = f.hbar * sum(k -> frequency(f, k), periodic(g).k) / 2

"A field drawn from the vacuum, made of one standard normal number for each point."
sample(f::Scalar, normals, g::Grid) = real(from_k(g, root.(f, periodic(g).k) .* waves(g, normals))) ./ sqrt(g.dx)

end
