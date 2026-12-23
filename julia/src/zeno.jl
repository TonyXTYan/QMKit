"Watching a state so often that it stays: the quantum Zeno effect."
module Zeno

import ..QMKit: Model, amplitude, floats, survival, watched, watched_rate, @positive

"Found in its first state at each of `n` looks, while driven through `angle` in all."
driven(n::Integer, angle = π) = (@positive n; cos(angle / 2n)^2n)

"Found there at the last look, whatever the others said."
population(n::Integer, angle = π) = (@positive n; (1 + cos(angle / n)^n) / 2)

struct Decay{T} <: Model
    rate::T
    width::T
    detuning::T
    golden::T
    zeno_time::T
end

"A level that decays into a Lorentz-shaped band of half-width `width`, whose centre lies `detuning` away."
function decay(; rate, width, detuning = 0)
    @positive rate width
    rate, width, detuning = floats(rate, width, detuning)
    return Decay(rate, width, detuning, rate / (1 + (detuning / width)^2), sqrt(2 / (rate * width)))
end

function amplitude(d::Decay, t::Real)
    mu = complex(d.width, -d.detuning)
    D = sqrt(mu^2 - 2 * d.rate * d.width)
    z = D * t / 2
    # Written with e^{−(μ ∓ D)t/2}, which cannot overflow, and μ − D as 2·rate·width/(μ + D), which keeps its digits in a slow decay.
    up, down = exp(-d.rate * d.width * t / (mu + D)), exp(-(mu + D) * t / 2)
    ratio = abs(z) > 1 ? (up - down) / 2D : exp(-mu * t / 2) * t / 2 * (iszero(z) ? one(z) : sinh(z) / z)
    return (up + down) / 2 + mu * ratio
end

survival(d::Decay, t::Real) = abs2(amplitude(d, t))

"Still there at each of `n` looks up to `t`."
watched(d::Decay, t::Real, n::Integer) = (@positive n; survival(d, t / n)^n)

"The decay rate that looks so far apart give."
watched_rate(d::Decay, interval::Real) = (@positive interval; -log(survival(d, interval)) / interval)

end
