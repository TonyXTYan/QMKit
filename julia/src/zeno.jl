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

"`(1 − e^{−x})/x`, and the same less 1. Each keeps its digits, the one for large `x` and the other for small `x`."
function fraction(x)
    abs(x) > 1 && (whole = (1 - exp(-x)) / x; return whole, whole - 1)
    total = term = -x / 2
    k = 2
    while abs(term) > eps(real(typeof(x))) / 16 * abs(total)
        k += 1
        term *= -x / k
        total += term
    end
    return 1 + total, total
end

"`log(1 + y) − y` for `y` up to 0.3, to its last digits for small `y` too."
function log_tail(y)
    power = -y^2
    total = term = power / 2
    k = 2
    while abs(term) > eps(real(typeof(y))) / 16 * abs(total)
        k += 1
        power *= -y
        term = power / k
        total += term
    end
    return total
end

# With a = (μ − D)/2 the amplitude is e^{−at}(1 + at·(1 − e^{−Dt})/(Dt)), which cannot overflow and has no trouble at D = 0. In a slow decay
# a is a small difference of large numbers, so it is written as rate·width/(μ + D). In one that swings fast it is not, and there its phase has to keep
# in step with D's. Returns at, that fraction, and it less 1.
function slow(d::Decay, t::Real)
    mu = complex(d.width, -d.detuning)
    pull = d.rate * d.width
    D = sqrt(mu^2 - 2pull)
    a = 2pull < abs2(mu) ? pull / (mu + D) : (mu - D) / 2
    return a * t, fraction(D * t)...
end

amplitude(d::Decay, t::Real) = ((at, whole, _) = slow(d, t); exp(-at) * (1 + at * whole))

survival(d::Decay, t::Real) = abs2(amplitude(d, t))

# Not the logarithm of survival(d, t), which has no digits left once that rounds to 1.
function log_survival(d::Decay, t::Real)
    at, whole, tail = slow(d, t)
    y = at * whole
    return max(abs(at), abs(y)) > 0.3 ? 2 * (log(abs(1 + y)) - real(at)) : 2 * real(at * tail + log_tail(y))
end

"Still there at each of `n` looks up to `t`."
watched(d::Decay, t::Real, n::Integer) = (@positive n; exp(n * log_survival(d, t / n)))

"The decay rate that looks so far apart give."
watched_rate(d::Decay, interval::Real) = (@positive interval; -log_survival(d, interval) / interval)

end
