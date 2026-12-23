"Shor's algorithm for small numbers: the register after the Fourier transform, and the arithmetic round it."
module Shor

import ..QMKit: QMKit, Model, amplitude, invalid, probabilities, probability, teeth, @positive, @nonnegative, @within

const MOST_QUBITS = 26

function moduli(base, modulus)
    @within 2 <= modulus <= 2^(MOST_QUBITS ÷ 2)
    @positive base
end

"`base^exponent mod modulus`."
power(base::Integer, exponent::Integer, modulus::Integer) = (moduli(base, modulus); @nonnegative exponent; powermod(base, exponent, modulus))

"The smallest `r ≥ 1` with `base^r = 1 mod modulus`."
function order(base::Integer, modulus::Integer)
    moduli(base, modulus)
    gcd(base, modulus) == 1 || invalid("$base and $modulus share a factor, so no power of one is 1 modulo the other")
    r, v = 1, mod(base, modulus)
    while v != 1
        r, v = r + 1, mod(v * mod(base, modulus), modulus)
    end
    return r
end

"The smallest `t` with `2^t ≥ modulus²`."
qubits(modulus::Integer) = (moduli(1, modulus); ndigits(modulus^2 - 1; base = 2))

struct Register <: Model
    period::Int
    qubits::Int
    size::Int
end

"The exponent's register of so many qubits, once the values with this period have been computed beside it."
function register(; period::Integer, qubits::Integer)
    @within 1 <= qubits <= MOST_QUBITS
    size = 2^Int(qubits)
    @within 1 <= period <= size
    return Register(period, qubits, size)
end

"How many teeth the comb `offset, offset + r, …` has."
teeth(r::Register, offset::Integer = 0) = (@within 0 <= offset <= r.period - 1; cld(r.size - offset, r.period))

"`Σ e^{2πi·j·y/size}` over so many teeth: its size with a sign, and the phase that goes with it in turns of `π`."
function comb(r::Register, reading, teeth)
    y = mod(r.period * reading, r.size)
    y == 0 && return (float(teeth), 0.0)
    turn(n) = mod(n * y, 2 * r.size) / r.size
    return (sinpi(turn(teeth)) / sinpi(turn(1)), turn(teeth - 1))
end

"The amplitude of `reading` after the transform, for the comb's first `teeth` alone; all of them unless told otherwise."
function amplitude(r::Register, reading::Integer; offset::Integer = 0, teeth::Integer = QMKit.teeth(r, offset))
    @within 0 <= reading <= r.size - 1
    @within 1 <= teeth <= QMKit.teeth(r, offset)
    size, phase = comb(r, reading, teeth)
    return cispi(phase + 2 * mod(offset * reading, r.size) / r.size) * size / sqrt(r.size * teeth)
end

"The chance of a reading, averaged over the offsets."
function probability(r::Register, reading::Integer)
    @within 0 <= reading <= r.size - 1
    few, longer = divrem(r.size, r.period)                 # so many offsets have one tooth more
    return (longer * comb(r, reading, few + 1)[1]^2 + (r.period - longer) * comb(r, reading, few)[1]^2) / r.size^2
end

"The chances of all the readings, from 0 on."
probabilities(r::Register) = [probability(r, c) for c in 0:r.size-1]

"The convergents `(p, q)` of the continued fraction of `reading/2^qubits` with `q < modulus`, in order."
function convergents(reading::Integer, qubits::Integer, modulus::Integer)
    @within 1 <= qubits <= MOST_QUBITS
    moduli(1, modulus)
    size = 2^Int(qubits)
    @within 0 <= reading <= size - 1
    found = Tuple{Int,Int}[]
    (p0, q0), (p1, q1), (a, b) = (0, 1), (1, 0), (Int(reading), size)
    while b != 0
        n, rest = divrem(a, b)
        (p0, q0), (p1, q1), (a, b) = (p1, q1), (n * p1 + p0, n * q1 + q0), (b, rest)
        q1 < modulus || break
        push!(found, (p1, q1))
    end
    return found
end

"The period that a reading points to, or 0 where it points to none."
function period(reading::Integer, qubits::Integer, base::Integer, modulus::Integer)
    moduli(base, modulus)
    for (_, q) in convergents(reading, qubits, modulus)
        powermod(base, q, modulus) == 1 && return q
    end
    return 0
end

"`[f, N/f]`, the smaller first, from `gcd(base^{period/2} ∓ 1, N)`; empty where there is nothing to be had."
function factors(base::Integer, period::Integer, modulus::Integer)
    moduli(base, modulus)
    @nonnegative period
    (period == 0 || isodd(period)) && return Int[]
    half = powermod(base, period ÷ 2, modulus)
    for v in (half - 1, half + 1)
        f = gcd(v, modulus)
        1 < f < modulus && return sort([f, modulus ÷ f])
    end
    return Int[]
end

"The chance that one run gives factors."
function chance(base::Integer, modulus::Integer, qubits::Integer = Shor.qubits(modulus))
    r = register(period = order(base, modulus), qubits = qubits)
    total = 0.0
    for reading in 0:r.size-1
        p = probability(r, reading)
        p > 1e-15 && !isempty(factors(base, period(reading, qubits, base, modulus), modulus)) && (total += p)
    end
    return total
end

end
