"Number states: counting quanta in one mode or several. States count from 0, and of several modes the last runs fastest."
module Fock

import LinearAlgebra: I, diagm
import ..QMKit: invalid, tame, floats, @within
import ..Matrix: state
import ..Spin: MOST, grow

const MODES = 8   # the most fermion modes, which make 256 states

"Symmetrised beat weight for distinct modes, given ⟨Na⟩, ⟨Nb⟩ and ⟨Na Nb⟩."
function beat_weight(mean_a, mean_b, joint)
    args = (mean_a, mean_b, joint)
    all(v -> v isa Real && !(v isa Bool) && isfinite(v) && v >= 0, args) || invalid("the number moments must be finite and non-negative")
    mean_a, mean_b, joint = floats(args...)
    (iszero(mean_a) || iszero(mean_b)) && !iszero(joint) && invalid("an empty mode requires a zero joint moment")
    # Halve small moments together to keep subnormals, large means apart to avoid overflow.
    weight = max(mean_a, mean_b, joint) < 1 ? (2 * joint + (mean_a + mean_b)) / 2 : joint + (mean_a / 2 + mean_b / 2)
    isfinite(weight) || invalid("the beat weight is outside the finite range")
    offset = oftype(weight, 0.25)
    return (; weight, intensity = weight + offset, offset)
end

at_least_one(n, name) = isinteger(n) && n >= 1 ? Int(n) : invalid("$name must be a positive whole number, got $n")

"The matrix of `a` on the states 0 to `size − 1`. Its adjoint adds a quantum."
lower(size) = (size = at_least_one(size, "size"); diagm(size, size, 1 => sqrt.(1.0:size-1)))

"`e^{−root²/2} rootⁿ/√n!` for n from 0, so many of them."
function amplitudes(root, count)
    now, power = one(float(root)), -root^2 / 2
    return map(1:count) do n
        out = now * exp(power / 2) * exp(power / 2)       # e^power may underflow where the product does not
        _, now, power = tame(zero(now), now * root / sqrt(n), power)
        out
    end
end

"The chance to count `n` quanta where there are `mean` on average, also for many."
function poisson(mean, n)
    mean >= 0 && isfinite(mean) || invalid("mean must not be negative, got $mean")
    isinteger(n) && n >= 0 || invalid("n must be a whole number from 0, got $n")
    return amplitudes(sqrt(mean), Int(n) + 1)[end]^2
end

"The amplitudes of a coherent state on the first `size` states, as they are, and the share `lost` beyond them: `(psi, lost)`."
function coherent(alpha, size)
    size, mean = at_least_one(size, "size"), abs2(alpha)
    isfinite(mean) || invalid("alpha must be finite, got $alpha")
    sizes = amplitudes(abs(alpha), size + 1)
    lost = zero(mean) * 1.0
    if mean < size                                        # term by term, so that a small share keeps its digits
        term, n = sizes[end]^2, size
        while term > eps(typeof(lost)) / 20 * lost
            lost, n = lost + term, n + 1
            term *= mean / n
        end
    else
        lost = max(1 - sum(abs2, sizes[1:size]), 0)
    end
    return (psi = sizes[1:size] .* cis.(angle(alpha) .* (0:size-1)), lost = lost)
end

"The lowering operator of each mode, on the states of all of them."
function modes(sizes)
    sizes = at_least_one.(vcat(sizes), "sizes")
    isempty(sizes) && invalid("sizes must name at least one mode")
    one(n) = Matrix{Float64}(I, n, n)
    return [kron(one(prod(sizes[1:j-1])), lower(sizes[j]), one(prod(sizes[j+1:end]))) for j in eachindex(sizes)]
end

"""
Two modes of so many states each after they have mixed, `e^{−iθ(a₁†a₂e^{iφ} + h.c.)}` with `φ = phase`: `(psi, lost)`, with `lost` the weight
that has gone to states beyond `sizes`. What is within them is exact.
"""
function beam_splitter(psi, sizes; theta, phase = 0)
    sizes = at_least_one.(vcat(sizes), "sizes")
    length(sizes) == 2 && sum(sizes) - 2 <= 2MOST || invalid("sizes must be those of two modes, for at most $(2MOST) quanta together, got $sizes")
    first, second = sizes
    psi = reshape(state(psi, "psi", first * second), second, first)
    s, c = sincos(theta)
    turn = cis.((phase + π / 2) .* (0:first+second))
    out, lost, d = zeros(eltype(psi .* turn[1]), second, first), 0.0, ones(typeof(c), 1, 1)
    # Two modes that hold `total` quanta are a spin total/2, with m half the difference, and the mixing turns it about an axis across z.
    for total in 0:first+second-2
        total > 0 && (d = grow(d, c, s))
        fits = max(0, total - first + 1):min(total, second - 1)      # the quanta in the second mode
        places = [CartesianIndex(n + 1, total - n + 1) for n in fits]
        all(iszero, psi[places]) && continue
        mixed = conj.(turn[1:total+1]) .* (d[:, fits.+1] * (turn[fits.+1] .* psi[places]))
        out[places] = mixed[fits.+1]
        lost += sum(abs2, mixed) - sum(abs2, mixed[fits.+1])
    end
    return (psi = vec(out), lost = max(lost, 0))
end

"The lowering operator of each fermion mode, with a minus for every fermion in a mode before it."
function fermions(modes)
    @within 1 <= modes <= MODES
    sign, one = [1.0 0; 0 -1], [1.0 0; 0 1]
    return [reduce(kron, [k < j ? sign : k == j ? lower(2) : one for k in 1:modes]) for j in 1:modes]
end

end
