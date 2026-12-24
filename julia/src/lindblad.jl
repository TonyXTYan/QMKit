"Small systems that lose, gain or dephase: the master equation, and single runs of it. The rates stand inside the jumps."
module Lindblad

import LinearAlgebra: Diagonal, I, diag, kron, logabsdet, lu, norm
import ..QMKit: Model, invalid, step, @positive
import ..Matrix: hermitian, square, state

const REACH = 3       # the largest norm of a step's exponent: far enough to be quick, short enough that no digits cancel
const SLOW = 1e-10    # the rate, over the fastest, that tells what stays from what goes
const LESS = 1 // 20, 1 // 200, 1 // 2000    # three smaller ε, a tenth of each other, to count the steady states by, as shares of the first

"`dρ/dt = Gρ + ρG† + Σ LρL†`, with `G = −iH/ħ − ½ΣL†L`."
struct Generator{M,T}
    G::M
    jumps::Vector{M}
    size::T
    shift::T          # the middle of H over ħ, which is taken out: it changes no density matrix, and this shortens the series
end
function Generator(H, jumps, hbar)
    @positive hbar
    H = hermitian(H, "H")
    n = size(H, 1)
    foreach(L -> square(L, "each jump", n), jumps)
    loss = sum((L' * L for L in jumps); init = zero(complex(H)))
    middle = sum(extrema(real(diag(H)))) / 2
    H = H - middle * I
    widest(A) = maximum(sum(abs, A; dims = 2))
    size_ = widest(H) / hbar + widest(loss) / 2
    isfinite(size_) || invalid("H and the jumps are too large")
    G = Base.Matrix(-im * H / hbar - loss / 2)
    return Generator(G, typeof(G)[L for L in jumps], promote(size_, middle / hbar)...)
end
(gen::Generator)(rho) = sum((L * rho * L' for L in gen.jumps); init = gen.G * rho + rho * gen.G')

"The terms `(t·act)^k v / k!` until they no longer count."
function series(act, v, t)
    terms, total, most, small = [v], copy(v), 0.0, 0
    while small < 2                                       # one term may vanish and the next not
        push!(terms, act(terms[end]) .* (t / length(terms)))
        total .+= terms[end]
        most = max(most, maximum(abs, total))
        small = maximum(abs, terms[end]) <= eps(typeof(most)) / 20 * most ? small + 1 : 0
    end
    return terms, total
end
function flow(gen, rho, t)
    steps = ceil(Int, 2 * gen.size * t / REACH)
    for _ in 1:steps
        rho = series(gen, rho, t / steps)[2]
    end
    return rho
end

"The density matrix that a run starts from, given as one or as a state."
start(rho::AbstractVector, gen) = (psi = complex(float(state(rho, "rho", size(gen.G, 1)))); psi * psi')
start(rho, gen) = complex(float(square(rho, "rho", size(gen.G, 1))))

in_order(times) = all(isfinite, times) && issorted(times) && all(>=(0), times) ? times : invalid("times must run from 0 on and never go back")

"ρ at each of the times, from `rho` at 0, which may also be a state."
function evolve(H, jumps, rho, times; hbar = 1)
    gen = Generator(H, jumps, hbar)
    rho, now = start(rho, gen), zero(eltype(times))
    return map(in_order(times)) do t
        rho, now = flow(gen, rho, t - now), t
        copy(rho)
    end
end

struct Stepper{G,T} <: Model
    gen::G
    dt::T
end
"Steps of a fixed length for `qm.step(stepper, rho, steps)`."
stepper(H, jumps, dt; hbar = 1) = (@positive dt; Stepper(Generator(H, jumps, hbar), dt))
function step(s::Stepper, rho, steps::Integer = 1)
    steps >= 0 || invalid("steps must not be negative, got $steps")
    return copy(flow(s.gen, start(rho, s.gen), s.dt * steps))
end

"""
The density matrix that no longer changes. `ε(ε − 𝓛)⁻¹ρ` is the mean of `ρ(t)` over a very long time. It is taken of two starts, which must
come to the same. Two starts can be alike in just what a system keeps, so the steady states are counted too: each makes `det(ε − 𝓛)` smaller in
step with `ε`. What fades, at a rate `λ`, adds `ln(λ + ε)` to `ln det`, which is nearly straight in `ε`. Three `ε` a tenth of each other take that
out, however many slow rates there are.
"""
function steady(H, jumps; hbar = 1)
    gen = Generator(H, jumps, hbar)
    n = size(gen.G, 1)
    n == 1 && return ones(eltype(gen.G), 1, 1)
    refuse() = invalid("there is more than one steady state")
    gen.size == 0 && refuse()
    one = Base.Matrix{eltype(gen.G)}(I, n, n)
    L = sum((kron(conj(J), J) for J in gen.jumps); init = kron(one, gen.G) + kron(conj(gen.G), one))
    # A Hermitian ρ is the real matrix Re ρ + Im ρ, which halves the work.
    flipped = L[:, vec(permutedims(reshape(1:n^2, n, n)))]
    act = real(L + flipped) + imag(L + flipped) + real(im * (L - flipped)) + imag(im * (L - flipped))
    epsilon = 2 * SLOW * gen.size
    back = lu(epsilon * I - act / 2)
    # A mixture with shares √1, √2, …, and a pure state with even shares and uneven phases. No set of the n states but all of them has the same
    # chance in both: the largest prime p up to n is over n/2, so √p comes in once and nothing cancels it.
    wave = cis.((0:n-1) .^ 2)
    x = [vec(Base.Matrix(Diagonal(sqrt.(1:n)))) vec(real(wave * wave') + imag(wave * wave'))]
    apart = Inf
    for _ in 1:20
        x = back \ x
        x ./= sum(x[1:n+1:end, :]; dims = 1)
        apart = maximum(abs, x[:, 1] - x[:, 2])
        apart < 1e-13 && break
    end
    apart < 1e-9 || refuse()
    p, q, r = (first(logabsdet(lu(share * epsilon * I - act / 2))) for share in LESS)
    (10 * (q - r) - (p - q)) / (9 * log(10)) < 1.9 || refuse()
    x = reshape(x[:, 1], n, n)
    return (x + x') / 2 + im * (x - x') / 2
end

function drawn(random)
    v = random()
    return 0 <= v < 1 ? v : invalid("random must give numbers from 0 up to but not 1, got $v")
end

"""
A single run from `psi`: `(states, clicks)`, with a state for each of the times and `(t, jump)` for each click, the jumps counted from 1.
`random` is asked when the next click comes, then which jump it is, and so on in turn: `rand` will do.
"""
function trajectory(H, jumps, psi, times, random; hbar = 1)
    gen = Generator(H, jumps, hbar)
    psi = complex(float(state(psi, "psi", size(gen.G, 1))))
    psi, now = psi / norm(psi), 0.0
    clicks = @NamedTuple{t::Float64, jump::Int}[]
    least = drawn(random)                                 # the next click comes when the chance that there was none falls to this
    states = map(in_order(times)) do t
        while now < t
            span = gen.size > 0 ? min(t - now, REACH / gen.size) : t - now
            terms = series(v -> gen.G * v, psi, span)[1]
            at(s) = evalpoly(s, terms)
            there(s) = sum(abs2, at(s))
            if there(1.0) <= least
                lo, hi = 0.0, 1.0
                while lo < (lo + hi) / 2 < hi
                    there((lo + hi) / 2) > least ? (lo = (lo + hi) / 2) : (hi = (lo + hi) / 2)
                end
                after = [L * at(hi) for L in gen.jumps]
                sums = cumsum(sum.(abs2, after))
                if !isempty(sums) && sums[end] > 0        # or it was round-off that made the norm fall
                    which = something(findfirst(>(drawn(random) * sums[end]), sums), 1)
                    psi, now = after[which] / norm(after[which]), now + hi * span
                    push!(clicks, (t = now, jump = which))
                    least = drawn(random)
                    continue
                end
            end
            psi, now = at(1.0), span == t - now ? float(t) : now + span
            iszero(least) && (psi /= norm(psi))           # then no click ever comes, and the norm would fall until nothing is left of it
        end
        psi / norm(psi) * cis(-gen.shift * t)
    end
    return (; states, clicks)
end

end
