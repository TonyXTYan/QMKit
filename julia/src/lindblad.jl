"Small systems that lose, gain or dephase: the master equation, and single runs of it. The rates stand inside the jumps."
module Lindblad

import LinearAlgebra: Diagonal, I, diag, kron, logabsdet, lu, norm
import ..QMKit: Model, follow, invalid, step, @positive
import ..Matrix: hermitian, square, state

const REACH = 3       # the largest norm of a step's exponent: far enough to be quick, short enough that no digits cancel
const SLOW = 1e-10    # the rate, over the fastest, that tells what stays from what goes
const LESS = 1 // 20, 1 // 200, 1 // 2000    # three smaller ε, a tenth of each other, to count the steady states by, as shares of the first

"The largest sum of a row's sizes, a bound on the norm."
widest(A) = maximum(sum(abs, A; dims = 2))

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
"`e^(t·act)` on `v`, in steps short enough for the series. `size` is a bound on the norm of `act`."
function along(act, size, v, t)
    steps = ceil(Int, size * abs(t) / REACH)
    for _ in 1:steps
        v = series(act, v, t / steps)[2]
    end
    return v
end
flow(gen, rho, t) = along(gen, 2 * gen.size, rho, t)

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

"""
`dρ = 𝓛ρ dt + Σ√η (Lρ + ρL† − ⟨L + L†⟩ρ) dW`, with the record `√η⟨L + L†⟩ + dW/dt` averaged over each step.

Without the last term it is linear in ρ: `dρ = 𝓛ρ dt + Σ 𝓑ρ dY` with `𝓑ρ = √η(Lρ + ρL†)`. For one step that gives `e^(D dt/2) e^(𝓑Y) e^(D dt/2)`
with `D = 𝓛 − ½Σ𝓑²`, and each of the three keeps a density matrix positive and a pure state pure where nothing is missed.
"""
struct Monitor{M,T,C} <: Model
    dt::T
    G::M
    size::T
    efficiency::Vector{Float64}
    apart::Vector{Float64}     # what the middles of the jumps add to the record
    kicks::Vector{M}           # √η L
    missed::Vector{M}
    drives::Vector{M}          # −iF/ħ
    seen::Vector{M}
    mean::Vector{M}            # with `push`, the record of a step on average
    push::Base.Matrix{M}       # one row for each jump and one column for each drive
    joint::Base.Matrix{M}      # how the records of two jumps vary together, beside the noise
    turn::C
end
"""
A system that is watched all the time, for `qm.step(monitor, rho, noise, drive)` and `qm.follow(monitor, rho, record, drive)`. `efficiency` is
the share of each jump that the detectors see, and `drives` are the matrices whose strengths can be set anew at each step.
"""
function monitor(H, jumps, dt; efficiency = 1, drives = (), hbar = 1)
    @positive dt
    gen = Generator(H, jumps, hbar)
    n = size(gen.G, 1)
    # The middle c = tr L/n of a jump tells nothing: L − c with iħ(c*L − cL†)/2 more in H moves the same states, and adds 2√η Re c to the record.
    # So it is taken out first, or the likelihoods would cancel only after the digits are gone.
    middles = [sum(diag(L)) / n for L in gen.jumps]
    bare = [L - c * I for (L, c) in zip(gen.jumps, middles)]
    gen = Generator(sum((im * hbar / 2 * (conj(c) * L - c * L') for (L, c) in zip(bare, middles)); init = complex(float(H))), bare, hbar)
    M = typeof(gen.G)
    eta = efficiency isa Number ? fill(Float64(efficiency), length(gen.jumps)) : listed(efficiency, "efficiency", length(gen.jumps))
    all(e -> 0 <= e <= 1, eta) || invalid("efficiency must lie in [0, 1], got $efficiency")
    kicks = M[sqrt(e) * L for (e, L) in zip(eta, gen.jumps)]
    squares = M[K * K for K in kicks]
    drives = M[-im * hermitian(F, "each drive", n) / hbar for F in drives]
    seen = M[K + K' for K in kicks]
    back(c) = sum((L' * c * L for L in gen.jumps); init = gen.G' * c + c * gen.G)
    joint(c, K, d, J) = (c * K + K' * c + d * J + J' * d) / 2
    size_ = gen.size + sum(widest, squares; init = 0.0) / 2
    return Monitor(promote(dt, size_)[1], gen.G - sum(squares; init = zero(gen.G)) / 2, promote(dt, size_)[2], eta, [2sqrt(e) * real(c) for (e, c) in zip(eta, middles)], kicks,
                   M[sqrt(1 - e) * L for (e, L) in zip(eta, gen.jumps) if e < 1], drives, seen, M[c + dt / 2 * back(c) for c in seen],
                   M[dt / 2 * (c * F - F * c) for c in seen, F in drives],
                   M[joint(seen[j], kicks[k], seen[k], kicks[j]) for j in eachindex(kicks), k in eachindex(kicks)], cis(-gen.shift * dt))
end

"`size` real numbers, or `nothing` for zeros."
listed(::Nothing, name, size) = zeros(size)
function listed(v, name, size)
    v isa Number && (v = [v])
    length(v) == size || invalid("$name must hold $size numbers, got $(length(v))")
    all(isfinite, v) || invalid("$name must hold finite numbers")
    return collect(Float64, v)
end

"A state stays one where all is seen."
function begin_with(w::Monitor, rho::AbstractVector)
    psi = complex(float(state(rho, "rho", size(w.G, 1))))
    psi = psi / norm(psi)
    return isempty(w.missed) ? psi : psi * psi'
end
function begin_with(w::Monitor, rho)
    rho = complex(float(square(rho, "rho", size(w.G, 1))))
    total = real(sum(diag(rho)))
    total > 0 || invalid("rho must have a positive trace")
    return rho / total
end
act(A, v::AbstractVector, missed) = A * v
act(A, rho, missed) = sum((L * rho * L' for L in missed); init = A * rho + rho * A')
total(psi::AbstractVector) = norm(psi)
total(rho) = real(sum(diag(rho)))

whole(rho, problem) = (all_ = total(rho); 0 < all_ < Inf || invalid(problem); rho / all_)
"`e^(t·act)` on a state, made whole after every short piece: the state may stay near 1 where its likelihood leaves the range of numbers."
function whole_along(act, size, v, t)
    steps = size * abs(t) / REACH
    steps <= 1e6 || invalid("the step is too long for what is measured or driven")
    steps = ceil(Int, steps)
    for _ in 1:steps
        v = whole(series(act, v, t / steps)[2], "this record cannot come from this state")
    end
    return v
end

function after(w::Monitor, rho, record, drive)
    G = sum((u * F for (u, F) in zip(drive, w.drives)); init = w.G)
    size_ = w.size + sum((abs(u) * widest(F) for (u, F) in zip(drive, w.drives)); init = 0.0)
    half(v) = whole_along(v -> act(G, v, w.missed), 2 * size_, v, w.dt / 2)
    rho = half(rho)
    on = findall(>(0), w.efficiency)
    there = [(k, record[k] * w.dt / 2) for k in on[1:max(end - 1, 0)]]    # there and back, so that the order of the jumps makes no first-order difference
    for (k, y) in [there; [(k, record[k] * w.dt) for k in last(on, 1)]; reverse(there)]
        rho = whole_along(v -> act(w.kicks[k], v, ()), 2 * widest(w.kicks[k]), rho, y)
    end
    rho = half(rho)
    return rho isa AbstractVector ? rho * w.turn : rho
end

"The state after a step in which the detectors gave this record: one number for each jump."
follow(w::Monitor, rho, record, drive = nothing) =
    after(w, begin_with(w, rho), listed(record, "record", length(w.kicks)) .- w.apart, listed(drive, "drive", length(w.drives)))

"`(state, record)` after a step, where `noise` has a normal number for each jump, such as `randn`'s."
function step(w::Monitor, rho, noise, drive = nothing)
    noise, drive = listed(noise, "noise", length(w.kicks)), listed(drive, "drive", length(w.drives))
    rho = begin_with(w, rho)
    of(A) = rho isa AbstractVector ? real(rho' * A * rho) : real(sum(rho .* transpose(A)))
    now, jumps = map(of, w.seen), eachindex(w.kicks)
    on = w.efficiency .> 0
    record = map(jumps) do j
        on[j] || return 0.0
        more = sum(((of(w.joint[j, k]) - now[j] * now[k]) * noise[k] for k in jumps if on[k]); init = 0.0)
        of(w.mean[j]) + sum((u * of(w.push[j, k]) for (k, u) in enumerate(drive)); init = 0.0) + (noise[j] + w.dt / 2 * more) / sqrt(w.dt)
    end
    return (; state = after(w, rho, record, drive), record = record .+ w.apart)
end

end
