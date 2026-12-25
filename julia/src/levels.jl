"A few levels whose matrix changes, in time or along any other line."
module Levels

import LinearAlgebra: I, diag, dot, norm
import ..QMKit: invalid, @positive
import ..Lindblad: REACH, series
import ..Matrix: eigh, hermitian, state

const ERROR = 1e-10         # how far a step may be off
const CLOSE = 1e-9          # levels closer than this share of the largest one count as equal
const CLEAR = 0.75          # a state goes on in the one that holds at least this share of it
const NODE = sqrt(0.15)     # the outer two of Gauss's three places, from the middle of a step

"`−i[a, b]`, Hermitian if both are."
swap(a, b) = (c = a * b; -im * (c - c'))

"The Hermitian `O` for which `e^{−iO}` is the step, to sixth order in `d` and to fourth (Magnus; Blanes, Casas, Oteo and Ros 2009)."
function magnus(first, middle, last, d)
    a, b, c = d * middle, sqrt(15) * d / 3 * (last - first), 10d / 3 * (last - 2middle + first)
    ab = swap(a, b)
    mean = a + c / 12
    return mean + swap(-20a - c + ab, b - swap(a, 2c + ab) / 60) / 240, mean - ab / 12
end

"`e^{−iO}ψ` as a power series, summed until its terms no longer count."
function turned(O, psi)
    middle = sum(extrema(real(diag(O)))) / 2
    G = -im * (O - middle * I)
    parts = max(1, ceil(Int, maximum(sum(abs, G; dims = 2)) / REACH))
    for _ in 1:parts
        psi = series(v -> G * v, psi, 1 / parts)[2]
    end
    return psi * cis(-middle)
end

"""
    evolve(H, psi, times; hbar = 1, start = 0, step = nothing)

The state at each of the times, from `psi` at `start`, for a function `H(t)` that gives a small matrix. Every step is one exponential, so the
norm stays. The steps choose their own length, at most `step`: a hundredth of the whole unless you say otherwise.
"""
function evolve(H, psi, times; hbar = 1, start = 0, step = nothing)
    @positive hbar
    isnothing(step) || @positive step
    all(isfinite, times) && isfinite(start) && issorted([start; times]) || invalid("times must run from the start on and never go back")
    psi = complex(float(state(psi)))
    from, size = start, norm(psi)
    span = float(isempty(times) ? zero(start) : last(times) - start)
    isnothing(step) || span + step != span || invalid("step is too short to count beside the time from the start to the last of the times")
    most = d = isnothing(step) ? span / 100 : float(step)
    return map(times) do time
        # The way to each time counts from the one before, because a short step added to a large time would be rounded, or lost.
        until = float(time - from)
        now = zero(until)
        while now < until
            h = min(d, until - now)
            here = (hermitian(H(from + (now + h * s)), "H", length(psi)) for s in (0.5 - NODE, 0.5, 0.5 + NODE))
            fine, rough = magnus(here..., h / hbar)
            error = norm((fine - rough) * psi) / size
            isfinite(error) || invalid("H is too large")
            change = error > 0 ? clamp(0.9 * (ERROR / error)^0.2, 0.2, 4) : 4.0
            if error > ERROR && h > 1e-13 * span
                d = h * change
                continue
            end
            psi = turned(fine, psi)
            cut = h == until - now
            now = cut ? until : now + h
            # A step cut short by the time asked for says nothing about the next, unless it was too long already.
            (!cut || change < 1) && (d = min(most, h * change))
        end
        from = time
        psi
    end
end

widest(lists...) = maximum(l -> maximum(abs, l), lists)

"""
The levels at a new place, each put where the state goes on that it holds most of, and whether nothing is left in doubt: that no two have
changed places since `old`, and each is clearly the same. Equal ones, no further apart than `close`, are mixed until they fit.
"""
function line_up(old, new, close)
    n = length(new.values)
    groups = [[1]]
    for k in 2:n
        new.values[k] - new.values[k-1] <= close ? push!(groups[end], k) : push!(groups, [k])
    end
    shares = [sum(abs2(dot(new.vectors[:, k], old.vectors[:, line])) for k in group) for group in groups, line in 1:n]
    takes, clear = [Int[] for _ in groups], 1.0
    for _ in 1:n
        share, at = findmax(shares)
        clear = min(clear, share)
        push!(takes[at[1]], at[2])
        shares[:, at[2]] .= -1
        length(takes[at[1]]) == length(groups[at[1]]) && (shares[at[1], :] .= -1)
    end
    values, vectors = similar(new.values), zeros(ComplexF64, n, n)
    for (group, lines) in zip(groups, takes), (i, line) in enumerate(sort!(lines))
        values[line] = new.values[group[i]]
        part = new.vectors[:, group]
        v = part * (part' * old.vectors[:, line])
        for other in lines[1:i-1]
            v -= vectors[:, other] * dot(vectors[:, other], v)
        end
        vectors[:, line] = v / norm(v)
    end
    in_order = all(Iterators.product(1:n, 1:n)) do (i, j)
        x, y = old.values[i] - old.values[j], values[i] - values[j]
        x * y >= 0 || abs(x) <= close || abs(y) <= close
    end
    return (; values, vectors), clear >= CLEAR && in_order
end

"""
    follow(H, values)

The levels and states of `H(v)` at each of the values: `(values, vectors)`, a vector of levels and a matrix of states for each. A level keeps
its place in the list, and its state its phase, from one value to the next. Two of them cross only where they meet.
"""
function follow(H, values)
    !isempty(values) && all(isfinite, values) || invalid("values must be finite numbers, one at least")
    at(v) = eigh(H(v))
    function go(a, here, b, there, close)
        ahead = [(b, there)]    # the places still ahead, the nearest last
        while !isempty(ahead)
            to, then = ahead[end]
            next, sure = line_up(here, then, close)
            middle = (a + to) / 2
            # H may jump, and only numbers with none between them end the search then: a thousand halvings.
            if sure || !(min(a, to) < middle < max(a, to))
                a, here = to, next
                pop!(ahead)
            else    # two of them may have met on the way, or only come near each other: look closer
                push!(ahead, (middle, at(middle)))
            end
        end
        return here
    end
    places = float.(collect(values))
    here = at(places[1])
    here = (values = here.values, vectors = complex(here.vectors))
    close = CLOSE * widest(here.values)
    if length(places) > 1 && any(<=(close), diff(here.values))    # equal at the start: what they are just after tells them apart
        here = line_up(at(places[1] + 1e-4 * (places[2] - places[1])), here, close)[1]
    end
    out = [here]
    for (a, b) in zip(places, places[2:end])
        there = at(b)
        push!(out, go(a, out[end], b, there, CLOSE * widest(out[end].values, there.values)))
    end
    return (values = [o.values for o in out], vectors = [o.vectors for o in out])
end

end
