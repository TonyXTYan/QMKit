"A flat quantum fluid: its energies by scale, its vortices, the flow of energy between scales, and a loop that acts on its sound."
module Fluid

import ..QMKit: QMKit, Grid2D, Model, both, energy, fastest_fading, fits, flux, floats, frequency, imprint, invalid, look, motion, settle, spectra, spectra_at, vortices, wavenumbers, @nonnegative, @positive
import ..QMKit: bisect, bogoliubov, scaled_product
import AbstractFFTs: fft, ifft

const CORE = 1 / 0.8249^2     # n = r²/(r² + CORE·ξ²) has the right slope in the middle of a vortex (Bradley and Anderson, PRX 2, 041001)
const THIN = 1e-3             # the least density, as a share of the usual one, that a smooth flow is worked out with

"""
    flat(; a, omega, m = 1, hbar = 1)

What a gas with the scattering length `a` becomes that a trap with the angular frequency `omega` squeezes flat: `thickness`, `√(ħ/mω)`, `strength`,
`√(8π)·a/thickness`, and `g`, that times `ħ²/m`.
"""
function flat(; a, omega, m = 1, hbar = 1)
    @positive a omega m hbar
    a, omega, m, hbar = floats(a, omega, m, hbar)
    thickness = sqrt(hbar / (m * omega))
    strength = sqrt(8 * oftype(a, π)) * a / thickness
    return (thickness = thickness, strength = strength, g = strength * hbar^2 / m)
end

"""
    vortex_pair(; x1, y1, x2, y2, circulation, t)

Two equal signed circulations in the open plane. Positive circulation turns anticlockwise.
"""
function vortex_pair(; x1, y1, x2, y2, circulation, t)
    args = (x1, y1, x2, y2, circulation, t)
    all(x -> x isa Real && !(x isa Bool) && isfinite(x), args) || invalid("a vortex pair needs six finite real numbers")
    x1, y1, x2, y2, circulation, t = floats(args...)
    dx, dy = x1 - x2, y1 - y2
    distance = hypot(dx, dy)
    0 < distance < Inf || invalid("the vortex separation must be finite and positive")
    unit = oftype(distance, π)
    omega = scaled_product((circulation,), (unit, distance, distance))
    scale = (2 * unit, distance, distance)
    half = scaled_product((circulation, t), scale)
    all(isfinite, (omega, half)) || invalid("the vortex rate or turn is too large")
    s, c = sincos(half)
    # Form the chord before rounding a subnormal half-angle.
    tiny = half isa Base.IEEEFloat && abs(half) < floatmin(typeof(half))
    chord(z) = tiny ? scaled_product((circulation, t, z), scale) : s * z
    u, v = chord(dx), chord(dy)
    x, y = -s * u - c * v, c * u - s * v
    x1, y1, x2, y2 = x1 + x, y1 + y, x2 - x, y2 - y
    all(isfinite, (x1, y1, x2, y2)) || invalid("a vortex position is outside the finite range")
    return (; x1, y1, x2, y2, distance, omega)
end

"""
    damped_mode(; omega, rate, q, p, dt, steps)

One linear sound mode with q′ = ωp and p′ = −ωq − 2Γp. Return `q`, `p` and the energy `loss` summed at the midpoints.
"""
function damped_mode(; omega, rate, q, p, dt, steps)
    all(x -> x isa Real && !(x isa Bool) && isfinite(x), (omega, rate, q, p, dt, steps)) || invalid("a damped mode needs six finite real numbers")
    @positive dt
    @nonnegative omega rate
    isinteger(steps) && 0 <= steps <= 1_000_000 || invalid("steps must be a whole number from 0 to 1000000")
    omega, rate, q, p, dt = floats(omega, rate, q, p, dt)
    all(isfinite, (omega, rate, q, p, dt)) || invalid("a damped mode needs finite inputs")
    turn, drag = omega * dt, rate * dt
    a, twice = turn / 2, 2 * drag
    d = 1 + drag + a * a
    isfinite(d) && isfinite(twice) || invalid("dt is too large for this mode")
    loss = zero(d)
    for _ in 1:Int(steps)
        mid = (p - a * q) / d
        q += turn * mid
        p = 2 * mid - p
        loss += twice * mid * mid
    end
    all(isfinite, (q, p, loss)) || invalid("the mode or its loss is too large")
    return (; q, p, loss)
end

middle(g) = first(g.x) + g.length / 2

"A box with a flat bottom, `side` wide around the middle of the grid, and walls that climb to `height` over about `edge`."
function box(grid::Grid2D, side::Real, height::Real; edge::Real = 1)
    @positive side edge
    far(x, y) = max(abs(x - middle(grid.gx)), abs(y - middle(grid.gy))) - side / 2
    return height / 2 .* (1 .+ tanh.(far.(grid.x, transpose(grid.y)) ./ edge))
end

"The share of vortices whose nearest neighbour turns the same way: ½ for signs drawn by lot, less for pairs and more for groups."
function likeness(vortices)
    length(vortices) < 2 && return 0.5
    same = count(eachindex(vortices)) do i
        v = vortices[i]
        near = argmin(j -> j == i ? Inf : (vortices[j].x - v.x)^2 + (vortices[j].y - v.y)^2, eachindex(vortices))
        vortices[near].sign == v.sign
    end
    return same / length(vortices)
end

"""
    next_gap(short, long, prefer_long)

Use a two-unit gap if preferred and available, or if only long gaps remain.
Return the gap and the remaining counts. A gap of zero ends the block.
"""
function next_gap(short, long, prefer_long)
    all(n -> n isa Integer && !(n isa Bool) && 0 <= n <= typemax(UInt32), (short, long)) ||
        invalid("gap counts must be unsigned 32-bit integers")
    prefer_long isa Bool || invalid("prefer_long must be a boolean")
    short, long = Int64(short), Int64(long)
    if long > 0 && (prefer_long || short == 0)
        return (gap = 2, short = short, long = long - 1)
    end
    short > 0 && return (gap = 1, short = short - 1, long = long)
    return (gap = 0, short = 0, long = 0)
end

"""
    link(before, after, reach; period = nothing)

Link vortices of the same sign within reach when each is the other's only candidate. Give both lengths for a periodic grid.
The links have indices i, j from 1 and displacements dx, dy. The counts before and after include every candidate.
"""
link(before, after, reach::Real; period = nothing) = match_vortices(before, after, reach, period, false)

"""
    nearest(before, after, reach; period = nothing)

As in [`link`](@ref), but keep a pair when each is the other's unique nearest candidate.
A tie for the shortest distance at either end leaves the pair unlinked. The counts still include every candidate.
"""
nearest(before, after, reach::Real; period = nothing) = match_vortices(before, after, reach, period, true)

mutable struct VortexChoice
    count::Int
    best::Tuple{Int, Real}
    link::Union{NamedTuple, Nothing}
end

function match_vortices(before, after, reach, period, by_distance)
    0 < reach < Inf || invalid("reach must be finite and positive")
    if !isnothing(period)
        length(period) == 2 && all(l -> 2 * float(reach) < l < Inf, period) || invalid("period needs two finite lengths above twice the reach")
    end
    for v in Iterators.flatten((before, after))
        isfinite(v.x) && isfinite(v.y) && v.sign in (-1, 1) || invalid("each vortex needs finite coordinates and sign 1 or -1")
    end
    function step(d, axis)
        isnothing(period) && return d
        l = period[axis]
        r = rem(d, l)
        return abs(r) > l / 2 ? r - sign(r) * l : r
    end
    choices(frame) = [VortexChoice(0, (2, Inf), nothing) for _ in 1:length(frame)]
    left, right = choices(before), choices(after)
    for (i, a) in enumerate(before), (j, b) in enumerate(after)
        a.sign == b.sign || continue
        dx, dy = step(float(b.x) - a.x, 1), step(float(b.y) - a.y, 2)
        # Use one binary scale per extreme range, keeping equal grid distances tied.
        square = dx * dx + dy * dy
        band = square < floatmin(Float64) ? -1 : isinf(square) ? 1 : 0
        scale = band == 0 ? 1.0 : band < 0 ? 2.0^600 : 2.0^-600
        if band != 0
            x, y = dx * scale, dy * scale
            square = x * x + y * y
        end
        if sqrt(square) / scale <= reach
            # For the sole-candidate rule all choices tie.
            score = by_distance ? (band, square) : (0, 0)
            for side in (left[i], right[j])
                side.count += 1
                if score < side.best
                    side.best = score
                    side.link = (; i, j, dx, dy)
                elseif score == side.best
                    side.link = nothing
                end
            end
        end
    end
    links = NamedTuple[a.link for a in left if !isnothing(a.link) && right[a.link.j].link == a.link]
    return (; links, before = [a.count for a in left], after = [b.count for b in right])
end

# Number the eight corners from one, with x changing fastest, then y, then time.
# Seen from outside the cell each of these loops goes anticlockwise.
const FACES = ((1, 5, 7, 3), (2, 4, 8, 6), (1, 2, 6, 5), (3, 7, 8, 4), (1, 3, 4, 2), (5, 6, 8, 7))
const NORMALS = ((-1, 0, 0), (1, 0, 0), (0, -1, 0), (0, 1, 0), (0, 0, -1), (0, 0, 1))

# The raw phase differences around each face cancel. Count just the turns added to wrap them.
function crossings(phase)
    inward = outward = 0
    for (i, face) in enumerate(FACES)
        winding = 0
        previous = phase[last(face)]
        for vertex in face
            d = phase[vertex] - previous
            abs(abs(d) - π) <= 1e-12 && return nothing
            winding += (d < -π) - (d > π)
            previous = phase[vertex]
        end
        if winding == -1 && inward == 0
            inward = i
        elseif winding == 1 && outward == 0
            outward = i
        elseif winding != 0
            return nothing  # several possible continuations
        end
    end
    return inward, outward
end

"""
    worldlines(phases, shape; periodic = false)

Trace signed vortex lines across pictures of a plane. Supply a flat list of phases in radians
from −π to π, with x changing fastest, then y, then time, and the three sample counts in that
order. Use NaN where the phase is unknown. The periodic option wraps both spatial axes only.

Return oriented paths through face centres and the lower corners of ambiguous and masked cells.
All coordinates are in grid steps from zero. A positive vortex travels towards increasing time.
A missing link can reflect sampling alone. Two pictures cannot reveal events between them.
"""
function worldlines(phases, shape; periodic = false)
    periodic isa Bool || invalid("periodic must be true or false")
    shape isa Union{Tuple,AbstractVector} && length(shape) == 3 && all(n -> n isa Integer && n >= 2, shape) ||
        invalid("shape needs three integer sample counts of at least two")
    phases isa Union{Tuple,AbstractVector} && prod(big, shape) == length(phases) ||
        invalid("give one phase per vertex in a flat list")
    nx, ny, nt = Int.(shape)
    periodic && min(nx, ny) < 3 && invalid("a periodic plane needs at least three samples per axis")
    all(p -> p isa Real && (isnan(p) || -π <= p <= π), phases) ||
        invalid("each phase must be in [−π, π] or NaN")
    values = phases isa Vector{Float64} ? phases : Float64.(phases)
    ambiguous, masked = NTuple{3,Int}[], NTuple{3,Int}[]
    point = NTuple{3,Float64}
    next, incoming, order = Dict{point,point}(), Set{point}(), point[]
    # Shared face centres have exact integer or half-integer coordinates.
    function centre(x, y, t, i)
        a, b, c = NORMALS[i]
        u, v = x + (1 + a) / 2, y + (1 + b) / 2
        return (periodic && u == nx ? 0.0 : u, periodic && v == ny ? 0.0 : v, t + (1 + c) / 2)
    end
    for t in 0:nt-2, y in 0:(periodic ? ny-1 : ny-2), x in 0:(periodic ? nx-1 : nx-2)
        base = 1 + x + nx * (y + ny * t)
        dx, dy, dt = x == nx - 1 ? 1 - nx : 1, y == ny - 1 ? nx * (1 - ny) : nx, nx * ny
        offsets = (0, dx, dy, dx+dy, dt, dx+dt, dy+dt, dx+dy+dt)
        phase = map(d -> values[base+d], offsets)
        if any(isnan, phase)
            push!(masked, (x, y, t))
            continue
        end
        faces = crossings(phase)
        if isnothing(faces)
            push!(ambiguous, (x, y, t))
        elseif first(faces) != 0
            a, b = map(i -> centre(x, y, t, i), faces)
            next[a] = b
            push!(incoming, b)
            push!(order, a)
        end
    end
    # Visit open paths first. Every remaining segment belongs to a closed loop.
    paths = Vector{point}[]
    for closed in (false, true), start in order
        !closed && start in incoming && continue
        haskey(next, start) || continue
        path = [start]
        while haskey(next, last(path))
            push!(path, pop!(next, last(path)))
        end
        push!(paths, path)
    end
    return (; paths, ambiguous, masked)
end

struct Gas{G<:Grid2D,T,A} <: Model
    grid::G
    g::T
    density::T
    m::T
    hbar::T
    mu::T
    healing::T
    speed::T
    longest_step::T
    k::NTuple{2,A}
    slope::NTuple{2,A}
    k2::A
end
Base.show(io::IO, gas::Gas) = print(io, "gas(g = ", gas.g, ", density = ", gas.density, ") on ", gas.grid)

"""
    gas(grid; g = 1, density = 1, m = 1, hbar = 1)

A flat quantum fluid whose usual density is `density`, with the push `g|ψ|²` of its atoms on each other. It has `mu`, `healing`, `speed` (of sound) and
`longest_step`, the longest step in time that leaves the fluid at rest in peace. What it does: `qm.frequency`, `qm.bogoliubov`, `qm.fastest_fading`, `qm.energy`, `qm.motion`, `qm.spectra`, `qm.spectra_at`, `qm.vortices`,
`qm.flux`, `qm.imprint`, `qm.settle` and `qm.Fluid.loop`.
"""
function gas(grid::Grid2D; g = 1, density = 1, m = 1, hbar = 1)
    @positive g density m hbar
    all(n -> n >= 4 && ispow2(n), size(grid)) || invalid("Fluid needs a power of two from 4 along each axis, got $(size(grid))")
    _, g, density, m, hbar = floats(grid.dx, g, density, m, hbar)
    kx, ky = wavenumbers(grid.gx), wavenumbers(grid.gy)
    # A slope of the one wave that is its own opposite has no direction.
    still(k) = [j == length(k) ÷ 2 + 1 ? zero(v) : v for (j, v) in enumerate(k)]
    wide(x, y) = (x .* one.(transpose(y)), one.(x) .* transpose(y))
    mu = g * density
    # In a step the shortest wave turns by its kinetic energy, and by up to 2·arctan(mu·dt/ħ) more by the push. Half a turn in all is too much.
    turn = hbar * oftype(mu, π)^2 * (1 / grid.dx^2 + 1 / grid.dy^2) / (2 * m)
    longest = bisect(dt -> turn * dt + 2 * atan(mu * dt / hbar) - π, zero(mu), π / turn)
    k = wide(kx, ky)
    return Gas(grid, g, density, m, hbar, mu, hbar / sqrt(m * mu), sqrt(mu / m), oftype(mu, longest), k, wide(still(kx), still(ky)), k[1] .^ 2 .+ k[2] .^ 2)
end

"The angular frequency of sound with the wavenumber `k`, after Bogoliubov."
function frequency(f::Gas, k)
    free = (f.hbar * k)^2 / (2 * f.m)
    return sqrt(free * (free + 2 * f.mu)) / f.hbar
end

"The amplitudes (u, −v) of a mode and the static structure factor at zero temperature."
function bogoliubov(f::Gas, k)
    0 < k < Inf || invalid("bogoliubov needs wavenumbers above 0, got $k")
    x = k * (f.healing / 2)
    y = hypot(1, x)
    structure = x / y
    scale = 2 * sqrt(structure)
    # 1 − S = 1 / (y²(1 + S)), even for short waves where S rounds to 1.
    return (; u = (1 + structure) / scale, v = 1 / scale / (1 + structure) / y / y, structure)
end

"The rate beyond which a loop that looks every `time`, and holds its answer, feeds this wave: none from a quarter of a turn on."
function fastest_fading(f::Gas, k, time)
    @positive time
    w = frequency(f, k)
    turn = w * time
    turn > 0 || return one(turn) / time
    return turn < π / 2 ? cos(turn) * w^2 * time / (4 * sin(turn / 2)^2) : zero(turn) / time
end

wave(f::Gas, psi) = complex.(float.(fits(f.grid, psi)))
"The slopes along `x` and `y` of what has these waves."
slopes(f::Gas, waves) = map(k -> ifft(im .* k .* waves), f.slope)

"`∫ħ²|∇ψ|²/2m + V|ψ|² + g(|ψ|² − n₀)²/2`, which is zero for the fluid at rest."
function energy(f::Gas, psi; V = nothing)
    psi = wave(f, psi)
    n = abs2.(psi)
    moving = f.hbar^2 / (2 * f.m) * sum(f.k2 .* abs2.(fft(psi))) / length(psi)
    rest = f.g / 2 * sum(abs2, n .- f.density)
    return (moving + rest + (isnothing(V) ? zero(rest) : sum(fits(f.grid, V) .* n))) * f.grid.dA
end

"Total mass and momentum, centre-of-mass velocity and kinetic energies, with no vector potential."
function motion(f::Gas, psi)
    weights = abs2.(fft(wave(f, psi)))
    per = f.grid.dA / length(weights)
    total = sum(weights)
    mass = f.m * per * total
    isfinite(mass) && mass > 0 || invalid("motion needs a finite positive total mass")
    x, y = map(s -> sum(s .* weights), f.slope)
    px, py = f.hbar * per * x, f.hbar * per * y
    vx, vy = px / mass, py / mass
    bulk = (px * vx + py * vy) / 2
    # Centre before squaring to keep small ripples on a fast flow. A Nyquist wave has energy but no signed momentum.
    spread(k, s, a) = (s - a / total)^2 + (k - s)^2
    variance = sum(weights .* (spread.(f.k[1], f.slope[1], x) .+ spread.(f.k[2], f.slope[2], y)))
    internal = f.hbar^2 / (2 * f.m) * per * variance
    return (; mass, px, py, vx, vy, kinetic = bulk + internal, bulk, internal)
end

"""
    spectra(gas, psi; inside = nothing)

The energy by scale, in rings of wavenumbers `k`, so that the sum of a part times the width of a ring is its energy: `vortical`, of the flow `√n·v` around vortices, which has no
divergence, `sound`, of that without curl, `pressure`, of the slopes of `√n`, and `squeezed`, of the squeezing, where `inside` weighs the places.
"""
function spectra(f::Gas, psi; inside = nothing)
    g = f.grid
    flow, press, (dense,) = map(part -> map(fft, part), parts(f, psi, inside))
    along = abs2.(f.k[1] .* flow[1] .+ f.k[2] .* flow[2]) ./ ifelse.(f.k2 .> 0, f.k2, one(f.mu))
    dx, dy = 2 * oftype(f.mu, π) / g.gx.length, 2 * oftype(f.mu, π) / g.gy.length
    dk = max(dx, dy)
    rings = floor(Int, min(g.nx * dx, g.ny * dy) / (2 * dk) + 1e-9)
    kin, push = f.hbar^2 / (2 * f.m), f.g / 2
    ring = floor.(Int, sqrt.(f.k2) ./ dk .+ 1 / 2)
    function add(part, weight)
        out = zeros(eltype(part), rings + 1)
        for q in eachindex(ring)
            ring[q] <= rings && (out[ring[q]+1] += part[q])
        end
        return out .* (weight * g.dA / length(ring) / dk)
    end
    return (k = collect(0:rings) .* dk, vortical = add(abs2.(flow[1]) .+ abs2.(flow[2]) .- along, kin), sound = add(along, kin),
            pressure = add(abs2.(press[1]) .+ abs2.(press[2]), kin), squeezed = add(abs2.(dense), push))
end

"`√n·v` and `∇√n`, each along `x` and `y`, and the squeezing."
function parts(f::Gas, psi, inside)
    psi = wave(f, psi)
    isnothing(inside) || fits(f.grid, inside)
    size = abs.(psi)
    s = map(d -> ifelse.(size .> 0, conj.(psi) .* d ./ max.(size, floatmin(f.mu)), zero(eltype(psi))), slopes(f, fft(psi)))
    return map(d -> imag.(d), s), map(d -> real.(d), s), ((size .^ 2 .- f.density) .* (isnothing(inside) ? 1 : inside),)
end

"`J₀` or `J₂`, by its series, and by Hankel's from where that loses digits: good to about 1e-11."
function bessel_even(n, z)
    if z < 14
        term = total = n == 0 ? one(z) : z^2 / 8
        for j in 1:47
            term *= -z^2 / (4j * (j + n))
            total += term
        end
        return total
    end
    p, q, term = one(z), zero(z), one(z)
    for j in 1:25
        term *= (4n^2 - (2j - 1)^2) / (8j * z)
        part = isodd(j ÷ 2) ? -term : term
        isodd(j) ? (q += part) : (p += part)
    end
    at = z - n * oftype(z, π) / 2 - oftype(z, π) / 4
    return sqrt(2 / (π * z)) * (p * cos(at) - q * sin(at))
end

"""
    spectra_at(gas, psi, k; inside = nothing)

The parts of [`spectra`](@ref QMKit.spectra) at any wavenumbers `k`, a number or a list, for fields that have nothing beyond the grid: smooth curves, with no sorting into rings. The integral over the
directions of `k` is done by hand, which leaves the correlations of the fields weighed by Bessel functions of the distance (Bradley, Kumar, Pal and Yu, PRA 106, 043322).
"""
function spectra_at(f::Gas, psi, k; inside = nothing)
    k = oftype.(f.mu, k isa Number ? [k] : collect(k))
    all(v -> 0 < v < Inf, k) || invalid("spectra_at needs wavenumbers above 0, got $k")
    g = f.grid
    # On twice as many points each way no field meets its own images.
    function pad(part)
        all = zeros(eltype(part), 2 * g.nx, 2 * g.ny)
        all[1:g.nx, 1:g.ny] = part
        return fft(all)
    end
    (ux, uy), (px, py), (dense,) = map(part -> map(pad, part), parts(f, psi, inside))
    # What all pairs of points i and j steps apart add up to, forwards and backwards.
    function pairs(waves, way = 1)
        c = real.(ifft(waves))
        return [(i > 0 ? 2 : 1) * (j > 0 ? 2 : 1) * (c[i+1, j+1] + way * c[mod(-i, 2 * g.nx)+1, j+1]) / 2 for i in 0:g.nx-1, j in 0:g.ny-1]
    end
    x, y = (0:g.nx-1) .* g.dx, transpose((0:g.ny-1) .* g.dy)
    r = hypot.(x, y)
    whole = pairs(abs2.(ux) .+ abs2.(uy))
    turned = ((x .^ 2 .- y .^ 2) .* pairs(abs2.(ux) .- abs2.(uy)) .+ 2 .* x .* y .* pairs(2 .* real.(conj.(ux) .* uy), -1)) ./ ifelse.(r .> 0, r .^ 2, one(f.mu))
    steep, squeezes = pairs(abs2.(px) .+ abs2.(py)), pairs(abs2.(dense))
    kin, push = f.hbar^2 / (2 * f.m), f.g / 2
    sums(n, c) = [q * g.dA^2 / (2 * oftype(f.mu, π)) * sum(bessel_even(n, q * r[at]) * c[at] for at in eachindex(r)) for q in k]
    a, b = sums(0, whole), sums(2, turned)
    return (k = k, vortical = kin .* (a .+ b) ./ 2, sound = kin .* (a .- b) ./ 2, pressure = kin .* sums(0, steep), squeezed = push .* sums(0, squeezes))
end

"The places that the phase runs around once, `[(x, y, sign), …]`, in the squares of four points whose corners all have `inside` above 0."
function vortices(f::Gas, psi; inside = nothing)
    psi, g = wave(f, psi), f.grid
    isnothing(inside) || fits(g, inside)
    phase = angle.(psi)
    wrap(d) = d > π ? d - 2π : d < -π ? d + 2π : d
    out = NamedTuple{(:x, :y, :sign),Tuple{typeof(f.mu),typeof(f.mu),Int}}[]
    for i in 1:g.nx, j in 1:g.ny
        east, north = mod1(i + 1, g.nx), mod1(j + 1, g.ny)
        at = ((i, j), (east, j), (east, north), (i, north))
        turns = sum(wrap(phase[at[mod1(c + 1, 4)]...] - phase[at[c]...]) for c in 1:4)
        abs(turns) > 1 || continue
        isnothing(inside) || all(q -> inside[q...] > 0, at) || continue
        # Where the plane through the four corners is zero.
        a, b, c, d = (psi[q...] for q in at)
        level, right, up = (a + b + c + d) / 4, (b + c - a - d) / 2, (c + d - a - b) / 2
        det = real(right) * imag(up) - real(up) * imag(right)
        u, v = iszero(det) ? (det, det) : ((real(up) * imag(level) - real(level) * imag(up)) / det, (real(level) * imag(right) - real(right) * imag(level)) / det)
        push!(out, (x = g.x[i] + (clamp(u, -1 / 2, 1 / 2) + 1 / 2) * g.dx, y = g.y[j] + (clamp(v, -1 / 2, 1 / 2) + 1 / 2) * g.dy, sign = turns > 0 ? 1 : -1))
    end
    return out
end

"""
    flux(gas, psi, scales; V = nothing, loop = nothing)

For each wavenumber of `scales`, the density and the flow of momentum are smoothed with `e^{−k²/2K²}`. `held` is the energy of that smooth motion, and the other four add up to its rate of
change: what comes `up` from smaller scales through the stresses that the smoothing hides, what the `pressure` does where the smooth flow spreads, and what the forces of `V`
(`beams`) and of a loop's potential (`loop`) do.
"""
function flux(f::Gas, psi, scales; V = nothing, loop = nothing)
    psi, g = wave(f, psi), f.grid
    all(>(0), scales) || invalid("scales must be positive wavenumbers, got $scales")
    n, s = abs2.(psi), slopes(f, fft(psi))
    waves = fft(n)
    flow = map(d -> fft(f.hbar .* imag.(conj.(psi) .* d)), s)
    kin = f.hbar^2 / f.m
    stress(a, b) = kin .* (fft(real.(conj.(s[a]) .* s[b])) .+ f.k[a] .* f.k[b] .* waves ./ 4)       # what of the component a of momentum is carried along b
    push = f.g / 2 .* fft(n .^ 2)
    tensor = (stress(1, 1) .+ push, stress(1, 2), stress(2, 2) .+ push)
    force(U) = isnothing(U) ? nothing : map(d -> fft(-n .* real.(d)), slopes(f, fft(fits(g, U))))
    beams, steer = force(V), force(loop)
    each = map(collect(scales)) do K
        blur = exp.(-f.k2 ./ (2 * K^2))
        soft(w) = real.(ifft(w .* blur))
        mass = f.m .* max.(soft(waves), THIN * f.density)
        v = map(w -> soft(w) ./ mass, flow)
        (xx, xy), (yx, yy) = map(c -> map(d -> real.(d), slopes(f, fft(c))), v)
        Txx, Txy, Tyy = map(soft, tensor)
        Rxx, Rxy, Ryy = Txx .- mass .* v[1] .^ 2, Txy .- mass .* v[1] .* v[2], Tyy .- mass .* v[2] .^ 2
        work(F) = isnothing(F) ? zero(f.mu) : sum(v[1] .* soft(F[1]) .+ v[2] .* soft(F[2])) * g.dA
        (held = sum(mass .* (v[1] .^ 2 .+ v[2] .^ 2)) / 2 * g.dA, up = sum((Rxx .- Ryy) ./ 2 .* (xx .- yy) .+ Rxy .* (xy .+ yx)) * g.dA,
         pressure = sum((Rxx .+ Ryy) ./ 2 .* (xx .+ yy)) * g.dA, beams = work(beams), loop = work(steer))
    end
    return (held = [e.held for e in each], up = [e.up for e in each], pressure = [e.pressure for e in each], beams = [e.beams for e in each], loop = [e.loop for e in each])
end

"`θ₁(π(x + iy)/wide)` for a square lattice, but for a constant factor: zero at every place of the lattice, once around in phase."
function theta(x, y, wide)
    sum(0:7) do j
        a = (2j + 1) * oftype(wide, π) / wide
        (-1)^j * exp(-oftype(wide, π) * j * (j + 1)) .* (sin.(a .* x) .* transpose(cosh.(a .* y)) .+ im .* cos.(a .* x) .* transpose(sinh.(a .* y)))
    end
end

"`psi` with `vortices`, each `(x, y, sign)`, in it, each with the flow that the four walls of a box make of it, `side` wide around the middle of the grid."
function imprint(f::Gas, psi, vortices, side::Real)
    @positive side
    psi, g = copy(wave(f, psi)), f.grid
    half = side / 2
    cx, cy = middle(g.gx), middle(g.gy)
    x, y = clamp.(g.x .- cx, -half, half), clamp.(g.y .- cy, -half, half)
    for v in vortices
        abs(v.sign) == 1 || invalid("the sign of a vortex is 1 or -1, got $(v.sign)")
        X, Y = v.x - cx, v.y - cy
        abs(X) < half && abs(Y) < half || invalid("a vortex must be inside the box, got $v")
        # The flow between four walls is that of the vortex and its mirror images, and of theirs: a lattice twice as wide as the box.
        for (u, w, way) in ((X, Y, v.sign), (-side - X, Y, -v.sign), (X, -side - Y, -v.sign), (-side - X, -side - Y, v.sign))
            turn = sign.(theta(x .- u, y .- w, 2 * float(side)))
            psi .*= way > 0 ? turn : conj.(turn)
        end
        r2 = (x .- X) .^ 2 .+ transpose(y .- Y) .^ 2
        psi .*= sqrt.(r2 ./ (r2 .+ CORE * f.healing^2))
    end
    return psi
end

"Lets `psi` come to rest for a while in `V` at the chemical potential `mu`: steps of about `0.2ħ/mu` in imaginary time."
function settle(f::Gas, psi, V, time::Real)
    @positive time
    psi, V = copy(wave(f, psi)), fits(f.grid, V)
    steps = max(floor(Int, time * f.mu / (f.hbar / 5) + 1 / 2), 1)
    tau = time / steps / f.hbar
    fade = exp.(-tau * f.hbar^2 / (2 * f.m) .* f.k2)
    press!() = psi .*= exp.(-tau / 2 .* (V .+ f.g .* abs2.(psi) .- f.mu))
    for _ in 1:steps
        press!()
        psi .= ifft(fft(psi) .* fade)
        press!()
    end
    return psi
end

mutable struct Loop{G<:Gas,T,A} <: Model
    const gas::G
    const gain::A
    const time::T
    const most::T
    const delay::Int
    last::Union{Nothing,A}
    const waiting::Vector{A}
end
Base.show(io::IO, w::Loop) = print(io, "loop(time = ", w.time, ", delay = ", w.delay, ") on ", w.gas)

"""
    loop(gas, rate, time; most = Inf, delay = 0)

A loop that looks at the density every `time`, with [`look`](@ref QMKit.look), and answers with a potential no deeper than `most`, `delay` looks late. `rate`, a number or a function of the wavenumber, is how fast
sound shall fade, and where it is below 0 sound grows. No wave gets more than half of what [`fastest_fading`](@ref QMKit.fastest_fading) allows.
"""
function loop(f::Gas, rate, time::Real; most::Real = Inf, delay::Integer = 0)
    @positive time most
    @nonnegative delay
    gain = map(f.k2) do k2
        iszero(k2) && return zero(f.mu)
        k = sqrt(k2)
        asked = rate isa Number ? rate : rate(k)
        isfinite(asked) || invalid("rate must be finite for every k above 0")
        limit = fastest_fading(f, k, time) / 2
        return oftype(f.mu, 2 * f.m * clamp(asked, -limit, limit) / (f.density * k2))
    end
    return Loop(f, gain, oftype(f.mu, time), oftype(f.mu, most), Int(delay), nothing, typeof(gain)[])
end

"The potential to go on with, after this look at the density. The first looks give none."
function look(w::Loop, density)
    now = convert(typeof(w.gain), collect(fits(w.gas.grid, density)))
    push = isnothing(w.last) ? zero(now) : clamp.(real.(ifft(fft((now .- w.last) ./ w.time) .* w.gain)), -w.most, w.most)
    w.last = now
    push!(w.waiting, push)
    return length(w.waiting) > w.delay ? popfirst!(w.waiting) : zero(now)
end

end
