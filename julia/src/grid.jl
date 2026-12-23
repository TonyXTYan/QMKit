"A uniform grid in one dimension: a [`PeriodicGrid`](@ref) or a [`DirichletGrid`](@ref)."
abstract type Grid{T} <: Model end

"""
    PeriodicGrid(; n, length, center = 0)

`n` points `dx = length/n` apart, the last one step short of the far end, with the momentum axis `k` that belongs to them.
"""
struct PeriodicGrid{T,X,K} <: Grid{T}
    n::Int
    dx::T
    dk::T
    length::T
    x::X
    k::K
end

function PeriodicGrid(; n::Integer, length::Real, center::Real = 0)
    @positive n length
    len, mid = floats(length, center)
    dx, dk = len / n, 2 * oftype(len, π) / len
    x, k = range(mid - len / 2; step = dx, length = n), range(-(n ÷ 2) * dk; step = dk, length = n)
    return PeriodicGrid{typeof(dx),typeof(x),typeof(k)}(n, dx, dk, len, x, k)
end

"""
    DirichletGrid(; n, x_min, x_max)

`n` points inside walls at `x_min` and `x_max`, where a wavefunction is zero.
"""
struct DirichletGrid{T,X} <: Grid{T}
    n::Int
    dx::T
    x_min::T
    x_max::T
    x::X
end

function DirichletGrid(; n::Integer, x_min::Real, x_max::Real)
    @positive n
    x_max > x_min || invalid("the walls need x_min < x_max")
    lo, hi = floats(x_min, x_max)
    dx = (hi - lo) / (n + 1)
    x = range(lo + dx; step = dx, length = n)
    return DirichletGrid{typeof(dx),typeof(x)}(n, dx, lo, hi, x)
end

Base.show(io::IO, g::PeriodicGrid) = print(io, "PeriodicGrid(n = ", g.n, ", length = ", g.length, ", center = ", first(g.x) + g.length / 2, ")")
Base.show(io::IO, g::DirichletGrid) = print(io, "DirichletGrid(n = ", g.n, ", x_min = ", g.x_min, ", x_max = ", g.x_max, ")")

"The values belong to the grid's points, one for each."
fits(g::Grid, f) = size(f) == (g.n,) ? f : invalid("expected $(g.n) values, one for each point, got an array of size $(size(f))")

"""
    to_k(grid, psi)

`φ(k_m) = (dx/√2π) Σ_j ψ_j e^{−i k_m x_j}` on `grid.k`. With the measures it is unitary: `Σ|φ|² dk = Σ|ψ|² dx`.
"""
to_k(g::PeriodicGrid{T}, psi) where {T} = FFTW.fftshift(FFTW.fft(fits(g, psi))) .* cis.(-first(g.x) .* g.k) .* (g.dx / sqrt(2 * T(π)))

"""
    from_k(grid, phi)

The inverse of [`to_k`](@ref).
"""
from_k(g::PeriodicGrid{T}, phi) where {T} =
    FFTW.ifft(FFTW.ifftshift(fits(g, phi) .* cis.(first(g.x) .* g.k))) .* (g.n * g.dk / sqrt(2 * T(π)))

to_k(::DirichletGrid, psi) = invalid("transforms need a periodic grid")
from_k(::DirichletGrid, phi) = invalid("transforms need a periodic grid")

"""
    coverage(grid, a, b)

The interval from `a` to `b` sampled for walls and slits, so that sums against it are integrals over it to third order in `dx`.
"""
function coverage(g::Grid, a, b)
    b > a || invalid("coverage needs a < b, got $a and $b")
    ramp(u) = (v = clamp(u, -one(u), one(u)); v < 0 ? (1 + v)^2 / 2 : 1 - (1 - v)^2 / 2)
    hat(x, s) = ramp((b - x) / g.dx - s) - ramp((a - x) / g.dx - s)
    # Hat-function weights are exact for linear integrands; the second difference removes their next error, in dx².
    return [(14 * hat(x, 0) - hat(x, -1) - hat(x, 1)) / 12 for x in g.x]
end

"`Σ f dx`."
integrate(g::Grid, f) = sum(fits(g, f)) * g.dx

"`√(Σ|ψ|² dx)`, and with `dx dy` on a [`Grid2D`](@ref)."
norm(g::Grid, psi) = sqrt(sum(abs2, fits(g, psi)) * g.dx)

"The wavefunction over its norm."
function normalize(g, psi)
    size = norm(g, psi)
    size > 0 || invalid("cannot normalise a zero wavefunction")
    return psi ./ size
end

"`Σ conj(a) b dx`."
overlap(g::Grid, a, b) = LinearAlgebra.dot(fits(g, a), fits(g, b)) * g.dx

function moments_of(axis, density, step)
    all = sum(density) * step
    all > 0 || invalid("zero density")
    mean = sum(axis .* density) * step / all
    return (norm = sqrt(all), mean = mean, sigma = sqrt(sum((axis .- mean) .^ 2 .* density) * step / all))
end

"`(norm, mean, sigma)` of `|ψ|²` on the grid, with `sigma` the standard deviation."
moments(g::Grid, psi) = moments_of(g.x, abs2.(fits(g, psi)), g.dx)

"`(norm, mean, sigma)` of `|φ|²` on the momentum axis."
moments_k(g::PeriodicGrid, phi) = moments_of(g.k, abs2.(fits(g, phi)), g.dk)
