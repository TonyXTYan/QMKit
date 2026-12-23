"Two values, one for each axis, from a pair or from one number for both."
both(v::Number) = (v, v)
both(v) = length(v) == 2 ? (v[1], v[2]) : invalid("expected a number or a pair, got $v")

"""
    Grid2D(; n, length, center = 0)

A periodic grid in `x` and `y`. Each setting is a pair, or one number for both axes. Arrays on it have the size `(nx, ny)`, with the value at
`(x[i], y[j])` in `[i, j]`.
"""
struct Grid2D{T,GX<:PeriodicGrid{T},GY<:PeriodicGrid{T}} <: Model
    gx::GX
    gy::GY
    nx::Int
    ny::Int
    dx::T
    dy::T
    dA::T
end

function Grid2D(; n, length, center = 0)
    (nx, ny), (lx, ly), (cx, cy) = both(n), both(length), both(center)
    lx, ly, cx, cy = floats(lx, ly, cx, cy)
    gx, gy = PeriodicGrid(n = nx, length = lx, center = cx), PeriodicGrid(n = ny, length = ly, center = cy)
    return Grid2D(gx, gy, gx.n, gy.n, gx.dx, gy.dx, gx.dx * gy.dx)
end

function Base.getproperty(g::Grid2D, name::Symbol)
    name === :x && return getfield(g, :gx).x
    name === :y && return getfield(g, :gy).x
    return getfield(g, name)
end
Base.propertynames(::Grid2D) = (fieldnames(Grid2D)..., :x, :y)
Base.size(g::Grid2D) = (g.nx, g.ny)
Base.show(io::IO, g::Grid2D) = print(io, "Grid2D(n = ", size(g), ", length = ", (g.gx.length, g.gy.length), ")")

fits(g::Grid2D, f) = size(f) == size(g) ? f : invalid("expected an array of size $(size(g)), got $(size(f))")

"`f(x) g(y)` on the grid, for product states and walls."
product(g::Grid2D, fx, fy) = fits(g, fx .* transpose(fy))

integrate(g::Grid2D, f) = sum(fits(g, f)) * g.dA
norm(g::Grid2D, psi) = sqrt(sum(abs2, fits(g, psi)) * g.dA)
overlap(g::Grid2D, a, b) = LinearAlgebra.dot(fits(g, a), fits(g, b)) * g.dA

"`(x, y)`: the densities of `x` alone and of `y` alone."
function marginals(g::Grid2D, psi)
    density = abs2.(fits(g, psi))
    return (x = vec(sum(density; dims = 2)) * g.dy, y = vec(sum(density; dims = 1)) * g.dx)
end

"`(norm, mean_x, sigma_x, mean_y, sigma_y)`."
function moments(g::Grid2D, psi)
    m = marginals(g, psi)
    x, y = moments_of(g.x, m.x, g.dx), moments_of(g.y, m.y, g.dy)
    return (norm = x.norm, mean_x = x.mean, sigma_x = x.sigma, mean_y = y.mean, sigma_y = y.sigma)
end
