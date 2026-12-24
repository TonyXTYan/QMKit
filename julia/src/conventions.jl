"Textbook conventions, translated to and from the one that the library keeps (spec/conventions.md)."
module Conventions

import ..QMKit: Model, energy, from_core, invalid, k, mean_x, psi, sigma_p, sigma_x, to_core, x_matrix, @positive
import ..Wells

# For each quantity what the names stand for: the value is A·v^p, with v in the library's convention, which comes first.
const TABLES = (
    gaussian_width = (sigma = (1.0, 1), amplitude = (sqrt(2), 1), waist = (2.0, 1), fwhm = (2sqrt(2log(2)), 1), exponent = (0.25, -2)),
    size = (width = (1.0, 1), half_width = (0.5, 1)),
    frequency = (angular = (1.0, 1), cycles = (1 / 2π, 1), period = (2π, -1)),
    rabi = (full = (1.0, 1), half = (0.5, 1), cycles = (1 / 2π, 1)),
    detuning = (light_minus_atom = (1.0, 1), atom_minus_light = (-1.0, 1)),
    decay = (population = (1.0, 1), amplitude = (0.5, 1), lifetime = (1.0, -1), half_life = (log(2), -1), linewidth = (1 / 2π, 1)),
    lattice_depth = (full = (1.0, 1), cosine = (0.5, 1)),
    measurement = (jump = (1.0, 1), double_commutator = (0.5, 1), record = (4.0, 1), noise = (0.25, -1)),
)
# Where a well of width w starts, and its width, as shares of what the book calls its size.
const LAYOUTS = (from_zero = (0, 1), centred = (-1 // 2, 1), half_width = (-1, 2))

function pick(what, name, among)
    haskey(among, Symbol(name)) || invalid("$what must be one of $(join(keys(among), ", ")), got $name")
    return among[Symbol(name)]
end

"`value` of a `quantity` in the convention `source`, in the convention `target`. With a dot it takes many."
function convert(value, quantity, source, target)
    table = pick("quantity", quantity, TABLES)
    (a, p), (b, q) = pick("source", source, table), pick("target", target, table)
    Symbol(source) == Symbol(target) && return float(value)
    p == q == 1 && return value * (b / a)
    value > 0 || invalid("$quantity must be positive here, got $value")
    return b * (value / a)^(q / p)
end

"φ'(q) = factor ∫ψ(x) e^{−i·scale·q·x} dx, and ψ(x) = inverse ∫φ'(q) e^{+i·scale·q·x} dq. ∫|φ'|² dq times `weight` is 1."
struct Transform <: Model
    factor::Float64
    scale::Float64
    inverse::Float64
    weight::Float64
    function Transform(factor, scale)
        factor > 0 && isfinite(factor) || invalid("factor must be positive, got $factor")
        !iszero(scale) && isfinite(scale) || invalid("scale must be a finite number other than 0, got $scale")
        inverse = abs(scale) / (2π * factor)
        return new(factor, scale, inverse, inverse / factor)
    end
end

"A convention by its name, or by its own `factor` and `scale`."
function fourier(; name = :symmetric, sign = -1, hbar = 1, factor = nothing, scale = nothing)
    @positive hbar
    sign in (-1, 1) || invalid("sign must be -1 or 1, got $sign")
    a, s = pick("name", name, (symmetric = (1 / sqrt(2π), 1), one_sided = (1, 1), forward = (1 / 2π, 1), cycles = (1, 2π), momentum = (1 / sqrt(2π * hbar), 1 / hbar)))
    return Transform(something(factor, a), -sign * something(scale, s))
end
from_core(f::Transform, k, phi) = (q = k ./ f.scale, phi = phi .* (f.factor * sqrt(2π)))
to_core(f::Transform, q, phi) = (k = q .* f.scale, phi = phi ./ (f.factor * sqrt(2π)))

"A well of the library, seen from other axes: x of the library is x + shift, and its energy E − lift."
struct Infinite{W,T} <: Model
    core::W
    left::T
    right::T
    shift::T
    lift::T
    turned::Bool
end
struct Finite{W,T} <: Model
    core::W
    left::T
    right::T
    shift::T
    lift::T
    count::Int
end
const Placed = Union{Infinite,Finite}
Base.getproperty(w::Placed, name::Symbol) = name in (:m, :hbar) ? getproperty(getfield(w, :core), name) : getfield(w, name)

"An infinite well by its `size` and `layout`. The states of a centred one are cos for odd n and +sin for even n, as books write them."
function infinite_well(; size, layout = :from_zero, m = 1, hbar = 1)
    start, width = pick("layout", layout, LAYOUTS)
    @positive size
    core = Wells.infinite(; L = width * size, m, hbar)
    left = oftype(core.L, start * size)
    return Infinite(core, left, left + core.L, -left, zero(left), Symbol(layout) != :from_zero)
end
"A finite well by its `size` and `layout`. `zero` says where the energy is 0: at the `:rim` of the well, as in the library, or at its `:bottom`."
function finite_well(; V0, size, layout = :half_width, zero = :rim, m = 1, hbar = 1)
    start, width = pick("layout", layout, LAYOUTS)
    lift = pick("zero", zero, (rim = 0, bottom = 1))
    @positive size V0
    core = Wells.finite(; V0, a = width * size / 2, m, hbar)
    left = oftype(core.a, start * size)
    return Finite(core, left, left + 2 * core.a, -core.a - left, lift * core.V0, core.count)
end

turn(w::Infinite, n) = w.turned && isodd(n ÷ 2) ? -1 : 1
turn(::Finite, _) = 1
energy(w::Placed, n::Integer) = energy(w.core, n) + w.lift
psi(w::Placed, n::Integer, x::Real) = turn(w, n) * psi(w.core, n, x + w.shift)
k(w::Infinite, n::Integer) = k(w.core, n)
mean_x(w::Infinite, n::Integer) = mean_x(w.core, n) - w.shift
sigma_x(w::Infinite, n::Integer) = sigma_x(w.core, n)
sigma_p(w::Infinite, n::Integer) = sigma_p(w.core, n)
x_matrix(w::Infinite, i::Integer, j::Integer) = i == j ? mean_x(w, i) : turn(w, i) * turn(w, j) * x_matrix(w.core, i, j)

end
