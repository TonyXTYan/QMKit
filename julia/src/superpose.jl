struct Superposition{B,T} <: Model
    basis::B
    coeffs::Vector{Complex{T}}
    probabilities::Vector{T}
    energies::Vector{T}
    mean_energy::T
    delta_energy::T
end

"""
    superpose(basis, coeffs; normalize = true)

`Σ c_n ψ_n`, with `coeffs[1]` for the basis's lowest level. The basis can be anything with methods for `energy(basis, n)` and
`psi(basis, n, x)` and a field `hbar`; `mean_x` also needs `x_matrix(basis, m, n)`, and levels that do not start at 1 an `n_min(basis)`.
"""
function superpose(basis, coeffs; normalize = true)
    size = sum(abs2, coeffs; init = 0)
    size > 0 || invalid("need at least one non-zero coefficient")
    E = [float(energy(basis, n)) for n in n_min(basis) .+ (0:length(coeffs)-1)]
    F = promote_type(eltype(E), float(real(eltype(coeffs))))       # one type for all, the wider of the basis's and the coefficients'
    c = Complex{F}.(vec(collect(coeffs))) ./ (normalize ? sqrt(F(size)) : 1)
    p, E = abs2.(c), F.(E)
    mean = sum(p .* E)
    return Superposition(basis, c, p, E, mean, sqrt(sum(p .* (E .- mean) .^ 2)))
end

Base.show(io::IO, s::Superposition) = print(io, "superpose(", s.basis, ", ", s.coeffs, ")")

"The levels that take part, as `(index, n)`."
levels(s::Superposition) = [(i, i - 1 + n_min(s.basis)) for i in eachindex(s.coeffs) if s.coeffs[i] != 0]

function psi(s::Superposition, x::Real, t::Real = 0)
    first = n_min(s.basis) - 1
    return sum(s.coeffs[i] * psi(s.basis, first + i, x) * cis(-s.energies[i] * t / s.basis.hbar) for i in eachindex(s.coeffs) if s.coeffs[i] != 0)
end
density(s::Superposition, x::Real, t::Real = 0) = abs2(psi(s, x, t))

"""
    psi_map(state, x, t)

`Ψ(x[i], t[r])` in `[r, i]`: one row for each time.
"""
function psi_map(s::Superposition, x::AbstractVector, t::AbstractVector)
    states = [s.coeffs[i] * psi(s.basis, n, at) for (i, n) in levels(s), at in x]
    turns = [cis(-s.energies[i] * at / s.basis.hbar) for at in t, (i, n) in levels(s)]
    return turns * states
end

function mean_x(s::Superposition, t::Real = 0)
    applicable(x_matrix, s.basis, 1, 1) || invalid("mean_x needs a basis with x_matrix")
    E, c = s.energies, s.coeffs
    return sum(real(conj(c[i]) * c[j] * x_matrix(s.basis, m, n) * cis((E[i] - E[j]) * t / s.basis.hbar)) for (i, m) in levels(s), (j, n) in levels(s))
end

"The time after which two levels are back in step, `2πħ/|E_m − E_n|`."
function beat_period(s::Superposition, m::Integer, n::Integer)
    gap = abs(energy(s.basis, m) - energy(s.basis, n))
    gap > 0 || invalid("equal energies have no beat")
    return 2 * oftype(gap, π) * s.basis.hbar / gap
end
