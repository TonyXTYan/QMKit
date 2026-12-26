"Small Hermitian matrices: levels and states, evolution, and products of systems."
module Matrix          # so the type of that name is Base.Matrix in here

import LinearAlgebra
import ..QMKit: invalid, @positive

"A square matrix of finite numbers; with `size` rows where that is given."
function square(A, name, size = nothing)
    A isa AbstractMatrix && axes(A, 1) == axes(A, 2) && !isempty(A) || invalid("$name must be a square matrix")
    isnothing(size) || Base.size(A, 1) == size || invalid("$name must have $size rows, got $(Base.size(A, 1))")
    all(isfinite, A) || invalid("$name must hold finite numbers")
    return A
end

"The same, and Hermitian but for round-off, which is taken out."
function hermitian(A, name, size = nothing)
    square(A, name, size)
    maximum(abs, A - A') <= 1e-10 * maximum(abs, A) || invalid("$name must be Hermitian")
    return LinearAlgebra.Hermitian((A + A') / 2)
end

"A state: finite and not zero; with `size` amplitudes where that is given."
function state(psi, name = "psi", size = nothing)
    psi isa AbstractVector && !isempty(psi) || invalid("$name must be a vector of amplitudes")
    isnothing(size) || length(psi) == size || invalid("$name must have $size amplitudes, got $(length(psi))")
    all(isfinite, psi) || invalid("$name must hold finite numbers")
    sum(abs2, psi) > 0 || invalid("$name must not be zero")
    return psi
end

"""
`(values, vectors)` of a Hermitian matrix, lowest first, with the vectors as columns. Each has the first of its largest entries real and
positive, so that it does not jump when `H` changes a little.
"""
function eigh(H)
    values, vectors = LinearAlgebra.eigen(hermitian(H, "H"))
    return (; values, vectors = fix_phase!(vectors))
end

"Turns each column until the first of its largest entries is real and positive."
function fix_phase!(vectors)
    for v in eachcol(vectors)
        lead = v[findfirst(>((1 - 1e-6) * maximum(abs, v)), abs.(v))]
        v .*= conj(lead) / abs(lead)
    end
    return vectors
end

"`e^{−iHt/ħ}` on a state: for one time, or for a vector of them, when it gives a vector of states."
function evolve(H, psi, t; hbar = 1)
    @positive hbar
    values, vectors = LinearAlgebra.eigen(hermitian(H, "H"))
    shares = vectors' * state(psi, "psi", length(values))
    at(time) = vectors * (cis.(-values .* time ./ hbar) .* shares)
    return t isa Number ? at(t) : map(at, t)
end

"The product of two systems, the second one's index running fastest."
kron(A, B) = Base.kron(square(A, "A"), square(B, "B"))

end
