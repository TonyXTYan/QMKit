"Density matrices, and one part of a state."
module Density

import LinearAlgebra: dot, eigvals, tr
import ..QMKit: invalid, @positive
import ..Matrix: hermitian, square, state

"`|ψ⟩⟨ψ|`"
pure(psi) = state(psi) * psi'

"The kept parts, the others, and what puts a list that runs its last index fastest into an array with an axis for each part."
function split(size, dims, keep)
    dims, keep = Int.(vcat(dims)), Int.(vcat(keep))
    all(>(0), dims) || invalid("dims must be positive whole numbers, got $dims")
    prod(dims) == size || invalid("dims $dims make $(prod(dims)) states, not $size")
    !isempty(keep) && allunique(keep) && issubset(keep, eachindex(dims)) || invalid("keep must name parts from 1 to $(length(dims)), each once, got $keep")
    return dims, keep, setdiff(eachindex(dims), keep)
end
"The states with the kept parts along the rows and the others along the columns."
function table(places, dims, keep, rest)
    parts = length(dims):-1:1                             # an array's first index runs fastest, and a state's last
    a = permutedims(reshape(places, reverse(dims)...), [parts[reverse(keep)]; parts[reverse(rest)]])
    return reshape(a, prod(dims[keep]), :)
end

"The density matrix of the parts named in `keep`, counted from 1, for a state of parts with `dims` states each."
function reduce(psi, dims, keep)
    a = table(state(psi), split(length(psi), dims, keep)...)
    return a * a'
end

"The same for a density matrix of the whole."
function partial_trace(rho, dims, keep)
    square(rho, "rho")
    places = table(axes(rho, 1), split(size(rho, 1), dims, keep)...)
    return sum(rho[p, p] for p in eachcol(places))
end

"`⟨A⟩`, for a density matrix or for a state."
expect(rho::AbstractVector, A) = dot(state(rho, "rho", size(square(A, "A"), 1)), A, rho)
expect(rho, A) = sum(square(rho, "rho", size(square(A, "A"), 1)) .* transpose(A))

"A density matrix over its trace, which must be above zero."
function whole(rho)
    rho = hermitian(rho, "rho")
    real(tr(rho)) > 0 || invalid("rho must have a positive trace")
    return rho / real(tr(rho))
end

purity(rho) = sum(abs2, whole(rho))

"In bits, unless `base` says otherwise."
function entropy(rho; base = 2)
    @positive base
    base == 1 && invalid("base must not be 1")
    return abs(sum(p -> p > 0 ? p * log(p) : zero(p), eigvals(whole(rho)))) / log(base)
end

"Of a pure state of two qubits."
concurrence(psi) = ((a, b, c, d) = state(psi, "psi", 4); 2 * abs(a * d - b * c) / sum(abs2, psi))

end
