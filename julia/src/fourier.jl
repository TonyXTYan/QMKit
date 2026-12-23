"Fourier pairs."
module Fourier

import ..QMKit: Model, invalid, phi, psi, series_coeff, @positive

struct Box{T} <: Model
    a::T
end

"`ψ = 1/√(2a)` on `−a < x < a`."
box(; a) = (@positive a; Box(float(a)))

psi(b::Box, x::Real) = abs(x) < b.a ? 1 / sqrt(2 * b.a) : zero(b.a)
phi(b::Box{T}, k::Real) where {T} = sqrt(b.a / T(π)) * sinc(k * b.a / T(π))

"`c_n` for the basis `e^{i2πnx/L}/√L` on `[−L/2, L/2]`, which has to cover the box."
function series_coeff(b::Box{T}, n::Integer, L::Real) where {T}
    L >= 2 * b.a || invalid("the period L must cover the box, L >= 2a")
    return sqrt(2 * T(π) / L) * phi(b, 2 * T(π) * n / L)
end

end
