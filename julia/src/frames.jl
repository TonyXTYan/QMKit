"Jumping onto a quantum particle: reference frames for positions."
module Frames

import LinearAlgebra
import ..QMKit: invalid, purity

square(psi) = size(psi, 1) == size(psi, 2) && size(psi, 1) >= 2 && iseven(size(psi, 1)) ? size(psi, 1) :
              invalid("psi must be square with an even side, got the size $(size(psi))")

"`ψ(x_A, x_B)` to `ψ′(q_B, q_C) = ψ(x_A = −q_C, x_B = q_B − q_C)`. Three times is none."
function change(psi::AbstractMatrix)
    n = square(psi)
    return [psi[mod(-c, n)+1, mod(b - c + n ÷ 2, n)+1] for b in 0:n-1, c in 0:n-1]       # the middle, n/2 + 1, is place 0
end

"`Tr ρ²` of either particle alone."
function purity(psi::AbstractMatrix)
    square(psi)
    all = sum(abs2, psi)
    all > 0 || invalid("the zero state has no purity")
    return sum(abs2, psi * psi') / all^2
end

end
