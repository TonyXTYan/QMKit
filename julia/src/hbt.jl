"Atoms that arrive together or apart, after Hanbury Brown and Twiss."
module Hbt

import ..QMKit: invalid, @nonnegative, @positive

"How far apart two atoms still show their kind, `ħt/(m·size)`, after a flight `t` from a source of this `size`."
length(; size, t, m = 1, hbar = 1) = (@positive size t m hbar; hbar * t / (m * size))

function sign_of(statistics)
    kinds = (bosons = 1, fermions = -1, coherent = 0)
    return haskey(kinds, Symbol(statistics)) ? kinds[Symbol(statistics)] : invalid("statistics must be bosons, fermions or coherent, got $statistics")
end

"Pairs at this distance against pairs of unrelated atoms, with each position off by an error `blur` along each of `axes` axes."
function g2(distance, length; statistics = :bosons, blur = 0, axes::Integer = 1)
    @positive length axes
    @nonnegative blur
    wide = length^2 + 4 * blur^2
    return 1 + sign_of(statistics) * (length / sqrt(wide))^axes * exp(-distance^2 / wide)
end

"How full the fullest state is on average."
filling(density, length; axes::Integer = 1) = (@positive density length axes; density * (sqrt(2 * oftype(float(length), π)) * length)^axes)

end
