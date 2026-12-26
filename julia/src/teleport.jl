"Sending a qubit's state, or that of many, with a shared pair and two bits for each. Alice's answers are 0 to 3."
module Teleport

import ..QMKit: invalid, @positive, @share, @within

# What each of the four answers has done to Bob's arrow: nothing, or half a turn about z, x or y.
const TURNS = [1 1 1; -1 -1 1; 1 -1 -1; -1 1 -1]
const ALIKE = [1 -1 1]                                                                  # how the two of |00⟩ + |11⟩ come out along x, y and z

arrow(v) = length(v) == 3 && sum(abs2, v) <= 1 + 1e-9 ? collect(float.(v)) : invalid("a state is an arrow of three numbers, no longer than 1")

"Bob's arrow after each answer, one row each, before he does anything. Answer 0 is the first row."
arrows(v, quality = 1) = (@share quality; quality .* TURNS .* transpose(arrow(v)))

"What Bob does when he hears the answer: the same half turn again."
fix(v, answer::Integer) = (@within 0 <= answer <= 3; TURNS[answer+1, :] .* arrow(v))

"How well the state that arrives matches a pure one that was sent."
fidelity(quality = 1) = (@share quality; (1 + quality) / 2)

"The chance that every one of the pairs does what a perfect one would: how well a register arrives, whatever it is entangled with."
intact(quality = 1, qubits::Integer = 1) = (@share quality; @positive qubits; ((1 + 3quality) / 4)^qubits)

"""
What Bob's qubits hold after Alice's answers, one for each qubit of `psi`, up to a phase of the whole. The same call undoes it. The first
qubit is the slowest place, so the amplitude of `|q₁q₂…⟩` stands at 1 plus the number with these digits.
"""
function register(psi::AbstractVector, answers::AbstractVector{<:Integer})
    !isempty(answers) && all(in(0:3), answers) || invalid("answers must be a list of 0, 1, 2 or 3, one for each qubit")
    length(answers) < 62 && length(psi) == 2^length(answers) ||
        invalid("psi must hold 2^$(length(answers)) amplitudes for $(length(answers)) answers, got $(length(psi))")
    digits(of) = foldl((all, a) -> 2all + of(a), answers; init = 0)
    flip, sign = digits(a -> a > 1), digits(isodd)
    whole = (-1im)^count(==(3), answers)
    return [(isodd(count_ones(i & sign)) ? -whole : whole) * psi[xor(i, flip)+1] for i in 0:length(psi)-1]
end

"How the outer two of two pairs come out along x, y and z, for each answer about the middle two, one row each."
swap(first = 1, second = 1) = (@share first second; first * second .* TURNS .* ALIKE)

end
