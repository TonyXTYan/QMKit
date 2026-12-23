"Sending a qubit's state with a shared pair and two bits. Alice's answers are 0 to 3."
module Teleport

import ..QMKit: invalid, @share, @within

# What each of the four answers has done to Bob's arrow: nothing, or half a turn about z, x or y.
const TURNS = [1 1 1; -1 -1 1; 1 -1 -1; -1 1 -1]

arrow(v) = length(v) == 3 && sum(abs2, v) <= 1 + 1e-9 ? collect(float.(v)) : invalid("a state is an arrow of three numbers, no longer than 1")

"Bob's arrow after each answer, one row each, before he does anything. Answer 0 is the first row."
arrows(v, quality = 1) = (@share quality; quality .* TURNS .* transpose(arrow(v)))

"What Bob does when he hears the answer: the same half turn again."
fix(v, answer::Integer) = (@within 0 <= answer <= 3; TURNS[answer+1, :] .* arrow(v))

"How well the state that arrives matches a pure one that was sent."
fidelity(quality = 1) = (@share quality; (1 + quality) / 2)

end
