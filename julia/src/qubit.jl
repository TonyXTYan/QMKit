"A driven two-level system on the Bloch sphere. State 0 is the north pole."
module Qubit

import ..QMKit: invalid, @positive

"The Bloch vector `(x, y, z)` of a state."
function bloch(c0, c1)
    all = abs2(c0) + abs2(c1)
    all > 0 || invalid("the zero state has no Bloch vector")
    w = conj(c0) * c1
    return (2 * real(w) / all, 2 * imag(w) / all, (abs2(c0) - abs2(c1)) / all)
end

"The arrow `v` after a time `t` in a drive of strength `omega`, `delta` off resonance: an exact turn about `(Ω cos φ, Ω sin φ, Δ)`."
function rotate(v; omega, delta, phase, t)
    length(v) == 3 || invalid("an arrow is (x, y, z), got $v")
    x, y, z = float.(Tuple(v))
    w = hypot(omega, delta)
    w == 0 && return (x, y, z)
    ax, ay, az = omega * cos(phase) / w, omega * sin(phase) / w, delta / w
    s, c = sincos(w * t)
    d = (ax * x + ay * y + az * z) * (1 - c)
    return (x * c + (ay * z - az * y) * s + ax * d, y * c + (az * x - ax * z) * s + ay * d, z * c + (ax * y - ay * x) * s + az * d)
end

"The probability of state 1."
p1(v) = (1 - v[3]) / 2

"`p1` from state 0 after a time `t`: `Ω²/W² sin²(Wt/2)`, `W = √(Ω² + Δ²)`."
rabi(; omega, delta, t) = (w = hypot(omega, delta); w == 0 ? w : (omega / w * sin(w * t / 2))^2)

"`p1` from state 0 after two pulses of length `π/(2Ω)`, `wait` apart."
function ramsey(; omega, delta, wait)
    @positive omega
    w = hypot(omega, delta)
    half, turn = w * π / (4 * omega), delta * wait / 2
    return (2 * omega / w * sin(half) * (cos(turn) * cos(half) - delta / w * sin(turn) * sin(half)))^2
end

end
