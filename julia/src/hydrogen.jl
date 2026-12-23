struct Hydrogen{T} <: Model
    Z::T
    m::T
    k::T
    hbar::T
    a::T
end

"""
    hydrogen(; Z = 1, m = 1, k = 1, hbar = 1)

One electron and a fixed point charge, `V = −Zk/r`. The defaults are atomic units.
"""
function hydrogen(; Z = 1, m = 1, k = 1, hbar = 1)
    @positive Z m k hbar
    Z, m, k, hbar = floats(Z, m, k, hbar)
    return Hydrogen(Z, m, k, hbar, hbar^2 / (m * k * Z))
end

numbers(n::Integer, l::Integer, m::Integer = 0) =
    n >= 1 && 0 <= l < n && abs(m) <= l ? (n, l, m) : invalid("need n >= 1, 0 <= l < n and |m| <= l, got $n, $l, $m")
state_numbers(state) = length(state) == 3 ? numbers(state...) : invalid("a state is (n, l, m), got $state")

energy(h::Hydrogen, n::Integer) = (numbers(n, 0); -h.k * h.Z / (2 * h.a * n^2))
mean_r(h::Hydrogen, n::Integer, l::Integer) = (numbers(n, l); h.a * (3 * n^2 - l * (l + 1)) / 2)

"`R_nl(r)`, positive near the origin, with `∫R²r²dr = 1`."
function radial(h::Hydrogen, n::Integer, l::Integer, r::Real)
    numbers(n, l)
    rho = 2 * r / (n * h.a)
    # rho^l √((n−l−1)!/(n+l)!) a factor at a time, times the associated Laguerre polynomial L_{n−l−1}^{2l+1} by its recurrence.
    before, now, power = zero(rho), one(rho), -rho / 2
    for j in 1:l
        before, now, power = tame(before, now * rho / sqrt(oftype(rho, n^2 - j^2)), power)
    end
    for q in 0:n-l-2
        before, now, power = tame(now, ((2q + 2l + 2 - rho) * now - (q + 2l + 1) * before) / (q + 1), power)
    end
    return sqrt((2 / (n * h.a))^3 / 2) / n * now * exp(power)
end

"The part of `Y_lm` that depends on `u = cos θ`, with its normalisation and the Condon–Shortley sign."
function polar(h::Hydrogen, l::Integer, m::Integer, u::Real)
    numbers(l + 1, l, m)
    u = float(first(promote(u, h.a)))
    T = typeof(u)
    q = abs(m)
    s = sqrt(max(1 - u^2, 0))
    before, now, power = zero(s), one(s), zero(s)
    for j in 1:q
        before, now, power = tame(before, -now * s * sqrt(1 + 1 / T(2j)), power)
    end
    for j in q+1:l
        back = j == q + 1 ? zero(T) : sqrt(T((j - 1)^2 - q^2) / (4 * (j - 1)^2 - 1))
        before, now, power = tame(now, sqrt(T(4 * j^2 - 1) / (j^2 - q^2)) * (u * now - back * before), power)
    end
    return (m < 0 && isodd(q) ? -now : now) * exp(power) / sqrt(4 * T(π))
end

"`R_nl Y_lm` for `state = (n, l, m)` at a point."
function psi(h::Hydrogen, state, x::Real, y::Real, z::Real)
    n, l, m = state_numbers(state)
    r = hypot(x, y, z)
    return radial(h, n, l, r) * polar(h, l, m, r > 0 ? z / r : one(r)) * cis(m * atan(y, x))
end

"`∫ R₁ r³ R₂ dr`, by the trapezoid rule in `ln r`, which converges exponentially."
function r_matrix(h::Hydrogen, n1::Integer, l1::Integer, n2::Integer, l2::Integer)
    numbers(n1, l1), numbers(n2, l2)
    n = max(n1, n2)
    # In ln r the product swings with up to n1 + n2, and the points have to be closer than one swing. Here at least three fall into each.
    per = max(64, n)
    return sum(-10*per:ceil(Int, per * log(n * (4n + 80)))) do j
        r = h.a * exp(oftype(h.a, j) / per)
        radial(h, n1, l1, r) * radial(h, n2, l2, r) * r^4 / per
    end
end

"`⟨s1|(x, y, z)|s2⟩` for two states `(n, l, m)`: three complex numbers."
function position_matrix(h::Hydrogen{T}, s1, s2) where {T}
    (n1, l1, m1), (n2, l, m) = state_numbers(s1), state_numbers(s2)
    none = zero(Complex{T})
    abs(l1 - l) == 1 && abs(m1 - m) <= 1 || return (none, none, none)
    up = l1 == l + 1
    size = r_matrix(h, n1, l1, n2, l) / sqrt(T(up ? (2l + 1) * (2l + 3) : (2l - 1) * (2l + 1)))
    m1 == m && return (none, none, complex(size * sqrt(T(up ? (l + 1)^2 - m^2 : l^2 - m^2))))
    # From (x ± iy)/r, which raises or lowers m by one.
    way = m1 - m
    w = up ? -way * sqrt(T((l + way * m + 1) * (l + way * m + 2))) : way * sqrt(T((l - way * m) * (l - way * m - 1)))
    return (complex(size * w / 2), complex(zero(T), -way * size * w / 2), none)
end
