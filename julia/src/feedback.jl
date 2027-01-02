"An oscillator whose position is watched all the time, and a force that answers. Its states are `(x, p, xx, pp, xp)`: means, variances and covariance."
module Feedback

import ..QMKit: Model, control, energy, floats, follow, force, invalid, scaled_product, step, stepper, thermal, @nonnegative, @positive

"Stationary moments for feedback against the derivative of a noisy, filtered position."
function filtered_moments(; omega, gain, bandwidth, noise, m = 1)
    @positive omega gain bandwidth m
    @nonnegative noise
    omega, gain, bandwidth, noise, m = floats(omega, gain, bandwidth, noise, m)
    all(isfinite, (omega, gain, bandwidth, noise, m)) || invalid("filtered_moments needs finite numbers")
    half, quarter = oftype(m, 0.5), oftype(m, 0.25)
    xx = scaled_product((gain, noise, half))
    zz = scaled_product((bandwidth, noise, half))
    vz = -scaled_product((gain, bandwidth, noise, half))
    # Normalise both terms of omega² + gain * bandwidth before adding.
    scale = max(omega, sqrt(gain) * sqrt(bandwidth))
    spring = (omega / scale)^2
    extra = scaled_product((gain, bandwidth), (scale, scale))
    velocity = (gain, noise, scale, scale)
    vv = scaled_product((velocity..., spring + extra, half))
    # The mass can restore a scale lost in the rounded covariances.
    displacement = (m, gain, noise, omega, omega)
    inferred = scaled_product((displacement..., half))
    potential = scaled_product((displacement..., quarter))
    kinetic = scaled_product((velocity..., spring + extra, m, quarter))
    total = scaled_product((velocity..., 2 * spring + extra, m, quarter))
    all(isfinite, (xx, zz, vz, vv, inferred, total)) || invalid("filtered_moments result is outside the finite range")
    return (; xx, xv = zero(xx), xz = zero(xx), vv, vz, zz, potential, kinetic, total, inferred)
end

const State = NamedTuple{(:x, :p, :xx, :pp, :xp)}

finite(name, v) = isfinite(v) ? float(v) : invalid("$name must be a finite number, got $v")

"`a − sin a`, without the loss of digits where `a` is small."
function less_sine(a)
    abs(a) > 0.5 && return a - sin(a)
    term = total = a^3 / 6
    k = 4
    while abs(term) > eps(typeof(a)) / 20 * abs(total)
        term *= -a^2 / (k * (k + 1))
        total += term
        k += 2
    end
    return total
end

struct Oscillator{T} <: Model
    strength::T
    efficiency::T
    heating::T
    omega::T
    m::T
    hbar::T
    variances::NamedTuple{(:xx, :pp, :xp),NTuple{3,T}}
    purity::T
    floor::T
end

"""
The measurement is the jump `√strength·x`: it kicks `p` by `ħ²·strength` a unit of time, and its record is `x` with white noise of density
`1/(4·efficiency·strength)`. `heating` kicks `p` as so much more strength would, and nobody sees it. `variances` are where the filter settles, and
`floor` is the least energy that any force can hold.
"""
function oscillator(; strength, efficiency = 1, heating = 0, omega = 1, m = 1, hbar = 1)
    @positive strength omega m hbar
    0 < efficiency <= 1 || invalid("efficiency must lie in (0, 1], got $efficiency")
    @nonnegative heating
    finite("heating", heating)
    strength, efficiency, heating, omega, m, hbar = floats(strength, efficiency, heating, omega, m, hbar)
    kick, seen, spring = hbar^2 * (strength + heating), 4 * efficiency * strength, m * omega^2
    # 4ηk·xp² + 2mω²·xp = ħ²(k + heating), written so that it keeps its digits when little is seen.
    xp = kick / (spring + sqrt(spring^2 + seen * kick))
    xx = sqrt(2 * xp / (seen * m))
    return Oscillator(strength, efficiency, heating, omega, m, hbar, (xx = xx, pp = m * xx * (spring + seen * xp), xp = xp),
                      sqrt(efficiency * strength / (strength + heating)), spring * xx + seen * xx * xp / 2 + omega * xp)
end
kick(o::Oscillator) = o.hbar^2 * (o.strength + o.heating)
seen(o::Oscillator) = 4 * o.efficiency * o.strength

"The state in thermal balance with `nbar` quanta, at rest in the middle."
function thermal(o::Oscillator, nbar = 0)
    @nonnegative nbar
    n = finite("nbar", nbar) + 1 / 2
    return (x = zero(n), p = zero(n), xx = n * o.hbar / (o.m * o.omega), pp = n * o.hbar * o.m * o.omega, xp = zero(n))
end

function check(o, state)
    all(name -> hasproperty(state, name), (:x, :p, :xx, :pp, :xp)) || invalid("a state has x, p, xx, pp and xp, got $state")
    foreach(name -> finite(name, getproperty(state, name)), (:x, :p, :xx, :pp, :xp))
    (; xx, pp, xp) = state
    xx > 0 && pp > 0 && xx * pp - xp^2 >= o.hbar^2 / 4 * (1 - 1e-9) || invalid("no state has these variances: xx·pp − xp² must be at least ħ²/4")
    return state
end
energy(o::Oscillator, state) = (check(o, state); (state.p^2 + state.pp) / 2o.m + o.m * o.omega^2 * (state.x^2 + state.xx) / 2)

struct Stepper{T} <: Model
    atom::Oscillator{T}
    dt::T
    turn::NTuple{4,T}
    area::NTuple{2,T}       # ∫x dt over the step is this much of x and p at its start
    push::NTuple{3,T}       # what one unit of force adds to x, p and the area
    stir::NTuple{6,T}       # what kicks of p add: xx, pp, xp, x with the area, p with it, and the area's own
end
"Steps of `dt` for `qm.step(stepper, state, noise; force)` and `qm.follow(stepper, state, record; force)`. The record is the mean of a step."
function stepper(o::Oscillator, dt)
    @positive dt
    w, m, a = o.omega, o.m, o.omega * dt
    s, c = sincos(a)
    v = 2 * sin(a / 2)^2                                  # 1 − cos
    k, one, two = kick(o) / w, less_sine(a), less_sine(2a) / 4
    return Stepper(o, oftype(w, dt), (c, s / (m * w), -m * w * s, c), (s / w, v / (m * w^2)), (v / (m * w^2), s / w, one / (m * w^3)),
                   (k * two / (m * w)^2, k * (a - two), k * s^2 / (2 * m * w), k * v^2 / (2 * m^2 * w^3), k * (two - one) / (m * w^2),
                    k * (2 * one - two) / (m * w^2)^2))
end

"The state after the step if nobody looked, the area, its variance, and how it goes together with x and p."
function ahead(s::Stepper, state, force)
    (; x, p, xx, pp, xp) = check(s.atom, state)
    finite("force", force)
    (a, b, c, d), (e, f), (fx, fp, fy), (qxx, qpp, qxp, qxy, qpy, qyy) = s.turn, s.area, s.push, s.stir
    ux, up = xx * e + xp * f, xp * e + pp * f
    return (x = a * x + b * p + fx * force, p = c * x + d * p + fp * force, xx = a^2 * xx + 2 * a * b * xp + b^2 * pp + qxx,
            pp = c^2 * xx + 2 * c * d * xp + d^2 * pp + qpp, xp = a * c * xx + (a * d + b * c) * xp + b * d * pp + qxp,
            area = e * x + f * p + fy * force, vary = e * ux + f * up + qyy + s.dt / seen(s.atom), gx = a * ux + b * up + qxy, gp = c * ux + d * up + qpy)
end
"Once the area has turned out to be so far off what was expected."
after((; x, p, xx, pp, xp, vary, gx, gp), off) =
    (x = x + gx / vary * off, p = p + gp / vary * off, xx = xx - gx^2 / vary, pp = pp - gp^2 / vary, xp = xp - gx * gp / vary)

"The state after a step with this record, under a `force` that held still."
function follow(s::Stepper, state, record; force = 0)
    at = ahead(s, state, force)
    return after(at, finite("record", record) * s.dt - at.area)
end
"`(state, record)` after a step, with the record that the normal number `noise` makes."
function step(s::Stepper, state, noise::Real; force = 0)
    at = ahead(s, state, force)
    off = finite("noise", noise) * sqrt(at.vary)
    return (state = after(at, off), record = (at.area + off) / s.dt)
end

struct Control{T} <: Model
    gain::T
    stiffness::T
    wander::NamedTuple{(:xx, :pp, :xp),NTuple{3,T}}
    spread::NamedTuple{(:xx, :pp, :xp),NTuple{3,T}}
    energy::T
    m::T
end
"""
The force `−gain·p − m·stiffness·x` at the expected place and momentum. Without a `stiffness` it is the one that goes with this gain where the energy
is made least at a price on force. `wander` is how far the expected place and momentum still go, `spread` that and the state's own, and `energy` what
it all comes to in the long run.
"""
function control(o::Oscillator, gain; stiffness = nothing)
    @positive gain
    finite("gain", gain)
    w, m = o.omega, o.m
    gain = oftype(w, gain)
    stiffness = oftype(w, stiffness === nothing ? w * gain^2 / (sqrt(4 * w^2 + gain^2) + 2w) : finite("stiffness", stiffness))
    pull = w^2 + stiffness
    pull > 0 || invalid("stiffness must be above −omega²")
    (; xx, pp, xp) = o.variances
    # Stirred by the record's noise: 0 = As + sAᵀ + bbᵀ. These are b², and the product of the two is seen·xx·xp.
    bx, bp = seen(o) * xx^2, seen(o) * xp^2
    wide = (bp + m^2 * pull * bx) / (2 * gain)
    wander = (xx = (wide / m + gain * m * bx / 2 + seen(o) * xx * xp) / (m * pull), pp = wide, xp = -m * bx / 2)
    spread = (xx = xx + wander.xx, pp = pp + wide, xp = xp + wander.xp)
    return Control(gain, stiffness, wander, spread, spread.pp / 2m + m * w^2 * spread.xx / 2, m)
end
force(c::Control, state) = -c.gain * finite("p", state.p) - c.m * c.stiffness * finite("x", state.x)

end
