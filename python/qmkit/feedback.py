"""An oscillator whose position is watched all the time, and a force that answers (spec/api.md, `feedback`)."""

import math

from ._check import positive, scaled_product


def _number(name, v, least=-math.inf):
    v = float(v)
    if not (math.isfinite(v) and v >= least):
        raise ValueError(f"{name} must be a finite number{'' if least == -math.inf else f' from {least:g}'}, got {v!r}")
    return v


def _less(a):
    """a − sin a, without the loss of digits where a is small."""
    if abs(a) > 0.5:
        return a - math.sin(a)
    term = total = a**3 / 6
    k = 4
    while abs(term) > 1e-17 * abs(total):
        term *= -a * a / (k * (k + 1))
        total += term
        k += 2
    return total


class Oscillator:
    """Its state is Gaussian: the means `x` and `p`, the variances `xx` and `pp`, and the covariance `xp`.

    The measurement is the jump √strength·x: it kicks p by ħ²·strength a unit of time, and its record is x with white noise of density
    1/(4·efficiency·strength). `heating` kicks p as so much more strength would, and nobody sees it."""

    def __init__(self, strength, efficiency=1.0, heating=0.0, omega=1.0, m=1.0, hbar=1.0):
        positive(strength=strength, omega=omega, m=m, hbar=hbar)
        if not 0 < efficiency <= 1:
            raise ValueError(f"efficiency must lie in (0, 1], got {efficiency!r}")
        self.strength, self.efficiency, self.heating = float(strength), float(efficiency), _number("heating", heating, 0)
        self.omega, self.m, self.hbar = float(omega), float(m), float(hbar)
        kick, seen, spring = self._kick, self._seen, self.m * self.omega**2
        # Where the filter settles: 4ηk·xp² + 2mω²·xp = ħ²(k + heating), written so that it keeps its digits when little is seen.
        xp = kick / (spring + math.sqrt(spring**2 + seen * kick))
        xx = math.sqrt(2 * xp / (seen * self.m))
        self.variances = {"xx": xx, "pp": self.m * xx * (spring + seen * xp), "xp": xp}
        self.purity = math.sqrt(self.efficiency * self.strength / (self.strength + self.heating))
        self.floor = spring * xx + seen * xx * xp / 2 + self.omega * xp

    @property
    def _kick(self):
        return self.hbar**2 * (self.strength + self.heating)

    @property
    def _seen(self):
        return 4 * self.efficiency * self.strength

    def thermal(self, nbar=0.0):
        n = _number("nbar", nbar, 0) + 0.5
        return {"x": 0.0, "p": 0.0, "xx": n * self.hbar / (self.m * self.omega), "pp": n * self.hbar * self.m * self.omega, "xp": 0.0}

    def energy(self, state):
        x, p, xx, pp, _ = self._read(state)
        return (p * p + pp) / (2 * self.m) + self.m * self.omega**2 * (x * x + xx) / 2

    def stepper(self, dt):
        return Stepper(self, dt)

    def control(self, gain, stiffness=None):
        return Control(self, gain, stiffness)

    def _read(self, state):
        x, p, xx, pp, xp = (_number(k, state[k]) for k in ("x", "p", "xx", "pp", "xp"))
        if not (xx > 0 and pp > 0 and xx * pp - xp * xp >= self.hbar**2 / 4 * (1 - 1e-9)):
            raise ValueError("no state has these variances: xx·pp − xp² must be at least ħ²/4")
        return x, p, xx, pp, xp


class Stepper:
    """Steps of dt, each with a force that holds still. The record is the mean of a step, and the state is what follows from the records so far,
    for steps of any length."""

    def __init__(self, atom, dt):
        positive(dt=dt)
        self.dt, self._atom = float(dt), atom
        w, m, a = atom.omega, atom.m, atom.omega * dt
        c, s, v = math.cos(a), math.sin(a), 2 * math.sin(a / 2) ** 2  # v = 1 − cos
        self._move = (c, s / (m * w)), (-m * w * s, c)
        self._area = s / w, v / (m * w * w)  # ∫x dt over the step is this much of x and p at its start
        self._push = v / (m * w * w), s / w, _less(a) / (m * w**3)  # what one unit of force adds to x, p and the area
        # Kicks of p that come during the step, on x, p and the area.
        k, one, two = atom._kick / w, _less(a), _less(2 * a) / 4
        self._stir = (k * two / (m * w) ** 2, k * (a - two), k * s * s / (2 * m * w),
                      k * v * v / (2 * m * m * w**3), k * (two - one) / (m * w * w), k * (2 * one - two) / (m * w * w) ** 2)

    def _ahead(self, state, force):
        """The state after the step if nobody looked, the area, its variance, and how it goes together with x and p."""
        x, p, xx, pp, xp = self._atom._read(state)
        force = _number("force", force)
        (a, b), (c, d) = self._move
        e, f = self._area
        qxx, qpp, qxp, qxy, qpy, qyy = self._stir
        fx, fp, fy = self._push
        ux, up = xx * e + xp * f, xp * e + pp * f
        means = a * x + b * p + fx * force, c * x + d * p + fp * force
        spreads = (a * a * xx + 2 * a * b * xp + b * b * pp + qxx, c * c * xx + 2 * c * d * xp + d * d * pp + qpp,
                   a * c * xx + (a * d + b * c) * xp + b * d * pp + qxp)
        noise = self.dt / self._atom._seen
        return means, spreads, e * x + f * p + fy * force, e * ux + f * up + qyy + noise, (a * ux + b * up + qxy, c * ux + d * up + qpy)

    def _after(self, ahead, off):
        """Once the area has turned out to be so far off what was expected."""
        (x, p), (xx, pp, xp), _, var, (gx, gp) = ahead
        return {"x": x + gx / var * off, "p": p + gp / var * off, "xx": xx - gx * gx / var, "pp": pp - gp * gp / var, "xp": xp - gx * gp / var}

    def follow(self, state, record, force=0.0):
        ahead = self._ahead(state, force)
        return self._after(ahead, _number("record", record) * self.dt - ahead[2])

    def step(self, state, noise, force=0.0):
        ahead = self._ahead(state, force)
        off = _number("noise", noise) * math.sqrt(ahead[3])
        return {"state": self._after(ahead, off), "record": (ahead[2] + off) / self.dt}


class Control:
    """The force −gain·p − m·stiffness·x at the expected place and momentum, and what it comes to in the long run."""

    def __init__(self, atom, gain, stiffness=None):
        self.gain = _number("gain", gain, 0)
        if not self.gain > 0:
            raise ValueError("gain must be positive")
        w, m, (xx, _, xp), seen = atom.omega, atom.m, atom.variances.values(), atom._seen
        root = math.sqrt(4 * w * w + self.gain**2)
        self.stiffness = w * self.gain**2 / (root + 2 * w) if stiffness is None else _number("stiffness", stiffness)
        pull = w * w + self.stiffness
        if not pull > 0:
            raise ValueError("stiffness must be above −omega²")
        self._m = m
        # How far the expected place and momentum still wander, stirred by the record's noise: 0 = As + sAᵀ + bbᵀ.
        bx, bp = seen * xx * xx, seen * xp * xp  # b², and the product of the two is seen·xx·xp
        between = -m * bx / 2
        pp = (bp + m * m * pull * bx) / (2 * self.gain)
        self.wander = {"xx": (pp / m + self.gain * m * bx / 2 + seen * xx * xp) / (m * pull), "pp": pp, "xp": between}
        v = atom.variances
        self.spread = {k: v[k] + self.wander[k] for k in v}
        self.energy = self.spread["pp"] / (2 * m) + m * w * w * self.spread["xx"] / 2

    def force(self, state):
        return -self.gain * _number("p", state["p"]) - self._m * self.stiffness * _number("x", state["x"])


def oscillator(strength, efficiency=1.0, heating=0.0, omega=1.0, m=1.0, hbar=1.0):
    return Oscillator(strength, efficiency, heating, omega, m, hbar)


def filtered_moments(omega, gain, bandwidth, noise, m=1.0):
    """Stationary moments of displacement, velocity and filtered position.

    Detector noise of the given two-sided intensity is the only drive. The acceleration
    opposes the derivative of the filter output, with no delay or quantum back-action.
    """
    positive(omega=omega, gain=gain, bandwidth=bandwidth, m=m)
    omega, gain, bandwidth, noise, m = (_number(key, v, 0) for key, v in (
        ("omega", omega), ("gain", gain), ("bandwidth", bandwidth), ("noise", noise), ("m", m)))
    xx = scaled_product((gain, noise, 0.5))
    zz = scaled_product((bandwidth, noise, 0.5))
    vz = -scaled_product((gain, bandwidth, noise, 0.5))
    # Normalise both terms of omega² + gain * bandwidth before adding.
    scale = max(omega, math.sqrt(gain) * math.sqrt(bandwidth))
    spring = (omega / scale)**2
    extra = scaled_product((gain, bandwidth), (scale, scale))
    velocity = (gain, noise, scale, scale)
    vv = scaled_product((*velocity, spring + extra, 0.5))
    # The mass can restore a scale lost in the rounded covariances.
    displacement = (m, gain, noise, omega, omega)
    inferred = scaled_product((*displacement, 0.5))
    potential = scaled_product((*displacement, 0.25))
    kinetic = scaled_product((*velocity, spring + extra, m, 0.25))
    total = scaled_product((*velocity, 2 * spring + extra, m, 0.25))
    if not all(map(math.isfinite, (xx, zz, vz, vv, inferred, total))):
        raise ValueError("filtered_moments result is outside the finite range")
    return dict(xx=xx, xv=0.0, xz=0.0, vv=vv, vz=vz, zz=zz, potential=potential,
                kinetic=kinetic, total=total, inferred=inferred)
