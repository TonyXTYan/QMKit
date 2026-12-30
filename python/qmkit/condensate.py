"""A trapped Bose gas that condenses, and how it looks after a flight (spec/api.md, `condensate`)."""

import math
from sys import float_info

import numpy as np

from ._check import positive, scaled_product

ZETA2 = math.pi**2 / 6
ZETA3 = 1.2020569031595942
ZETA4 = math.pi**4 / 90
# ζ(0), ζ(−1), ζ(−3), … over the factorials that go with them, by power of ln z.
_LI2 = ((2, -1 / 4), (3, -1 / 72), (5, 1 / 14400), (7, -1 / 1270080), (9, 1 / 87091200), (11, -1 / 5269017600), (13, 691 / 32760 / 6227020800))
_LI3 = ((3, -1 / 12), (4, -1 / 288), (6, 1 / 86400), (8, -1 / 10160640), (10, 1 / 870912000), (12, -1 / 63228211200))
_LI4 = ((4, -1 / 48), (5, -1 / 1440), (7, 1 / 604800), (9, -1 / 91445760), (11, 1 / 9580032000), (13, -1 / 821966745600))


def _li(order, z):
    if z < 0.5:
        out, power, k = 0.0, z, 1
        while power > 1e-18 * z and k < 80:
            out += power / k**order
            k += 1
            power *= z
        return out
    u = math.log(z)
    if u == 0:
        return {2: ZETA2, 3: ZETA3, 4: ZETA4}[order]
    if order == 2:
        return ZETA2 + u * (1 - math.log(-u)) + sum(c * u**k for k, c in _LI2)
    if order == 3:
        return ZETA3 + ZETA2 * u + u * u / 2 * (1.5 - math.log(-u)) + sum(c * u**k for k, c in _LI3)
    return ZETA4 + ZETA3 * u + ZETA2 * u * u / 2 + u**3 / 6 * (11 / 6 - math.log(-u)) + sum(c * u**k for k, c in _LI4)


def polylog(order, z):
    if order not in (2, 3, 4):
        raise ValueError(f"order must be 2, 3 or 4, got {order}")
    v = np.asarray(z, dtype=float)
    if not (np.all(v >= 0) and np.all(v <= 1)):
        raise ValueError(f"z must lie in [0, 1], got {z}")
    out = np.array([_li(order, float(x)) for x in v.ravel()]).reshape(v.shape)
    return float(out) if v.ndim == 0 else out


def _bisect(f, lo, hi):
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if mid <= lo or mid >= hi:
            break
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def _flown(flight):
    if not flight >= 0:
        raise ValueError(f"flight must not be negative, got {flight}")


class Trap:
    def __init__(self, atoms, axial, radial, a=0.0, m=1.0, hbar=1.0):
        positive(atoms=atoms, axial=axial, radial=radial, m=m, hbar=hbar)
        if not a >= 0:
            raise ValueError(f"a must not be negative, got {a}")
        self.atoms, self.axial, self.radial, self.a, self.m, self.hbar = map(float, (atoms, axial, radial, a, m, hbar))
        self.omega = (axial * radial * radial) ** (1 / 3)
        self.length = math.sqrt(hbar / (m * self.omega))
        self.kTc = hbar * self.omega * (atoms / ZETA3) ** (1 / 3)
        self.eta = self.chemical(1.0) / self.kTc

    def chemical(self, share):
        """The Thomas–Fermi chemical potential with this share of the atoms condensed."""
        return 0.5 * self.hbar * self.omega * (15 * share * self.atoms * self.a / self.length) ** 0.4

    def _t(self, t):
        positive(t=t)
        return float(t)

    def fraction(self, t):
        t = self._t(t)
        if t >= 1:
            return 0.0
        k = ZETA2 / ZETA3 * self.eta * t * t
        return _bisect(lambda f: f + k * f**0.4 - (1 - t**3), 0.0, 1 - t**3) if k > 0 else 1 - t**3

    def fugacity(self, t):
        t = self._t(t)
        return 1.0 if t <= 1 else _bisect(lambda z: _li(3, z) - ZETA3 / t**3, 0.0, 1.0)

    def scales(self, flight):
        """How many times the condensate has grown along the axis and across it, after Castin and Dum."""
        _flown(flight)
        wa, wr = self.axial, self.radial
        if self.a == 0:
            return np.array([math.hypot(1, wa * flight), math.hypot(1, wr * flight)])
        n = max(1, math.ceil(50 * max(wa, wr) * flight))
        h = flight / n

        def pull(p, q):
            volume = p * q * q
            return wa * wa / (p * volume), wr * wr / (q * volume)

        p, q, u, v = 1.0, 1.0, 0.0, 0.0
        for _ in range(n):
            a1, b1 = pull(p, q)
            a2, b2 = pull(p + h / 2 * u, q + h / 2 * v)
            a3, b3 = pull(p + h / 2 * u + h * h / 4 * a1, q + h / 2 * v + h * h / 4 * b1)
            a4, b4 = pull(p + h * u + h * h / 2 * a2, q + h * v + h * h / 2 * b2)
            p, u = p + h * u + h * h / 6 * (a1 + a2 + a3), u + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
            q, v = q + h * v + h * h / 6 * (b1 + b2 + b3), v + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
        return np.array([p, q])

    def cloud(self, t, flight=0.0):
        _flown(flight)
        speed = math.sqrt(self._t(t) * self.kTc / self.m)
        return np.array([speed / w * math.hypot(1, w * flight) for w in (self.axial, self.radial)])

    def core(self, t, flight=0.0):
        share, grown = self.fraction(t), self.scales(flight)
        if self.a == 0:
            return np.array([math.sqrt(self.hbar / (2 * self.m * w)) * b for w, b in zip((self.axial, self.radial), grown)])
        speed = math.sqrt(2 * self.chemical(share) / self.m)
        return np.array([speed / w * b for w, b in zip((self.axial, self.radial), grown)])

    def column(self, x, y, t, flight=0.0):
        x, y = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (x, y))
        share, z = self.fraction(t), self.fugacity(t)
        sa, sr = self.cloud(t, flight)
        thermal = (1 - share) * self.atoms / (2 * math.pi * sa * sr * _li(3, z)) * polylog(
            2, z * np.exp(-((x[:, None] / sa) ** 2 + (y[None, :] / sr) ** 2) / 2))
        if share == 0:
            return {"thermal": thermal, "core": np.zeros_like(thermal)}
        ra, rr = self.core(t, flight)
        r2 = (x[:, None] / ra) ** 2 + (y[None, :] / rr) ** 2
        if self.a == 0:
            core = share * self.atoms / (2 * math.pi * ra * rr) * np.exp(-r2 / 2)
        else:
            core = 5 * share * self.atoms / (2 * math.pi * ra * rr) * np.maximum(1 - r2, 0) ** 1.5
        return {"thermal": thermal, "core": core}


trap = Trap


def slab_mode(height, coupling, density, k, profile="periodic", m=1.0, hbar=1.0):
    """Project the contact interaction onto a uniform or frozen sine profile.

    Density counts atoms per unit area. The frequency is angular and k may have either sign.
    """
    if profile not in ("periodic", "sine"):
        raise ValueError("profile must be periodic or sine")
    height = float(height)
    positive(height=height, density=density, m=m, hbar=hbar)
    if not all(map(math.isfinite, (height, coupling, density, k, m, hbar))) or coupling < 0:
        raise ValueError("slab_mode needs finite inputs and non-negative coupling")
    shape = 1.0 if profile == "periodic" else 1.5
    overlap = shape / height
    planar = scaled_product((shape, coupling), (height,))
    interaction = (density, coupling, shape)
    mu = scaled_product(interaction, (height,))
    # Take the square root before applying the full scale, even if mu rounded to zero.
    speed = scaled_product(interaction, (height, m), root=True)

    def frequency(q):
        # q is the outer wave number in abs(q) * hypot(speed, hbar * k / (2 * m)).
        sound = scaled_product((*interaction, q, q), (height, m), root=True)
        recoil = scaled_product((hbar, k, q), (2, m))
        return math.hypot(sound, recoil)

    omega = frequency(k)
    # The two terms can each round to zero even when their norm is representable.
    if k and omega < float_info.min:
        omega = frequency(float(k) / float_info.epsilon) * float_info.epsilon
    if not all(map(math.isfinite, (overlap, planar, mu, speed, omega))):
        raise ValueError("slab_mode result is outside the finite range")
    return dict(overlap=overlap, planar=planar, mu=mu, speed=speed, omega=omega)
