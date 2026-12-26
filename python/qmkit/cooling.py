"""Atoms in six beams of light and a quadrupole field: the push of the light, and what it cools to (spec/api.md, `cooling`)."""

import math

from ._check import positive


def _number(name, v, least=-math.inf):
    v = float(v)
    if not (math.isfinite(v) and v >= least):
        raise ValueError(f"{name} must be a finite number{'' if least == -math.inf else f' from {least:g}'}, got {v!r}")
    return v


def _three(name, v):
    v = [_number(name, a) for a in v]
    if len(v) != 3:
        raise ValueError(f"{name} must have three parts, got {len(v)}")
    return v


class LightTrap:
    """Six beams along x, y and z, and a field moment·gradient·(−x/2, −y/2, z). The atom has one state below and three above, m = −1, 0 and 1.

    Each beam is split into the parts that drive the three lines, about the direction of the field at the atom. Every part takes
    γ/2 · s/(1 + full + 4δ²/γ²) photons a unit of time. `full` is all the light, each part of it counted by how close it is in the atom's eyes."""

    def __init__(self, detuning, saturation, gradient=0.0, waist=math.inf, moment=1.0, gamma=1.0, k=1.0, hbar=1.0):
        positive(saturation=saturation, waist=waist, gamma=gamma, k=k, hbar=hbar)
        self.detuning, self.saturation, self.gradient = _number("detuning", detuning), _number("saturation", saturation), _number("gradient", gradient)
        self.waist, self.moment = float(waist), _number("moment", moment)
        self.gamma, self.k, self.hbar = float(gamma), float(k), float(hbar)
        d, full = self.detuning / self.gamma, 1 + 6 * self.saturation
        self.damping = -8 * self.hbar * self.k**2 * self.saturation * d / (full + 4 * d * d) ** 2
        self.stiffness = self.damping * self.moment * self.gradient / (self.hbar * self.k)
        self.kT = self.hbar * self.gamma * (full + 4 * d * d) / (-8 * d) if d < 0 else math.inf

    def rates(self, position, velocity):
        x, y, z = position = _three("position", position)
        velocity = _three("velocity", velocity)
        shift = self.moment * self.gradient / (self.hbar * self.gamma)
        field = [-shift * x / 2, -shift * y / 2, shift * z]
        size = math.sqrt(sum(b * b for b in field))
        parts = []                                                        # the beam, how much light, and its detuning in linewidths
        for axis in range(3):
            off = sum(a * a for i, a in enumerate(position) if i != axis)
            bright = self.saturation * math.exp(-2 * off / self.waist**2)
            along = field[axis] / size if size else float(axis == 2)
            turn = along if axis == 2 else -along                         # the light on the axis of the coils turns the other way
            doppler = self.k * velocity[axis] / self.gamma
            for side, sign in enumerate((1, -1)):
                for q, share in ((1, (1 + sign * turn) ** 2 / 4), (0, (1 - along * along) / 2), (-1, (1 - sign * turn) ** 2 / 4)):
                    parts.append((2 * axis + side, bright * share, self.detuning / self.gamma - sign * doppler - q * size))
        wide = 1 + sum(s for _, s, _ in parts) / 2
        out = [0.0] * 6
        for beam, s, d in parts:
            full = sum(t / (1 + 4 * (d - e) ** 2 / wide) for _, t, e in parts)
            out[beam] += self.gamma / 2 * s / (1 + full + 4 * d * d)
        return out

    def force(self, position, velocity):
        r = self.rates(position, velocity)
        return [self.hbar * self.k * (r[2 * i] - r[2 * i + 1]) for i in range(3)]


def trap(detuning, saturation, gradient=0.0, waist=math.inf, moment=1.0, gamma=1.0, k=1.0, hbar=1.0):
    return LightTrap(detuning, saturation, gradient, waist, moment, gamma, k, hbar)


def coldest(saturation=0.0, gamma=1.0, hbar=1.0):
    saturation = _number("saturation", saturation, 0)
    positive(gamma=gamma, hbar=hbar)
    wide = math.sqrt(1 + 6 * saturation)
    return {"detuning": -gamma * wide / 2, "kT": hbar * gamma * wide / 2}
