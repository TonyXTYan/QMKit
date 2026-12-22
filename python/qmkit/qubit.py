"""A driven two-level system on the Bloch sphere (spec/api.md, `qubit`)."""

import math

from ._check import positive


def bloch(c0, c1):
    c0, c1 = complex(c0), complex(c1)
    total = abs(c0) ** 2 + abs(c1) ** 2
    if total == 0:
        raise ValueError("the zero state has no Bloch vector")
    w = c0.conjugate() * c1
    return (2 * w.real / total, 2 * w.imag / total, (abs(c0) ** 2 - abs(c1) ** 2) / total)


def rotate(v, omega, delta, phase, t):
    x, y, z = (float(c) for c in v)
    w = math.hypot(omega, delta)
    if w == 0:
        return (x, y, z)
    ax, ay, az = omega * math.cos(phase) / w, omega * math.sin(phase) / w, delta / w
    c, s = math.cos(w * t), math.sin(w * t)
    d = (ax * x + ay * y + az * z) * (1 - c)
    return (x * c + (ay * z - az * y) * s + ax * d,
            y * c + (az * x - ax * z) * s + ay * d,
            z * c + (ax * y - ay * x) * s + az * d)


def p1(v):
    return (1 - v[2]) / 2


def rabi(omega, delta, t):
    w = math.hypot(omega, delta)
    return 0.0 if w == 0 else (omega / w * math.sin(w * t / 2)) ** 2


def ramsey(omega, delta, wait):
    positive(omega=omega)
    w = math.hypot(omega, delta)
    half = w * math.pi / (4 * omega)
    turn = delta * wait / 2
    inner = math.cos(turn) * math.cos(half) - delta / w * math.sin(turn) * math.sin(half)
    return (2 * omega / w * math.sin(half) * inner) ** 2
