"""Shor's algorithm for small numbers: the register after the Fourier transform, and the arithmetic round it (spec/api.md, `shor`)."""

import cmath
import math

import numpy as np

from ._check import count_of

MOST_QUBITS = 26   # as in the browser, where products of two readings must stay exact in a double


def _moduli(base, modulus):
    count_of(2, 2 ** (MOST_QUBITS // 2), modulus=modulus)
    count_of(1, base=base)


def power(base, exponent, modulus):
    _moduli(base, modulus)
    count_of(0, exponent=exponent)
    return pow(int(base), int(exponent), int(modulus))


def order(base, modulus):
    _moduli(base, modulus)
    if math.gcd(base, modulus) != 1:
        raise ValueError(f"{base} and {modulus} share a factor, so no power of one is 1 modulo the other")
    r, v = 1, base % modulus
    while v != 1:
        v = v * base % modulus
        r += 1
    return r


def qubits(modulus):
    _moduli(1, modulus)
    t = 1
    while 2**t < modulus * modulus:
        t += 1
    return t


class Register:
    def __init__(self, period, qubits):
        count_of(1, MOST_QUBITS, qubits=qubits)
        self.qubits, self.size = int(qubits), 2 ** int(qubits)
        count_of(1, self.size, period=period)
        self.period = int(period)

    def teeth(self, offset=0):
        count_of(0, self.period - 1, offset=offset)
        return -((offset - self.size) // self.period)

    def _sum(self, reading, teeth):
        """Σ e^{2πi·j·y/size} over so many teeth: its size with a sign, and the phase that goes with it."""
        y = self.period * reading % self.size
        if y == 0:
            return float(teeth), 0.0
        turn = lambda n: math.pi * (n * y % (2 * self.size)) / self.size
        return math.sin(turn(teeth)) / math.sin(turn(1)), turn(teeth - 1)

    def amplitude(self, reading, offset=0, teeth=None):
        count_of(0, self.size - 1, reading=reading)
        most = self.teeth(offset)
        n = most if teeth is None else teeth
        count_of(1, most, teeth=n)
        size, phase = self._sum(reading, n)
        return cmath.rect(1, phase + 2 * math.pi * (offset * reading % self.size) / self.size) * size / math.sqrt(self.size * n)

    def probability(self, reading):
        count_of(0, self.size - 1, reading=reading)
        few, longer = divmod(self.size, self.period)   # so many offsets have one tooth more
        long, short = self._sum(reading, few + 1)[0], self._sum(reading, few)[0]
        return (longer * long**2 + (self.period - longer) * short**2) / self.size**2

    def probabilities(self):
        return np.array([self.probability(c) for c in range(self.size)])


register = Register


def convergents(reading, qubits, modulus):
    count_of(1, MOST_QUBITS, qubits=qubits)
    _moduli(1, modulus)
    count_of(0, 2**qubits - 1, reading=reading)
    out, (p0, q0, p1, q1), (a, b) = [], (0, 1, 1, 0), (int(reading), 2 ** int(qubits))
    while b:
        n = a // b
        p0, q0, p1, q1 = p1, q1, n * p1 + p0, n * q1 + q0
        a, b = b, a - n * b
        if q1 >= modulus:
            break
        out.append((p1, q1))
    return out


def period(reading, qubits, base, modulus):
    _moduli(base, modulus)
    return next((q for _, q in convergents(reading, qubits, modulus) if pow(base, q, modulus) == 1), 0)


def factors(base, period, modulus):
    _moduli(base, modulus)
    count_of(0, period=period)
    if period == 0 or period % 2:
        return []
    half = pow(base, period // 2, modulus)
    for v in (half - 1, half + 1):
        f = math.gcd(v, modulus)
        if 1 < f < modulus:
            return sorted((f, modulus // f))
    return []


def chance(base, modulus, qubits=None):
    qubits = globals()["qubits"](modulus) if qubits is None else qubits
    r = Register(order(base, modulus), qubits)
    total = 0.0
    for reading in range(r.size):
        p = r.probability(reading)
        if p > 1e-15 and factors(base, period(reading, qubits, base, modulus), modulus):
            total += p
    return total
