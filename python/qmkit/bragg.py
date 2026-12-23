"""Atoms that take photons from one beam and give them to the other: Bragg diffraction (spec/api.md, `bragg`)."""

import cmath
import math

import numpy as np

from ._check import positive, positive_int

CUT = 5.0  # a Gaussian pulse is followed this many widths to either side
# Six stages of fourth order (Blanes and Moan 2002): shares of a step for the free phases and, between them, for the light.
_A = (0.0792036964311957, 0.353172906049774, -0.0420650803577195)
_B = (0.209515106613362, -0.143851773179818)
FREE = (*_A, 1 - 2 * (_A[0] + _A[1] + _A[2]), _A[2], _A[1], _A[0])
LIGHT = (*_B, 0.5 - _B[0] - _B[1], 0.5 - _B[0] - _B[1], _B[1], _B[0])
# The reburp pulse of Geen and Freeman (1991): its cosines, divided by their sum so that the peak is 1.
REBURP = tuple(a / 6.24 for a in (0.48, 1.03, 1.09, 1.59, 0.86, 0.44, 0.27, 0.17, 0.1, 0.08, 0.04, 0.04, 0.01, 0.02, 0, 0.02))


def _sine_integral(x):
    """∫ sin(u)/u du from 0 to x, by Simpson's rule."""
    n = 2 * math.ceil(100 + 20 * x)
    inner = math.fsum((4 if i % 2 else 2) * math.sin(x * i / n) * n / (x * i) for i in range(1, n))
    return (1 + math.sin(x) / x + inner) * x / (3 * n)


class Pulse:
    def __init__(self, order, rabi, width, shape="gaussian", step=0.05, zeros=3, tones=((1, 0, 0),)):
        positive_int(order=order)
        positive(width=width, step=step, zeros=zeros)
        self.tones = [tuple(float(v) for v in it) for it in tones]
        if not self.tones or not all(len(it) == 3 and all(map(math.isfinite, it)) for it in self.tones):
            raise ValueError("tones must be one or more of (share, rate, phase)")
        if not rabi >= 0:
            raise ValueError(f"rabi must not be negative, got {rabi!r}")
        shapes = {
            "gaussian": (CUT * width, math.sqrt(2 * math.pi) * width, width / 3, lambda t: math.exp(-t * t / (2 * width * width))),
            "sine": (width / 2, width / 2, width / 12, lambda t: math.cos(math.pi * t / width) ** 2),
            "square": (width / 2, width, math.inf, lambda t: 1.0),
            "sinc": (width / 2, width * _sine_integral(math.pi * zeros) / (math.pi * zeros) if shape == "sinc" else 0, width / (12 * max(zeros, 1)),
                     lambda t: float(np.sinc(2 * zeros * t / width))),
            "reburp": (width / 2, width * REBURP[0], width / 180,
                       lambda t: sum(a * math.cos(2 * math.pi * n * t / width) for n, a in enumerate(REBURP))),
        }
        if shape not in shapes:
            raise ValueError(f"shape must be one of {', '.join(shapes)}, got {shape!r}")
        half, area, smooth, self._rise = shapes[shape]
        self.order, self.rabi, self.width, self.shape, self.step = int(order), float(rabi), float(width), shape, float(step)
        self.start, self.end, self.area = -half, half, rabi * area
        self.zeros = float(zeros)
        self._smooth = smooth
        self._strongest = rabi * sum(abs(share) for share, _, _ in self.tones)

    def envelope(self, t):
        f = lambda v: self.rabi * self._rise(v) if abs(v) <= self.end else 0.0
        return f(t) if np.ndim(t) == 0 else np.array([f(float(v)) for v in np.ravel(t)]).reshape(np.shape(t))

    def _sum(self, t):
        """The sum of the tones at time t, without the envelope: what takes m to m + 2."""
        return sum(share * complex(math.cos(rate * t + phase), -math.sin(rate * t + phase)) for share, rate, phase in self.tones)

    def drive(self, t):
        out = self.envelope(t)
        return out * self._sum(t) if np.ndim(t) == 0 else out * np.array([self._sum(float(v)) for v in np.ravel(t)]).reshape(np.shape(t))

    def _reach(self, offset):
        """About the largest momentum that the light gives. Several tones can hand an atom on from one to the next, as far as any is resonant: at
        rate/4 − offset, halfway between two states."""
        far = max(max(abs(rate / 4), abs(rate / 4 - offset)) for _, rate, _ in self.tones)
        return math.sqrt(self._strongest + self.order ** 2) + max(abs(offset), far)

    def _most(self, offset):
        """The longest step: shorter for strong light, for neighbours far apart in energy and for fast tones, whose phase must not come round within
        one, and for short pulses."""
        s = self.step
        return min(s, min(40 * s, 8) / self._strongest if self._strongest else s, min(40 * s, 4) / (4 * (self._reach(offset) + 1)), self._smooth)

    def _basis(self, offset):
        """The states m, enough of them that none of the edge is ever reached, and the start, every atom in −order."""
        n = self.order
        more = 4 + math.ceil(max(self._reach(offset) - n, 0) / 2)
        m = 2 * np.arange(-more, n + more + 1) - n
        c = np.zeros(m.size, dtype=complex)
        c[more] = 1
        return m, c, more + n

    def _carry(self, offset, m, c, t0, t1):
        """The amplitudes `c` taken from t0 to t1, in equal steps."""
        if not t1 > t0:
            return c
        steps = max(math.ceil((t1 - t0) / self._most(offset) - 1e-9), 1)
        dt = (t1 - t0) / steps
        turn = [np.exp(-1j * a * dt * (m + offset) ** 2) for a in FREE]
        place = np.arange(m.size)
        for k in range(steps):
            t = t0 + k * dt
            for s in range(6):
                c = c * turn[s]
                t += FREE[s] * dt
                # A phase of the light is a phase between neighbours: it is taken out of the states and put back after.
                light = self._sum(t)
                wind = np.exp(1j * cmath.phase(light) * place) if light.imag else None
                if wind is not None:
                    c = c * wind.conj()
                # e^{−iθX} with X the step to either neighbour, halved, which is never longer than 1: its power series, to the last digit.
                angle = self.rabi * self._rise(t) * LIGHT[s] * dt * (light.real if wind is None else abs(light))
                term, size, j = c, 1.0, 0
                while True:
                    j += 1
                    size *= abs(angle) / j
                    if size < 1e-16:
                        break
                    both = np.zeros_like(term)
                    both[1:] += term[:-1]
                    both[:-1] += term[1:]
                    term = both * (-1j * angle / (2 * j))
                    c = c + term
                if wind is not None:
                    c = c * wind
            c = c * turn[6]
        return c

    def amplitudes(self, offset=0.0, t=None):
        m, c, _ = self._basis(offset)
        return {"orders": m, "psi": self._carry(offset, m, c, self.start, self.end if t is None else min(t, self.end))}

    def transfer(self, offset=0.0):
        def one(q):
            m, c, into = self._basis(q)
            return abs(self._carry(q, m, c, self.start, self.end)[into]) ** 2
        return one(offset) if np.ndim(offset) == 0 else np.array([one(float(q)) for q in offset])

    def trace(self, times, offset=0.0):
        m, c, _ = self._basis(offset)
        at, rows = self.start, []
        for t in times:
            to = min(max(t, self.start), self.end)
            if to < at:
                raise ValueError("times must not go back")
            c = self._carry(offset, m, c, at, to)
            at = to
            rows.append(np.abs(c) ** 2)
        return {"orders": m, "rows": np.array(rows).reshape(-1, m.size)}


pulse = Pulse


def effective_rabi(order, rabi):
    positive_int(order=order)
    out = float(rabi)
    for j in range(1, order):
        out *= rabi / (8 * j * j)
    return out


def two_level(order, rabi, time, offset=0.0):
    w = effective_rabi(order, rabi)
    total = w * w + (4 * order * np.asarray(offset, dtype=float)) ** 2
    out = np.where(total > 0, w * w / np.where(total > 0, total, 1), 0) * np.sin(np.sqrt(total) * time / 2) ** 2
    return float(out) if np.ndim(offset) == 0 else out
