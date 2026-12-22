"""Grover's search, step by step and between the steps (spec/api.md, `grover`)."""

import cmath
import math

from ._check import count_of


class Search:
    def __init__(self, items, marked=1):
        count_of(1, items=items)
        count_of(1, items, marked=marked)
        self.items, self.marked = int(items), int(marked)
        self.angle = math.asin(math.sqrt(marked / items))
        # The nearest whole step to the top of the first hump; of two that tie, the earlier.
        self.best = max(0, math.ceil(math.pi / (4 * self.angle) - 1 - 1e-9))

    def amplitudes(self, steps):
        if not steps >= 0:
            raise ValueError(f"steps must not be negative, got {steps}")
        whole = math.floor(steps)
        part = steps - whole
        c, s = math.cos(self.angle), math.sin(self.angle)
        a = (2 * whole + 1) * self.angle
        # Along the even sum of the other items, and along that of the marked ones.
        rest = complex(math.cos(a))
        marked = math.sin(a) * cmath.exp(2j * math.pi * min(part, 0.5))
        if part > 0.5:
            along = c * rest + s * marked
            turn = cmath.exp(-2j * math.pi * (part - 0.5))
            rest, marked = along * c + turn * (rest - along * c), along * s + turn * (marked - along * s)
        others = self.items - self.marked
        return {"marked": marked / math.sqrt(self.marked), "rest": rest / math.sqrt(others) if others else 0j}

    def success(self, steps):
        return self.marked * abs(self.amplitudes(steps)["marked"]) ** 2

    def classical(self, looks):
        count_of(0, looks=looks)
        missed = 1.0
        for i in range(int(looks)):
            if missed == 0:
                break
            missed *= max(self.items - self.marked - i, 0) / (self.items - i)
        return 1 - missed


search = Search
