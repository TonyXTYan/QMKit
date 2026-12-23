"""Recurrences that keep the size of their members apart. A state can be of ordinary size where its Gaussian or its factorials alone are 0
or infinite, so two neighbours stand for `before·e^power` and `now·e^power`."""

import numpy as np


def tame(before, now, power):
    """The same two neighbours, with their size moved into the power where it has strayed far from 1."""
    size = np.maximum(np.abs(before), np.abs(now))
    far = (size > 1e100) | ((size < 1e-100) & (size > 0))
    if not np.any(far):
        return before, now, power
    size = np.where(far, size, 1.0)
    return before / size, now / size, power + np.log(size)


def whole(now, power):
    """now·e^power, in two halves because e^power may underflow where the product does not."""
    half = np.exp(power / 2)
    return now * half * half
