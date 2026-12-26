"""The definitions of Polarisers, in numbers: the field `(x, y)`, and what a filter and a plate do to it."""
import numpy as np


def stokes(x, y):
    """Polarisers.stokes."""
    c = 2 * np.conj(x) * y
    return np.array([abs(x)**2 + abs(y)**2, abs(x)**2 - abs(y)**2, c.real, c.imag])


def turned(t, on, off, x, y):
    """Polarisers.filterField for `on = √passes` and `off = √leaks`, and Polarisers.plateField for `on = 1` and `off = e^{iδ}`."""
    c, s = np.cos(t), np.sin(t); along, across = x * c + y * s, y * c - x * s
    return on * along * c - off * across * s, on * along * s + off * across * c


def row(angles):
    """The power of Polarisers.row_eq behind each of a row of perfect filters."""
    return np.cumprod([.5, *np.cos(np.diff(angles))**2])
