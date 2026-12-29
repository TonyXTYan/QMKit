"""Numerical model of FluidCurvature and FluidResponse for the Lean comparisons.

The three entries are xx, xy, yy. A patch has x as its first axis. This is a
binary64 comparison, with no claim of outward rounding.
"""
from dataclasses import dataclass
import math

import numpy as np


def stencil(f, hx, hy):
    """Use each position in the three by three patch. A missing value breaks the estimate."""
    f = np.asarray(f, dtype=float)
    if f.shape != (3, 3) or not np.isfinite(f).all() or not (0 < hx < math.inf and 0 < hy < math.inf):
        return None
    return ((f[2, 1] - 2*f[1, 1] + f[0, 1]) / hx**2,
            (f[2, 2] - f[0, 2] - f[2, 0] + f[0, 0]) / (4*hx*hy),
            (f[1, 2] - 2*f[1, 1] + f[1, 0]) / hy**2)


def entry_error(hx, hy, fourth, noise, variation=0):
    """Bound each error by the largest of the three budgets.

    Pure second differences use Taylor's formula. The mixed difference
    averages the mixed derivative on a rectangle. Averaging first in x
    then in y costs Mxxxy hx²/6 + Mxyyy hy²/6. Variation allows for a
    centre offset and needs a separate bound on the third derivatives.
    """
    xxxx, xxxy, xyyy, yyyy = fourth
    if not all(0 <= v < math.inf for v in (*fourth, noise, variation)) or not (0 < hx < math.inf and 0 < hy < math.inf):
        raise ValueError("invalid error budget")
    return variation + max(xxxx*hx**2/12 + 4*noise/hx**2,
                           (xxxy*hx**2 + xyyy*hy**2)/6 + noise/(hx*hy),
                           yyyy*hy**2/12 + 4*noise/hy**2)


@dataclass(frozen=True)
class Estimate:
    status: str
    velocity: tuple | None = None
    bounds: tuple | None = None


def response(hessian, e, sign, b, tolerance):
    """Require a known orientation and a positive lower determinant bound."""
    if hessian is None:
        return Estimate("missing")
    if sign not in (-1, 1):
        return Estimate("orientation")
    if not all(math.isfinite(x) for x in (*hessian, b, e, tolerance)) or e < 0 or tolerance < 0:
        return Estimate("invalid")
    a, c, d = map(float, hessian)
    det = a*d - c*c
    slack = (abs(a) + abs(d) + 2*abs(c))*e + 2*e*e
    lower = det - slack
    if not math.isfinite(lower) or a <= e or lower <= 0:
        return Estimate("curvature")
    root = math.sqrt(lower)
    bounds = tuple(abs(b) * (e + abs(q)*slack/lower/2) / root for q in (-c, a))
    if not all(x <= tolerance for x in bounds):
        return Estimate("tolerance")
    velocity = tuple(sign*b*q / math.sqrt(det) for q in (-c, a))
    if not all(map(math.isfinite, velocity)):
        return Estimate("invalid")
    return Estimate("accepted", velocity, bounds)
