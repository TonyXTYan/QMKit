"""Errors carried through any calculation (spec/api.md, `uncertainty`)."""

import math

import numpy as np

STEP = 0.1  # of an error: how far the derivative looks to either side, and twice as far
# Where five points stand for a normal distribution, in standard deviations, and what each weighs: exact for powers up to the ninth.
NEAR, FAR = math.sqrt(5 - math.sqrt(10)), math.sqrt(5 + math.sqrt(10))
W_NEAR, W_FAR = (7 + 2 * math.sqrt(10)) / 60, (7 - 2 * math.sqrt(10)) / 60
ROUNDING = 1e-15  # as a share of the largest number that goes in: less than this is nothing
LOW, HIGH = 0.15865525393145705, 0.8413447460685429  # the shares of a normal distribution below −σ and below +σ


def covariance(errors, correlation):
    errors = np.asarray(errors, dtype=float)
    correlation = np.asarray(correlation, dtype=float)
    if errors.ndim != 1 or not np.all(errors >= 0) or not np.all(np.isfinite(errors)):
        raise ValueError("errors must be a list of numbers that are not negative")
    if correlation.shape != (len(errors),) * 2 or not np.array_equal(np.diag(correlation), np.ones(len(errors))):
        raise ValueError("correlation must be a square matrix, as large as errors is long, with 1 on its diagonal")
    out = correlation * np.outer(errors, errors)
    _root(out)
    return out


def _root(cov):
    """The lower triangle L with LLᵀ = cov. A direction without spread gives a column of zeros. Where next to nothing is left of a
    direction, it counts if the rest of the matrix agrees with it, and as the rounding of the matrix if not."""
    if not np.all(np.isfinite(cov)) or not np.allclose(cov, cov.T, rtol=1e-9, atol=0):
        raise ValueError("a covariance matrix must be symmetric and finite")
    n = len(cov)
    size = np.sqrt(np.maximum(np.diag(cov), 0.0))
    L = np.zeros((n, n))
    for j in range(n):
        left = cov[j, j] - L[j, :j] @ L[j, :j]
        rest = cov[j + 1 :, j] - L[j + 1 :, :j] @ L[j, :j]
        slack = 1e-10 * size[j]
        below = np.diag(cov)[j + 1 :] - (L[j + 1 :, :j] ** 2).sum(axis=1)
        agrees = lambda: np.all(rest**2 / left <= below + 1e-10 * size[j + 1 :] ** 2)
        if left > slack * size[j] or (left > (j + 1) * ROUNDING * size[j] ** 2 and agrees()):
            L[j, j] = math.sqrt(left)
            L[j + 1 :, j] = rest / L[j, j]
        elif left < -slack * size[j] or np.any(np.abs(rest) > 1e-5 * size[j] * size[j + 1 :]):
            raise ValueError("no set of errors has this covariance matrix: it is not positive")
    return L


def _apart(x, by):
    """How far apart x − by and x + by are, once rounded."""
    return (x + by) - (x - by)


def _inputs(values, errors):
    x, sigma, L = _read(values, errors)
    if np.any((sigma > 0) & (_apart(x, STEP * sigma) == 0)):
        raise ValueError("an error is too small beside its value to be told from none: give the value from a nearer origin, or an error of 0")
    return x, sigma, L


def _read(values, errors):
    values = np.atleast_1d(np.asarray(values, dtype=float))
    errors = np.asarray(errors, dtype=float)
    if values.ndim != 1 or len(values) == 0 or not np.all(np.isfinite(values)):
        raise ValueError("values must be a list of finite numbers")
    if errors.ndim < 2:
        errors = np.atleast_1d(errors)
        if errors.shape != values.shape or not np.all(errors >= 0) or not np.all(np.isfinite(errors)):
            raise ValueError("errors must hold one number that is not negative for each value, or be their covariance matrix")
        return values, errors, np.diag(errors)
    if errors.shape != (len(values),) * 2:
        raise ValueError("a covariance matrix must have one row and one column for each value")
    return values, np.sqrt(np.maximum(np.diag(errors), 0.0)), _root(errors)


def _normals(random, count):
    """Pairs of normal numbers from pairs of even ones (Box and Muller)."""
    out = []
    while len(out) < count:
        u, v = float(random()), float(random())
        if not (0 <= u < 1 and 0 <= v < 1):
            raise ValueError("random must give numbers from 0 up to but not 1")
        r = math.sqrt(-2 * math.log(1 - u))
        out += [r * math.cos(2 * math.pi * v), r * math.sin(2 * math.pi * v)]
    return np.array(out[:count])


class _Asked:
    """The function, with what it gives as a list of real numbers of one length."""

    def __init__(self, f):
        self.f, self.shape = f, None

    def __call__(self, x):
        out = np.asarray(self.f(*map(float, x)))
        if np.iscomplexobj(out) or out.ndim > 1 or out.size == 0:
            raise ValueError("f must give a real number or a list of them")
        if self.shape is None:
            self.shape = out.shape
        if out.shape != self.shape:
            raise ValueError("f must give as many numbers each time")
        return np.atleast_1d(out.astype(float))

    def finite(self, x):
        out = self(x)
        if not np.all(np.isfinite(out)):
            raise ValueError(f"f gives {out.tolist() if self.shape else float(out[0])} at {[float(v) for v in x]}, which lies within the errors")
        return out


def _derivative(f, x, sigma, L, centre):
    n = len(x)
    slope = np.zeros((n, len(centre)))  # what a whole error in each input changes, on the tangent
    for i in np.nonzero(sigma)[0]:
        at = lambda s: f.finite(x + np.eye(n)[i] * s * STEP * sigma[i])
        near, far = _apart(x[i], STEP * sigma[i]), _apart(x[i], 2 * STEP * sigma[i])
        slope[i] = sigma[i] * (4 * (at(1) - at(-1)) / near - (at(2) - at(-2)) / far) / 3
    along = np.array([L[:, j] @ np.divide(slope, sigma[:, None], out=np.zeros_like(slope), where=sigma[:, None] > 0) for j in range(n)])

    # How far f strays from its tangent, along each direction of the errors and where two of them go together.
    used = [j for j in range(n) if np.any(L[:, j])]
    square = shift = np.zeros(len(centre))
    size = np.abs(centre)
    try:
        beside = {}
        for j in used:
            mean = mean2 = 0.0
            for z, w in ((NEAR, W_NEAR), (-NEAR, W_NEAR), (FAR, W_FAR), (-FAR, W_FAR)):
                value = f(x + z * L[:, j])
                size = np.maximum(size, np.abs(value))
                off = value - centre - z * along[j]
                beside.setdefault(j, value)
                mean, mean2 = mean + w * off, mean2 + w * off**2
            shift, square = shift + mean, square + mean2 - mean**2
        for a, j in enumerate(used):
            for k in used[a + 1 :]:
                both = f(x + NEAR * (L[:, j] + L[:, k]))
                square = square + ((both - beside[j] - beside[k] + centre) / NEAR**2) ** 2
        stray = np.sqrt(np.maximum(square + shift**2, 0.0))
    except (ValueError, ArithmeticError):  # f does not accept what lies within the errors
        stray = np.full(len(centre), math.inf)
    stray = np.where(np.isfinite(stray), stray, math.inf)
    spread = np.sqrt((along**2).sum(axis=0))
    # Where all that f does is lost in the rounding, which the short step of the derivative magnifies, f counts as constant.
    lost = (stray <= ROUNDING * size) & (spread <= ROUNDING / STEP * size)
    with np.errstate(divide="ignore", invalid="ignore"):
        return slope, along, stray, spread, np.where(lost, 0.0, stray / spread)


def _result(shape, f, **parts):
    one = shape == ()
    out = {}
    for name, v in parts.items():
        if name == "covariance":
            out[name] = float(v[0, 0]) if one else v
        elif isinstance(v, np.ndarray):
            out[name] = (float(v[0]) if v.ndim == 1 else v[:, 0]) if one else v
        else:
            out[name] = v
    return out


def propagate(f, values, errors, *, method="auto", tolerance=0.1, samples=2000, random=None):
    if method not in ("auto", "derivative", "sampling"):
        raise ValueError(f'method must be "auto", "derivative" or "sampling", got {method!r}')
    if not tolerance >= 0:
        raise ValueError(f"tolerance must not be negative, got {tolerance!r}")
    if isinstance(samples, bool) or int(samples) != samples or samples < 10:
        raise ValueError(f"samples must be a whole number from 10, got {samples!r}")
    x, sigma, L = _inputs(values, errors)
    f = _Asked(f)
    centre = f.finite(x)
    about = dict(nonlinearity=None, linear=None, contributions=None)
    if method != "sampling":
        slope, along, stray, spread, nonlinearity = _derivative(f, x, sigma, L, centre)
        linear = bool(np.all(nonlinearity <= tolerance))
        about = dict(nonlinearity=nonlinearity, linear=linear, contributions=np.abs(slope))
        if linear or method == "derivative":
            return _result(f.shape, f, value=centre, sigma=spread, low=centre - spread, high=centre + spread, mean=centre, method="derivative",
                           sigma_error=stray, **about, covariance=along.T @ along)
    samples = int(samples)
    z = _normals(random or np.random.default_rng().random, samples * len(x)).reshape(samples, len(x))
    y = np.array([f.finite(x + L @ row) for row in z])
    off = y - y[0]  # counted from the first sample, so that a large offset costs no digits
    lead = off.mean(axis=0)
    mean, off = y[0] + lead, off - lead
    second = (off**2).mean(axis=0)
    spread = np.sqrt(second * samples / (samples - 1))
    with np.errstate(divide="ignore", invalid="ignore"):
        known = np.where(second > 0, spread * np.sqrt(np.maximum((off**4).mean(axis=0) / second**2 - 1, 0) / (4 * samples)), 0.0)
    low, high = np.quantile(y, [LOW, HIGH], axis=0)
    return _result(f.shape, f, value=centre, sigma=spread, low=low, high=high, mean=mean, method="sampling", sigma_error=known, **about,
                   covariance=off.T @ off / (samples - 1))
