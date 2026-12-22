"""The CHSH test on a spin singlet (spec/api.md, `bell`)."""

import math


def correlation(a, b, visibility=1.0):
    if not 0 <= visibility <= 1:
        raise ValueError(f"visibility must lie in [0, 1], got {visibility}")
    return -visibility * math.cos(a - b)


def probabilities(a, b, visibility=1.0):
    e = correlation(a, b, visibility)
    same, different = (1 + e) / 4, (1 - e) / 4
    return {"pp": same, "pm": different, "mp": different, "mm": same}


def local_correlation(a, b):
    return -1 + 2 * abs(math.remainder(a - b, 2 * math.pi)) / math.pi


def chsh(E):
    if len(E) != 4:
        raise ValueError("chsh needs four correlations")
    return abs(E[0] - E[1] + E[2] + E[3])


def estimate(counts):
    if len(counts) != 4 or any(len(row) != 4 for row in counts):
        raise ValueError("estimate needs four rows of four counts")
    E, sigma = [], []
    for pp, pm, mp, mm in counts:
        if not min(pp, pm, mp, mm) >= 0:
            raise ValueError("counts must not be negative")
        n, d = pp + pm + mp + mm, pp + mm - pm - mp
        E.append(d / n if n else 0.0)
        sigma.append(math.sqrt((1 - (d / (n + 2)) ** 2) / (n + 3)))
    return {"E": E, "sigma_E": sigma, "S": chsh(E), "sigma_S": math.sqrt(sum(s * s for s in sigma))}
