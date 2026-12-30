import math


def positive(**kw):
    for name, v in kw.items():
        if not (v > 0):
            raise ValueError(f"{name} must be positive, got {v!r}")


def positive_int(**kw):
    for name, v in kw.items():
        if int(v) != v or v < 1:
            raise ValueError(f"{name} must be a positive integer, got {v!r}")


def count_of(least, most=None, **kw):
    for name, v in kw.items():
        if isinstance(v, bool) or int(v) != v or v < least or (most is not None and v > most):
            raise ValueError(f"{name} must be a whole number from {least}{'' if most is None else f' to {most}'}, got {v!r}")


def scaled_product(factors, divisors=(), *, root=False):
    """Multiply a few finite factors before applying their combined binary scale."""
    mantissa, exponent = 1.0, 0
    for value in factors:
        part, shift = math.frexp(value)
        mantissa *= part
        exponent += shift
    for value in divisors:
        part, shift = math.frexp(value)
        mantissa /= part
        exponent -= shift
    if root:
        exponent, odd = divmod(exponent, 2)
        mantissa = math.sqrt(mantissa * (2 if odd else 1))
    try:
        return math.ldexp(mantissa, exponent)
    except OverflowError as exc:
        raise ValueError("Result is outside the finite range") from exc
