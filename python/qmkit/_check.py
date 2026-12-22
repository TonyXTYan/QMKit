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
