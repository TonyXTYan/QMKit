def positive(**kw):
    for name, v in kw.items():
        if not (v > 0):
            raise ValueError(f"{name} must be positive, got {v!r}")


def positive_int(**kw):
    for name, v in kw.items():
        if int(v) != v or v < 1:
            raise ValueError(f"{name} must be a positive integer, got {v!r}")
