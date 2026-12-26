"""Check the response model against moving cores. Run with Python and NumPy.

See core_protocol.md for the thresholds. The locator uses complex samples,
the stencil uses densities and the trajectory oracle supplies the comparison.
"""
import sys
from collections import Counter
from math import pi

import numpy as np

from core_oracle import cases
from core_response import entry_error, response, stencil

PERIOD = 2*pi
MESHES = (64, 128, 256, 512)
NOISE = (0., 1e-9, 1e-6)
LAGS = (1/16, 1/32, 1/64, 1/128)
TOL = 0.02


def step(value, dx, dy):
    matrix = np.array([[dx.real, dy.real], [dx.imag, dy.imag]])
    return np.linalg.solve(matrix, [-value.real, -value.imag]), np.sign(np.linalg.det(matrix))


def fitted_centre(field, near, h):
    # Only the initial cell is needed. The grid may cross a periodic seam.
    lower = h*np.floor(near/h)
    corners = lower + h*np.array([[0, 0], [1, 0], [0, 1], [1, 1]])
    a, b, c, d = field(*(corners % PERIOD).T, 0.)
    shift, sign = step((a+b+c+d)/4, (b+d-a-c)/2, (c+d-a-b)/2)
    return lower + h*(.5 + np.clip(shift, -.5, .5)), sign


def locate(field, start, t):
    # The test fields are band limited. Reconstruct them on the torus
    # and use Newton steps without reducing the position modulo the box.
    n = 9
    axis = PERIOD*np.arange(n)/n
    k = np.fft.fftfreq(n, 1/n)
    coeff = np.fft.fft2(field(axis[:, None], axis[None, :], t))/n**2
    r = start.copy()
    for _ in range(16):
        x, y = np.exp(1j*r[:, None]*k)
        terms = x[:, None]*coeff*y[None, :]
        correction, sign = step(terms.sum(), (1j*k[:, None]*terms).sum(), (1j*k*terms).sum())
        r += correction
        if np.max(np.abs(correction)) < 1e-10:
            return r, sign
    raise AssertionError("moving zero failed to converge")


def check_time(case, start):
    errors, worst = [], 0.
    for lag in LAGS:
        roots = []
        for t in (lag, -lag):
            r, sign = locate(case.field, start, t)
            assert sign == case.s, case.name
            worst = max(worst, max(abs(r - case.root(t))))
            roots.append(r)
        v = (roots[0] - roots[1])/(2*lag)
        errors.append(max(abs(v - case.velocity())))
    assert worst <= 1e-7, (case.name, worst)
    return errors, worst


def trial(case, fitted, h, noise):
    start = np.array([case.x0, case.y0])
    centre, sign = fitted_centre(case.field, start, h) if fitted else (start, case.s)
    assert sign == case.s, case.name
    allowance = h @ h if fitted else 0.
    assert abs(centre - start).sum() <= allowance, case.name
    x, y = (centre[:, None] + h[:, None]*np.arange(-1, 2)) % PERIOD
    density = abs(case.field(x[:, None], y[None, :], 0.))**2
    # Worst-case diagonal noise in both axes, with independent corner errors.
    density += noise * np.array([[1, 1, -1], [1, -1, 1], [-1, 1, 1]])
    e = entry_error(*h, case.fourth(), noise, allowance*case.third())
    return response(stencil(density, *h), e, sign, case.b, TOL)


def run(held_out):
    counts, fine = Counter(), Counter()
    rows = []
    for case in cases(held_out):
        temporal, root_error = check_time(case, np.array([case.x0, case.y0]))
        for fitted in (False, True):
            for n in MESHES:
                h = PERIOD/np.array([n, 2*n])
                for noise in NOISE:
                    result = trial(case, fitted, h, noise)
                    counts[result.status] += 1
                    row = dict(case=case.name, sign=case.s, centre="fitted" if fitted else "known",
                               n=n, noise=noise, status=result.status, root_error=root_error,
                               time_coarse=temporal[0], time_fine=temporal[-1])
                    if result.status == "accepted":
                        errors = abs(np.array(result.velocity) - case.velocity())
                        assert np.all(errors <= np.array(result.bounds)+1e-10), (row, errors, result.bounds)
                        row.update(dx_error=errors[0], dy_error=errors[1], dx_bound=result.bounds[0], dy_bound=result.bounds[1])
                        if n == MESHES[-1] and noise == 0:
                            fine[fitted, case.s] += 1
                            if not fitted:
                                assert temporal[-1] <= temporal[0]/8 + 1e-9, (row, temporal)
                    rows.append(row)
    for s in (-1, 1):
        assert fine[False, s] >= 2 and fine[True, s] >= 1, fine
    assert counts["curvature"] > 0, counts
    print("Held out" if held_out else "Calibration", dict(counts), "finest clean by (fitted, sign)", dict(fine))
    return rows


def controls():
    # Exact dyadic data for the two sharp noise bounds.
    x, y = np.arange(-1, 2)[:, None]/2, np.arange(-1, 2)[None, :]/4
    f = 7 + 5*x - 6*y + x*x - 3*x*y + 4*y*y
    assert stencil(f, .5, .25) == (2., -3., 8.)
    sharp = np.array([[1, 1, -1], [1, -1, 1], [-1, 1, 1]])
    assert stencil(sharp, .5, .25) == (16., 8., 64.)
    assert stencil(f.T, .25, .5) == (8., -3., 2.)
    for i in range(9):
        masked = f.copy()
        masked.flat[i] = np.nan
        assert response(stencil(masked, .5, .25), 0, 1, 1, TOL).status == "missing"
    assert response((1, 1, 1), 0, 1, 1, TOL).status == "curvature"
    assert response((1, 0, 1), 0, None, 1, TOL).status == "orientation"
    assert response((1, 0, 1), 0, -1, 1, 0).velocity == (0., -1.)
    assert response((2, 1, 1), 0, 1, 1, 0).velocity == (-1., 2.)


if __name__ == "__main__":
    controls()
    run(False)
    if "--calibration" not in sys.argv:
        run(True)
