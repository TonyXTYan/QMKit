"""A moving zero with an exact trajectory on a square of side 2π.

Run with Python and NumPy alone. The reference trajectory comes from the two
equations for the zero, independently of any estimate of the density curvature.
This finite sum of waves satisfies ∂t ψ = -i b ∂x ψ. Applying that evolution
to arbitrary data can amplify high frequencies without bound.
"""
from dataclasses import dataclass, replace
from math import asin, atan, cos, pi, sinh, tanh

import numpy as np


@dataclass(frozen=True)
class Case:
    """At time zero the chosen zero is (x0, y0), with orientation s in the x,y plane."""
    name: str
    s: int
    b: float
    x0: float
    y0: float
    A: float = 1.
    B: float = 1.
    C: float = 0.
    phase: float = 0.

    def field(self, x, y, t):
        """Complex values at physical coordinates, with NumPy broadcasting."""
        X = np.asarray(x) - self.x0 - 1j * self.b * np.asarray(t)
        Y = np.asarray(y) - self.y0
        return np.exp(1j * self.phase) * (self.A * np.sin(X) + (self.C + 1j * self.s * self.B) * np.sin(Y))

    def root(self, t):
        """Unwrapped coordinates at scalar time t, on the branch |X|, |Y| < π/2.

        Removing the phase, the imaginary part gives sin Y = s A cos X sinh(bt)/B.
        Substituting in the real part fixes tan X = -s C tanh(bt)/B.
        """
        u = self.b * t
        X = atan(-self.s * self.C / self.B * tanh(u))
        sin_y = self.s * self.A / self.B * cos(X) * sinh(u)
        if not -1 < sin_y < 1:
            raise ValueError("The chosen simple zero has reached the end of its branch")
        return self.x0 + X, self.y0 + asin(sin_y)

    def velocity(self):
        """Derivative of root(t) at zero. The unperturbed field (b = 0) is stationary."""
        return -self.s * self.b * self.C / self.B, self.s * self.b * self.A / self.B

    def fourth(self):
        """Bounds on absolute density derivatives xxxx, xxxy, xyyy, yyyy at time zero.

        The density is A² sin² X + (B² + C²) sin² Y + 2AC sin X sin Y.
        The pure fourth derivative of sin² has amplitude 8, and every
        derivative of the product of the two sines has magnitude at most 1.
        """
        cross = 2 * abs(self.A * self.C)
        return 8 * self.A**2 + cross, cross, cross, 8 * (self.B**2 + self.C**2) + cross

    def third(self):
        """Bound on each third partial at time zero. Multiply by the L1 error in the centre."""
        return 4 * max(self.A**2, self.B**2 + self.C**2) + 2 * abs(self.A * self.C)


def cases(held_out=False):
    """All the branches below exist for at least |t| ≤ 1/8."""
    if held_out:
        yield Case("shifted", -1, -1., 0.251, 2.741, A=0.75, B=0.75, phase=0.125)
        yield Case("wrapped", 1, -0.375, 2*pi - 0.0001, 0.0004, A=0.875, B=1.375, C=0.625, phase=-2.41)
        yield Case("oblique", -1, 1.125, 2.534, 1.32, A=0.75, B=1.5, C=-0.625, phase=2.3)
        yield Case("elongated", 1, 0.875, 2.78, 2.23, A=1.75, B=0.875, C=0.25)
        yield Case("dim", -1, -0.75, 3.07, 3.82, A=0.1875, B=0.125, C=-0.125, phase=0.45)
        yield Case("bright", 1, 0.375, 5.06, 4.75, A=3., B=2., C=1.75, phase=-1.11)
        yield Case("almost-parallel", -1, -2.0**-11, 5.21, 0.14, A=0.75, B=2.0**-11, C=0.625, phase=0.25)
        return
    yield Case("circular", 1, 0.5, 1.13, 2.07)
    yield Case("stretched", -1, -0.5, 3.17, 5.83, A=1.5, B=0.75)
    tilted = Case("tilted", 1, 0.75, 2.11, 1.71, A=1.25, B=0.875, C=-0.375)
    yield tilted
    yield replace(tilted, name="conjugate", s=-1, b=-tilted.b)
    yield replace(tilted, name="rotated-phase", phase=1.23)
    yield replace(tilted, name="rescaled", A=5., B=3.5, C=-1.5)
    yield Case("seam", -1, 0.5, 2*pi - 0.001, 0.001, C=0.5, phase=-0.7)
    yield Case("near-singular", 1, -0.625, 3.42, 1.83, A=2.0**-13, C=0.625)


def _check(c):
    assert 0 <= c.x0 < 2*pi and 0 <= c.y0 < 2*pi and c.A > 0 and c.B > 0 and c.b != 0
    assert c.root(0.) == (c.x0, c.y0)
    for t in (-0.125, -0.001, 0., 0.001, 0.125):
        x, y = c.root(t)
        assert max(abs(x - c.x0), abs(y - c.y0)) < pi/2
        np.testing.assert_allclose(c.field(x, y, t), 0., atol=4e-14)
    h = 1.e-5
    measured = (np.array(c.root(h)) - np.array(c.root(-h))) / (2*h)
    np.testing.assert_allclose(measured, c.velocity(), rtol=1.e-9, atol=1.e-10)

    # Count turns along a small anticlockwise circle.
    u = np.arange(64) * (2*pi/64)
    z = c.field(c.x0 + np.cos(u)/8, c.y0 + np.sin(u)/8, 0.)
    np.testing.assert_allclose(np.angle(np.roll(z, -1) * z.conj()).sum(), 2*pi*c.s, atol=1.e-12, rtol=0)

    # The resolved field has only unit frequencies. Independently differentiate
    # the x samples in Fourier space and compare with the time difference.
    n = 12
    grid = np.arange(n) * (2*pi/n)
    x, y = grid[:, None], grid[None, :]
    k = np.fft.fftfreq(n, 1/n)
    psi = c.field(x, y, 0.)
    rhs = np.fft.ifft(c.b * k[:, None] * np.fft.fft(psi, axis=0), axis=0)
    dt = (c.field(x, y, h) - c.field(x, y, -h)) / (2*h)
    np.testing.assert_allclose(dt, rhs, atol=2.e-10, rtol=1.e-9)

    # Sum absolute Fourier coefficients of the differentiated density.
    coeff = np.abs(np.fft.fft2(np.abs(psi)**2)) / n**2

    def bound(i, j):
        return np.sum(coeff * np.abs(k[:, None])**i * np.abs(k[None, :])**j)

    np.testing.assert_allclose([bound(i, 4-i) for i in (4, 3, 1, 0)], c.fourth(), atol=1.e-10, rtol=1.e-10)
    np.testing.assert_allclose(max(bound(i, 3-i) for i in range(4)), c.third(), atol=1.e-10, rtol=1.e-10)


if __name__ == "__main__":
    fixtures = [*cases(), *cases(held_out=True)]
    samples = {c.name: c for c in fixtures}
    assert len(samples) == len(fixtures)
    for case in samples.values():
        _check(case)
    with np.testing.assert_raises(ValueError):
        samples["circular"].root(2.)
    x1, y1 = samples["seam"].root(0.125)
    assert x1 > 2*pi and y1 < 0
    args = (np.array([0.37, 2.3]), 1.23, np.array([-0.125, 0.125]))
    z = samples["tilted"].field(*args)
    np.testing.assert_allclose(samples["conjugate"].field(*args), z.conj())
    np.testing.assert_allclose(samples["rotated-phase"].field(*args), np.exp(1.23j)*z)
    np.testing.assert_allclose(samples["rescaled"].field(*args), 4*z)
    print(f"Checked {len(samples)} moving zeros, velocities, signs and derivative bounds.")
