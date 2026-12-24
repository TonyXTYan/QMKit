"""What one bowling pin should soak up of the ball's wave, by a route that shares nothing with the simulation.

The simulation steps a wavepacket on a grid past a disc with the potential −iW. Here the packet is taken apart into plane waves and
those into angular momenta, and each of these meets the disc by itself: an ordinary differential equation along r gives what is
reflected, |S_m(k)|², and P = Σ_m ∫ k dk |a_m(k)|² (1 − |S_m(k)|²). Needs SciPy. The numbers it prints are in tests/js/demos/bowling.test.mjs.

    python3 tests/reference/absorbing_disc.py
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import hankel1, h1vp, hankel2, h2vp

R, W, SOFT = 0.9, 14.0, 0.3 * 16 / 128  # radius, depth, and the softness of the rim, as in demos/bowling.js


def reflected(m, k):
    """|S_m|² of the disc −iW/(1 + e^{(r−R)/SOFT})."""
    v = lambda r: -1j * W / (1 + np.exp(np.minimum((r - R) / SOFT, 60)))
    r0, r1 = 1e-3 if m == 0 else 0.02, R + 14 * SOFT
    f = lambda r, y: [y[1], -y[1] / r + (m * m / r**2 + 2 * v(r) - k * k) * y[0]]
    # Regular at the centre: u ~ r^m, up to a factor that drops out.
    s = solve_ivp(f, (r0, r1), [1 + 0j, (m / r0 if m else 0) + 0j], rtol=1e-9, atol=1e-12, method="DOP853")
    g = s.y[1, -1] / s.y[0, -1]
    x = k * r1
    # u = H2 + S H1 outside.
    return abs((g * hankel2(m, x) - k * h2vp(m, x)) / (g * hankel1(m, x) - k * h1vp(m, x))) ** 2


def absorbed(stand, waist, speed, start=-15.0, along=1.4):
    ks = np.linspace(speed - 7 / (2 * along) * 1.3, speed + 7 / (2 * along) * 1.6, 90)
    dk = ks[1] - ks[0]
    th = np.linspace(-np.pi, np.pi, 4096, endpoint=False)
    total = norm = 0.0
    top = int(np.ceil(speed * R)) + 9
    for k in ks:
        if k <= 0:
            continue
        kx, ky = k * np.cos(th), k * np.sin(th)
        flight = -start / speed
        phi = (2 * along**2 / np.pi) ** 0.25 * np.exp(-(along**2) * (kx - speed) ** 2 - 1j * kx * start)
        phi = phi * (2 * waist**2 / np.pi) ** 0.25 * np.exp(-(waist**2) * ky**2 - 1j * ky * stand + 0.5j * ky**2 * flight)
        a = np.fft.fft(phi) / len(th) * np.sqrt(2 * np.pi)
        norm += k * dk * np.sum(np.abs(a) ** 2)
        for m in range(top + 1):
            here = 1 - reflected(m, k)
            total += k * dk * here * (abs(a[m]) ** 2 + (abs(a[-m]) ** 2 if m else 0))
    return total, norm


if __name__ == "__main__":
    for stand, waist, speed in [(0, 0.9, 6.5), (1.2, 0.6, 6.5), (0, 2.0, 5.0)]:
        p, norm = absorbed(stand, waist, speed)
        print(f"stand {stand}, waist {waist}, speed {speed}: {p:.4f} (all of the packet: {norm:.5f})")
