"""Independent reference for js/fluid.js, not a call to it: NumPy's transforms, plain formulas, double precision.
Requires NumPy. python tests/reference/fluid.py prints the values that tests/js/quantum-fluid.test.mjs compares with.
"""
import json

import numpy as np

N, SIDE, DT = 64, 32.0, 0.05
DX = SIDE / N
x = (np.arange(N) + 0.5 - N / 2) * DX
X, Y = np.meshgrid(x, x, indexing="ij")
k = 2 * np.pi * np.fft.fftfreq(N, DX)
KX, KY = np.meshgrid(k, k, indexing="ij")
K2 = KX**2 + KY**2
D = 2 * np.pi / SIDE
# The one wave that is its own opposite has no slope.
flat = np.where(np.abs(k) > (N / 2 - 0.5) * D, 0, k)
SX, SY = np.meshgrid(flat, flat, indexing="ij")


def start():
    """Uneven, moving, with places where the wave vanishes, and smooth enough for the grid."""
    a = 0.55 + 0.4 * np.cos(D * X) * np.cos(2 * D * Y) + 0.3 * np.sin(D * Y + 0.4)
    b = 0.5 * np.sin(2 * D * X + 0.3) + 0.35 * np.cos(D * (X + Y))
    return a + 1j * b


V = 0.8 * np.cos(D * X + 0.2) * np.sin(D * Y)
LOOP = 0.2 * np.sin(2 * D * X) * np.cos(D * Y - 0.5)


def evolve(psi, steps, V, gamma=0.0):
    for _ in range(steps):
        half = lambda p: p * np.exp(-(1j + gamma) * DT / 2 * (V + np.abs(p) ** 2 - 1))
        psi = half(np.fft.ifft2(np.fft.fft2(half(psi)) * np.exp(-(1j + gamma) * DT * K2 / 2)))
    return psi


def slopes(p):
    f = np.fft.fft2(p)
    return np.fft.ifft2(1j * SX * f), np.fft.ifft2(1j * SY * f)


def spectra(psi):
    size = np.abs(psi)
    gx, gy = slopes(psi)
    u = [np.fft.fft2((psi.conj() * g).imag / size) / N**2 for g in (gx, gy)]
    q = [np.fft.fft2((psi.conj() * g).real / size) / N**2 for g in (gx, gy)]
    along = np.abs(KX * u[0] + KY * u[1]) ** 2 / np.where(K2 > 0, K2, 1)
    ring = np.rint(np.sqrt(K2) / D).astype(int)
    out = {}
    for name, e in (("sound", along), ("vortical", np.abs(u[0]) ** 2 + np.abs(u[1]) ** 2 - along), ("pressure", np.abs(q[0]) ** 2 + np.abs(q[1]) ** 2)):
        out[name] = [float(e[ring == r].sum() * SIDE**2 / 2 / D) for r in (1, 2, 5, 9)]
    return out


def directions(psi, k, phase):
    """Spectra at one wave number k, as they are defined: the mean over 512 directions of what is there, with nothing outside the points."""
    size = np.abs(psi)
    gx, gy = slopes(psi)
    u = [(psi.conj() * g).imag / size for g in (gx, gy)]
    q = [(psi.conj() * g).real / size for g in (gx, gy)]
    a = 2 * np.pi * (np.arange(512) + 0.5) / 512
    cos, sin = np.cos(a), np.sin(a)
    ex, ey = np.exp(-1j * k * np.outer(cos, x)), np.exp(-1j * k * np.outer(sin, x))
    wave = lambda f: np.einsum("ai,ij,aj->a", ex, f, ey) * DX**2 / (2 * np.pi)
    mean = lambda *f: float(k * np.pi * sum(np.abs(wave(v)) ** 2 for v in f).mean())
    if not phase:
        along, across = cos * wave(u[0]) + sin * wave(u[1]), cos * wave(u[1]) - sin * wave(u[0])
        return {"vortical": float(k * np.pi * (np.abs(across) ** 2).mean()), "sound": float(k * np.pi * (np.abs(along) ** 2).mean()), "pressure": mean(*q)}
    # The part of the flow along k, on twice as many points each way, and back. Where k = 0 half of it is along any direction.
    m = 2 * np.pi * np.fft.fftfreq(2 * N, DX)
    MX, MY = np.meshgrid(m, m, indexing="ij")
    f = [np.fft.fft2(c, (2 * N, 2 * N)) for c in u]
    size2 = np.where(MX**2 + MY**2 > 0, MX**2 + MY**2, 1)
    along = (MX * f[0] + MY * f[1]) / size2
    c = []
    for i, M in enumerate((MX, MY)):
        g = M * along
        g[0, 0] = f[i][0, 0] / 2
        c.append(np.fft.ifft2(g).real[:N, :N])
    turn = psi / size
    parts = {"vortical": [1j * turn * (u[i] - c[i]) for i in (0, 1)], "sound": [1j * turn * c[i] for i in (0, 1)], "pressure": [turn * q[i] for i in (0, 1)]}
    return {name: mean(*p) for name, p in parts.items()} | {"kinetic": mean(gx, gy)}


def flux(psi, K):
    """The budget of the smooth motion, from the stress tensor, with nothing taken from differences in time."""
    n = np.abs(psi) ** 2
    gx, gy = slopes(psi)
    soft = lambda f: np.fft.ifft2(np.fft.fft2(f) * np.exp(-K2 / (2 * K * K))).real
    by = lambda f, i: np.fft.ifft2(1j * (SX, SY)[i] * np.fft.fft2(f)).real
    j = [(psi.conj() * g).imag for g in (gx, gy)]
    T = [[(a.conj() * b).real for b in (gx, gy)] for a in (gx, gy)]
    for a in range(2):
        for b in range(2):
            T[a][b] = T[a][b] + np.fft.ifft2(np.fft.fft2(n) * (KX, KY)[a] * (KX, KY)[b] / 4).real + (a == b) * n * n / 2
    m = soft(n)
    v = [soft(c) / m for c in j]
    R = [[soft(T[a][b]) - m * v[a] * v[b] for b in range(2)] for a in range(2)]
    trace, spread = (R[0][0] + R[1][1]) / 2, by(v[0], 0) + by(v[1], 1)
    up = sum((R[a][b] - (a == b) * trace) * by(v[a], b) for a in range(2) for b in range(2)).sum() * DX**2
    work = lambda U: -sum((v[a] * soft(n * by(U, a))).sum() for a in range(2)) * DX**2
    return {"held": float((m * (v[0] ** 2 + v[1] ** 2)).sum() * DX**2 / 2), "up": float(up), "pressure": float((trace * spread).sum() * DX**2), "beams": float(work(V)), "loop": float(work(LOOP))}


after = evolve(start(), 40, V)
warm = evolve(start(), 40, V, 0.05)
at = [(3, 7), (30, 41), (63, 0)]
print(json.dumps({
    "after": [[float(after[p].real), float(after[p].imag)] for p in at],
    "warm": [[float(warm[p].real), float(warm[p].imag)] for p in at],
    "spectra": spectra(after),
    "directions": {str(k): directions(after, k, False) for k in (0.05, 0.4, 1.3, 4.0)},
    "phase": {str(k): directions(after, k, True) for k in (0.05, 0.4, 1.3, 4.0)},
    "flux": {str(K): flux(start(), K) for K in (0.3, 0.6)},
}, indent=1))
