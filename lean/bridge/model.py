"""The definitions of the Lean files, written out in NumPy as they stand there: plain sums, no fast transform.

Each function has the name of its Lean definition. `compare.py` holds QMKit's code against them.
"""
import numpy as np


def dft(x):
    n = len(x); j = np.arange(n)
    return np.array([np.sum(x * np.exp(-2j * np.pi * j * m / n)) for m in range(n)])


def idft(X):
    n = len(X); m = np.arange(n)
    return np.array([np.sum(X * np.exp(2j * np.pi * j * m / n)) / n for j in range(n)])


def freq(n, j):
    return j if j < n - n // 2 else j - n


def src(n, m):
    return (m - n // 2) % n                      # Python's %, like Lean's Int.emod, is never negative


class Grid:
    def __init__(self, n, L, x0):
        self.n, self.L, self.x0 = n, L, x0
        self.dx, self.dk = L / n, 2 * np.pi / L
        self.x = np.array([x0 + self.dx * j for j in range(n)])
        self.k = np.array([(m - n // 2) * self.dk for m in range(n)])

    def toK(self, psi):
        """The right-hand side of `Grid.toK_eq`."""
        return np.array([self.dx / np.sqrt(2 * np.pi) * np.sum(psi * np.exp(-1j * k * self.x)) for k in self.k])

    def kineticAngle(self, m, hbar, dt):
        return np.array([-(hbar * (freq(self.n, b) * self.dk) ** 2 * dt / (2 * m)) for b in range(self.n)])


def turn(theta, psi):
    return np.exp(1j * theta) * psi


def turnBins(theta, psi):
    return idft(np.exp(1j * theta) * dft(psi))


def step(h, K, psi):
    return turn(h, K(turn(h, psi)))


def fwdX(psi): return np.apply_along_axis(dft, 0, psi)
def invX(psi): return np.apply_along_axis(idft, 0, psi)
def fwdY(psi): return np.apply_along_axis(dft, 1, psi)
def invY(psi): return np.apply_along_axis(idft, 1, psi)


def kinetic2D(theta, eta, psi):
    return invX(invY(turn(np.add.outer(theta, eta), fwdY(fwdX(psi)))))


def linesX(theta, psi): return invX(turn(theta, fwdX(psi)))
def linesY(eta, psi): return invY(turn(eta, fwdY(psi)))


def kineticA(Lx, Ly, theta, eta, psi):
    return linesX(theta, turn(-(Lx - Ly), linesY(eta, turn(Lx - Ly, linesX(theta, psi)))))


def bookStep(w, h, K, state):
    psi, absorbed = state
    new = step(h, K, psi)
    return w * new, absorbed + (1 - w**2) * np.abs(new) ** 2


def kernel(m, hbar, t, a, b):
    return np.sqrt(m / (2 * np.pi * hbar * t)) * np.exp(1j * (m * (b - a) ** 2 / (2 * t) / hbar - np.pi / 4))


def arrow(m, hbar, t1, t2, a, y, b):
    return np.sqrt(m / (2 * np.pi * hbar * t1) * (m / (2 * np.pi * hbar * t2))) * np.exp(
        1j * ((m * (y - a) ** 2 / (2 * t1) + m * (b - y) ** 2 / (2 * t2)) / hbar - np.pi / 2))


def straight(t1, t2, a, b): return (a * t2 + b * t1) / (t1 + t2)
def zone(m, hbar, t1, t2): return np.sqrt(2 * np.pi * hbar / (m * (t1 + t2) / (t1 * t2)))
