"""The definitions of Search, Watching, Decay, WatchedDecay, Gate, Cavity, Meeting, Records, Teleport, TeleportRegister, Density and Frames, written out as they stand in Lean. See `../model.py`."""
import numpy as np

from model import *                                                              # noqa: F401,F403


PI = np.pi


def searchAngle(N, M):
    return np.arcsin(np.sqrt(M / N))


def searchState(N, M, steps):
    """`Search.state`: the algorithm on all N places, the first M of them right. Returns every amplitude."""
    k = int(np.floor(steps)); part = steps - k; right = np.arange(N) < M
    psi = np.full(N, 1 / np.sqrt(N), dtype=complex)
    for _ in range(k):
        psi = np.where(right, -psi, psi); psi = 2 * np.mean(psi) - psi
    psi = np.where(right, np.exp(2j * PI * min(part, .5)) * psi, psi)
    return np.mean(psi) + np.exp(-2j * PI * max(part - .5, 0)) * (psi - np.mean(psi))


def searchBest(theta, slack):
    return max(0, int(np.ceil(PI / (4 * theta) - 1 - slack)))


def missed(N, M, looks):
    out = 1.0
    for i in range(looks):
        out = 0.0 if out == 0 else out * max(N - M - i, 0) / (N - i)
    return out


def driven(n, angle):
    return np.cos(angle / (2 * n)) ** (2 * n)


def population(n, angle):
    return (1 + np.cos(angle / n) ** n) / 2


def looks(n, angle):
    """`(found * pulse)^n` and `round^[n]` on the atom itself: the two chances that `driven_eq` and `population_eq` are about."""
    c, s = np.cos(angle / n / 2), np.sin(angle / n / 2); U = np.array([[c, -1j * s], [-1j * s, c]])
    psi, rho = np.array([1, 0], dtype=complex), np.diag([1, 0]).astype(complex)
    for _ in range(n):
        psi = np.diag([1, 0]) @ U @ psi; rho = np.diag(np.diag(U @ rho @ U.conj().T))
    return np.sum(np.abs(psi) ** 2), rho[0, 0].real


def fraction(x):
    return 1.0 if x == 0 else (1 - np.exp(-x)) / x


class Decay:
    def __init__(self, rate, width, detuning):
        self.rate, self.width, self.detuning, self.pull = rate, width, detuning, rate * width
        self.mu = complex(width, -detuning); self.d = np.sqrt(self.mu * self.mu - 2 * self.pull)
        self.slow = self.pull / (self.mu + self.d) if 2 * self.pull < abs(self.mu) ** 2 else (self.mu - self.d) / 2
        self.golden, self.zenoTime = rate / (1 + (detuning / width) ** 2), np.sqrt(2 / (rate * width))

    def amplitude(self, t):
        return np.exp(-self.slow * t) * (1 + self.slow * t * fraction(self.d * t))

    def survival(self, t):
        return abs(self.amplitude(t)) ** 2

    def watched(self, t, n):
        """The right-hand side of `watched_eq`."""
        return self.survival(t / n) ** n

    def watchedRate(self, tau):
        return -np.log(self.survival(tau)) / tau


class Gate:
    def __init__(self, coupling, detuning, nbar, heating):
        self.w, self.d, self.nbar, self.heating = coupling, detuning, nbar, heating
        self.radius, self.loopTime = coupling / abs(detuning), 2 * PI / abs(detuning)

    def displacement(self, t):
        return -(self.w / self.d) * (np.exp(1j * self.d * t) - 1)

    def phase(self, t):
        return self.radius ** 2 * (self.d * t - np.sin(self.d * t))

    def blur(self, t):
        return 4 * (self.radius * np.sin(self.d * t / 2)) ** 2 * (self.nbar + .5) + 2 * self.heating * self.radius ** 2 * (t - np.sin(self.d * t) / self.d)

    def bits(self, t):
        """The density matrix of the spins in the basis of 0 and 1, from the one in the basis of J, as `Gate.bits` has it."""
        b, th, side = self.blur(t), self.phase(t), np.array([1, -1])
        s = [(i, j) for i in (0, 1) for j in (0, 1)]; push = np.array([(side[i] + side[j]) / 2 for i, j in s])
        spins = np.exp(1j * np.subtract.outer(push ** 2, push ** 2) * th - b * np.subtract.outer(push, push) ** 2) / 4
        turned = np.array([[(side[k] if i else 1) * (side[m] if j else 1) / 2 for k, m in s] for i, j in s])
        return turned @ spins @ turned.T

    def fidelity(self, t):
        v = np.array([1, 0, 0, 1j if self.phase(t) >= 0 else -1j]) / np.sqrt(2)
        return (v.conj() @ self.bits(t) @ v).real


def design(coupling, loops):
    d = 2 * coupling * np.sqrt(loops)
    return d, 2 * PI * loops / d


def rabi(g, delta, n):
    return np.sqrt(delta ** 2 + (2 * g * np.sqrt(n + 1)) ** 2)


def excited(g, delta, a, t):
    """The right-hand side of `excited_eq`."""
    n = np.arange(len(a)); w = rabi(g, delta, n)
    return np.sum(np.abs(a * (np.cos(w * t / 2) + 1j * delta / w * np.sin(w * t / 2))) ** 2)


def homWave(R, sign, phi, chi):
    """The three chances from `Meeting.wave`, for any two states."""
    U = {(0, 0): np.sqrt(R), (0, 1): 1j * np.sqrt(1 - R), (1, 0): 1j * np.sqrt(1 - R), (1, 1): np.sqrt(R)}
    way = lambda p, q: (U[0, p] * U[1, q] * np.outer(phi, chi) + sign * U[1, p] * U[0, q] * np.outer(chi, phi)) / np.sqrt(2)
    at = lambda p, q: np.sum(np.abs(way(p, q)) ** 2)
    return at(0, 1) + at(1, 0), at(0, 0), at(1, 1)


def homVisibility(R, o):
    return 2 * R * (1 - R) * o / (R * R + (1 - R) * (1 - R))


def overlap(delay, sigma, detuning, angle, purity):
    return purity * np.cos(angle) ** 2 * np.exp(-(purity * sigma * delay) ** 2 - (detuning / sigma) ** 2 / 4)


def hbtLength(size, t, m, hbar):
    return hbar * t / (m * size)


def g2(distance, length, sg, blur, axes):
    w = length ** 2 + 4 * blur ** 2
    return 1 + sg * (length / np.sqrt(w)) ** axes * np.exp(-distance ** 2 / w)


def total(width, wavelength, distance, x):
    s = width / (wavelength * distance)
    return s * np.sinc(s * x) ** 2


def joint(separation, width, wavelength, distance, x, theta, phase, coherence):
    """The right-hand sides of `joint_eq`: from the waves of the two slits, by `slit_wave`."""
    s = width / (wavelength * distance)
    wave = lambda centre: np.sqrt(s) * np.sinc(s * x) * np.exp(-2j * PI * x / (wavelength * distance) * centre)
    A, B = wave(separation / 2), wave(-separation / 2)

    def found(u, v):
        a, b = np.conj(u) * A, np.conj(v) * B
        return (abs(a) ** 2 + abs(b) ** 2 + coherence * 2 * (a * np.conj(b)).real) / 2

    e, c, z = np.exp(1j * phase), np.cos(theta / 2), np.sin(theta / 2)
    return found(c, e * z), found(z, -e * c)


def remainder(x):
    return x - 2 * PI * np.floor(x / (2 * PI) + .5)


def localCorrelation(a, b):
    return -1 + 2 * abs(remainder(a - b)) / PI


def sigma(pp, pm, mp, mm):
    n = pp + pm + mp + mm
    return np.sqrt((1 - ((pp + mm - pm - mp) / (n + 2)) ** 2) / (n + 3))


turns = np.array([[1, 1, 1], [-1, -1, 1], [1, -1, -1], [-1, 1, -1]])
bellStates = np.array([[[1, 0], [0, 1]], [[1, 0], [0, -1]], [[0, 1], [1, 0]], [[0, 1], [-1, 0]]])


def bobArrows(v, quality):
    """Bob's four arrows from `Teleport.bob`: three qubits, a worn pair, and Alice's four answers."""
    rho = np.array([[1 + v[2], v[0] - 1j * v[1]], [v[0] + 1j * v[1], 1 - v[2]]]) / 2
    pair = quality * np.einsum("ab,cd->abcd", bellStates[0], bellStates[0]) / 2 + (1 - quality) * np.einsum("ac,bd->abcd", np.eye(2), np.eye(2)) / 4
    out = []
    for B in bellStates:
        bob = np.einsum("sa,st,abcd,tc->bd", B, rho, pair, B) / 2
        bob = bob / np.trace(bob)
        out.append([2 * bob[1, 0].real, 2 * bob[1, 0].imag, (bob[0, 0] - bob[1, 1]).real])
    return np.array(out)


def register(psi, answers):
    """`TeleportRegister.there`: the half turn of each answer on its qubit, as a sum over all digits."""
    all_ = np.eye(1)
    for a in answers:
        all_ = np.kron(all_, [np.eye(2), np.diag([1, -1]), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]])][a])
    return all_ @ psi


def swapAlike(first, second):
    """`TeleportRegister.outer` and `alike`: two worn pairs, the middle two found in each of the four states, and the outer two along x, y and z."""
    pair = [q * np.einsum("ab,cd->abcd", bellStates[0], bellStates[0]) / 2 + (1 - q) * np.einsum("ac,bd->abcd", np.eye(2), np.eye(2)) / 4 for q in (first, second)]
    along = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    return np.array([[4 * np.einsum("abcd,ca,db->", np.einsum("mk,amcx,kbyd,xy->abcd", B, pair[0], pair[1], B) / 2, s, s).real for s in along] for B in bellStates])


def intact(quality, qubits):
    return ((1 + 3 * quality) / 4) ** qubits


def places(dims, parts):
    if not parts:
        return [0]
    step = int(np.prod(dims[parts[0] + 1:], dtype=int))
    return [i * step + p for i in range(dims[parts[0]]) for p in places(dims, parts[1:])]


def partialTrace(rho, dims, keep):
    rows, rest = places(dims, keep), places(dims, [k for k in range(len(dims)) if k not in keep])
    return np.array([[sum(rho[r + o, q + o] for o in rest) for q in rows] for r in rows])


def purity(rho):
    return np.sum(np.abs(rho / np.trace(rho).real) ** 2)


def entropy(rho, base):
    p = np.linalg.eigvalsh(rho / np.trace(rho).real); p = p[p > 0]
    return abs(np.sum(p * np.log(p))) / np.log(base)


def concurrence(a, b, c, d):
    return 2 * abs(a * d - b * c) / (abs(a) ** 2 + abs(b) ** 2 + abs(c) ** 2 + abs(d) ** 2)


def change(psi):
    n = len(psi)
    return np.array([[psi[(-c) % n, (b - c + n // 2) % n] for c in range(n)] for b in range(n)])


def framesPurity(psi):
    return np.sum(np.abs(psi @ psi.conj().T) ** 2) / np.sum(np.abs(psi) ** 2) ** 2


def expSeries(A, terms=60):
    """`NormedSpace.exp A`, from its series, after halving A until it is small."""
    k = max(0, int(np.ceil(np.log2(max(np.linalg.norm(A), 1e-9)))) + 1); B = A / 2 ** k
    out = term = np.eye(len(A), dtype=complex)
    for j in range(1, terms):
        term = term @ B / j; out = out + term
    for _ in range(k):
        out = out @ out
    return out


def turned(v, alike=1e-6):
    """`_fix_phase` on one column, with the entry that `Picks` names."""
    size = np.abs(v); lead = v[next(i for i in range(len(v)) if np.all(size[i] > (1 - alike) * size))]
    return v * np.conj(lead) / abs(lead)


def rotate(v, omega, delta, phase, t):
    w = np.sqrt(omega ** 2 + delta ** 2)
    if w == 0:
        return v
    ax, ay, az, c, s = omega * np.cos(phase) / w, omega * np.sin(phase) / w, delta / w, np.cos(w * t), np.sin(w * t)
    d = (ax * v[0] + ay * v[1] + az * v[2]) * (1 - c)
    return (v[0] * c + (ay * v[2] - az * v[1]) * s + ax * d, v[1] * c + (az * v[0] - ax * v[2]) * s + ay * d, v[2] * c + (ax * v[1] - ay * v[0]) * s + az * d)


def ramsey(omega, delta, wait):
    """The right-hand side of `ramsey_eq`: a pulse, a free turn and a pulse."""
    v = rotate((0, 0, 1), omega, delta, 0, PI / (2 * omega))
    v = rotate(rotate(v, 0, delta, 0, wait), omega, delta, 0, PI / (2 * omega))
    return (1 - v[2]) / 2
