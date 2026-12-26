"""The definitions of Anomalies, GaugeReps, GaugeRunning and GaugeTheories, in numbers."""
import numpy as np
from itertools import product


def weights3(p, q):
    """GaugeReps.weight, for generators with the entries (x, y, −x − y), as (what x gets, what y gets) for each state."""
    return np.array([(q - j + k - (p - i + j), q + i - k - (p - i + j)) for i in range(p + 1) for j in range(q + 1) for k in range(i + j + 1)], float)


def numbers3(p, q, rng):
    """dim, T and A of su3_states, su3_square and su3_cube, from sums over the states."""
    x, y = rng.uniform(.5, 2, 2); w = weights3(p, q) @ [x, y]; e = np.array([x, y, -x - y])
    return [len(w), np.sum(w**2) / (2 * np.sum(e**2)), np.sum(w**3) / np.sum(e**3)]


def numbers2(m):
    """The same for m states of SU(2): doublet_index."""
    return [m, np.sum((m - 1 - 2 * np.arange(m))**2) / 4, 0]


def moments(fields, x, y):
    """tr X and tr X³ of Anomalies.Act over all fermions, for one generator of SU(3) × SU(2) × SU(3)′ × U(1) × U(1)′: eigenvalues add up over the factors."""
    one = three = 0
    for f in fields:
        parts = [weights3(*f["a"]) @ x[:2], (f["b"] - 1 - 2 * np.arange(f["b"])) * x[2], weights3(*f["c"]) @ x[3:5], [f["q"][0] * y[0] + f["q"][1] * y[1]]]
        s = np.array([sum(c) for c in product(*parts)])
        one, three = one + f["copies"] * np.sum(s), three + f["copies"] * np.sum(s**3)
    return one, three


part = lambda sign, h: -sign * (2 * h**2 - 1 / 6)                                                # GaugeRunning.part: share, with its sign


def beta(adjoint, fermions, scalars):
    """GaugeTheories.beta, with the three numbers from boson, weyl and scalar."""
    return (part(1, 1) + part(1, -1)) * adjoint + 2 * part(-1, .5) * fermions + 2 * part(1, 0) * scalars


def straight(inverse, b, l):
    """GaugeRunning.straight."""
    return inverse - b / (2 * np.pi) * l


def together(H, B):
    """GaugeRunning.mixed_pole: how far H − l B/2π stays positive, from the largest eigenvalue of H⁻¹B."""
    return 2 * np.pi / np.max(np.linalg.eigvals(np.linalg.solve(H, B)).real)
