"""Holds the code against Recurrence, SpinTurn, SpinTwist and Fock. See `../compare.py`."""
import math
from fractions import Fraction

import numpy as np

import spin_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for n in (0, 1, 2, 3, 7, 16):                                                                       # Recurrence, SpinTurn, SpinTwist and Fock
        angle, (x, y, z) = rng.uniform(-7, 7), M.spinMatrices(n)
        d = M.grown(np.cos(angle / 2), np.sin(angle / 2), n)
        assert np.max(abs(d - M.turned(n, angle))) < 1e-12                                              # rotation_eq
        def run(qm):
            it = qm.spin.matrices(n / 2)
            return np.concatenate([np.ravel(it["x"]), np.ravel(it["y"]), np.ravel(it["z"]), np.ravel(qm.spin.rotation(n / 2, angle))])
        case(f"spin 2j={n}", np.concatenate([x.ravel(), y.ravel(), z.ravel(), d.ravel()]) if n else [0, 0, 0, 1], run, ["spinTurn", dict(j=n / 2, angle=angle)])

    for n in (2, 3, 4, 9, 40):
        parts = ("mean", "least", "most", "tilt")
        for angle in (0.0, rng.uniform(-1, 1), rng.uniform(1, 6), np.pi / 2):
            psi = M.twisted(n, angle)
            told, seen = M.twist(n, angle), M.squeezing(*M.spinMoments(n, psi))
            if angle and abs(angle - np.pi / 2) > 1e-9:                                                 # twist_eq
                assert np.allclose([abs(told[0]), told[1], told[2], told[3] * (-1 if told[0] < -1e-9 else 1)], seen, atol=1e-9)
            case(f"twisted n={n}", [*psi, *told], lambda qm: (lambda t: [*qm.spin.twisted(n, angle), *(t[q] for q in parts)])(qm.spin.twist(n, angle)),
                 ["twisted", dict(n=n, angle=angle)])
        wild = wave(n + 1)
        arrow, spread = M.spinMoments(n, wild)
        def run(qm):
            it, s = qm.spin.moments(wild), qm.spin.squeezing(wild)
            return np.concatenate([it["arrow"], np.ravel(it["spread"]), [s[q] for q in parts]])
        case(f"moments n={n}", np.concatenate([arrow, spread.ravel(), M.squeezing(arrow, spread)]), run, ["moments", dict(state=split(wild))])

    for size, alpha in ((1, 0j), (1, .4 + .3j), (12, 1.5 - 2j), (20, -6 + 1j), (30, .1j), (900, 28 + 9j), (1600, 40j)):   # the last two start below the least double
        psi, lost = M.coherentState(alpha, size)
        def run(qm):
            s = qm.fock.coherent(alpha, size)
            return [*s["psi"], s["lost"], *np.ravel(qm.fock.poisson(abs(alpha)**2, np.arange(size)))]
        case(f"coherent {size}", [*psi, lost, *(abs(psi)**2)], run, ["coherent", dict(alpha=[alpha.real, alpha.imag], size=size)], 1e-9)
        if size <= 30 and size > 1:
            case(f"lower {size}", M.lower(size), lambda qm: qm.fock.lower(size), ["lower", dict(size=size)])

    for sizes in ([3], [2, 3], [3, 1, 2], [2, 2, 3, 2]):
        case(f"modes {sizes}", np.concatenate([M.mode(sizes, j).ravel() for j in range(len(sizes))]), lambda qm: np.ravel(qm.fock.modes(sizes)), ["modes", dict(sizes=sizes)])
    for n in (1, 2, 3, 5):
        case(f"fermions {n}", np.concatenate([M.fermion(n, j).ravel() for j in range(n)]), lambda qm: np.ravel(qm.fock.fermions(n)), ["fermions", dict(modes=n)])

    for first, second in ((1, 1), (1, 4), (3, 2), (5, 5), (4, 9)):
        psi, theta, phase = wave((first, second)), rng.uniform(-4, 4), rng.uniform(-4, 4)
        out, lost = M.beamSplitter(first, second, theta, phase, psi)
        assert abs(np.sum(abs(out)**2) + lost - np.sum(abs(psi)**2)) < 1e-12 * np.sum(abs(psi)**2)      # split_norm
        def run(qm):
            s = qm.fock.beam_splitter(psi.ravel(), [first, second], theta, phase)
            return [*s["psi"], s["lost"]]
        case(f"beam splitter {first} {second}", [*out.ravel(), lost], run, ["beamSplitter", dict(psi=split(psi), sizes=[first, second], theta=theta, phase=phase)])

    for _ in range(8):                                                                                  # run_whole and tame_small: a recurrence that leaves the range of a double, in fractions too
        a, b, power = rng.normal(size=300) * 10 ** rng.uniform(-4, 4), rng.normal(size=300) * 10 ** rng.uniform(-4, 4), rng.uniform(-3, 3)
        x, (s, t), held = [Fraction(0), Fraction(1)], ((0.0, 1.0, power), (0.0, 1.0, power)), []
        for j in range(300):
            x.append(Fraction(a[j]) * x[-1] + Fraction(b[j]) * x[-2])
            s, t = M.tame(s[1], a[j] * s[1] + b[j] * s[0], s[2]), qmkit._recurrence.tame(t[1], a[j] * t[1] + b[j] * t[0], t[2])
            assert 1e-100 <= max(abs(s[0]), abs(s[1])) <= 1e100 and np.allclose(s, t, rtol=1e-13, atol=0)
        size = math.log(abs(x[-1].numerator)) - math.log(x[-1].denominator)
        assert abs(math.log(abs(t[1])) + t[2] - power - size) < 1e-9 and (t[1] > 0) == (x[-1] > 0)
        p = -t[2] + rng.uniform(-5, 5) if abs(t[2]) < 600 else rng.uniform(-900, 0)
        assert abs(qmkit._recurrence.whole(t[1], p) - M.whole(t[1], p)) <= 1e-13 * abs(M.whole(t[1], p))
