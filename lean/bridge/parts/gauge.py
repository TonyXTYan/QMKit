"""Holds js/gauge.js against Anomalies, GaugeReps, GaugeRunning and GaugeTheories. See `../compare.py`."""
import numpy as np

import gauge_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for p, q in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 1), (2, 5), (7, 4), (0, 9)]:                       # su3_states, su3_square, su3_cube
        case(f"SU(3) [{p},{q}]", M.numbers3(p, q, rng), None, ["representation", dict(group="SU(3)", labels=[p, q])])
    for m in (1, 2, 3, 6, 9, 14):                                                                               # doublet_index
        case(f"SU(2), {m} states", M.numbers2(m), None, ["representation", dict(group="SU(2)", labels=[m - 1])])
    for n in range(8):                                                                                          # line_field, cube_field, conditions_iff, gravity_iff and doublets
        labels = lambda: [int(v) for v in rng.integers(0, 3, 2)]
        fields = [dict(a=labels(), b=int(rng.integers(1, 6)), c=labels(), q=[int(v) for v in rng.integers(-3, 4, 2)], copies=int(rng.integers(1, 4))) for _ in range(4)]
        x, y = rng.uniform(-1, 1, 5), rng.uniform(-1, 1, 2)
        case(f"four random fields {n}", M.moments(fields, x, y), None, ["moments", dict(fields=fields, x=x.tolist(), y=y.tolist())])
    for n in range(6):                                                                                          # beta, straight, meet_iff
        gen, higgs, extra = int(rng.integers(0, 6)), int(rng.integers(0, 4)), int(rng.integers(1, 4)); a = rng.uniform(8, 60, 3); mass, l = rng.uniform(1, 9), rng.uniform(10, 20)
        b = np.array([M.beta(3, 2 * gen, 0), M.beta(2, 2 * gen, higgs / 2), M.beta(0, 10 / 3 * gen, higgs / 2)]); more = np.array([2 / 3 * 3 * extra, 0, 0])
        at = M.straight(M.straight(a, b, mass), b + more, l - mass)
        case(f"running {n}", [*b, *(b + more), *M.straight(a, b, -3), *at], None, ["running", dict(gen=gen, higgs=higgs, extra=extra, a=a.tolist(), mass=float(mass), l=float(l))])
        case(f"poles {n}", [(2 * np.pi / abs(v) * u) * np.sign(v) for u, v in zip(a, b)], None, ["poles", dict(gen=gen, higgs=higgs, a=a.tolist())])      # pole
        i = 3 / 5 * a[2]; L = (i - a[1]) * 2 * np.pi / (3 / 5 * b[2] - b[1]) if b[1] < 3 / 5 * b[2] else 0
        case(f"crossing {n}", [L, M.straight(a[1], b[1], L)], None, ["meeting", dict(gen=gen, higgs=higgs, a=a.tolist(), none=bool(L == 0))])
    for n in range(8):                                                                                          # mixed_iff and mixed_pole: two U(1)s
        q = rng.integers(-3, 4, (3, 2)); q[0] = [1, 2]; b = 4 / 3 * q.T @ q; h = rng.uniform(5, 40, 2); c = rng.uniform(-.6, .6) * np.sqrt(h[0] * h[1]); H = np.array([[h[0], c], [c, h[1]]])
        case(f"two U(1)s {n}", [M.together(H, b), *M.straight(H, b, 2.5)[np.triu_indices(2)]], None, ["leaking", dict(q=q.tolist(), h=h.tolist(), c=float(c))])
