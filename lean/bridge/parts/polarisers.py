"""Holds demos/parts/polarisers.js against Polarisers. See `../compare.py`."""
import numpy as np

import polarisers_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for n in range(8):                                                                # filter_right, plate_right and, for a mixture, filter_mix and plate_mix
        weights, fields = rng.dirichlet([1, 1, 1]), [wave(2) for _ in range(3)]; start = sum(w * M.stokes(*f) for w, f in zip(weights, fields)); want, pieces = [start], []
        for _ in range(5):
            t = rng.uniform(0, np.pi)
            if rng.uniform() < .5:
                p, q = rng.uniform(0, 1, 2); on, off = np.sqrt([p, q]); pieces.append(dict(angle=np.degrees(t), passes=p, leaks=q))
            else:
                d = rng.uniform(0, 2 * np.pi); on, off = 1, np.exp(1j * d); pieces.append(dict(angle=np.degrees(t), delay=np.degrees(d)))
            fields = [M.turned(t, on, off, *f) for f in fields]; want.append(sum(w * M.stokes(*f) for w, f in zip(weights, fields)))
        chances = [after[0] / before[0] for before, after in zip(want, want[1:])]      # photons
        case(f"a row of five {n}", [*np.concatenate(want), *chances], None, ["row", dict(start=start.tolist(), pieces=pieces)])
    for n in range(4):                                                                # split_whole, with what goes each way from the field
        x, y = wave(2); t = rng.uniform(0, np.pi); start = M.stokes(x, y); ways = [M.stokes(*M.turned(t, *on, x, y)) for on in ((1, 0), (0, 1))]
        assert abs(ways[0][0] + ways[1][0] - start[0]) < 1e-12
        case(f"a beam splitter {n}", np.concatenate(ways), None, ["split", dict(start=start.tolist(), angle=np.degrees(t))])
    for between in (0, 1, 7, 30):                                                     # row_eq at the angles of `rung`, so ladder_eq
        N = between + 1
        case(f"a ladder of {N} steps", M.row(np.pi / 2 * np.arange(N + 1) / N), None, ["steps", dict(between=between)])
