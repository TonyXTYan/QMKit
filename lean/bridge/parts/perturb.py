"""Holds the code against Perturbation. See `../compare.py`."""
import numpy as np

import perturb_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for n, own, within in ((2, [0], 0), (4, [2], 0), (5, [1, 2], .2), (6, [3, 4, 5], .3), (4, [0, 1], 0)):
        e = np.arange(n) + rng.uniform(-.2, .2, n)
        if len(own) > 1:
            e[own] = e[own[0]] + (np.arange(len(own)) * .1 if within else 0)
        e = np.sort(e); V = wave((n, n)) / 4; V = V + V.conj().T; N, s = 7, rng.uniform(-.1, .1)
        # e is in order and H0 is diagonal, so its states are the unit vectors, with the phase 1.
        omega, a = M.bloch(e, V, own, N); x, y = M.root(M.product([w.conj().T for w in omega], omega))
        h, states = M.product(M.product(x, a), y), M.product(omega, y)
        values = np.linalg.eigvalsh(M.upTo(h, 4, s))
        want = [*np.ravel(h), *np.ravel(states), *(z.trace() for z in a), *values]

        def run(qm):
            z = qm.perturb.expand(np.diag(e), V, own[0], N, within)
            assert list(z.levels) == own
            return [*np.ravel(z.h), *np.ravel(z.states), *z.energies, *z.at(s, 4)["values"]]

        case(f"perturb n={n} group={len(own)}", want, run, ["perturb", dict(H0=np.diag(e).ravel().tolist(), V=split(V), level=own[0], order=N, within=within, strength=s, upTo=4)], 1e-9)
        if len(own) == 1:
            k = own[0]; rest = [i for i in range(n) if i != k]
            want = [*(omega[1][i, 0] for i in rest), *(abs(V[i, k]) ** 2 / (e[k] - e[i]) for i in rest)]

            def run(qm):
                z = qm.perturb.mixing(np.diag(e), V, k)
                return [*z["amplitudes"], *z["parts"]]

            case(f"mixing n={n}", want, run, ["mixing", dict(H0=np.diag(e).ravel().tolist(), V=split(V), level=k)])

    for _ in range(4):                                                              # the two levels of the lab
        v, b, t = rng.uniform(.1, 1), rng.uniform(-1, 1), rng.uniform(0, 1)
        most = min(1.8 / np.sqrt(4 * v * v + b * b), 8)
        case("two levels of the lab", [M.twoLevels(b, v, t * most)[0], abs(M.meet(b, v)), abs(np.angle(M.meet(b, v)))], None, ["twoLevels", dict(coupling=v, lean=b, t=t)])
