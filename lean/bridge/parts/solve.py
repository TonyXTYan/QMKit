"""Holds the code against Errors, Chain, Lanczos, Shapes and Minimise. See `../compare.py`."""
import numpy as np

import solve_model as M


def cases(case, rng, qmkit, modules, wave, split):
    def several(P, b, c):
        """Outputs that are polynomials of one input each, and products of two."""
        P, b = np.array(P), np.array(b)                                                # output, input, power 1 to 4 ; output, input, input
        return lambda y: [c[o] + sum(P[o, i, k] * y[i] ** (k + 1) for i in range(P.shape[1]) for k in range(4))
                          + sum(b[o, i, k] * y[i] * y[k] for i in range(P.shape[1]) for k in range(i)) for o in range(len(c))]


    for n, kind in ((1, "errors"), (3, "errors"), (3, "cov"), (4, "zero"), (2, "one"), (3, "cov")):
        x, s = rng.uniform(-2, 2, n), rng.uniform(.1, 1, n)
        if kind == "zero":
            s[1] = 0
        P, b, c = rng.normal(size=(2, n, 4)) / [1, 2, 6, 24], rng.normal(size=(2, n, n)), rng.normal(size=2)
        if kind == "one":                                                             # one goes with the other: a direction without spread
            s, corr = np.array([.5, .25]), np.ones((2, 2))
        else:
            A = rng.normal(size=(n, n)); corr = A @ A.T; corr = corr / np.sqrt(np.outer(np.diag(corr), np.diag(corr))); np.fill_diagonal(corr, 1)
            corr = np.tril(corr) + np.tril(corr, -1).T
        f, errors = several(P, b, c), s if kind == "errors" else corr * np.outer(s, s)
        L = np.diag(s) if kind == "errors" else M.root(errors)
        each = [M.derived(lambda y: np.asarray(f(y))[o], x, L, s) for o in range(2)]
        want = np.concatenate([f(x), [e[2] for e in each], [e[3] for e in each], [each[a][1] @ each[d][1] for a in range(2) for d in range(2)], np.abs([e[0] for e in each]).T.ravel()])

        def run(qm):
            r = qm.uncertainty.propagate(lambda *y: f(y), x, errors, method="derivative")
            return np.concatenate([np.ravel(r[k]) for k in ("value", "sigma", "sigma_error", "covariance", "contributions")])

        args = dict(x=x.tolist(), errors=np.asarray(errors).tolist(), P=P.tolist(), b=b.tolist(), c=c.tolist())
        case(f"uncertainty derivative {kind}", want, run, ["uncertainty", args], 1e-8)
        even = rng.uniform(0, 1, 2 * ((20 * n + 1) // 2)); z = np.array([v for u, w in zip(even[::2], even[1::2]) for v in M.normals(u, w)])[:20 * n].reshape(20, n)
        y = np.array([f(x + L @ row) for row in z])
        want = np.concatenate([y.mean(0), np.cov(y.T).ravel()])

        def drawn(qm):
            left = iter(even.tolist())
            r = qm.uncertainty.propagate(lambda *y: f(y), x, errors, method="sampling", samples=20, random=lambda: next(left))
            return np.concatenate([r["mean"], np.ravel(r["covariance"])])

        case(f"uncertainty sampling {kind}", want, drawn, ["uncertainty", dict(args, even=even.tolist())], 1e-9)

    for atoms, sites, ring in ((1, 1, False), (3, 2, True), (2, 4, True), (4, 3, False), (3, 4, True)):
        J, U = rng.uniform(.2, 2), rng.uniform(-2, 5); H, S = M.chainMatrix(sites, atoms, J, U, ring), M.occupations(sites, atoms)
        psi, k, mu, t = wave(len(S)), rng.uniform(-4, 4, 3), rng.uniform(1, 2), rng.uniform(-2, 2)
        E, ground, miss = M.lanczos(H, np.full(len(S), len(S) ** -.5), len(S)); C = M.coherence(sites, atoms, psi)
        w, v = np.linalg.eigh(H)
        want = np.concatenate([np.ravel(S), [E], ground, v @ (np.exp(-1j * w * t) * (v.T @ psi)), np.diag(C), M.variance(sites, atoms, psi), C.ravel(), [M.momentum(C, q) for q in k],
                               [M.lobe(mu, 2), M.lobe(mu, 1)]])
        assert miss < 1e-9 and abs(sum(M.momentum(C, 2 * np.pi * q / sites) for q in range(sites)) - atoms) < 1e-9

        def bosons(qm):
            c = qm.hubbard.chain(atoms, sites, J, U, ring); g = c.ground()
            return np.concatenate([np.ravel(c.states), [g["energy"]], g["psi"], c.evolve(psi, t), c.numbers(psi), c.variance(psi), np.ravel(c.coherence(psi)), c.momentum(psi, k),
                                   [qm.hubbard.lobe(mu, 2), qm.hubbard.lobe(mu, 1)]])

        case(f"hubbard {atoms} on {sites}", want, bosons, ["hubbard", dict(atoms=atoms, sites=sites, J=J, U=U, ring=ring, psi=split(psi), k=k.tolist(), mu=mu, t=t)], 1e-9)

    for shape, walls in (((5, 6), False), ((9, 8), True), ((19, 15), True), ((14, 22), False)):
        L = tuple(rng.uniform(4, 9, 2)); V = rng.uniform(0, 4, shape); m, hb = rng.uniform(.5, 2, 2); tx, ty = (hb**2 / (2 * m * (l / n) ** 2) for l, n in zip(L, shape))
        region = rng.uniform(-.12, 1, shape) if walls else None
        d = M.diagonal(V, region, tx, ty); found = []
        for points in M.pieces(M.insideOf(shape, region)):
            H = np.array([[M.entry(d, tx, ty, p, q) for q in points] for p in points]); found += np.linalg.eigvalsh(H).tolist()
            low = min(V[p] for p in points); B = rng.normal(size=len(points))
            i, j = np.array(points).T
            case("solve2d inverse", M.inverse(points, d - low, tx, ty, B),
                 lambda qm: qm.solve2d._Inverse(i, j, d[i, j], low, tx, ty)(B[:, None]) if qm is qmkit else M.inverse(points, d - low, tx, ty, B), ["nothing", {}])
        case(f"solve2d {shape} walls={walls}", sorted(found)[:6], lambda qm: qm.solve2d.eigen(V, qm.Grid2D.periodic(shape, L), region, m, hb, 6)["energies"],
             ["solve2d", dict(n=shape, length=L, V=V.ravel().tolist(), region=None if region is None else region.ravel().tolist(), m=m, hbar=hb, count=6)], 1e-8)

    for n, g in ((16, 3.0), (25, 30.0), (32, 0.0), (32, -.4)):
        L, m, hb = rng.uniform(6, 10), rng.uniform(.6, 1.5), rng.uniform(.7, 1.2); dx = L / n; x = -L / 2 + dx * np.arange(n); V = x**2 / 2 + 1
        psi, mu, E = M.condensate(V, dx, g, m, hb, np.exp(-x**2 / 2))

        def cloud(qm):
            r = qm.solve1d.condensate(V, qm.Grid.periodic(n, L), g, m, hb)
            return np.concatenate([[r["mu"], r["energy"]], r["psi"]])

        case(f"condensate g={g}", np.concatenate([[mu, E], psi]), cloud, ["condensate", dict(n=n, length=L, V=V.tolist(), g=g, m=m, hbar=hb)], 1e-9)
