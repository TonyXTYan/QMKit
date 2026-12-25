"""Holds the code against Plain, Sums, FluidParts, Zener, LabPaths and LabWaves. See `../compare.py`."""
import numpy as np

import rest_model as M


def cases(case, rng, qmkit, modules, wave, split):
    unit = lambda n: (lambda v: v / np.linalg.norm(v))(wave(n))
    for _ in range(8):                                                                # Plain.lean
        phi, chi, R, size, t, m, hb, dens = unit(3), unit(3), rng.uniform(), *rng.uniform(.5, 2, 5); axes, like = int(rng.integers(1, 4)), abs(np.vdot(phi, chi)) ** 2
        case("classical and filling", [M.classical(phi, chi, R), M.filling(dens, size, t, m, hb, axes)],
             lambda qm: [qm.hom.classical(like, R), qm.hbt.filling(dens, qm.hbt.length(size, t, m, hb), axes)],
             ["plain", dict(overlap=like, R=R, density=dens, size=size, t=t, m=m, hbar=hb, axes=axes)])
        psi, A, rho = wave(3), wave((3, 3)), wave((3, 3))
        case("expect", [M.expect(rho, A), M.expect(np.outer(psi, psi.conj()), A)], lambda qm: [qm.density.expect(rho, A), qm.density.expect(psi, A)],
             ["expect", dict(rho=split(rho), A=split(A), psi=split(psi))])
        (a, b), (om, de), ph, t = wave(2), rng.uniform(-3, 3, 2), rng.uniform(-7, 7), rng.uniform(0, 5)     # bloch_turns, p1_bloch, rabi_eq
        up = M.drive(om, de, ph, 1, 0, t)[1]
        case("qubit", [*M.bloch(a, b), *M.bloch(*M.drive(om, de, ph, a, b, t)), abs(b) ** 2 / (abs(a) ** 2 + abs(b) ** 2), abs(up) ** 2],
             lambda qm: [*qm.qubit.bloch(a, b), *qm.qubit.rotate(qm.qubit.bloch(a, b), om, de, ph, t), qm.qubit.p1(qm.qubit.bloch(a, b)), qm.qubit.rabi(om, de, t)],
             ["qubit", dict(a=split(a), b=split(b), omega=om, delta=de, phase=ph, t=t)])
        a, b, V = *rng.uniform(-7, 7, 2), rng.uniform(); four = rng.uniform(-7, 7, 4); E = [M.singletChance(x, y, V, 1, 1) * 4 - 1 for x in four[:2] for y in four[2:]]
        case("singlet", [*(M.singletChance(a, b, V, s, t) for s, t in ((1, 1), (1, -1), (-1, 1), (-1, -1))), sum(s * t * M.singletChance(a, b, V, s, t) for s in (1, -1) for t in (1, -1)), abs(E[0] - E[1] + E[2] + E[3])],
             lambda qm: [*(qm.bell.probabilities(a, b, V)[k] for k in ("pp", "pm", "mp", "mm")), qm.bell.correlation(a, b, V), qm.bell.chsh([qm.bell.correlation(x, y, V) for x in four[:2] for y in four[2:]])],
             ["singlet", dict(a=a, b=b, V=V, four=four.tolist())])
    for n, p in ((2, 2), (2, 3), (3, 2), (1, 4)):                                       # kron_first and kron_second
        A, B = wave((n, n)), wave((p, p)); K = M.kron(A, B)
        case(f"kron {n} {p}", [*K.ravel(), *(A * np.trace(B)).ravel(), *(B * np.trace(A)).ravel()],
             lambda qm: (lambda K: [*K.ravel(), *qm.density.partial_trace(K, [n, p], [0]).ravel(), *qm.density.partial_trace(K, [n, p], [1]).ravel()])(qm.matrix.kron(A, B)),
             ["kron", dict(A=split(A), B=split(B), dims=[n, p])])

    for n in (1, 2, 5, 8, 15):                                                        # Sums.lean
        L, x0, a, b = rng.uniform(2, 20), rng.uniform(-5, 5), wave(n), wave(n); g = M.Grid(n, L, x0); axis = x0 + g.dx * np.arange(n); ks = (np.arange(n) - n // 2) * g.dk
        norm = lambda f: np.sqrt(np.sum(np.abs(f) ** 2) * g.dx)
        waves = np.arange(1 - n, n); coef = wave(len(waves)); f = lambda x: np.sum(coef * np.exp(1j * waves * g.dk * x)); inside = np.exp(1j * waves * g.dk * x0) * np.where(waves == 0, L, 0)
        want = [np.sum(coef * inside), norm(a), *(a / norm(a)), np.sum(a.conj() * b) * g.dx, *M.moments(axis, np.abs(a) ** 2, g.dx), *M.moments(ks, np.abs(b) ** 2, g.dk)]
        psi = np.array([f(x) for x in axis])                                          # integrate_exact

        def run(qm):
            q = qm.Grid.periodic(n, L, x0 + L / 2); r, s = q.moments(a), q.moments_k(b)
            return [q.integrate(psi), q.norm(a), *q.normalize(a), q.overlap(a, b), r["norm"], r["mean"], r["sigma"], s["norm"], s["mean"], s["sigma"]]

        case(f"sums n={n}", want, run, ["sums", dict(n=n, length=L, center=x0 + L / 2, f=split(psi), a=split(a), b=split(b))], 1e-10)
        v = rng.normal(size=n); h = L / (n + 1); full = np.r_[0, v, 0]
        case(f"trapezoid n={n}", [np.sum(h * (full[1:] + full[:-1]) / 2)], lambda qm: [qm.Grid.dirichlet(n, x0, x0 + L).integrate(v)], ["trapezoid", dict(n=n, xMin=x0, xMax=x0 + L, f=v.tolist())])
    for n in ((2, 3), (4, 4), (8, 4)):
        L, at, a, b, fx, fy = rng.uniform(3, 12, 2), rng.uniform(-3, 3, 2), wave(n), wave(n), rng.normal(size=n[0]), rng.normal(size=n[1])
        gx, gy = (M.Grid(n[i], L[i], at[i] - L[i] / 2) for i in (0, 1)); X, Y = (at[i] - L[i] / 2 + g.dx * np.arange(g.n) for i, g in enumerate((gx, gy))); dA = gx.dx * gy.dx; d = np.abs(a) ** 2
        mx, my = M.moments(X, d.sum(1) * gy.dx, gx.dx), M.moments(Y, d.sum(0) * gx.dx, gy.dx); width = L / 3
        want = [*np.outer(fx, fy).ravel(), a.sum() * dA, np.sqrt(d.sum() * dA), np.vdot(a, b) * dA, *(d.sum(1) * gy.dx), *(d.sum(0) * gx.dx), *mx, *my[1:],
                *(M.edge(X[0], X[0] + L[0], width[0], x) * M.edge(Y[0], Y[0] + L[1], width[1], y) for x in X[1:] for y in Y[1:])]

        def run(qm):
            q = qm.Grid2D.periodic(n, tuple(L), tuple(at)); s, r = q.marginals(a), q.moments(a)
            return [*q.product(fx, fy).ravel(), q.integrate(a), q.norm(a), q.overlap(a, b), *s["x"], *s["y"], *(r[k] for k in ("norm", "mean_x", "sigma_x", "mean_y", "sigma_y")),
                    *qm.evolve2d.absorbing_mask(q, tuple(width))[1:, 1:].ravel()]

        case(f"sums in 2D n={n}", want, run, ["sums2", dict(n=n, length=L.tolist(), center=at.tolist(), a=split(a), b=split(b), fx=fx.tolist(), fy=fy.tolist(), width=width.tolist())])
    V, W, dt, psi = rng.normal(size=(4, 8)), rng.normal(size=(4, 8)), .1, wave((4, 8)); gx, gy = M.Grid(4, 5., -2.5), M.Grid(8, 7., -3.5)
    want = M.step(-W * dt / 2, lambda f: M.kinetic2D(gx.kineticAngle(1, 1, dt), gy.kineticAngle(1, 1, dt), f), psi)       # the same steps in another potential
    case("another potential", want, lambda qm: qm.evolve2d.split_step(qm.Grid2D.periodic((4, 8), (5., 7.)), V, dt).potential(W).step(psi),
         ["potential", dict(n=[4, 8], length=[5., 7.], V=V.ravel().tolist(), W=W.ravel().tolist(), dt=dt, psi=split(psi))])

    for n in ((4, 8), (8, 8)):                                                        # FluidParts.lean
        L, (g, n0, m, hb) = rng.uniform(6, 9, 2), rng.uniform(.6, 1.6, 4); gx, gy = (M.Grid(n[i], L[i], -L[i] / 2) for i in (0, 1)); X, Y = (g_.x0 + g_.dx * np.arange(g_.n) for g_ in (gx, gy))
        psi, V, U, K, time = wave(n) / 4 + 1.5, rng.normal(size=n) / 3, rng.normal(size=n) / 3, rng.uniform(.5, 2), rng.uniform(.1, 1.5); side, xi = 5., hb / np.sqrt(m * g * n0)
        vortices = [(*rng.uniform(-2.3, 2.3, 2), s) for s in (1, -1, 1)]; a, om, high, soft = rng.uniform(.5, 2, 4)
        asked = [dict(x=x, y=y, sign=s) for x, y, s in vortices]
        want = np.concatenate([M.flat(a, om, m, hb), [M.box(side, high, soft, x, y) for x in X for y in Y], [M.gasEnergy(gx, gy, g, n0, m, hb, V, psi)], M.flux(gx, gy, g, n0, m, hb, V, U, psi, K),
                               M.imprint(psi, X, Y, vortices, side, xi).ravel(), M.settle(gx, gy, g, g * n0, m, hb, V, time, psi).ravel()])

        def run(qm):
            q = qm.Grid2D.periodic(n, tuple(L)); gas = qm.fluid.gas(q, g, n0, m, hb); s, f = qm.fluid.flat(a, om, m, hb), gas.flux(psi, [K], V, U)
            return np.concatenate([[s["thickness"], s["strength"], s["g"]], qm.fluid.box(q, side, high, soft).ravel(), [gas.energy(psi, V)], *(f[k] for k in ("held", "up", "pressure", "beams", "loop")),
                                   gas.imprint(psi, asked, side).ravel(), gas.settle(psi, V, time).ravel()])

        case(f"fluid parts n={n}", want, run, ["fluid", dict(n=n, length=L.tolist(), g=g, density=n0, m=m, hbar=hb, a=a, omega=om, side=side, height=high, edge=soft, V=V.ravel().tolist(),
                                                               loop=U.ravel().tolist(), psi=split(psi), K=K, vortices=asked, time=time)], 1e-10)
    for n in (0, 1, 2, 3, 9):
        at, sign = rng.integers(0, 4, (n, 2)).astype(float), rng.choice([-1, 1], n)          # whole numbers, so that distances tie
        asked = [dict(x=x, y=y, sign=int(s)) for (x, y), s in zip(at, sign)]
        case(f"likeness of {n}", [1 + M.likeness(at, sign)], lambda qm: [1 + qm.fluid.likeness(asked)], ["likeness", dict(vortices=asked)])
    rub = dict(m=1.443160648e-25, a=100.4 * 5.29177210544e-11)
    for side in (9., 40., 83., 200., 330., 540.):
        dens, f, heal = *rng.uniform(1, 90, 2), rng.uniform(.1, 2); k = rng.uniform(.01, 4)
        case("the lab's units and grid", [*M.scales(dens, f, **rub, hbar=1.0545718176461563913e-34), heal, *M.labGrid(side), k * np.sqrt(1 + k * k / 4)], None,
             ["lab", dict(density=dens, squeeze=f, healing=heal, side=side, k=k)])
    n, dx, k = 8, .7, [.3, 1.1, 2.9]; field = rng.normal(size=(2 * n, 2 * n)); field = field + np.roll(field[::-1, ::-1], 1, (0, 1))
    case("spectra at any wave number", [M.aroundAll(field, None, dx, v, n) for v in k], None, ["directions", dict(n=n, dx=dx, k=k, even=field.ravel().tolist())], 1e-4)     # J₀ from a table: shares_exact

    for n in (2, 3, 6):                                                               # Zener.lean
        depth, d, m, hb = rng.uniform(.5, 2, 4); F = rng.normal()
        case("zener", [M.zener(M.gapOf(depth, d, m, hb), m, d, hb, F)], lambda qm: [qm.lattice.optical(depth, d, m, hb).zener(F)], ["zener", dict(depth=depth, d=d, m=m, hbar=hb, force=F)], 1e-9)
        psi = wave(n + 1)
        case("fisher", [M.fisher(psi)], lambda qm: [qm.spin.squeezing(psi)["fisher"]], ["fisher", dict(psi=split(psi))])

    for _ in range(4):                                                                # LabPaths.lean
        n, dt, trap = int(rng.integers(1, 9)), rng.uniform(.05, .3), rng.uniform(0, 1.2); A, B = M.kernelList(dt, trap, n)
        kinks, spread, x = int(rng.integers(0, 30)), rng.uniform(.1, 2), rng.normal(size=7)
        case("slices", [*A, *B, M.meanArrow(kinks, spread), M.action(dt, x)], None, ["slices", dict(slices=n, dt=dt, trap=trap, kinks=kinks, spread=spread, x=x.tolist())])
        case("arrows", [M.meanArrow(kinks, spread), M.action(dt, x)], lambda qm: [qm.paths.mean_arrow(kinks, spread), qm.paths.action(x, dt)], ["arrows", dict(kinks=kinks, spread=spread, x=x.tolist(), dt=dt)])
        F, hb, aim = rng.normal(), rng.uniform(.3, 1), rng.uniform(-2, 2); at = (aim - F) / 2
        each = int(np.ceil(8 / min(.02, .6 * hb / 8, 8 / 120))); y = at - 4 + (rng.integers(0, each, 5) + .5) * 8 / each
        case("arrows under a force", M.kinkArrow(F, 1, hb, y, aim, 8 / each), None, ["force", dict(hbar=hb, detector=aim, force=F, kinks=y.tolist())], 1e-10)     # force_shift

    n, x, size, angle, r = 14, rng.uniform(-3, 3), rng.uniform(0, 2), rng.uniform(-4, 4), rng.uniform(-1, 1)       # LabWaves.lean
    scaled = lambda v: v / np.linalg.norm(v)
    case("the lab's oscillator", np.concatenate([M.levels(x, n), M.coherent(size, angle, n), M.squeezed(r, n), scaled(M.bright(size, r, n))]), None, ["oscillator", dict(n=n, x=x, size=size, angle=angle, r=r)], 1e-10)
    for n in (1, 2, 5):
        psi, th, ph, turn = scaled(wave(n + 1)), rng.uniform(0, 3), rng.uniform(-4, 4), rng.uniform(-3, 3); Jx, Jy, Jz = M.spinJ(n); rows, columns = 9, 12
        dirs = [(np.pi * i / (rows - 1), 2 * np.pi * j / columns) for i in range(rows) for j in range(columns)]
        husimi = [abs(np.vdot(M.spins(n, a, b), psi)) ** 2 for a, b in dirs]                                    # husimi_is
        delta = np.diag(qmkit.spin.kernel(n / 2, .3)); rho = np.outer(psi, psi.conj())
        kernels = {a: (lambda d: d @ delta @ d.T)(M.expi(Jy, a).real) for a, _ in dirs}
        whole = [M.picture(rho, kernels[a], b) for a, b in dirs]
        case(f"the lab's spin n={n}", np.concatenate([M.spins(n, th, ph), M.expi(Jx, turn) @ psi]), None, ["spin", dict(n=n, theta=th, phi=ph, turn=turn, psi=split(psi))], 1e-10)
        case(f"pictures on the sphere n={n}", np.concatenate([husimi, whole]), None, ["sphere", dict(n=n, s=.3, rows=rows, columns=columns, psi=split(psi))], 1e-6)     # the lab keeps them as Float32
    row, column = int(rng.integers(1, 64)), int(rng.integers(0, 128))
    case("the mean over the ball", [M.rule(64, row) / 256], None, ["ball", dict(at=row * 128 + column)])
    nm, thick, S = rng.uniform(380, 700, 6), rng.uniform(0, 7, 4), rng.uniform(560, 620, 5)
    case("colours and lines", [*np.concatenate([M.light(v) for v in nm]), *map(M.darkness, thick), M.apart((588.995, 589.592), S)], None, ["lines", dict(nm=nm.tolist(), thick=thick.tolist(), lines=S.tolist())])
