"""Holds the three modules beside the library, and the labs on them, against FreeFlight, RiceMele, PumpSteps, PumpMesh, Kutta, Stirap, StirapRun, StirapBooks and Contracts. See `../compare.py`."""
import numpy as np

import beside_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for n in ((4, 6), (8, 8), (5, 7), (16, 8)):                                                  # FreeFlight.lean
        L, at = rng.uniform(4, 12, 2), rng.uniform(-2, 2, 2); gx, gy = (M.Grid(n[i], L[i], at[i] - L[i] / 2) for i in (0, 1))
        psi, m, hb, t = wave(n), rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(.3, 6); s = hb * t / m
        phi = M.farPhi(gx, gy, s, psi)
        far = M.spreads(gx, gy, m, hb, psi, t, s * gx.k, s * gy.k)                               # detector_fresnel
        a = dict(n=n, length=L.tolist(), center=at.tolist(), m=m, hbar=hb, t=t, psi=split(psi))
        case(f"free flight n={n}", [*M.toK2(gx, gy, psi).ravel(), *M.fromK2(gx, gy, psi).ravel(), *M.flown(gx, gy, m, hb, t, psi).ravel(), *M.flown(gx, gy, m, hb, -t, psi).ravel()], None, ["fly", a])
        case(f"the detector n={n}", [*far.ravel(), *phi.ravel(), *(abs(far) ** 2 * s ** 2).ravel(), *(s * gx.k), *(s * gy.k), s * gx.dk, s * gy.dk], None, ["detect", a])
    g = M.Grid(24, 32, -16)
    for scene in ("two", "vortex"):                                                              # the lab: its score, and its brush for the phase
        X, Y = np.meshgrid(g.x, g.x, indexing="ij")
        start = np.exp(-((X - 3) ** 2 + Y ** 2) / 2) + np.exp(-((X + 3) ** 2 + Y ** 2) / 2) + 0j if scene == "two" else (X + 1j * Y) * np.exp(-(X ** 2 + Y ** 2) / 6)
        start = start / np.sqrt(np.sum(abs(start) ** 2) * g.dx ** 2)
        at, r, chosen = rng.uniform(-3, 3, 2), rng.uniform(2, 4), rng.uniform(-3, 3)
        d = np.hypot(X - at[0], Y - at[1]) / (2 * r); w = np.where(d < 1, (1 - d ** 2) ** 2, 0)
        after = np.where(d < 1, M.painted(start, chosen, w), start); after = after / np.sqrt(np.sum(abs(after) ** 2) * g.dx ** 2)
        times = rng.uniform(g.dx / g.dk + .1, 90, 3)
        case(f"the lab of flight, {scene}", [*(M.score(g, g, t, start) for t in times), *after.ravel()], None, ["lab", dict(scene=scene, n=24, times=times.tolist(), at=at.tolist(), radius=r, angle=chosen)])

    for i in range(12):                                                                          # RiceMele.lean, PumpSteps.lean and PumpMesh.lean
        J = rng.uniform(.5, 1.5); p = (J, J * rng.uniform(.1, 1), rng.uniform(.1, 2), rng.uniform(-2, 2)); way = int(rng.choice([-1, 1])); T = rng.uniform(1, 9)
        nk, dt, by = int(rng.integers(8, 14)), rng.uniform(.05, .3), rng.uniform(.5, 1) * T
        steps = int(by / dt); hs = [dt] * steps + [by - steps * dt]
        w = way * 2 * np.pi / T; ks, spins, q, t = M.ran(p, w, nk, hs); ds = [M.field(p, k, w * t) for k in ks]
        k, th = rng.uniform(-9, 9, 2)
        a = dict(p=dict(J=J, delta=p[1], Delta=p[2], bias=p[3], direction=way, duration=T, nk=nk, dt=dt), by=by, k=k, theta=th)
        want = [*M.field(p, k, th), *M.speed(p, k, th), M.gap(p), M.ideal(p, way), *np.ravel(spins), q, t, np.mean([M.lifted(s, d) for s, d in zip(spins, ds)]),
                np.mean([(1 + s[2]) / 2 for s in spins]), np.mean([s @ M.speed(p, k, w * t) for s, k in zip(spins, ks)])]
        case("the pump", want, None, ["pump", a])
        if i < 6:
            mesh = 8 + 2 * i
            u = [[M.lower(M.field(p, -np.pi + 2 * np.pi * j / mesh, way * 2 * np.pi * l / mesh)) for l in range(mesh)] for j in range(mesh)]
            index = M.meshIndex(u); assert abs(index - round(index)) < 1e-12                      # mesh_whole
            case("the index on a mesh", [1, index], None, ["mesh", dict(a, mesh=mesh)])
    for goals in ([3.1, 1.2, 1.9, 4.0, .33], [.2, 5.9, 3.4]):                                    # never_depends, with the part of a step that `frame` adds
        dt, T, p = .05, 6, (1, .4, .8, .3); m = int(np.floor(goals[-1] / dt + 1e-9)); rest = goals[-1] - m * dt
        _, spins, q, _ = M.ran(p, 2 * np.pi / T, 20, [dt] * m + [rest])
        case("the conveyor", [q, np.mean([(1 + s[2]) / 2 for s in spins])], None,
             ["conveyor", dict(goals=goals, set=dict(mission=0, contrast=.4, stagger=.8, bias=.3, duration=T, momenta=20, dt=dt, direction="forward", limits="off", cycles=1))], 1e-10)

    for i in range(8):                                                                           # Stirap.lean, StirapRun.lean and StirapBooks.lean
        T, A, d, w, D, dd, G = rng.uniform(5, 40), rng.uniform(.3, 2), rng.uniform(-.3, .3), rng.uniform(.08, .3), rng.normal(), rng.normal() / 5, rng.uniform(0, 1) * (i % 2)
        N = int(np.ceil(T)) + int(rng.integers(5, 60)); y, exposure, missed = M.evolved(T, A, d, w, D, dd, G, N)
        P, S = rng.normal(size=2) * 10 ** rng.uniform(-3, 3)
        case("stirap", [*M.dark(P, S), *np.ravel(y), *exposure, exposure[-1] * G, 1 + max(missed)], None,
             ["stirap", dict(P=P, S=S, set=dict(duration=T, amplitude=A, delay=d, width=w, detuning=D, twoPhoton=dd, loss=G, steps=N, samples=N))])
        t = rng.uniform(0, T); times = [i * (T / N) for i in range(N + 1)]; lo, hi = M.find(times, t, 0, N); u = (t - times[lo]) / (times[hi] - times[lo])
        share = [v[4] ** 2 + v[5] ** 2 for v in y]
        case("the place in a run", [share[lo] + u * (share[hi] - share[lo])], None, ["place", dict(t=t, set=dict(duration=T, amplitude=A, delay=d, width=w, detuning=D, twoPhoton=dd, loss=G, steps=N, samples=N))], 1e-10)
    for _ in range(12):                                                                          # Contracts.lean
        limits = [(100, 1.5), (56, 2.5), (90, 2)][i := int(rng.integers(3))]
        F, m, T, A = rng.uniform(0, 1), rng.uniform(0, 1), rng.uniform(20, 125), rng.uniform(.5, 3)
        target, tol, most, deadline, cycles = [(1, .08, .025, 18, 1), (-1, .1, .035, 12, 1), (2, .1, .025, 40, 2)][i]
        error, left, time = rng.uniform(0, tol), rng.uniform(0, most), rng.uniform(.2, 1) * deadline / cycles
        case("the two scores", [np.floor(M.courier(F, m, T, A, *limits) + .5), np.floor(M.conveyor(time * cycles, deadline, error, tol, left, most) + .5)], None,
             ["scores", dict(mission=i, F=F, m=m, T=T, A=A, q=target + error, left=left, time=time)])
