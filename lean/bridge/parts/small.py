"""Holds the code against Search, Watching, Decay, WatchedDecay, Gate, Cavity, Meeting, Records, Teleport, TeleportRegister, Density and Frames. See `../compare.py`."""
import numpy as np

import small_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for _ in range(10):                                                               # Search.lean
        N = int(rng.integers(2, 60)); marks = int(rng.integers(1, N + 1)); steps, count = [float(v) for v in (0, 3, *rng.uniform(0, 9, 4))], int(rng.integers(0, N + 1))
        want = [M.searchAngle(N, marks), M.searchBest(M.searchAngle(N, marks), 1e-9), 1 - M.missed(N, marks, count)]
        for k in steps:
            psi = M.searchState(N, marks, k)
            want += [psi[0], psi[-1] if marks < N else 0, np.sum(np.abs(psi[:marks]) ** 2)]

        def run(qm):
            s = qm.grover.search(N, marks); out = [s.angle, s.best, s.classical(count)]
            for k in steps:
                a = s.amplitudes(k); out += [a["marked"], a["rest"], s.success(k)]
            return out

        case("grover", want, run, ["grover", dict(items=N, marked=marks, steps=steps, looks=count)])

    for _ in range(8):                                                                # Watching.lean, Decay.lean and WatchedDecay.lean
        n, angle = int(rng.integers(1, 40)), rng.uniform(-4, 4)
        case("zeno looks", M.looks(n, angle), lambda qm: [qm.zeno.driven(n, angle), qm.zeno.population(n, angle)], ["looks", dict(n=n, angle=angle)])
        (rate, width), away, t, tau = rng.uniform(.2, 4, 2), rng.uniform(-5, 5), rng.uniform(.05, 6), rng.uniform(.05, 1)
        a = M.Decay(rate, width, away); z = a.amplitude(t)
        want = [z, a.survival(t), a.golden, a.zenoTime, a.watched(t, n), a.watchedRate(tau)]

        def run(qm):
            d = qm.zeno.decay(rate, width, away)
            return [d.amplitude(t), d.survival(t), d.golden, d.zeno_time, d.watched(t, n), d.watched_rate(tau)]

        case("zeno decay", want, run, ["decay", dict(rate=rate, width=width, detuning=away, t=t, n=n, interval=tau)], 1e-10)

    for _ in range(8):                                                                # Gate.lean and Cavity.lean
        c, d, nbar, hot, t, loops = rng.uniform(.2, 2), rng.uniform(.4, 3) * rng.choice([-1, 1]), rng.uniform(0, 1), rng.uniform(0, .1), rng.uniform(.1, 6), int(rng.integers(1, 5))
        a = M.Gate(c, d, nbar, hot); rho = a.bits(t)
        want = [a.displacement(t), a.radius, a.loopTime, a.phase(t), a.blur(t), rho[0, 0], rho[1, 1] + rho[2, 2], rho[3, 3], a.fidelity(t), *M.design(c, loops)]

        def run(qm):
            g, plan = qm.ions.gate(c, d, nbar, hot), qm.ions.design(c, loops); p = g.populations(t)
            return [g.displacement(t), g.radius, g.loop_time, g.phase(t), g.blur(t), p["both0"], p["odd"], p["both1"], g.fidelity(t), plan["detuning"], plan["time"]]

        case("ions", want, run, ["ions", dict(coupling=c, detuning=d, nbar=nbar, heating=hot, t=t, loops=loops)])
        light, g, off, hb = wave(12) / 4, rng.uniform(.2, 2), rng.uniform(-3, 3), rng.uniform(.5, 2)
        want = [M.excited(g, off, light, t), M.rabi(g, off, loops), -hb * M.rabi(g, off, loops) / 2, hb * M.rabi(g, off, loops) / 2]

        def run(qm):
            atom = qm.cavity.jaynes_cummings(g, off, hb)
            return [atom.excited(light, t), atom.rabi(loops), *atom.levels(loops)]

        case("cavity", want, run, ["cavity", dict(g=g, delta=off, hbar=hb, light=split(light), t=t, n=loops)])

    for _ in range(8):                                                                # Meeting.lean and Records.lean
        phi, chi, R = wave(3), wave(3), rng.uniform(0, 1); phi, chi = phi / np.linalg.norm(phi), chi / np.linalg.norm(chi); like = abs(np.vdot(phi, chi)) ** 2
        want = [*M.homWave(R, 1, phi, chi), *M.homWave(R, -1, phi, chi), M.homVisibility(R, like)]

        def run(qm):
            return [qm.hom.probabilities(like, R, kind)[k] for kind in ("bosons", "fermions") for k in ("coincidence", "first", "second")] + [qm.hom.visibility(like, R)]

        case("hom", want, run, ["hom", dict(overlap=like, reflectivity=R)])
        delay, sg, off, angle, share, b, axes = rng.uniform(-1, 1), *rng.uniform(.5, 2, 2), rng.uniform(-3, 3), rng.uniform(.1, 1), rng.uniform(0, 1), int(rng.integers(1, 4))
        size, t, m, hb = rng.uniform(.5, 2, 4)
        want = [M.overlap(delay, sg, off, angle, share), M.hbtLength(size, t, m, hb), *(M.g2(delay, size, s, b, axes) for s in (1, -1, 0))]

        def run(qm):
            return [qm.hom.overlap(delay, sg, off, angle, share), qm.hbt.length(size, t, m, hb), *(qm.hbt.g2(delay, size, k, b, axes) for k in ("bosons", "fermions", "coherent"))]

        case("overlap and g2", want, run, ["pairs", dict(delay=delay, sigma=sg, detuning=off, angle=angle, purity=share, size=size, t=t, m=m, hbar=hb, blur=b, axes=axes)])
        slits, x, theta, phase, c = [2 * size, size, t, m], rng.uniform(-5, 5), rng.uniform(-7, 7), rng.uniform(-7, 7), rng.uniform(0, 1)
        want = [M.total(*slits[1:], x), *M.joint(*slits, x, theta, phase, c), c * abs(np.sin(theta)), abs(np.cos(theta))]

        def run(qm):
            s = qm.eraser.slits(*slits); both = s.joint(x, theta, phase, c)
            return [s.total(x), both["plus"], both["minus"], qm.eraser.visibility(theta, c), qm.eraser.distinguishability(theta)]

        case("eraser", want, run, ["eraser", dict(zip(("separation", "width", "wavelength", "distance"), slits), x=x, theta=theta, phase=phase, coherence=c)])
        counts, (p, q) = rng.integers(0, 9, (4, 4)).tolist(), rng.uniform(-20, 20, 2)
        case("bell", [M.localCorrelation(p, q), *(M.sigma(*row) for row in counts)], lambda qm: [qm.bell.local_correlation(p, q), *qm.bell.estimate(counts)["sigma_E"]],
             ["bell", dict(a=p, b=q, counts=counts)])

    for dims, keep in (((2, 2), (0,)), ((2, 2), (1,)), ((2, 3, 2), (2, 0)), ((3, 2, 2), (1,)), ((2, 2, 3), (0, 1, 2)), ((4,), (0,)), ((2, 1, 2, 3), (3, 1))):   # Teleport.lean and Density.lean
        psi = wave(int(np.prod(dims))); mix = wave((len(psi), len(psi))); mix = mix @ mix.conj().T; dims, keep = list(dims), list(keep)
        part = M.partialTrace(mix, dims, keep); one = M.partialTrace(np.outer(psi, psi.conj()), dims, keep); base = rng.uniform(1.5, 9)
        want = [*one.ravel(), *part.ravel(), M.purity(part), M.entropy(part, base), M.concurrence(*psi[:4]), 1 + 1]
        ends = np.sqrt(2 * (1 - M.purity(M.partialTrace(np.outer(psi[:4], psi[:4].conj()), [2, 2], [1]))))      # concurrence_eq

        def run(qm):
            d = qm.density; out = d.partial_trace(mix, dims, keep)
            return [*d.reduce(psi, dims, keep).ravel(), *out.ravel(), d.purity(out), d.entropy(out, base), d.concurrence(psi[:4]), 1 + d.concurrence(psi[:4]) / ends]

        case(f"density {dims} {keep}", want, run, ["density", dict(psi=split(psi), mix=split(mix), dims=dims, keep=keep, base=base, ends=ends)])
        v = rng.normal(size=3); v *= rng.uniform(0, 1) / np.linalg.norm(v); worn = rng.uniform(.1, 1); answer = int(rng.integers(0, 4))
        arrive = M.bobArrows(v, worn)
        case("teleport", [*arrive.ravel(), *(worn * v), (1 + worn) / 2], lambda qm: [*np.ravel(qm.teleport.arrows(v, worn)), *qm.teleport.fix(arrive[answer], answer), qm.teleport.fidelity(worn)],
             ["teleport", dict(v=v.tolist(), quality=worn, answer=answer, arrive=arrive[answer].tolist())])

        size = int(rng.integers(1, 6)); psi, told, other = wave(2 ** size), [int(a) for a in rng.integers(0, 4, size)], rng.uniform(0, 1)      # TeleportRegister.lean
        case(f"teleport {size} qubits", [*M.register(psi, told), *M.swapAlike(worn, other).ravel(), M.intact(worn, size)],
             lambda qm: [*qm.teleport.register(psi, told), *np.ravel(qm.teleport.swap(worn, other)), qm.teleport.intact(worn, size)],
             ["register", dict(psi=split(psi), answers=told, first=worn, second=other)])

    for n in (2, 4, 6, 8):                                                            # Frames.lean
        psi = wave((n, n)); once = M.change(psi)
        case(f"frames n={n}", [*once.ravel(), M.framesPurity(psi)], lambda qm: [*qm.frames.change(psi).ravel(), qm.frames.purity(psi)], ["frames", dict(psi=split(psi))])
        H = psi + psi.conj().T; state0, t, hb = wave(n), rng.uniform(-2, 2), rng.uniform(.5, 2)
        values, V = np.linalg.eigh(H); V = np.stack([M.turned(V[:, k] * np.exp(1j * rng.uniform(0, 6))) for k in range(n)], 1)
        case(f"matrix n={n}", [*(M.expSeries(-1j * t / hb * H) @ state0), *values, *V.ravel()],
             lambda qm: [*qm.matrix.evolve(H, state0, t, hb), *qm.matrix.eigh(H)["values"], *qm.matrix.eigh(H)["vectors"].ravel()], ["evolved", dict(H=split(H), psi=split(state0), t=t, hbar=hb)], 1e-9)
        omega, off, wait = rng.uniform(.5, 3), rng.uniform(-3, 3), rng.uniform(0, 5)
        case("ramsey", 1 + M.ramsey(omega, off, wait), lambda qm: 1 + qm.qubit.ramsey(omega, off, wait), ["ramsey", dict(omega=omega, delta=off, wait=wait)])
