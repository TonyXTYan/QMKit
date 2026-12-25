"""Holds the code against Series, SeriesUse, Master, Steady, SteadyCount, Runs, Bragg, Magnus, MagnusOrder, MagnusError and Lines. See `../compare.py`."""
import numpy as np

import flow_model as M


def cases(case, rng, qmkit, modules, wave, split):
    unit = lambda n: (lambda z: z / np.linalg.norm(z))(wave(n))
    herm = lambda n, size=1.0: (lambda a: size * (a + a.conj().T) / 2)(wave((n, n)))

    for atoms, sites, ring in ((1, 4, True), (2, 3, False), (3, 3, True), (4, 2, False)):
        J_, U_, hb, t = rng.uniform(.2, 2), rng.uniform(-3, 5), rng.uniform(.5, 2), rng.uniform(-6, 6)
        ch = qmkit.hubbard.chain(atoms, sites, J_, U_, ring, hb); psi = unit(len(ch.states))
        levels_ = [U_ / 2 * sum(v * (v - 1) for v in s) for s in ch.states.tolist()]
        a = dict(atoms=atoms, sites=sites, J=J_, U=U_, ring=ring, hbar=hb, t=t, psi=split(psi))
        case(f"chain {atoms} on {sites}", M.chain(levels_, ch._to, ch._from, J_ * ch._by, t, hb, psi),
             lambda qm: qm.hubbard.chain(atoms, sites, J_, U_, ring, hb).evolve(psi, t), ["hubbard", a])

    for n in (1, 2, 5, 9):
        b, x, t, psi = rng.normal(size=3), rng.normal(size=(3, 3)), rng.uniform(-3, 3), unit(n + 1); x = x + x.T
        case(f"spin evolve n={n}", M.spinEvolve(n, b, x, t, psi), lambda qm: qm.spin.evolve(psi, t, b, x),
             ["spinEvolve", dict(psi=split(psi), t=t, field=b.tolist(), twist=x.tolist())])

    for n, k in ((2, 1), (3, 2), (4, 2)):
        H, jumps, hb, t = herm(n, 2), [.6 * wave((n, n)) / np.sqrt(n) for _ in range(k)], rng.uniform(.5, 2), rng.uniform(.5, 3)
        a = dict(H=split(H), jumps=[split(L) for L in jumps], hbar=hb)
        rho, psi = wave((n, n)), unit(n)
        case(f"master n={n}", M.flowCode(M.middleOut(H), jumps, hb, t, rho), lambda qm: qm.lindblad.evolve(H, jumps, rho, [t], hb)[0], ["master", dict(a, rho=split(rho), t=t)])
        want, count = M.steady(H, jumps, hb)
        assert abs(count - 1) < 1e-3
        case(f"steady n={n}", want, lambda qm: qm.lindblad.steady(H, jumps, hb), ["steady", a], 1e-9)
        numbers = rng.uniform(0, 1, 400).tolist()
        end, clicks = M.run(H, jumps, psi, t, numbers, hb)
        middle = (np.diag(H).real.max() + np.diag(H).real.min()) / 2                                 # `run` keeps it, the code puts it back

        def one_run(qm):
            left = iter(numbers)
            out = qm.lindblad.trajectory(H, jumps, psi, [t], lambda: next(left), hb)
            return [*out["states"][0], *(v for it in out["clicks"] for v in (it["t"], it["jump"]))]

        case(f"run n={n} clicks={len(clicks) // 2}", [*end, *clicks], one_run, ["run", dict(a, psi=split(psi), t=t, numbers=numbers)], 1e-9)

    for shape, order in (("gaussian", 1), ("sine", 2), ("square", 1), ("sinc", 3), ("reburp", 1)):
        rabi, width, offset, zeros = rng.uniform(1, 6), rng.uniform(.3, .8), rng.uniform(-1, 1), int(rng.integers(1, 4))
        tones = [(rng.uniform(.2, 1), rng.uniform(-4, 4), rng.uniform(0, 6)) for _ in range(2)] if order < 3 else [(1.0, 0.0, 0.0)]
        pulse_ = qmkit.bragg.pulse(order, rabi, width, shape, zeros=zeros, tones=tones)
        m, start, _ = pulse_._basis(offset); half = 5 * width if shape == "gaussian" else width / 2; at = rng.uniform(-.5, .2) * half
        up = lambda t: M.rise[shape](width, zeros, t)
        times = (rng.uniform(-1.2, 1.2, 5) * half).tolist()
        two = [-half, M.effectiveRabi(rabi, order), M.twoLevel(order, M.effectiveRabi(rabi, order), width, offset)]
        drive = [rabi * up(t) * M.tonesAt(tones, t) if abs(t) <= half else 0 for t in times]

        def all_of(qm):
            p = qm.bragg.pulse(order, rabi, width, shape, zeros=zeros, tones=tones)
            return [*p.amplitudes(offset, at)["psi"], *p.drive(times), p.start, qm.bragg.effective_rabi(order, rabi), qm.bragg.two_level(order, rabi, width, offset)]

        case(f"bragg {shape}", [*M.carry((m + offset)**2, rabi, pulse_._most(offset), -half, at, up, tones, start), *drive, *two], all_of,
             ["pulse", dict(order=order, rabi=rabi, width=width, shape=shape, zeros=zeros, tones=tones, offset=offset, times=times, at=at)])

    for n in (2, 3, 4):
        A_, B_, C_, psi, t, hb = herm(n, 2), herm(n), herm(n), unit(n), rng.uniform(.5, 1.5), rng.uniform(.5, 2)
        H = lambda s: A_ + np.sin(3 * s) * B_ + s * s * C_
        case(f"levels evolve n={n}", M.evolve(H, psi, t, hb), lambda qm: qm.levels.evolve(H, psi, [t], hb)[0],
             ["changing", dict(A=split(A_), B=split(B_), C=split(C_), psi=split(psi), t=t, hbar=hb)], 1e-10)

    for n, equal in ((3, 1), (4, 2), (6, 3)):
        v = np.linalg.eigh(herm(n))[1]; e = np.sort(np.repeat(rng.normal(size=-(-n // equal)), equal)[:n]); second = v @ np.diag(e) @ v.conj().T
        tilted = v @ np.linalg.qr(np.eye(n) + .15 * wave((n, n)))[0]; first = tilted @ np.diag(np.sort(rng.normal(size=n))) @ tilted.conj().T
        second, first = (second + second.conj().T) / 2, (first + first.conj().T) / 2
        old = qmkit.levels.follow(lambda x: first, [0])["vectors"][0]; at_ = np.linalg.eigh(second)
        w, u = M.lineUp(old, *at_, 1e-9 * max(np.abs(np.linalg.eigvalsh(first)).max(), np.abs(at_[0]).max()))

        def followed(qm):
            r = qm.levels.follow(lambda x: first if x < .5 else second, [0, 1])
            return [*r["values"][1], *r["vectors"][1].ravel()]

        case(f"lines n={n} equal={equal}", [*w, *u.ravel()], followed, ["lines", dict(first=split(first), second=split(second))], 1e-9)
