"""Holds the labs' code against Bets, Branches, DecayLab, Game, GamePlay, GameSearch, GameWorth, Fades, Clicks, Pins, TableLab and Normal. See `../compare.py`."""
import numpy as np

import chances_model as M
from model import exponential


def cases(case, rng, qmkit, modules, wave, split):
    PI = np.pi
    for separation in (7.0, rng.uniform(4, 9)):                                       # Bets.lean
        s = dict(separation=separation, width=rng.uniform(1, 2), wave=rng.uniform(.8, 1.4), distance=rng.uniform(15, 25)); reach, n, steps = rng.uniform(8, 14), 40, 2400
        end = s["distance"] * s["wave"] / (2 * PI)
        waves = lambda y: [qmkit.packets.free_gaussian(s["width"] / 4, c * separation / 2).psi(np.asarray(y, float), end) for c in (-1, 1)]
        angles = 2 * PI * np.arange(n) / n; p = M.parts(*waves(np.linspace(-reach, reach, steps + 1)))
        on = np.array([M.over(reach, steps, M.density(p, a)) for a in angles])
        dots, at, sure, phase = rng.uniform(-reach, reach, 25), rng.uniform(-reach, reach, 4), rng.uniform(0, 12), rng.uniform(0, 6)
        told, place = np.ones(n), M.parts(*waves(at))
        for y in dots:
            told = M.see(angles, on, M.parts(*waves([y]))[:, 0], told)
        w = told * M.prior(sure, phase, angles)
        want = [*on, *told, *(M.chancesOf(angles, on, w, place[:, i]) for i in range(4)), np.max(p[0] + np.hypot(p[1], p[2])) / on.min()]
        case("bets", want, None, ["bets", dict(set=s, reach=reach, n=n, dots=dots.tolist(), at=at.tolist(), sure=sure, phase=phase)], 1e-10)

    for n in (3, 9, 17, 24):                                                          # Branches.lean
        reach, sums = rng.uniform(5, 15), np.concatenate([[0], np.cumsum(rng.uniform(0, 1, 240))]); sums /= sums[-1]
        w = [M.weigh(sums, 240, n, i) for i in range(n)]; bright = [v > 1 / n + 1e-9 for v in w]
        tally, y = rng.integers(0, 6, n).tolist(), rng.uniform(-1.2 * reach, 1.2 * reach, 5)
        born, even = sum(v for v, b in zip(w, bright) if b), sum(bright) / n; N = int(rng.integers(5, 300))
        piles = [M.pile(N, q) for q in (born, even)]
        want = [*(M.stretch(v, reach, n) for v in y), *w, born, even, sum(k for k, b in zip(tally, bright) if b), np.sum(np.array(tally) * np.log10(w)),
                *(v for f, c in piles for v in (f, *c)), *(M.within(f, c, N, born, .1) for f, c in piles)]
        case(f"branches n={n}", want, None, ["branches", dict(sums=sums.tolist(), n=n, reach=reach, tally=tally, y=y.tolist(), N=N, born=born, even=even)], 1e-10)
    w = rng.uniform(0, 1, 4); w /= w.sum(); bright = [v > .25 + 1e-9 for v in w]
    case("branches one by one", [M.histories(w, bright, 6, k) for k in range(7)], None, ["pile", dict(N=6, p=sum(v for v, b in zip(w, bright) if b))])

    for kind in ("oscillator", "qubits", "oscillator", "qubits"):                      # DecayLab.lean
        n = int(rng.integers(4, 9)); a = rng.uniform(0, .5, 5); t = rng.uniform(.1, 3); B = wave((n, n)); rho = B @ B.conj().T; rho /= np.trace(rho).real
        jumps = M.oscillatorJumps(*a) if kind == "oscillator" else M.qubitJumps(n - 1, *a[:4])
        G = np.array([M.generator(n, jumps, e.reshape(n, n)).ravel() for e in np.eye(n * n)]).T
        later = (exponential(t * G) @ rho.ravel()).reshape(n, n)
        want = [*(M.band(n, jumps, k, i, c) for k in range(n) for i in range(n - k) for c in range(n - k)), np.trace(later).real, np.trace(later @ later).real,
                sum(i * later[i, i].real for i in range(n)), *later.ravel()]
        case(f"decay, {kind}", want, None, ["fall", dict(n=n, kind=kind, rates=a.tolist(), t=t, rho=split(rho))])

    for chance in (False, True) * 5:                                                   # Game.lean, GamePlay.lean and GameSearch.lean: a game with random moves
        marks, seen = [], []
        while True:
            free = [s for s in range(9) if (s, s) not in marks]
            if len(free) < 2 or M.pointsOf(marks) is not None:
                break
            a, b = (int(v) for v in rng.choice(free, 2, replace=False)); n = len(marks); way = M.path(marks, n + 1, a, b, [])
            two = [M.settle(marks + [(a, b)], n, s) for s in (a, b)] if way is not None else []
            assert all(len({p for p in out if p[0] == p[1]}) == sum(p[0] == p[1] for p in out) and all(M.path(out, n + 2, *p, [j]) is None for j, p in enumerate(out) if p[0] != p[1])
                       for out in two)                                                 # good_outcome: no square twice, and no loop left
            seen.append((marks, a, b, way, two)); marks = two[int(rng.integers(2))] if two else marks + [(a, b)]
        want, moves = [], []
        for marks, a, b, way, two in seen:
            next_ = marks + [(a, b)]
            want += [M.NONE] if way is None else [*way, len(marks)]
            want += [v for out in two for p in out for v in p]
            want += [v for f in M.boards(next_) for v in f] + [v for i in range(len(next_)) for v in M.odds(next_, i)]
            for out in two:
                got = M.pointsOf(out); want += [got or 0.0, float(got is not None)]
                assert got is None or two
            moves.append(dict(marks=[list(p) for p in marks], a=a, b=b))
        late = next((m for m, *_ in seen if sum(p[0] == p[1] for p in m) >= (4 if len(m) > 5 else 5)), None)
        if late is not None:
            want.append(M.worth(late, chance))
        case(f"noughts, chance={chance}", want, None, ["noughts", dict(moves=moves, chance=chance, late=None if late is None else [list(p) for p in late])])

    for mode in ("rabi", "ramsey") * 3:                                                # Fades.lean
        rabi, detuning, wait, window, t1, tphi = rng.uniform(.25, 2), rng.uniform(-1.5, 1.5), rng.uniform(.5, 4), rng.uniform(1, 5), rng.uniform(.5, 30), rng.uniform(.5, 30)
        omega, delta, quarter = 2 * PI * rabi, 2 * PI * detuning, 1 / (4 * rabi)
        pieces = [(quarter, omega), (wait, 0), (quarter, omega)] if mode == "ramsey" else [(window, omega)]
        v, dt, total = rng.normal(size=3) / 3, rng.uniform(.01, 2), sum(p[0] for p in pieces); t = rng.uniform(0, total); past = np.cumsum([p[0] for p in pieces]); at = next(i for i, e in enumerate(past) if t < e)
        alpha, loss, phi = rng.uniform(.8, 3), rng.uniform(.01, .3), rng.uniform(0, 1, 6); phi /= phi.sum(); E = rng.uniform(1, 40, 6)
        y, spacing, curve, flux = np.arange(60) * .4 - 12, rng.uniform(2, 5), rng.uniform(0, 1, 60), None
        want = [*M.fade(1 / t1, 1 / tphi, dt, v), M.along(0, 0, delta, pieces), M.along(1 / t1, 1 / tphi, delta, pieces), total, past[at] - t, float(pieces[at][1] > 0), *M.halves(alpha, loss),
                M.returned(phi, E, dt), M.fringePhase(curve, 1 + np.cos(2 * PI * y / spacing), y, spacing), M.fringePhase(np.roll(curve, 3), curve, y, spacing)]
        case(f"fades, {mode}", want, None, ["fades", dict(v=v.tolist(), dt=dt, mode=mode, rabi=rabi, detuning=detuning, wait=wait, window=window, t1=t1, tphi=tphi, t=t, alpha=alpha, loss=loss,
                                                          chances=phi.tolist(), energies=E.tolist(), y=y.tolist(), spacing=spacing, curves=[curve.tolist(), (1 + np.cos(2 * PI * y / spacing)).tolist(),
                                                                                                                                     np.roll(curve, 3).tolist()])], 1e-9)
    for flux in (.35,):
        rows = rng.integers(0, 65536, 40); x, y = -28 + 52 / 256 * (rows // 256), -30 + 60 / 256 * (rows % 256)                                      # the grid of `SLITS`
        case("a solenoid", np.exp(1j * M.turn(flux, x + 4.6 + 1j * y)), None, ["solenoid", dict(flux=flux, rows=rows.tolist())], 1e-9)

    for _ in range(8):                                                                # Clicks.lean
        w, u, v = rng.uniform(0, 1, 7), rng.uniform(0, 1), rng.uniform(0, 1); y = np.arange(7) * .5
        wrong, missed, sight, angles = rng.uniform(0, .4), rng.uniform(0, .5), rng.uniform(0, 1), rng.uniform(0, 360, 4)
        a, a2, b, b2 = angles * PI / 180; E = [-sight * np.cos(p - q) for p, q in ((a, b), (a, b2), (a2, b), (a2, b2))]
        told = [M.heard(e, wrong, missed) for e in E]; draws, shots = rng.uniform(0, 1, 30), 30
        p, x, dx, (one, two) = rng.uniform(0, 1, 9), np.arange(9) * .3, .3, np.sort(rng.uniform(0, 2.4, 2))
        want = [y[M.pick(w, u * w.sum())] + (v - .5) * .5, *np.ravel(told), *(t[0] - t[1] - t[2] + t[3] for t in told), np.mean(draws < sight),
                sum(q * M.left(z, dx, one) for q, z in zip(p, x)), sum(q * (M.left(z, dx, two) - M.left(z, dx, one)) for q, z in zip(p, x)), sum(q * (1 - M.left(z, dx, two)) for q, z in zip(p, x))]
        case("clicks", want, None, ["clicks", dict(w=w.tolist(), u=u, v=v, y=y.tolist(), wrong=wrong, missed=missed, visibility=sight, angles=angles.tolist(), draws=draws.tolist(), shots=shots,
                                                   p=p.tolist(), x=x.tolist(), dx=dx, edges=[one, two])])

    for _ in range(12):                                                               # Pins.lean
        def frame():
            first = 10 if rng.random() < .35 else int(rng.integers(0, 10))
            return [10] if first == 10 else [first, 10 - first if rng.random() < .35 else int(rng.integers(0, 11 - first))]

        turns, last = [frame() for _ in range(9)], frame()
        if sum(last) == 10:
            last = (last + frame() + frame())[:3]
        balls = [b for f in (*turns, last) for b in f]
        open_ = [len([b for f in turns for b in f])]                                   # moments before the game is over
        at, heading, speed = rng.uniform(2.2, 4), rng.uniform(-.2, .2), rng.uniform(3, 9); normal = -np.array([np.cos(at), np.sin(at)])
        ball, pin = M.knock(4.3, 1, .65, normal, speed * np.array([np.cos(heading), np.sin(heading)]), np.zeros(2)); start = -.9 * normal
        want = [*M.ruled(turns, last), *(float(M.rack(balls[:k]) is None) for k in range(open_[0] + 1)), *(start + .01 * ball), *(.01 * np.exp(-.55 * .01) * pin)]
        case("ten pins", want, None, ["pins", dict(balls=balls, until=open_[0], at=at, heading=heading, speed=speed)])

    for hit in (.02, .98, .5):                                                         # TableLab.lean and Normal.lean
        n, L = 12, 9.0; dx = L / n; g = np.arange(n) * dx - L / 2; X, Y = np.meshgrid(g, g, indexing="ij"); lost = rng.uniform(0, .3)
        psi = wave((n, n)); psi *= np.sqrt((1 - lost) / (np.sum(abs(psi) ** 2) * dx * dx)); x, y, r = *rng.uniform(-3, 3, 2), rng.uniform(1, 3)
        soft = np.exp(-((X - x) ** 2 + (Y - y) ** 2) / (2 * r * r)); chance = np.sum(soft * abs(psi) ** 2) * dx * dx; yes = hit < chance
        after, gone = M.weighed(dx * dx, np.sqrt(soft if yes else 1 - soft), 0 if yes else lost, psi)
        q, a, b = rng.uniform(-3, 3, (3, 2)); u, v = rng.uniform(0, 1, 2); d, wide = rng.normal(), rng.uniform(.1, 1); steps = int(rng.integers(1, 1000)); V = rng.normal(size=(n, n))
        kinetic = -.5 * np.sum((psi.conj() * (M.second(dx, psi, 0) + M.second(dx, psi, 1))).real) * dx * dx / (1 - lost)
        want = [M.toSegment(q, a, b), M.toSegment(q, a, a), M.soft(d, wide), M.draw(u, v)[0], steps, kinetic, np.sum(V * abs(psi) ** 2) * dx * dx / (1 - lost), chance, gone, *after.ravel()]
        case("the table", want, None, ["table", dict(q=q.tolist(), a=a.tolist(), b=b.tolist(), u=u, v=v, d=d, wide=wide, time=steps * .01, n=n, length=L, psi=split(psi), lost=lost, x=x, y=y,
                                                     radius=r, hit=hit, V=V.ravel().tolist())], 1e-10)
