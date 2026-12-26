"""Holds `demos/parts/pool.js` against Pool, PoolOdds and PoolWaves. See `../compare.py`."""
import numpy as np

import pool_model as M


def cases(case, rng, qmkit, modules, wave, split):
    HX, HY, D = 16.8, 7.8, 2.4
    for _ in range(3):                                                             # meets_first, meets_never, meets_inside
        way, way[:, 4] = np.concatenate([rng.normal(size=(40, 4)) * 4, np.zeros((40, 1))], 1), rng.uniform(.5, 3, 40)
        way[::4, 2:4] -= way[::4, :2]                                              # some that surely come closer
        when = [M.meets(*p) for p in way]
        for p, t in zip(way, when):
            line = lambda s, p=p: np.hypot(p[0] + p[2] * s, p[1] + p[3] * s) - p[4]
            s = np.linspace(0, 20 if t is None else t, 500)[:-1]
            assert t == 0 or line(0) <= 0 or (np.all(line(s) > 0) and (t is None or abs(line(t)) < 1e-9)), (p, t)
        case("pool: when two meet", [1e9 if t is None else t for t in when], None, ["meets", dict(all=way.tolist())], 1e-9)
    for _ in range(6):                                                             # knock_keeps, knock_twice
        a, b = rng.normal(size=(2, 4)) * 3
        got = M.knock(a, b)
        a2, b2 = np.concatenate([a[:2], got[:2]]), np.concatenate([b[:2], got[2:]])
        assert np.allclose(got[:2] + got[2:], a[2:] + b[2:]) and np.isclose(got @ got, a[2:] @ a[2:] + b[2:] @ b[2:]) and np.allclose(M.knock(a2, b2), [*a[2:], *b[2:]])
        beam = lambda q: dict(zip(("x", "y", "vx", "vy"), q.tolist()))
        case("pool: a hit", got, None, ["knock", dict(a=beam(a), b=beam(b))])
    for _ in range(6):                                                             # wave_eq, spreads_eq, wave_along, resting_least
        x, y, vx, vy = rng.normal(size=4); (a, b), hb, t, run = rng.uniform(.1, 1, 2), rng.uniform(.01, .3), rng.uniform(0, 8), rng.uniform(1, 9)
        e, f = np.array([vx, vy]) / np.hypot(vx, vy)
        c = M.wave(a, b, hb, e, f); q = rng.normal(size=(4, 4)); q = q @ q.T
        along = np.array([e, f, 0, 0])
        assert np.isclose(along @ M.spreads(t, c) @ along, a**2 + (hb * t / (2 * a))**2) and np.isclose(np.linalg.det(M.spreads(t, q)), np.linalg.det(q))
        case("pool: spreads", np.concatenate([c.ravel(), M.spreads(t, c).ravel(), M.spreads(t, q).ravel(), [np.sqrt(hb * run / 2)]]), None,
             ["spreads", dict(ball=dict(x=x, y=y, vx=vx, vy=vy), sigma=[a, b], hbar=hb, t=t, c=q.ravel().tolist(), run=run)])
    x = rng.uniform(-HX, 3 * HX, 12)                                               # mirror_error is about places beyond a cushion that have come back
    case("pool: back on the table", [2 * HX - v if v > HX else v for v in x], None, ["fold", dict(x=x.tolist(), h=HX)])

    for _ in range(3):                                                             # roots_eq, point_law, beam_law and flight_law on the beams of a cut
        x0, y0, v, hb = rng.uniform(-3, 3), rng.uniform(-2, 2), np.array([rng.uniform(4, 6), rng.uniform(-.3, .3)]), rng.uniform(.01, .05)
        s, drawn = rng.uniform(.2, .4), rng.uniform(size=4)
        at = (HX - x0) / v[0] - .5; t = .05 * np.ceil(at / .05 + .5)
        e, f = v / np.hypot(*v)
        c = M.spreads(at, M.wave(s, s, hb, e, f)); T = M.roots(c)
        assert np.allclose(T @ T.T, c)
        g = np.roots([1, 0, 0, 0, -1, -1]); g = g[(abs(g.imag) < 1e-9) & (g.real > 1)].real[0]          # g⁵ = g + 1
        want = []
        for k in range(400):
            u = (drawn + (k + 1) * g ** -np.arange(1, 5.)) % 1
            z = np.concatenate([M.draw(*u[:2]), M.draw(*u[2:])])
            here = M.fly(t - at) @ (np.array([x0 + v[0] * at, y0 + v[1] * at, *v]) + T @ z)
            want += [1 / 400, *here]
        want = np.array(want)
        assert np.all(want[1::5] < HX) and np.all(abs(want[2::5]) < HY)
        case("pool: beams of a wave", want, None, ["cut", dict(start=dict(x=x0, y=y0), v=v.tolist(), sigma=s, hbar=hb, t=t, drawn=drawn.tolist())], 1e-8)

    for n in (0, 1):                                                               # cushion_flies: turned round on the way or before it
        hb, a = rng.uniform(.01, .05), rng.uniform(.3, .5)
        c = M.spreads(rng.uniform(0, 3), M.wave(a, .8 * a, hb, *(lambda q: (np.cos(q), np.sin(q)))(rng.uniform(0, 6))))
        start, h = np.array([0., 0, .1, .15]), (HX, HY)[n]
        start[n] = h - .02
        done = M.fly(1.) @ M.image(n) @ start + 2 * h * np.eye(4)[n]
        case("pool: a wave at a cushion", np.concatenate([done, M.cushion(n, M.spreads(1., c)).ravel()]), None,
             ["cushion", dict(b=dict(zip(("x", "y", "vx", "vy"), start.tolist()), c=c.ravel().tolist()), hbar=hb, t=1.)])

    for n, most in ((30, 20), (200, 50), (60, 10)):                                # kept_whole, room_right
        w = rng.exponential(size=n) ** 2; w /= w.sum()
        goal, u = int(np.floor(.9 * most + .5)), rng.uniform()
        k, least = M.room(w, goal)
        small = [v for v in w if v < least]
        assert sum(v >= least for v in w) == k and np.isclose(sum(small), (goal - k) * least)
        lots = iter(M.keptAll(least, u * least, small))
        kept = np.array([v if v >= least else next(lots) for v in w])
        assert sum(kept > 0) == goal and np.isclose(kept.sum(), 1)
        case("pool: thinning", [*kept, *np.where(kept > 0, np.maximum(least / w, 1), 0)], None, ["thin", dict(weights=w.tolist(), most=most, drawn=u)])

    for kind in ("", "", "", "", "tiny", "edge"):                                 # read_bayes, read_square, read_code, read_wave, weigh_whole, read_rate, drop_small
        hb, rate, dt, n = rng.uniform(.01, .1), rng.uniform(.5, 5), .05, 200 if kind == "tiny" else 5
        V, w, drawn = M.noise(D, rate, dt), rng.uniform(.5, 1, n), rng.uniform(size=9)
        if kind == "tiny": w[1:] = 10 ** rng.uniform(-7, -5, n - 1); w[0] = 1 - w[1:].sum()  # many on either side of the limit below which they are dropped
        w /= w.sum()
        at = np.concatenate([rng.uniform(-2, 2, (n, 2)), rng.normal(size=(n, 2))], 1)
        cs = [M.spreads(rng.uniform(0, 4), M.wave(*rng.uniform(.2, .6, 2), hb, *(lambda q: (np.cos(q), np.sin(q)))(rng.uniform(0, 6)))) for _ in range(n)]
        if kind == "tiny": at[:, :2], cs = at[0, :2], cs[:1] * n                   # all in one place, so that no reading tells them apart
        if kind == "edge": at[:, 0], drawn[[1, 2, 5, 6]] = HX - np.linspace(0, 2, n), (.5, 0, .5, 0)      # at a cushion, with a reading beyond it
        k = int(np.searchsorted(np.cumsum(w), drawn[0], side="right"))
        z = [M.draw(u, v)[0] for u, v in drawn[1:].reshape(4, 2)]                  # one_normal: the module takes the cosine alone
        read = at[k, :2] + M.roots(cs[k][:2, :2]) @ z[:2] + np.sqrt(V) * np.array(z[2:])
        new = w * [M.like(read - q[:2], M.seen(c, M.places, V)) for q, c in zip(at, cs)]
        stay, left = M.drop(new / new.sum())
        assert stay.all() == (kind != "tiny")
        if kind == "tiny":
            fast, lost = at[:, 2] > 0, w[~stay].sum()
            assert 1e-5 < lost <= (~stay).sum() * 1e-6 and abs(left[fast[stay]].sum() - w[fast].sum()) <= lost
        moved = [q + M.gain(c, M.places, V) @ (read - q[:2]) for q, c in zip(at, cs)]
        off = [abs(q[0]) > HX for q in moved]
        assert (off[0] and not off[-1]) if kind == "edge" else not any(off)
        want = [np.concatenate([[p], M.on_table(q), (M.told(c, M.places, V) + M.kick(hb, V) * np.diag([0, 0, 1, 1])).ravel()]) for p, q, c in zip(left, np.array(moved)[stay], [c for c, s in zip(cs, stay) if s])]
        assert all(np.isclose(np.linalg.det(q[5:].reshape(4, 4)), (hb / 2)**4) for q in want)            # read_pure, for both axes
        case("pool: a tick of the collapse", np.concatenate(want), None,
             ["collapse", dict(weights=w.tolist(), waves=[dict(zip(("x", "y", "vx", "vy"), q.tolist()), c=c.ravel().tolist()) for q, c in zip(at, cs)], hbar=hb, rate=rate, dt=dt, drawn=drawn.tolist())], 1e-9)
