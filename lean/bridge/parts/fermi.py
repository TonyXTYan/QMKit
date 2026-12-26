"""Holds the code against Statistics, FermiTrap, TrapLine and Mixture. See `../compare.py`."""
import numpy as np

import fermi_model as M


def cases(case, rng, qmkit, modules, wave, split):
    u = np.concatenate([rng.uniform(-6, 0, 4), [0], rng.uniform(0, 12, 5)])                              # f2_is, f3_is, f4_is on both sides of 0
    case("Fermi's integrals", [M.f(s, v) for s in (2, 3, 4) for v in u], lambda qm: np.concatenate([qm.fermi.integral(s, u) for s in (2, 3, 4)]), ["integral", dict(u=u.tolist())], 1e-11)
    for t in (0.0, .03, .2, .7, 2.5):
        N, wa, wr, m, hb, fly = rng.uniform(1e3, 1e5), *rng.uniform(.3, 2, 2), *rng.uniform(.5, 2, 2), rng.uniform(.1, 2)
        EF, x = hb * (wa * wr * wr) ** (1 / 3) * (6 * N) ** (1 / 3), M.level(t)
        a, b = (np.sqrt(2 * EF / m) / w * np.sqrt(1 + (w * fly) ** 2) for w in (wa, wr))
        p, q, E = rng.uniform(-1.2, 1.2, 4) * a, rng.uniform(-1.2, 1.2, 3) * b, rng.uniform(.2, 1.8, 3)
        fill = [M.fermi((e - x) / t) if t else float(e < 1) for e in E]
        want = [x, M.energy(t, x), a / b, *fill, *(M.column(N, a, b, t, x, v, w) * a * b / N for v in p for w in q)]

        def run(qm):
            gas = qm.fermi.trap(N, wa, wr, m, hb)
            ends = gas.edge(fly)
            return np.concatenate([[gas.chemical(t) / gas.EF, gas.energy(t) / gas.EF, ends[0] / ends[1]], np.ravel(gas.occupation(E * EF, t)), np.ravel(gas.column(p, q, t, fly)) * a * b / N])

        case(f"Fermi gas t={t}", want, run,
             ["fermi", dict(set=dict(atoms=N, axial=wa, radial=wr, m=m, hbar=hb), t=t, flight=fly, E=(E * EF).tolist(), x=p.tolist(), y=q.tolist(), area=a * b / N)], 1e-10)

    for n in (1, 2, 3, 4):
        q, luck = rng.uniform(.2, .5), rng.uniform(0, 1, n)                                               # climb, raise, draw: the list from the lowest up, and the lab's from the top
        c = np.array([M.draw(q, n - i, luck[n - i - 1]) for i in range(n)])
        low = M.climbed(c)
        want = [*low[::-1], *M.raised(low)[::-1], *M.fillings(n, q, 24, 0)[:8], *M.fillings(n, q, 24, 1)[:8]]
        case(f"fillings n={n}", want, None, ["fillings", dict(luck=luck.tolist(), q=q)], 1e-6)

    for _ in range(6):
        b, c = rng.uniform(.005, .1), rng.uniform(.01, .1) * rng.choice([-1, 1])
        top = M.mixes(b, c)
        k = rng.uniform(.05, .9) * min(top, 1.2)
        n = rng.uniform(.1, 2)
        f, s = k * k + c * n, b * n + c * k**3                                                            # still_bosons, the other way round
        case("mixture", [M.climb(k * k * (1 - 2 * k / (3 * top)), top), top, M.spins(c)], None, ["mixture", dict(b=b, c=c, q=k * k * (1 - 2 * k / (3 * top)))], 1e-9)
        code = ["place", dict(b=b, c=c, f=f, s=s)]
        alone = np.sqrt(max(f, 0))
        other = M.cost(b, c, f, s, alone, 0) if s - c * alone**3 <= 0 else np.inf                         # pure fermions, where no boson would come in
        case("a place in the mixture", [min(M.cost(b, c, f, s, k, n), other)], None, code, 1e-9)
