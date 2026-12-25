"""Holds the labs' own code against Elimination, Ladder, Atoms, Nucleus, Billiard, Witness, BellTest and BestMoment. See `../compare.py`."""
import numpy as np

import rooms_model as M


def cases(case, rng, qmkit, modules, wave, split):
    pairs = lambda z: [[v.real, v.imag] for v in z]
    for n in (4, 5, 9, 30):                                                           # Elimination.lean
        t, b = rng.uniform(.2, 2), rng.normal(size=n)
        for low in (2.1 * t, 0.0):                                                    # the second is seldom positive
            d = low + rng.uniform(0, 2 * t, n); ok, pivot, x = M.ring(d, t, b)
            if ok:
                case(f"ring n={n}", [1, *pivot, *x], None, ["ring", dict(d=d.tolist(), t=t, b=b.tolist())])
            else:
                case(f"ring n={n} not positive", [1], None, ["ringBad", dict(d=d.tolist(), t=t)])
    for shape in ((3, 7), (5, 5)):
        inside = rng.uniform(size=shape) < .85; points = np.argwhere(inside).tolist(); n = len(points); place = {tuple(p): i for i, p in enumerate(points)}
        down, left = [place.get((i - 1, j), -1) for i, j in points], [place.get((i, j - 1), -1) for i, j in points]
        far, near, shift, b = rng.uniform(.5, 2), rng.uniform(.5, 2), rng.normal(), rng.normal(size=(n, 4)); diagonal = shift + 2 * (far + near) + rng.uniform(0, 1, n)
        A, first = M.filled(diagonal, down, left, far, near, shift), M.start(down, left)
        case(f"factorise {shape}", np.array([M.solved(A, first, b[:, c]) for c in range(4)]), None,
             ["cholesky", dict(diagonal=diagonal.tolist(), down=down, left=left, far=far, near=near, shift=shift, b=b.tolist())])

    for fine, whole in ((1, False), (2, False), (2, True)):                           # Ladder.lean
        set_ = dict(atom="he4", angle=90, duration=10, spread=2, window=60, points=32, fine=fine)
        k = 2 * np.pi * 276764.0947e9 / 299792458 * np.sin(np.pi / 4); m = 4.002603254 * 1.66053906892e-27; hbar = 6.62607015e-34 / (2 * np.pi)
        recoil, rate, k = hbar * k / m, 1e-6 * hbar * k**2 / (2 * m), 1e-6 * k
        sigma, dq = 2e-3 / recoil, 2 * np.pi / (k * 60 * fine); half = max(int(np.ceil(4 * sigma / dq)), 1); q = np.arange(-half, half + 1) * dq
        w = np.exp(-q**2 / (2 * sigma**2)); w /= w.sum()
        case(f"ladder fine={fine}", [half * dq, sigma, rate, *w, *(v for x in q for v in M.mix(half * dq, 41, x))], None, ["mix", dict(set=set_)], 1e-8)
        n, R, low = len(q), 8, -3
        U, c, pair, t, phase, turns = wave((R, R, n)) / 4, wave((R, n)), int(rng.integers(-1, 3)), rng.uniform(0, 3000), rng.uniform(-3, 3), rng.uniform(-3, 3, 2)
        out = M.hit(low, pair, rate, q, phase, t, U, c)
        want = [*out.ravel(), *(M.share(w, z) for z in out), *(v for p in turns for v in M.fringe(low, pair, rate, q, w, t, U, c, p))]
        case(f"hit and fringe fine={fine}", want, None,
             ["hit", dict(set=set_, U=[[split(z) for z in row] for row in U], pair=pair, t=t, phase=phase, cloud=[split(z) for z in c], turns=turns.tolist())], 1e-8)
        skip, N = 1 if whole else fine, 32 * (fine if whole else 1); used = np.arange(half % skip, n, skip); h, scale, r = len(used) // 2, rng.uniform(.5, 2), int(rng.integers(0, R))
        one = np.zeros((R, n), complex); one[r] = c[r]; p = 2 * (2 * (r + low) - 1)
        a = M.drawn(N // 2, h, (scale * np.sqrt(w * skip / N) * c[r] * np.exp(-1j * (p + q) * q * rate * t))[used])
        case(f"look fine={fine} all={whole}", np.abs(a) * a, None, ["look", dict(set=set_, cloud=[split(z) for z in one], t=t, scale=scale, all=whole)], 1e-8)
        times, at = np.sort(rng.uniform(0, 3000, 4)), rng.uniform(-200, 100); rungs, other = rng.integers(-2, 4, 5).tolist(), rng.integers(-2, 4, 5).tolist()
        moments = [at - 50, at, times[1], *rng.uniform(at, 4000, 5)]; v = [(2 * r - 1) * recoil for r in rungs]
        case("ways", [recoil, k, *(M.place(v, times, at, s) for s in moments), M.fall(k, 9.80665e-6, times, rungs, other)], None,
             ["ways", dict(set=set_, rungs=rungs, other=other, times=times.tolist(), at=at, t=moments)], 1e-8)
        e = wave((2, 6)); a, d, z = np.sum(np.abs(e[0])**2), np.sum(np.abs(e[1])**2), np.sum(e[0] * e[1].conj())
        case("halves", M.halves(a, d, z), None, ["halves", dict(a=a, d=d, c=[z.real, z.imag])])

    r = np.array(M.R)                                                                 # Atoms.lean
    for z, n, l, held in ((3, 2, 0, 2), (12, 3, 1, 10)):
        cloud = held * 4 * 8 * z**3 / 64 * r**2 * np.exp(-z * r); V = M.field(z, cloud, True); E = M.level(V.tolist(), n, l, z)
        case(f"atom z={z}", [*V, E, M.level(V.tolist(), n, l, z, E * 1.01), *M.wave(V.tolist(), l, E)], None, ["atom", dict(z=z, l=l, n=n, cloud=cloud.tolist())], 1e-6)
    for z, config, exchange in ((2, {"1s": 1}, False), (2, {"1s": 2}, True)):
        cloud, energies = M.settle(z, [(1, 0, config["1s"])], exchange, np.zeros(M.N))
        case(f"settle z={z}", [*energies, *cloud], None, ["settle", dict(z=z, config=config, exchange=exchange, cloud=[0] * M.N)], 1e-5)

    for n in (3, 5, 12):                                                              # Nucleus.lean
        shape = [(cut, wave(n)) for cut in (False, True, False)]; at = [z for z in wave(12)]
        case(f"depth n={n}", [v for p in at for v in (M.depth(shape[0][1], p), M.within(shape, p))], None,
             ["depth", dict(layers=[dict(how="cut" if cut else "add", points=pairs(c)) for cut, c in shape], at=pairs(at))])
    stroke = np.cumsum(wave(60) / 20); case("thin", M.thin(stroke, .08), None, ["thin", dict(points=pairs(stroke), apart=.08)])
    wide, high = rng.uniform(1, 9, 2); x0, y0 = rng.normal(size=2); step = max(wide, high) / 20
    want = [M.count(wide, step), M.count(high, step), M.placeOf(x0, x0 + wide, step, .13, 0), M.placeOf(x0, x0 + wide, step, .13, M.count(wide, step) - 1),
            M.placeOf(y0, y0 + high, step, .21, 0), M.placeOf(y0, y0 + high, step, .21, M.count(high, step) - 1)]
    case("hold", want, None, ["hold", dict(points=[[x0, y0], [x0 + wide, y0], [x0 + wide, y0 + high], [x0, y0 + high]])])
    E = [-1, .1, 1, 5, 80]; case("weyl", [M.weyl(e, 7.0, 11.0) for e in E], None, ["weyl", dict(E=E, area=7.0, edge=11.0)])
    region = rng.normal(size=(8, 6)) + .8; dx, dA, by = rng.uniform(.1, 1), rng.uniform(.1, 1), rng.uniform(.6, 1.6); energies = np.sort(rng.uniform(0, 9, 5))
    states = np.where((region > 0) & (np.arange(8)[:, None] > 0), rng.normal(size=(5, 8, 6)), 0)
    values = np.linalg.eigvalsh(M.whole(region, 1 / (2 * dx * dx), dA, states, energies, by))
    case("squeeze", [*values, *values], None,
         ["squeeze", dict(nx=8, ny=6, dx=dx, dA=dA, region=region.ravel().tolist(), states=[s.ravel().tolist() for s in states], energies=energies.tolist(), by=by)], 1e-10)
    A = rng.normal(size=(7, 7)); A = A + A.T; values, U = M.jacobi(A); case("turned", [*values, *U.ravel()], None, ["turned", dict(A=A.tolist())])

    for n in (1, 2, 7, 20, 61):                                                       # Billiard.lean
        case(f"gauss n={n}", M.gauss(n), None, ["gauss", dict(n=n)])
    th = (np.arange(80) + .5) * np.pi / 160; wall = np.array([np.cos(th), np.sin(th), np.cos(th), np.sin(th), np.full(80, np.pi / 160)]).T.tolist()
    for of, k in ((("even", "even"), 5.45), (("odd", "even"), 3.8)):                  # the zeros of Bessel's functions at 5.520 and 3.832
        case(f"near {of}", M.near(of[0] == "even", of[1] == "even", k, .15, 1.0, wall), None, ["near", dict(of=of, k=k, half=.15, reach=1.0, wall=wall)], 1e-7)

    for _ in range(6):                                                                # Witness.lean, BellTest.lean and BestMoment.lean
        phases, keep, a, b = rng.uniform(-3, 3, 4), rng.uniform(0, 1), *rng.uniform(-3, 3, 2); Phi = phases[0] + phases[3] - phases[1] - phases[2]
        rho, side = M.pair(phases, keep), -np.sign(np.sin(Phi / 2)); clean = M.pair(M.alone(Phi), keep)
        direct = 1 - M.measured(clean, "X", "X") - side * (M.measured(clean, "Y", "Z") + M.measured(clean, "Z", "Y"))
        want = [*(M.measured(rho, p, q) for p in "IXYZ" for q in "IXYZ"), direct, -2 * M.known(Phi, keep), M.bothUp(Phi, keep, a, b), M.bothUp(Phi, 1, a, b), *M.alone(Phi), M.bell(rho)]
        case("witness", want, None, ["witness", dict(phases=phases.tolist(), phase=Phi, keep=keep, a=a, b=b, side=side)])
        rate = rng.uniform(.1, 3); lost = rate / 2 * rng.uniform(.05, .95); time = M.most(rate, lost)
        case("most", [time, M.curve(rate, lost, time)], None, ["most", dict(rate=rate, lost=lost)], 1e-9)
    gas, angle, laser = dict(pressure=1e-13, temperature=4.0, size=1e-6), rng.uniform(10, 180), rng.uniform(-60, 60)
    mean_speed, n = np.sqrt(8 * 1.380649e-23 * 4 / (np.pi * 6.6464731e-27)), 1e-13 / (1.380649e-23 * 4)
    beam = 2 * np.pi * (276764.0947 + laser) * 1e9 / 299792458; m = 4.002603254 * 1.66053906892e-27
    k = np.linalg.norm([beam * np.cos(np.radians(angle)) - beam, beam * np.sin(np.radians(angle))]) / 2
    spins = [1 / 9, 3 / 9, 5 / 9, 1 / 3, 0, 2 / 3, 0, 1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 1 / 6, 1 / 4, 7 / 12]
    case("formulas", [n * mean_speed * 2 * np.pi * 1e-12, k, hbar * k / m, hbar * k**2 / (2 * m), *spins], None, ["formulas", dict(gas=gas, angle=angle, laser=laser)], 1e-9)
