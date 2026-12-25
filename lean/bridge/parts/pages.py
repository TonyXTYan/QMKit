"""Holds what the labs work out themselves against Patchy, SternGerlach, Galton, Photons, Fermions, Readings, Tones, Calming, Turned, Swings, Hunts, HomLines, Hills, Pages and Pulling. See `../compare.py`."""
import numpy as np

import pages_model as M


def cases(case, rng, qmkit, modules, wave, split):
    PI = np.pi
    for looks in (1, 2, 4, 7):                                                        # Patchy.lean: patchy_eq and at_eq, the mean over all patterns
        miss, x = rng.uniform(0, 1), rng.uniform(0, 1); f = lambda k: np.cos(PI * k / looks / 2)**2; i = int(rng.integers(0, looks))
        want = [M.mean(miss, f, f, looks - 1), M.mean(miss, f, lambda k: f(k - 1 + x), i)]
        case(f"patchy {looks}", want, None, ["patchy", dict(looks=looks, miss=miss, i=i, x=x)])

    for atoms, n in (("half", 1), ("one", 2)):                                        # SternGerlach.lean: chain_right and through_right
        for middle in ("keep", "look", "rejoin"):
            turns = rng.uniform(-180, 180, 3); rho = np.eye(n + 1) / (n + 1)
            for a, after in zip(np.radians(turns), ("keep", middle)):
                rho = M.filter(n, rho, a, after)
            end = [np.trace(M.beam(n, np.radians(turns[2]), m) @ rho) for m in range(n + 1)]
            case(f"stern-gerlach {atoms} {middle}", [*np.array(end) / np.trace(rho), np.trace(rho)], None,
                 ["magnets", dict(atoms=atoms, chain=3, first=turns[0], second=turns[1], third=turns[2], middle=middle)])

    for rows, watched in ((1, 0), (6, .3), (9, 0), (9, 1)):                           # Galton.lean
        way = wave(2); way /= np.linalg.norm(way); straight = rng.uniform(0, 1); on, back = np.sqrt([straight, 1 - straight])
        rough = [rng.uniform(-3, 3, 2 * k + 4) for k in range(rows)]; rho, a = np.outer(way, way.conj()), way
        for f in rough:
            rho, a = M.row(on, back, 1 - watched, f, rho), M.rowUnseen(on, back, 1 - watched, f, a)
        p = np.diag(rho).real
        case(f"galton {rows} {watched}", np.concatenate([p, a, p[::2] + p[1::2], [M.choose(rows, k) / 2**rows for k in range(rows + 1)]]), None,
             ["galton", dict(rows=rows, watched=watched, way=[[v.real, v.imag] for v in way], straight=straight, rough=[f.tolist() for f in rough])])

    n = np.arange(128)                                                                # Photons.lean
    for mean in (3, 20):
        p = M.scaled(rng.uniform(0, 1, 128) * np.exp(-n / mean) + 1e-6); q = M.yes(*(comb := (8, rng.uniform(0, 4), .03)), n); stay = rng.uniform(.6, 1)
        average = np.sum(n * p)
        want = [M.scaled(M.more(p)), M.scaled(M.fewer(p)), M.scaled(p * q), M.scaled(p * (1 - q)), [M.thinned(p, stay, m) for m in n],
                [M.worth(p, q), average, np.sum(n * n * p) - average**2, np.sum(M.negMulLog(p)) / np.log(2)]]
        case(f"photons {mean}", np.concatenate(want), None, ["photons", dict(p=p.tolist(), period=comb[0], shift=comb[1], wrong=comb[2], stay=stay)], 1e-10)

    side, modes = 3., np.array([[i, j] for i in (-1, 0, 1) for j in (-1, 0, 1)])      # Fermions.lean: the draws of the code, kept or not by `used`
    draws, atoms, e = [.5] * 9, [], []
    while len(e) < 9:
        x, y, r = rng.uniform(0, 1, 3); draws += [x, y, r]; v = M.wave(side, modes, side * x, side * y)
        if M.used(e, v) < 9 * (1 - r):
            left = M.rest(e, v); e.append(left / np.linalg.norm(left)); atoms += [side * x, side * y]
    case("fermions", atoms, None, ["fermions", dict(side=side, modes=modes.tolist(), draws=draws)])

    for n in (3, 8):                                                                  # Readings.lean
        a, v = rng.uniform(0, PI), wave(n + 1); v /= np.linalg.norm(v)
        case(f"results {n}", [abs(np.vdot(M.along(n, a, k), v))**2 for k in range(n + 1)], None, ["results", dict(n=n, a=a, psi=split(v))])
        u, share = rng.uniform(.3, 1.5), rng.uniform(.2, .8); start = np.array([M.choose(n, k) / 2**n for k in range(n + 1)]); m = n / 2 - np.arange(n + 1)
        found = np.sqrt(start) * M.kraus(u * u, u * u * m[np.searchsorted(np.cumsum(start), share)], m)
        case(f"measuring {n}", found / np.linalg.norm(found), None, ["measuring", dict(n=n, u=u, share=share)], 1e-9)

    several = [[wave(4) for _ in range(5)] for _ in "ab"]; w = rng.uniform(0, 1, 5)   # Tones.lean
    ports, swing = [(s, t) for s in (0, 1) for t in (0, 1)], []
    for phase in 2 * PI * np.arange(180) / 180:
        P = [sum(v * abs(M.pair(M.later(a, phase), b, s, t))**2 for v, a, b in zip(w, *several)) for s, t in ports]
        swing.append((P[0] + P[3] - P[1] - P[2]) / sum(P))
    ul, lu, near = *wave(2), rng.uniform(-9, 9)
    four = [[split(np.array(m)) for m in some] for some in several]
    case("fringes", [(max(swing) - min(swing)) / 2, M.imprint(ul, lu, near)], None, ["fringes", dict(a=four[0], b=four[1], weights=w.tolist(), ul=split(ul), lu=split(lu), near=near)])

    n, dx = 128, 24 / 128                                                             # Calming.lean
    v, g, blur, push = wave(n), rng.uniform(0, 3), rng.uniform(.4, 1.5), rng.uniform(1, 12); x = -12 + dx * np.arange(n)
    parts = lambda f, g: (np.sum(abs(M.slope(f, dx))**2) * dx / 2, g * np.sum(abs(f)**4) * dx / 2, np.sum(x**2 * abs(f)**2) * dx / 2)
    grid = qmkit.Grid.periodic(n, 24.0, 0.0)
    still = np.real(qmkit.solve1d.condensate(grid.x**2 / 2, grid, push)["psi"])
    case("condensate", [*parts(v, g), M.kick(blur)], None, ["energies", dict(psi=split(v), g=g, blur=blur, push=push)])
    case("breath", [M.breath(*parts(still, push))], None, ["breath", dict(blur=blur, push=push)], 1e-7)

    for items, marked in ((16, 1), (60, 7)):                                          # Turned.lean: places_right, on all places
        phi = rng.uniform(.3, 3); marks = np.arange(items) < marked; v, want = np.full(items, items**-.5, complex), []
        for _ in range(6):
            want += [v[0], v[-1], marked * abs(v[0])**2]; v = M.search(marks, np.exp(1j * phi), v)
        case(f"grover {items}", want, None, ["grover", dict(items=items, marked=marked, phi=phi, steps=6)])

    photons, delta, phase, t = 6., rng.uniform(.5, 3), rng.uniform(0, 360), rng.uniform(1, 9)   # Swings.lean
    size = np.exp(-photons / 2) * np.cumprod([1, *(np.sqrt(photons / np.arange(1, 60)))]); above = np.cumsum(size[::-1]**2)[::-1]
    size = np.where(above < 1e-6, 0, size); size = size[size > 0]; size /= np.linalg.norm(size); n = len(size) + 1
    light = np.append(size, 0) + 0j; state = np.array([light, np.exp(1j * np.radians(phase)) * light]) / np.sqrt(2)      # at rest, excited
    end = 1.25 * M.revival(delta, photons)
    def moved(t):
        out = np.array([state[0] * np.exp(-1j * delta * t / 2), state[1]])                                                   # the pair that has no partner only turns its phase
        for k in range(n - 1):
            out[1, k], out[0, k + 1] = M.swing(delta, k, t) @ [state[1, k], state[0, k + 1]]
        out[1, n - 1] = 0
        return out
    now = moved(t); curve = [np.sum(abs(moved(end * i / 900)[1])**2) for i in (0, 123, 900)]
    case("swings", np.concatenate([[*curve, M.revival(delta, photons)], np.sum(abs(now)**2, 0), abs(np.outer(now[1], now[0].conj())).ravel()]), None,
         ["swings", dict(light="coherent", photons=photons, detuning=delta, atom="both", turn=phase, t=t, at=[0, 123, 900])], 1e-9)

    for n in (6, 40):                                                                 # Hunts.lean: `lowest` in squeezing.js
        s = (0., 4 * n**(-2 / 3))
        for _ in range(60):
            s = M.keep(lambda a: qmkit.spin.twist(n, a)["wineland"], lambda a, b: b - M.gold * (b - a), lambda a, b: a + M.gold * (b - a), s)
        case(f"the best twist of {n}", [sum(s) / 2], None, ["twist", dict(n=n)], 1e-6)

    delays = rng.uniform(-300, 300, 4)                                                # HomLines.lean
    case("lines", [(1 - f(.01 * d)) / 2 for f in (M.square, M.decay) for d in (0, *delays)], None, ["lines", dict(delays=[0, *delays])])

    n = 9; B = wave((n - 1, n - 1)); rho = np.zeros((n, n), complex); rho[:-1, :-1] = B @ B.conj().T; rho /= np.trace(rho).real      # Hills.lean: moments_right
    X, P = M.place(n), M.push(n); x, p, xx, pp, xp = (np.trace(rho @ A).real for A in (X, P, X @ X, P @ P, (X @ P + P @ X) / 2))
    V = xx - x * x, pp - p * p, xp - x * p
    case("moments", [x, p, *V, np.trace(rho @ rho).real, 1 / (2 * np.sqrt(V[0] * V[1] - V[2]**2))], None, ["moments", dict(n=n, rho=split(rho))])

    v, s = rng.normal(size=2), rng.uniform(0, 3)                                      # Pages.lean
    a = rng.normal(size=3); a /= np.linalg.norm(a); q, slip = rng.uniform(0, 1), rng.uniform(.1, 1)
    arrive = np.mean([(1 + M.held(a, q, slip, k) @ a) / 2 for k in range(4)])
    depth, wide = rng.uniform(1, 9), rng.uniform(.5, 2)
    case("frames", [*M.carry(v, s), v[1] - v[0], -v[0], arrive, M.jitter(depth, wide)], None, ["frames", dict(v=v.tolist(), s=s, quality=q, slip=slip, depth=depth, size=wide)])
    counts, want = rng.uniform(1, 40, 6), []
    for orbit in M.ORBITS:                                                            # nearest_right: of all half numbers of waves in reach the nearest that fits
        for even in (True, False):
            fits = [w for w in np.arange(-4, 90) / 2 if abs(M.half(orbit, w) - (1 if even else -1)) < 1e-9]
            want += [min(fits, key=lambda w: abs(w - c)) for c in counts]
    case("in step", want, None, ["inStep", dict(orbits=list(M.ORBITS), counts=counts.tolist())])
    clay = dict(s2=(2, 0, 0), p0=(2, 1, 0), pp=(2, 1, 1), pm=(2, 1, -1), d0=(3, 2, 0), d2=(3, 2, 2), f0=(4, 3, 0), f3=(4, 3, 3))
    amounts, t = rng.uniform(-50, 50, 8), rng.uniform(1, 90); H = qmkit.hydrogen()    # mean_right
    psi = M.psi(amounts / np.linalg.norm(amounts), np.array([-1 / (2 * k[0]**2) for k in clay.values()]), t)
    R = np.array([[H.position_matrix(one, two) for two in clay.values()] for one in clay.values()])
    case("swinging cloud", np.einsum("a,abi,b->i", psi.conj(), R, psi), None, ["cloud", dict(mix=dict(zip(clay, amounts)), t=t)], 1e-9)
    A, B, d, noise, at = *rng.normal(size=3), rng.uniform(0, 2), rng.uniform(0, 6, 3); E = rng.uniform(-1, 1, (2, 48))
    fringe = B * np.cos(2 * PI * np.arange(48) / 48 + [[0], [PI / 2]])
    case("fringes of a loop", [*(A + M.kept(1, noise) * B * np.cos(at + d)), *(A + M.kept(2, noise) * B * np.cos(2 * at + d)), M.chsh(12, *E), 2 * np.sqrt(2) * abs(B)], None,
         ["loop", dict(A=A, B=B, d=d, noise=noise, at=at.tolist(), E=E.tolist(), fringe=fringe.tolist())])

    for n, rank in ((2, 2), (3, 3), (4, 4), (4, 2), (4, 1)):                            # Pulling.lean
        B = wave((n, rank)); rho = B @ B.conj().T; rho /= np.trace(rho).real; i, j = rng.choice(n, 2, False); z, p = .4 * wave(()) / 2, rng.uniform(0, 1)
        m, r = M.room(rho, i, j); at = M.alone(m, r, z); one = rho.copy(); one[i, j], one[j, i] = at, np.conj(at); result = np.arange(n) // 2
        want = [np.append(one, [m, r]), M.weighed(rho, i, p), M.unread(result, rho)]
        # What pullAll should find is known if it is built from the end: x, with what the two halves take away added to it.
        x = B[:, :max(rank - 1, 1)] @ B[:, :max(rank - 1, 1)].conj().T; x /= np.trace(x).real
        d, V = np.linalg.eigh(x); u, a, b = V[:, 0], .1 * wave(()), rng.uniform(-.1, .1); far = x - .1 * np.outer(u, u.conj()) + b * np.eye(n); far[i, j] += a; far[j, i] += np.conj(a)
        case(f"pulled {n} {rank}", np.concatenate([w.ravel() for w in want]), None,
             ["pulled", dict(n=n, i=int(i), j=int(j), z=split(z), p=p, rho=split(rho))], 1e-6 if rank < n - 2 else 1e-9)
        if abs(x[i, j]) < .49:
            case(f"pulled, all {n} {rank}", x, None, ["pulledAll", dict(n=n, i=int(i), j=int(j), z=split(x[i, j]), rho=split(far))], 1e-5)
        if n == 4:
            d, V = np.linalg.eigh(rho); s = (V * np.sqrt(np.maximum(d, 0))) @ V.conj().T; c = np.linalg.svd(M.turnedOver(s))[1]
            pure = [2 * abs(B[0, 0] * B[3, 0] - B[1, 0] * B[2, 0]) / np.sum(abs(B)**2)] if rank == 1 else [max(0, c[0] - c[1] - c[2] - c[3])]      # concurrence_pure
            case(f"entangled {rank}", [*pure, 1], None, ["entangled", dict(n=n, rho=split(rho))], 1e-6)
