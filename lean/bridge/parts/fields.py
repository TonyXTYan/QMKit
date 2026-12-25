"""Holds the code against SmallWaves, Rings, BestGains, Lattice, LatticeBands, PhaseSpace, Edges, Coupled, Polylog, Trap and Ghost. See `../compare.py`."""
import numpy as np

import fields_model as M


def cases(case, rng, qmkit, modules, wave, split):
    from qmkit.fluid import _bessel                                                  # the Python track's own, below 14 by `bessel_tail`
    for n, dx in ((8, 0.9), (16, 0.7)):                                                             # SmallWaves.lean, Rings.lean
        p, r, dt, z, eps = int(rng.integers(0, 4)), int(rng.integers(1, 4)), 0.1 * dx * dx, 0.6 - 0.8j, 1e-6
        ks = np.array([M.freq(n, b) * 2 * np.pi / (n * dx) for b in (p, r)])
        amplitude = z
        for _ in range(5):
            amplitude = M.ripple(np.sum(ks**2) * dt / 2, dt, amplitude)
        start, want = 1 + eps * z * M.gridWave(n, n, p, r), 1 + eps * amplitude * M.gridWave(n, n, p, r)
        case(f"a small wave n={n}", want, lambda qm: qm.evolve2d.split_step(qm.Grid2D.periodic(n, n * dx), np.full((n, n), -1.0), dt, g=1.0).step(start, 5),
             ["ripple", dict(n=n, length=n * dx, dt=dt, psi=split(start), steps=5)], 1e-10)         # what is left out is a part in 10^12
        k = rng.uniform(.1, 6, 5); m, hb, g, dense = rng.uniform(.5, 2, 4)
        mu, wild = g * dense, wave((n, n))
        deep = np.sqrt(m * mu) / hb
        seen, at = [], (np.arange(n) - n // 2) * dx
        X, Y = np.meshgrid(at, at, indexing="ij")
        flow, press = M.flowAndPress(wild, 2 * np.pi / (n * dx), 2 * np.pi / (n * dx))
        for q in k:
            (whole, along), (steep, _) = M.inDirections(q, flow, X, Y, dx * dx), M.inDirections(q, press, X, Y, dx * dx)
            size = hb**2 / (2 * m) * q / (2 * np.pi)
            seen += [size * along, size * (whole - along), size * steep]
        case(f"sound and spectra n={n}", [*(mu / hb * M.bogoliubov(k / deep)), *seen],
             lambda qm: (lambda gas: np.concatenate([gas.frequency(k), (lambda s: np.array([s["sound"], s["vortical"], s["pressure"]]).T.ravel())(gas.spectra_at(wild, k))]))(
                 qm.fluid.gas(qm.Grid2D.periodic(n, n * dx), g=g, density=dense, m=m, hbar=hb)),
             ["soundAt", dict(n=n, length=n * dx, g=g, density=dense, m=m, hbar=hb, k=k.tolist(), psi=split(wild))], 1e-9)
        found = M.whirls(wild, -n * dx / 2, -n * dx / 2, dx, dx)
        case(f"vortices n={n}", [v for one in found for v in one], lambda qm: [v[name] for v in qm.fluid.gas(qm.Grid2D.periodic(n, n * dx)).vortices(wild) for name in ("x", "y", "sign")],
             ["vortices", dict(n=n, length=n * dx, psi=split(wild))], 1e-9)
    z = np.concatenate([[0.0], rng.uniform(0, 14, 12), rng.uniform(14, 60, 8)])
    want = [M.besselJ(n, v) for n in (0, 2) for v in z]
    case("bessel", want, None, ["bessel", dict(z=z.tolist())], 1e-9)
    case("bessel in Python", want, lambda qm: np.concatenate(_bessel(z)), ["nothing", {}])

    for _ in range(6):                                                                               # BestGains.lean: from any start to the gains of the camera
        w, t, known = rng.uniform(.2, 4), rng.uniform(.1, .7), 10 ** rng.uniform(-.5, 2.5)
        A = rng.normal(size=(2, 2)) * 10 ** rng.uniform(-2, 2)
        P = A @ A.T
        for _ in range(3000):
            P = M.best(w, t, 1.0, (known * t) ** 2, P)
        case("best gains", M.gains(1.0, P), None, ["gains", dict(w=w, t=t, known=known)], 1e-9)

    for depth_, cells, n, d in ((3.0, 4, 64, 1.0), (25.0, 5, 81, rng.uniform(.5, 2)), (90.0, 7, 128, 0.7)):                           # Lattice.lean, LatticeBands.lean
        # With an even number of cells rounding can put −π/d at the other edge, one wave off. It does not for 4 cells of the length 1.
        m, hb, force = rng.uniform(.5, 2), rng.uniform(.5, 2), -rng.uniform(.1, 2)
        G, c_ = 2 * np.pi / d, hb**2 / (2 * m)
        depth = depth_ * c_ * (G / 2) ** 2
        beta, k = depth / 4, rng.uniform(-3, 3, 3) * G
        E = lambda q, b: M.bandEnergy(c_, G, beta, 12, b, q)
        want = [E(q, b) for b in range(3) for q in k]
        want += [M.bandSlope(c_, G, beta, 12, b, q) / hb for b in range(2) for q in k]
        want += [2 * np.pi * hb / (abs(force) * d), (E(G / 2, 0) - E(0, 0)) / abs(force)]
        psi, L = wave(n), cells * d
        g = M.Grid(n, L, -L / 2)
        want += [*M.population(g.toK(psi), g.dk, c_, G, beta, 12, cells, 3), 0, 1, 0]

        def run(qm):
            lat, grid = qm.lattice.optical(depth, d, m, hb), qm.Grid.periodic(n, L)
            packet = lat.packet(grid, x0=.3 * d, sigma=.7 * d, k0=.2 * G, band=1)
            return np.concatenate([*(lat.energy(k, b) for b in range(3)), *(lat.velocity(k, b) for b in range(2)), [lat.bloch_period(force), lat.swing(force)],
                                   lat.populations(psi, grid, 3), lat.populations(packet, grid, 3)])
        case(f"lattice of depth {depth_}", want, run,
             ["bands", dict(depth=depth, d=d, m=m, hbar=hb, k=k.tolist(), force=force, n=n, length=L, psi=split(psi), G=G)], 1e-8)

    for n in (5, 16, 33):                                                                             # PhaseSpace.lean
        L, hb, psi = rng.uniform(2, 9), rng.uniform(.5, 2), wave(n)
        dx = L / n
        p = rng.uniform(-1, 1, 6) * np.pi * hb / (2 * dx)
        case(f"wigner n={n}", [M.wigner(psi, dx, hb, i, q) for i in range(n) for q in p], lambda qm: qm.phase_space.wigner(psi, qm.Grid.periodic(n, L), p, hb),
             ["wigner", dict(n=n, length=L, hbar=hb, p=p.tolist(), psi=split(psi))])
    for alpha, phase in ((1.3 - .4j, 0.0), (.6 + .9j, 2.2), (.5j, np.pi)):
        kappa, om, m, hb, t = rng.uniform(.1, 1), rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(0, 3)
        x0 = np.sqrt(hb / (m * om))
        s, x, p = M.CatOf(alpha, phase, kappa, om, x0, hb), rng.uniform(-3, 3, 5) * x0, rng.uniform(-3, 3, 4) * hb / x0
        rho, b = s.element(t, 40), s.amplitude(t)
        want = [s.coherence(t), np.sum(np.arange(40) * np.diag(rho)).real, np.sum(np.abs(rho) ** 2), b.real, b.imag,
                *(s.kernel(t, q, q).real for q in x), *(s.wigner(t, q, v) for q in x for v in p)]

        def run(qm):
            one = qm.phase_space.cat(alpha, phase, kappa, om, m, hb)
            b = one.amplitude(t)
            return np.concatenate([[one.coherence(t), one.mean_n(t), one.purity(t), b.real, b.imag], one.density(x, t), np.ravel(one.wigner(x, p, t))])
        case("a cat", want, run, ["cat", dict(alpha=[alpha.real, alpha.imag], phase=phase, kappa=kappa, omega=om, m=m, hbar=hb, t=t, x=x.tolist(), p=p.tolist())])

    for n in (12, 31):                                                                                # Edges.lean
        L, width, flux, R, hb = rng.uniform(3, 9), rng.uniform(.4, 1.4), rng.normal(), rng.uniform(.2, 1), rng.uniform(.5, 2)
        dx, a, b = L / n, rng.uniform(-L / 2, 0), rng.uniform(.1, L / 2)
        at, mid = [-L / 2 + dx * j for j in range(n)], rng.uniform(-1, 1, 2)
        A = np.array([[M.tube(hb, flux, R, x - mid[0], y - mid[1]) for y in at] for x in at])
        case(f"edges n={n}", [*(M.cover(-L / 2, dx, a, b, j) for j in range(n)), *(M.edgeMask(-L / 2, L / 2, width, x) for x in at[1:]), *A[..., 0].ravel(), *A[..., 1].ravel()],
             lambda qm: np.concatenate([qm.Grid.periodic(n, L).coverage(a, b), qm.evolve1d.absorbing_mask(qm.Grid.periodic(n, L), width)[1:],
                                        *map(np.ravel, qm.evolve2d.flux_tube(qm.Grid2D.periodic(n, L), flux, R, tuple(mid), hb))]),
             ["edges", dict(n=n, length=L, a=a, b=b, width=width, flux=flux, radius=R, center=mid.tolist(), hbar=hb)])
    HBAR, KB = 6.62607015e-34 / (2 * np.pi), 1.380649e-23
    for _ in range(4):
        v, power, mass, length = rng.normal(), rng.integers(-3, 4, 4).astype(float), 10 ** rng.uniform(-27, -25), 10 ** rng.uniform(-8, -5)
        second = mass * length**2 / HBAR
        sizes = [mass, length, second, HBAR / second / KB]
        case("units", [M.convert(v, power, sizes, [1] * 4)], lambda qm: qm.units.convert(v, power.tolist(), qm.units.scaled(mass, length), qm.units.SI),
             ["units", dict(v=v, power=power.tolist(), m=mass, length=length)])
    turns_, places = [], {"gaussian_width": dict(sigma=(1, 1), amplitude=(2**.5, 1), waist=(2, 1), fwhm=(2 * (2 * np.log(2)) ** .5, 1), exponent=(.25, -2)),
                          "decay": dict(population=(1, 1), amplitude=(.5, 1), lifetime=(1, -1), half_life=(np.log(2), -1), linewidth=(1 / (2 * np.pi), 1)),
                          "frequency": dict(angular=(1, 1), cycles=(1 / (2 * np.pi), 1), period=(2 * np.pi, -1)), "measurement": dict(jump=(1, 1), double_commutator=(.5, 1), record=(4, 1), noise=(.25, -1))}
    v = rng.uniform(.3, 3)
    turns_ = [(q, a, b) for q, table in places.items() for a in table for b in table]
    case("conventions", [M.bookTurn(v, places[q][a], places[q][b]) for q, a, b in turns_], lambda qm: [qm.conventions.convert(v, q, a, b) for q, a, b in turns_],
         ["conventions", dict(v=v, all=turns_)])
    q, there, size, x, hb = rng.normal(size=4), wave(4), rng.uniform(.5, 3), rng.uniform(-.2, .2, 4), rng.uniform(.5, 2)
    factor, scale = 1 / np.sqrt(2 * np.pi * hb), 1 / hb
    sines = [np.sqrt(2 / size) * (np.cos if n % 2 else np.sin)(n * np.pi * x / size) for n in range(1, 7)]
    case("transforms and wells of others", np.concatenate([q / scale, there * factor * np.sqrt(2 * np.pi), [scale / (2 * np.pi * factor) / factor], *sines]),
         lambda qm: (lambda f: np.concatenate([f.from_core(q, there)["q"], f.from_core(q, there)["phi"], [f.weight],
                                               *(qm.conventions.infinite_well(size, "centred").psi(n, x) for n in range(1, 7))]))(qm.conventions.fourier("momentum", hbar=hb)),
         ["others", dict(q=q.tolist(), phi=split(there), hbar=hb, size=size, x=x.tolist())])

    for levels_, n, g in ((2, 8, 0.0), (3, 15, 0.7)):                                                 # Coupled.lean
        L, m, hb, dt, psi = rng.uniform(3, 9), rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(-.1, .1), wave((levels_, n))
        V = np.array([(a + a.conj().T) / 2 for a in wave((n, levels_, levels_)) * 2])
        want, theta = psi, M.Grid(n, L, -L / 2).kineticAngle(m, hb, dt)
        for _ in range(3):
            want = M.coupledStep(V, g, dt / (2 * hb), theta, want)
        case(f"coupled levels={levels_} n={n}", want, lambda qm: qm.evolve1d.coupled(qm.Grid.periodic(n, L), [[V[:, i, j] for j in range(levels_)] for i in range(levels_)], dt, g, m, hb).step(psi, 3),
             ["coupled", dict(n=n, length=L, V=[[split(V[:, i, j]) for j in range(levels_)] for i in range(levels_)], dt=dt, g=g, m=m, hbar=hb, psi=[split(f) for f in psi])])

    z = np.concatenate([rng.uniform(0, .5, 8), [.4999999, .5], rng.uniform(.5, 1, 8), [.999, .99999, 1.0]])   # Polylog.lean, Trap.lean
    case("polylog", [M.li(s, v) for s in (2, 3) for v in z], lambda qm: np.concatenate([qm.condensate.polylog(s, z) for s in (2, 3)]), ["polylog", dict(z=z.tolist())], 1e-13)
    for a in (0.0, 0.004, 0.03):
        N, wa, wr, m, hb, t, hot, fly, share = rng.uniform(1e3, 1e5), rng.uniform(.3, 2), rng.uniform(.3, 2), *rng.uniform(.5, 2, 2), rng.uniform(.2, .9), rng.uniform(1.1, 2), rng.uniform(.1, 2), rng.uniform(.1, 1)
        steps = max(1, int(np.ceil(50 * max(wa, wr) * fly)))
        crit = M.kTc(N, wa, wr, hb)
        mu = lambda part: M.chemical(N, wa, wr, a, m, hb, part) if a else 0.0
        part = M.rootOf(lambda f: M.lacking(M.li(2, 1) / M.li(3, 1) * mu(1) / crit * t * t, t, f), 0, 1)
        scales = M.growth(wa, wr, fly / steps, steps) if a else [np.sqrt(1 + (w * fly) ** 2) for w in (wa, wr)]
        speed, fast = np.sqrt(t * crit / m), np.sqrt(2 * mu(part) / m)
        sa, sr = (speed / w * np.sqrt(1 + (w * fly) ** 2) for w in (wa, wr))
        x, y = rng.uniform(-2, 2, 4) * sa, rng.uniform(-2, 2, 3) * sr
        x[0], y[0] = 0.1 * sa, 0.1 * sr
        ra, rr = (fast / wa * scales[0], fast / wr * scales[1]) if a else (np.sqrt(hb / (2 * m * w)) * b for w, b in zip((wa, wr), scales))
        core = M.corePicture if a else lambda N, f, ra, rr, x, y: f * N / (2 * np.pi * ra * rr) * np.exp(-((x / ra) ** 2 + (y / rr) ** 2) / 2)
        want = [part, *scales, M.rootOf(lambda z: M.spare(hot, z), 0, .9), *(M.thermalPicture(N, part, 1, sa, sr, u, v) / N for u in x for v in y),
                *(core(1, part, ra, rr, u, v) for u in x for v in y), *([crit / N, mu(share) / N])]

        def run(qm):
            trap = qm.condensate.trap(N, wa, wr, a, m, hb)
            both = trap.column(x, y, t, fly)
            return np.concatenate([[trap.fraction(t)], trap.scales(fly), [trap.fugacity(hot)], np.ravel(both["thermal"]) / N, np.ravel(both["core"]) / N, [trap.kTc / N, trap.chemical(share) / N]])
        case(f"a trap, a={a}", want, run,
             ["trap", dict(set=dict(atoms=N, axial=wa, radial=wr, a=a, m=m, hbar=hb), t=t, hot=hot, flight=fly, share=share, x=x.tolist(), y=y.tolist())])

    for kind in ("entangled", "classical", "thermal"):                                                # Ghost.lean
        delta, spread = rng.uniform(.2, .6), rng.uniform(.8, 1.5)
        source, holes = M.ghostSource(kind, delta, spread), [[-.9, -.2, -.5, .8], [.3, .7, -1.1, .4]]
        x, y, a, b = rng.uniform(-1, 1, 3), rng.uniform(-1, 1, 2), rng.normal(size=2), rng.normal(size=2)
        want = [M.ghostProduct(kind, delta, spread), *(f for s in source for f in (s.joint(a, b), s.click(holes), *(s.beam(u, v) for u in x for v in y), *(s.image(holes, u, v) for u in x for v in y)))]

        def run(qm):
            s = getattr(qm.ghost, kind)(delta, spread)
            return np.concatenate([[s.product], *(np.concatenate([[s.joint(p, a, b), s.click(p, holes)], np.ravel(s.beam(p, x, y)), np.ravel(s.image(p, holes, x, y))]) for p in ("position", "momentum"))])
        case(f"{kind} pairs", want, run, ["pairs", dict(kind=kind, delta=delta, spread=spread, rects=holes, x=x.tolist(), y=y.tolist(), a=a.tolist(), b=b.tolist())])
