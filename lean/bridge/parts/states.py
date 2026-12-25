"""Holds the code against Oscillator, HydrogenWaves, Harmonics, FiniteWell, Closed and SpinKernel. See `../compare.py`."""
import numpy as np

import states_model as M


def cases(case, rng, qmkit, modules, wave, split):
    cplain = lambda z: [np.asarray(z).real.ravel().tolist(), np.asarray(z).imag.ravel().tolist()]
    for _ in range(6):                                                                                      # Oscillator.solves, overlap, position
        n, a = int(rng.integers(0, 12)), dict(omega=rng.uniform(.3, 3), m=rng.uniform(.3, 3), hbar=rng.uniform(.3, 3))
        x0 = np.sqrt(a["hbar"] / (a["m"] * a["omega"])); x = rng.uniform(-4, 4, 5) * x0
        want = [*M.Oscillator.psi(x0, n, x), M.Oscillator.energy(a["hbar"], a["omega"], n), *(M.Oscillator.xMatrix(x0, n, j) for j in range(14))]
        case(f"oscillator n={n}", want, lambda qm: (lambda h: [*h.psi(n, x), h.energy(n), *(h.x_matrix(n, j) for j in range(14))])(qm.wells.harmonic(**a)),
             ["oscillator", dict(a=a, n=n, x=x.tolist())])
    for _ in range(8):                                                                                      # Hydrogen.solves, overlap
        n = int(rng.integers(1, 9)); l = int(rng.integers(0, n)); Z, m, k, hb = rng.uniform(.4, 2.5, 4); a = M.Hydrogen.bohr(Z, m, k, hb)
        r = np.array([0, *rng.uniform(0, 2 * n * n * a, 5)])
        case(f"radial n={n} l={l}", [*M.Hydrogen.radial(a, n, l, r), M.Hydrogen.energy(Z, k, a, n)],
             lambda qm: (lambda h: [*h.radial(n, l, r), h.energy(n)])(qm.hydrogen(Z, m, k, hb)), ["radial", dict(a=dict(Z=Z, m=m, k=k, hbar=hb), n=n, l=l, r=r.tolist())])
    for l, m in ((0, 0), (1, 0), (1, 1), (1, -1), (2, -1), (4, 3), (5, -3), (7, 2), (9, -9), (8, -4)):         # Harmonics.solves, overlap, position
        u, n = np.array([-1, 1, *rng.uniform(-1, 1, 4)]), l + 1
        others = [(l1, m1) for l1 in (l - 1, l, l + 1) for m1 in range(m - 2, m + 3) if abs(m1) <= l1]
        h = qmkit.hydrogen(1.3)
        want = [*M.Harmonics.polar(l, m, u), *(v for l1, m1 in others for v in M.Harmonics.positionMatrix(h.r_matrix(l1 + 2, l1, n, l), l1, m1, l, m))]
        case(f"polar l={l} m={m}", want, lambda qm: (lambda h: [*h.polar(l, m, u), *(v for l1, m1 in others for v in h.position_matrix((l1 + 2, l1, m1), (n, l, m)))])(qm.hydrogen(1.3)),
             ["polar", dict(l=l, m=m, n=n, u=u.tolist(), others=others)])
    for _ in range(8):                                                                                      # FiniteWell.found, count_eq, solves, norm_one
        V0, a, m, hb = rng.uniform(.5, 40), *rng.uniform(.5, 2, 3); W = M.FiniteWell; g0 = W.gamma0(V0, a, m, hb); x = rng.uniform(-3, 3, 6) * a
        g = [W.bisect(W.side(g0, q), W.low(q), W.high(g0, q), 200) for q in range(W.count(g0))]
        want = [W.count(g0), *(v for q, z in enumerate(g) for v in (z, W.energy(V0, a, m, hb, z), W.kappa(V0, a, m, hb, z), *W.psi(a, q, z / a, W.kappa(V0, a, m, hb, z), x)))]
        case(f"finite well γ₀={g0:.2f}", want, lambda qm: (lambda w: [w.count, *(v for s in w.bound_states() for v in (s["gamma"], s["E"], s["kappa"], *w.psi(s["n"], x)))])(qm.wells.finite(V0, a, m, hb)),
             ["finiteWell", dict(a=dict(V0=V0, a=a, m=m, hbar=hb), x=x.tolist())], 1e-9)
    for _ in range(4):                                                                                      # Closed.packet_transform, packet_density
        s0, x0, k0, m, hb, t = rng.uniform(.4, 2), *rng.uniform(-3, 3, 2), *rng.uniform(.4, 2, 2), rng.uniform(-3, 3); x, k = x0 + rng.uniform(-3, 3, 5), k0 + rng.uniform(-2, 2, 5)
        p = M.Closed.packet(s0, x0, k0, m, hb, t, x)
        want = [*p, *np.abs(p) ** 2, *M.Closed.packetPhi(s0, x0, k0, m, hb, t, k), M.Closed.sigma(s0, m, hb, t), M.Closed.meanX(x0, k0, m, hb, t)]
        case("packet", want, lambda qm: (lambda g: [*g.psi(x, t), *g.density(x, t), *g.phi(k, t), g.sigma(t), g.mean_x(t)])(qm.packets.free_gaussian(s0, x0, k0, m, hb)),
             ["packet", dict(a=dict(sigma0=s0, x0=x0, k0=k0, m=m, hbar=hb), t=t, x=x.tolist(), k=k.tolist())])
    for a in rng.uniform(.3, 3, 4):                                                                         # Closed.box_phi, box_series
        x, k, L = rng.uniform(-2, 2, 6) * a, np.array([0, 3e-7 / a, *rng.uniform(-9, 9, 5)]), rng.uniform(2, 5) * a
        want = [*M.Closed.box(a, x), *M.Closed.boxPhi(a, k), *(M.Closed.seriesCoeff(a, n, L) for n in range(-3, 6))]
        case("box", want, lambda qm: (lambda b: [*b.psi(x), *b.phi(k), *(b.series_coeff(n, L) for n in range(-3, 6))])(qm.fourier.box(a)), ["box", dict(a=a, L=L, x=x.tolist(), k=k.tolist())])
    for size in (2, 3, 6):                                                                                  # Closed.map_eq, mean_energy, delta_energy, mean_x, beat
        raw, w = wave(size), dict(omega=rng.uniform(.5, 2), m=rng.uniform(.5, 2), hbar=rng.uniform(.5, 2)); x, t = rng.uniform(-3, 3, 4), rng.uniform(-5, 5, 3)
        raw[size // 2] = 0 if size > 2 else raw[1]
        hb, x0 = w["hbar"], np.sqrt(w["hbar"] / (w["m"] * w["omega"])); c, E = M.Closed.normalised(raw), M.Oscillator.energy(hb, w["omega"], np.arange(size))
        phi = [lambda x, n=n: M.Oscillator.psi(x0, n, x) for n in range(size)]
        want = [*(v for s in t for v in M.Closed.psiMap(phi, E, hb, c, s, x)), *M.Closed.psi(phi, E, hb, c, t[0], x), M.Closed.meanEnergy(E, c), M.Closed.deltaEnergy(E, c),
                M.Closed.meanPlace(E, hb, lambda i, j: M.Oscillator.xMatrix(x0, i, j), c, t[1]), M.Closed.beatPeriod(E, hb, 0, 1)]
        case(f"superpose {size}", want, lambda qm: (lambda s: [*s.psi_map(x, t).ravel(), *s.psi(x, t[0]), s.mean_energy, s.delta_energy, s.mean_x(t[1]), s.beat_period(0, 1)])(
            qm.superpose(qm.wells.harmonic(**w), raw)), ["superposed", dict(w=w, c=cplain(raw), x=x.tolist(), t=t.tolist())])
    for n, s in ((0, 0), (1, .3), (2, -1), (5, 0), (6, 1), (9, -.4), (14, .8)):                               # SpinKernel.solves, orthonormal, kernel_sum, kernel_husimi
        case(f"spin kernel 2j={n} s={s}", [M.SpinKernel.kernel(n, s, i) for i in range(n + 1)], lambda qm: qm.spin.kernel(n / 2, s), ["spinKernel", dict(j=n / 2, s=s)], 1e-9)
