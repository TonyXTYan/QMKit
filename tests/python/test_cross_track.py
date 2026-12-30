"""The two Python tracks agree with each other, beyond the oracle: same inputs, outputs compared directly.

Needs both `qmkit` and `qmkit_rs`; skipped when either is missing, unless QMKIT_STRICT=1.
"""

import importlib
import math
import os
import runpy

import numpy as np
import pytest


def _load(name):
    try:
        return importlib.import_module(name)
    except ImportError as exc:
        if os.environ.get("QMKIT_STRICT") == "1":
            raise
        pytest.skip(f"{name} is not built: {exc}")


@pytest.fixture(scope="module")
def pair():
    return _load("qmkit"), _load("qmkit_rs")


@pytest.mark.parametrize("version", [22, 23, 24])
def test_rejects_stale_extension(pair, monkeypatch, version):
    _, rs = pair
    monkeypatch.setattr(rs._qmkit_rs, "ABI_VERSION", version)
    with pytest.raises(ImportError, match=rf"ABI {version}.*does not match this wrapper"):
        runpy.run_path(rs.__file__, run_name="qmkit_rs._abi_check")


def close(a, b, rtol=1e-12, atol=1e-13):
    np.testing.assert_allclose(np.asarray(a), np.asarray(b), rtol=rtol, atol=atol)


def test_transforms(pair):
    py, rs = pair
    r = np.random.default_rng(3)
    for n in (8, 31, 100, 256, 300):
        gp, gr = py.Grid.periodic(n, 7.5, 0.4), rs.Grid.periodic(n, 7.5, 0.4)
        close(gp.x, gr.x, atol=0)
        close(gp.k, gr.k, atol=1e-14)
        psi = r.normal(size=n) + 1j * r.normal(size=n)
        close(gp.to_k(psi), gr.to_k(psi))
        close(gp.from_k(psi), gr.from_k(psi))
        mp, mr = gp.moments(psi), gr.moments(psi)
        for key in mp:
            close(mp[key], mr[key])


def test_wells_and_superposition(pair):
    py, rs = pair
    for V0, a in [(10, 1), (50, 0.5), (3, 2)]:
        fp, fr = py.wells.finite(V0, a), rs.wells.finite(V0, a)
        assert fp.count == fr.count
        for sp, sr in zip(fp.bound_states(), fr.bound_states()):
            assert sp["parity"] == sr["parity"]
            close(sp["E"], sr["E"])
        x = np.linspace(-3 * a, 3 * a, 101)
        close(fp.psi(1, x), fr.psi(1, x))
    c = [1, 2j, -0.5, 0.25]
    sp, sr = py.superpose(py.wells.infinite(2.0), c), rs.superpose(rs.wells.infinite(2.0), c)
    close(sp.mean_energy, sr.mean_energy)
    close(sp.delta_energy, sr.delta_energy)
    for t in (0.0, 0.37, 5.0):
        close(sp.mean_x(t), sr.mean_x(t))
        close(sp.psi(np.linspace(0, 2, 41), t), sr.psi(np.linspace(0, 2, 41), t))


def test_scattering(pair):
    py, rs = pair
    edges, V = [-1.0, 0.0, 0.3, 1.2], [0.0, 2.0, -1.0, 5.0, 0.5]
    for E in (0.6, 1.9, 2.5, 7.0):
        a, b = py.scatter.piecewise(edges, V).solve(E), rs.scatter.piecewise(edges, V).solve(E)
        close(a.r, b.r, rtol=1e-11, atol=1e-12)
        close(a.t, b.t, rtol=1e-11, atol=1e-12)
        x = np.linspace(-2, 2, 33)
        close(a.psi(x), b.psi(x), rtol=1e-11, atol=1e-12)


def test_gaussian(pair):
    py, rs = pair
    gp, gr = py.packets.free_gaussian(0.7, -1.0, 3.0, 2.0, 1.5), rs.packets.free_gaussian(0.7, -1.0, 3.0, 2.0, 1.5)
    x = np.linspace(-5, 5, 51)
    for t in (0.0, 0.8, 3.0):
        close(gp.psi(x, t), gr.psi(x, t))
        close(gp.phi(x, t), gr.phi(x, t))


def test_eigen(pair):
    """Different algorithms (LAPACK eigh against Sturm bisection), so the tolerance is the solvers' accuracy."""
    py, rs = pair
    gp, gr = py.Grid.dirichlet(400, -6, 6), rs.Grid.dirichlet(400, -6, 6)
    V = 0.5 * gp.x**2
    ep, er = py.solve1d.eigen(V, gp, count=6), rs.solve1d.eigen(V, gr, count=6)
    close(ep["energies"], er["energies"], rtol=1e-10, atol=1e-10)
    for a, b in zip(ep["states"], er["states"]):
        close(a, b, rtol=0, atol=1e-8)
    sp, sr = py.solve1d.shoot(V, gp, 1.5), rs.solve1d.shoot(V, gr, 1.5)
    close(sp["mismatch"], sr["mismatch"], rtol=1e-11)


def test_eigen_2d(pair):
    """Different factorisations and different starts, on two rooms with hills in them, one of which reaches the edge of the grid."""
    py, rs = pair
    out = []
    for qm in pair:
        g = qm.Grid2D.periodic((48, 40), (12.0, 10.0), (0.3, -0.2))
        x, y = np.asarray(g.x)[:, None], np.asarray(g.y)[None, :]
        region = np.maximum(2.4 - np.hypot(x + 3, 1.2 * y), 2.7 - np.hypot(x - 4, y + 1))
        out.append(qm.solve2d.eigen(np.cos(2 * x + y), g, region, 0.8, 1.2, count=12))
    close(out[0]["energies"], out[1]["energies"], rtol=1e-11)
    for a, b in zip(out[0]["states"], out[1]["states"]):
        close(a, b, rtol=0, atol=1e-7)


def test_split_step(pair):
    py, rs = pair
    gp, gr = py.Grid.periodic(256, 40.0), rs.Grid.periodic(256, 40.0)
    V = np.where(np.abs(gp.x) < 1, 2.0, 0.0)
    psi0 = py.packets.free_gaussian(1.5, -8, 2).psi(gp.x)
    mask = py.evolve1d.absorbing_mask(gp, 5.0)
    close(mask, rs.evolve1d.absorbing_mask(gr, 5.0))
    a = py.evolve1d.split_step(gp, V, 0.01, mask=mask).step(psi0, 200)
    b = rs.evolve1d.split_step(gr, V, 0.01, mask=mask).step(psi0, 200)
    close(a, b, rtol=0, atol=1e-11)


def test_evolve2d(pair):
    py, rs = pair
    out = []
    for qm in (py, rs):
        g = qm.Grid2D.periodic((64, 32), (20.0, 16.0), (0.3, -0.2))
        V = 5 * np.multiply.outer(g.gx.coverage(0.1, 1.2), 1 - g.gy.coverage(-1.0, 0.7))
        psi = g.product(qm.packets.free_gaussian(1.1, -4, 2.5).psi(g.x), qm.packets.free_gaussian(1.4, 0, 0.5).psi(g.y))
        mask = qm.evolve2d.absorbing_mask(g, (4.0, 3.0))
        lost = np.zeros(g.shape)
        psi = qm.evolve2d.split_step(g, V, dt=0.02, mask=mask).step(psi, 200, lost)
        out.append((V, mask, psi, lost, g.marginals(psi)["x"], g.marginals(psi)["y"], list(g.moments(psi).values())))
    for a, b in zip(*out):
        close(a, b, rtol=1e-11, atol=1e-12)
    sp, sr = (qm.superpose(qm.wells.infinite(1.0), [1, 0, 2j, 0.4]) for qm in pair)
    x, t = np.linspace(0, 1, 33), np.linspace(0, 1.3, 20)
    close(sp.psi_map(x, t), sr.psi_map(x, t), atol=1e-12)


def test_eraser_and_ghost(pair):
    x, y = np.linspace(-6, 6, 97), np.linspace(-5, 5, 41)
    out = []
    for qm in pair:
        p = qm.eraser.slits(0.4, 0.1, 8.1e-4, 1000.0).joint(x, 1.1, 0.4, 0.8)
        row = [p["plus"], p["minus"]]
        for kind in ("entangled", "classical", "thermal"):
            s = getattr(qm.ghost, kind)(0.2, 1.0)
            for plane in ("position", "momentum"):
                row += [s.beam(plane, x, y), s.image(plane, [[-1, 0.3, -2, 1.2], [0.5, 4, 0, 1]], x, y)]
        out.append(row)
    for a, b in zip(*out):
        close(a, b)


def test_paths_hom_frames_lattice_and_zeno(pair):
    r = np.random.default_rng(5)
    psi = r.normal(size=(24, 24)) + 1j * r.normal(size=(24, 24))
    y, t = np.linspace(-6, 6, 97), np.linspace(-3, 3, 31)
    out = []
    for qm in pair:
        k, l, d = qm.paths.kinked(0.7, 1.9, 1.2, 0.3), qm.lattice.optical(9.0, 1.3, 0.8, 1.1), qm.zeno.decay(0.7, 1.4, 2.0)
        g = qm.Grid.periodic(512, 64 * 1.3)
        packet = l.packet(g, 1.3, 2.5, 0.4, 1)
        out.append([
            k.arrow(0.2, y, -0.5), k.action(0.2, y, -0.5), k.whole.kernel(0.2, y), k.zone, k.straight(0.2, -0.5),
            [k.opening(0.2, -0.5, *e) for e in ((-9, 9), (-np.inf, 0.3), (0.1, 0.2), (-np.inf, np.inf))],
            qm.paths.action(y, 0.1, 1.2), qm.paths.action(y, 0.1, 1.2, y**2),
            qm.hom.overlap(t, 1.3, 0.5, 0.2, 0.7), list(qm.hom.probabilities(0.7, 0.3, "fermions").values()), qm.hom.visibility(0.7, 0.3),
            qm.frames.change(psi), qm.frames.purity(psi), qm.frames.purity(qm.frames.change(psi)),
            l.energy(y, 2), l.velocity(y, 0), l.potential(y), [l.recoil, l.width, l.gap, l.bloch_period(-2), l.swing(2), l.zener(2)],
            packet, l.populations(packet, g, 4),
            [d.amplitude(v) for v in (0, 0.3, 2, 9)], [d.watched(3.0, n) for n in (1, 7, 400)], d.watched_rate(0.5), d.golden, d.zeno_time,
        ])
    for a, b in zip(*out):
        close(a, b, rtol=1e-10, atol=1e-11)


def test_a_free_field(pair):
    r = np.random.default_rng(8)
    k = np.linspace(-9, 9, 37)
    for n, mass in ((48, 0.0), (45, 0.7)):
        phi, pi, psi = r.normal(size=n), r.normal(size=n), r.normal(size=n) + 1j * r.normal(size=n)
        out = []
        for qm in pair:
            f, g = qm.field.scalar(mass, 1.2, 0.9), qm.Grid.periodic(n, 11, 0.3)
            out.append([f.gap, f.frequency(k), f.velocity(k), f.velocity(1.3), *f.evolve(phi, pi, g, 4.3).values(), f.energy(phi, pi, g), *f.ripple(psi, g).values(), *f.ripple(psi, g, 2.0).values(),
                        *f.particle(psi, g, -1.4).values(), f.quanta(phi, pi, g), f.correlation(g), f.zero_point(g), f.sample(phi, g)])
        for a, b in zip(*out):
            close(a, b, rtol=1e-10, atol=1e-11)


def test_grover_shor_and_ions(pair):
    t = np.linspace(0, 9, 31)
    out = []
    for qm in pair:
        s, r, g = qm.grover.search(1024, 3), qm.shor.register(12, 14), qm.ions.gate(0.3, -0.7, 2.0, 0.01)
        out.append([
            [s.angle, s.best, s.success(7.8), s.classical(100)], [v for k in (0, 2.3, 9.7) for v in s.amplitudes(k).values()],
            [r.size, r.teeth(), r.teeth(11), r.probability(1366)], r.probabilities(), [r.amplitude(1365, 5), r.amplitude(77, 5, 9)],
            [qm.shor.order(b, 91) for b in (2, 3, 5)], [qm.shor.qubits(91), qm.shor.power(5, 1000, 91)], qm.shor.convergents(6827, 14, 91),
            [qm.shor.period(c, 14, 2, 91) for c in (6827, 0, 8192)], qm.shor.factors(2, 12, 91), qm.shor.factors(3, 0, 91), qm.shor.chance(7, 15),
            g.displacement(t), g.displacement(2.0), g.phase(t), g.blur(t), g.blur(2.0), list(g.populations(3.0).values()), g.fidelity(4.0), g.radius, g.loop_time,
            list(qm.ions.design(0.2, 3).values()),
        ])
    for a, b in zip(*out):
        close(a, b, rtol=1e-11, atol=1e-12)


def test_hbt_spin_condensate_and_teleport(pair):
    d, z = np.linspace(-3, 3, 25), np.linspace(0, 1, 41)
    out = []
    for qm in pair:
        row = [qm.hbt.length(0.7, 2.0, 1.3, 0.9), qm.hbt.filling(0.3, 0.8, 3)]
        row += [qm.hbt.g2(d, 0.8, kind, 0.2, 2) for kind in ("bosons", "fermions", "coherent")]
        row += [qm.spin.rotation(j, a) for j, a in ((0, 1), (0.5, 0.3), (6.5, -2.2), (30, 1.1))] + [qm.spin.kernel(j) for j in (0, 1, 30)]
        row += [qm.spin.kernel(j, s) for j, s in ((1, 1), (12.5, 0.6), (30, -0.8))]
        spun = qm.spin.evolve(qm.spin.twisted(24, 0.1), 0.3, (0.4, -1.0, 0.2), ((0.1, 0.02, 0), (0.02, 0, 0.3), (0, 0.3, 0.2)))
        row += [spun, *qm.spin.moments(spun).values(), list(qm.spin.squeezing(spun).values())]
        row += [qm.spin.twisted(41, 0.3)] + [list(qm.spin.twist(n, a).values()) for n, a in ((2, 0.0), (41, 0.1), (400, 0.02), (9, -0.4))]
        row += [qm.condensate.polylog(2, z), qm.condensate.polylog(3, z.reshape(-1, 1)), qm.condensate.polylog(4, z)] + [qm.fermi.integral(order, 9 * d) for order in (2, 3, 4)]
        sea = qm.fermi.trap(2e4, 0.3, 1.2, 0.9, 1.1)
        row += [[sea.omega, sea.EF], sea.edge(2.0)] + [v for t in (0.0, 0.07, 1.3) for v in ([sea.chemical(t), sea.energy(t)], sea.occupation(12 * z, t), sea.cloud(t, 2.0), sea.column(d, z, t, 2.0))]
        for a in (0.0, 0.003):
            t = qm.condensate.trap(2e4, 0.3, 1.2, a, 0.9, 1.1)
            row += [[t.omega, t.length, t.kTc, t.eta, t.chemical(0.4), t.fraction(0.6), t.fraction(1.2), t.fugacity(1.3)], t.scales(7.0), t.cloud(0.6, 2.0), t.core(0.6, 2.0)]
            row += [t.column(d, z, share, 2.0)[part] for share in (0.6, 1.3) for part in ("thermal", "core")]
        row += [qm.teleport.arrows([0.1, -0.5, 0.7], 0.8), qm.teleport.fix([0.1, -0.5, 0.7], 3), qm.teleport.fidelity(0.4)]
        row += [qm.teleport.register(qm.spin.twisted(7, 0.4), [3, 1, 2]), qm.teleport.swap(0.9, 0.3), [qm.teleport.intact(0.9, 12), qm.teleport.intact()]]
        out.append(row)
    for a, b in zip(*out):
        close(a, b, rtol=1e-10, atol=1e-11)


def test_bragg(pair):
    out = []
    for qm in pair:
        row = []
        for i, shape in enumerate(("gaussian", "sine", "square", "sinc", "reburp")):
            more = {"tones": [(0.7, 1.3, 0.4), (-0.3, -2.0, 1.0)]} if i % 2 else {}
            p = qm.bragg.pulse(i % 3 + 1, 3.0 + 4 * (i % 3), 0.6, shape, zeros=2.3, **more)
            every, part, path = p.amplitudes(0.1), p.amplitudes(-1.4, 0.1), p.trace([-9, 0, 0.2, 9], 0.3)
            row += [[p.start, p.end, p.area, p.envelope(0.1)], p.envelope(np.array([-9, 0, 0.2])), p.drive(0.1), p.drive(np.array([-9, 0, 0.2])), every["orders"], every["psi"], part["orders"], part["psi"],
                    p.transfer(np.array([-0.4, 0, 2])), p.transfer(0.2), path["orders"], path["rows"],
                    qm.bragg.effective_rabi(i + 1, 5.0), qm.bragg.two_level(i + 1, 5.0, 2.0, np.array([0, 0.1])), qm.bragg.two_level(1, 0.0, 2.0)]
        out.append(row)
    for a, b in zip(*out):
        close(a, b, rtol=1e-11, atol=1e-12)


def test_small_systems(pair):
    """Different eigen-solvers, and different solvers for the steady state."""
    out = []
    for qm in pair:
        r = np.random.default_rng(6)
        some = lambda n: r.normal(size=(n, n)) + 1j * r.normal(size=(n, n))
        row = []
        for n in (1, 2, 7, 20):
            H, jumps, psi, draws = some(n), [some(n) / 2, some(n).real / 3], some(n)[0], r.random(200)
            H = H + H.conj().T
            run = qm.lindblad.trajectory(H, jumps, psi, [0.0, 0.3, 0.9], iter(draws).__next__, 1.3)
            row += [*qm.matrix.eigh(H).values(), qm.matrix.evolve(H, psi, [0.2, 3.0], 1.3), qm.lindblad.evolve(H, jumps, some(n), [0.0, 0.4, 2.0], 1.3), qm.lindblad.steady(H, jumps, 1.3),
                    qm.lindblad.stepper(H, jumps, 0.1, 1.3).step(psi, 7), run["states"], [c["t"] for c in run["clicks"]], [c["jump"] for c in run["clicks"]]]
            watch = qm.lindblad.monitor(H, jumps, 0.05, [0.4] * len(jumps), [H], 1.3)
            for start in (psi, some(n) @ some(n).conj().T):
                step = watch.step(start, np.linspace(-1, 1.5, len(jumps)), [0.3])
                row += [step["state"], step["record"], watch.follow(start, step["record"])]
        s, a = qm.fock.modes([2, 12])                                     # an atom in a cavity that leaks, driven and dephasing
        H, jumps = 0.8 * (s.T @ a + a.T @ s) + 0.3 * (a + a.T) - 0.4 * s.T @ s, [s, 0.7 * a, 0.2 * s.T @ s]
        rho = qm.lindblad.steady(H, jumps)
        row += [rho, qm.density.partial_trace(rho, [2, 12], 0), qm.density.partial_trace(rho, [2, 12], [1, 0]), qm.density.purity(rho), qm.density.entropy(rho, 3), qm.density.expect(rho, a)]
        psi = some(12)[:4].ravel()
        row += [qm.density.reduce(psi, [4, 4, 3], [2, 0]), qm.density.concurrence(psi[:4]), qm.density.pure(psi), qm.density.expect(psi, some(48)), qm.matrix.kron(some(2), some(3)), *qm.fock.fermions(3)]
        row += [*qm.fock.beam_splitter(psi, [6, 8], 0.7, 1.9).values(), *qm.fock.coherent(2 - 1.5j, 9).values(), qm.fock.poisson(30.0, np.arange(80)), qm.fock.poisson(2.0, 3)]
        atom = qm.cavity.jaynes_cummings(0.7, -0.4, 1.3)
        row += [atom.levels(5), atom.rabi(2), atom.excited(psi, np.linspace(0, 9, 12)), atom.excited(psi, 2.0)]
        out.append(row)
    for a, b in zip(*out):
        assert np.shape(a) == np.shape(b)
        close(a, b, rtol=1e-11, atol=1e-11)


def test_condensates_levels_and_sites(pair):
    out = []
    for qm in pair:
        r = np.random.default_rng(9)
        row = []
        for n, g in ((90, 30.0), (128, -3.0), (101, 0.0)):
            grid = qm.Grid.periodic(n, 14.0, 0.3)
            V, psi = (grid.x**2 - 6) ** 2 / 20 + 0.1 * grid.x, (r.normal(size=n) + 1j * r.normal(size=n)) / 5   # denser noise pushes itself about so hard that round-off grows
            c, mask = qm.solve1d.condensate(V, grid, g, 0.8, 1.2), qm.evolve1d.absorbing_mask(grid, 2.0)
            row += [[c[k] for k in ("mu", "energy", "kinetic", "potential", "interaction")], c["psi"] / 1000, qm.evolve1d.split_step(grid, V, 0.01, 0.8, 1.2, mask, g).step(psi, 30),
                    qm.evolve1d.coupled(grid, [[V, 0.4 + 0.3j], [0.4 - 0.3j, grid.x]], 0.01, g, 0.8, 1.2, mask).step([psi, psi[::-1]], 30)]
        a, b, c = (m + m.conj().T for m in r.normal(size=(3, 4, 4)) + 1j * r.normal(size=(3, 4, 4)))
        H = lambda t: a + math.sin(t) * b + t / 3 * c
        row += [*qm.levels.follow(H, [-3.0, -1.0, 0.5, 4.0]).values(), qm.levels.evolve(H, [1, 1j, 0.5, 0], [-0.5, 0.2, 4.0], 1.4, -1.0) / 100, qm.levels.evolve(H, [1, 0, 0, 0], [0.3], step=0.05)]
        row += [m for j in (0, 0.5, 3) for m in qm.spin.matrices(j).values()]
        for chain in (qm.hubbard.chain(3, 4, 0.6, -1.1, True, 1.3), qm.hubbard.chain(6, 3, U=2.2), qm.hubbard.chain(2, 1), qm.hubbard.chain(4, 2, 0.0, 1.5)):
            low, size = chain.ground(), len(chain.states)
            late = chain.evolve(r.normal(size=size) + 1j * r.normal(size=size), np.array([[2.0, -0.7]]))
            row += [low["energy"], low["psi"] / 100, late, np.array(chain.states), chain.evolve(low["psi"], 0.3)]
            row += [f(late[0, 0]) for f in (chain.numbers, chain.variance, chain.coherence)] + [chain.momentum(late[0, 1], np.array([[0, 0.4, 3]])), chain.momentum(late[0, 1], 0.4)]
        row += [qm.hubbard.lobe(np.linspace(-1, 4, 21).reshape(3, 7), 2), qm.hubbard.lobe(0.3)]
        out.append(row)
    for a, b in zip(*out):
        assert np.shape(a) == np.shape(b)
        close(a, b, rtol=1e-11, atol=1e-11)
