"""The values in python.json: what the Python version gives for whatever the paclet has that oracle/oracle.csv does not reach.

    python wolfram/Tests/python.py            write them
    python wolfram/Tests/python.py --check    fail if the Python version gives something else now

Each entry has a call in the Wolfram Language, the values of the symbols in it, and the numbers that Python gives, as (real, imaginary) pairs.
Oracle.wlt compares the call with exact numbers put in at the start, and the formula with them put in at the end.
"""

import json
import math
import pathlib
import sys

import numpy as np

root = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "python"))
import qmkit as qm  # noqa: E402

rows = []


def row(call, value, tol=1e-11, **symbols):
    """`symbols` are written as in the Wolfram Language, as text."""
    flat = np.concatenate([np.ravel(np.asarray(v, dtype=complex)) for v in (value if isinstance(value, list) else [value])])
    rows.append({"call": call, "with": symbols, "expected": [[float(z.real), float(z.imag)] for z in flat], "tol": tol})


pi = math.pi

# -- wells, scattering, packets, superpositions --
w = qm.wells.infinite(1.5, 0.7, 1.3)
row('WellsInfinite[l, m, h]["k", n]', w.k(3), l="3/2", m="7/10", h="13/10", n="3")
row('WellsInfinite[l, m, h]["mean_x", n]', w.mean_x(3), l="3/2", m="7/10", h="13/10", n="3")
row('WellsInfinite[l, m, h]["n_min"]', w.n_min)
o = qm.wells.harmonic(2.5, 0.7, 1.3)
row('WellsHarmonic[w, m, h]["mean_x", n]', o.mean_x(3), w="5/2", m="7/10", h="13/10", n="3")
row('WellsHarmonic[w, m, h]["sigma_p", n]', o.sigma_p(3), w="5/2", m="7/10", h="13/10", n="3")
row('WellsHarmonic[w, m, h]["x0"]', o.x0, w="5/2", m="7/10", h="13/10")
f = qm.wells.finite(20.0, 1.0)
row('WellsFinite[20, 1]["gamma0"]', f.gamma0)
for name, thing, e, call in (("Barrier", qm.scatter.barrier(6, 0.5, 0.7, 1.3), 4.5, "ScatterBarrier[v, a, m, h]"),
                             ("Well", qm.scatter.well(6, 0.5, 0.7, 1.3), 4.5, "ScatterWell[v, a, m, h]")):
    row(f'{call}["R", e]', thing.R(e), v="6", a="1/2", m="7/10", h="13/10", e="9/2")
row('ScatterStep[v, m, h]["R", e]', qm.scatter.step(3, 0.7, 1.3).R(4.5), v="3", m="7/10", h="13/10", e="9/2")
s = qm.scatter.piecewise([0, 0.5, 1.2], [0, 6, -2, 1], 0.7, 1.3).solve(4.5)
row('With[{s = ScatterPiecewise[{0, 1/2, 6/5}, {0, 6, -2, 1}, 7/10, 13/10]["solve", 9/2]}, {s["r"], s["t"], s["T"], s["R"], s["psi", {-1, 1/4, 1, 2}]}]',
    [s.r, s.t, s.T, s.R, s.psi(np.array([-1, 0.25, 1, 2]))])
g = qm.packets.free_gaussian(0.8, -0.5, 1.7, 0.7, 1.3)
packet = dict(s="4/5", x0="-1/2", k0="17/10", m="7/10", h="13/10")
row('PacketsFreeGaussian[s, x0, k0, m, h]["density", x, t]', g.density(0.4, 0.6), **packet, x="2/5", t="3/5")
row('PacketsFreeGaussian[s, x0, k0, m, h]["mean_x", t]', g.mean_x(0.6), **packet, t="3/5")
row('PacketsFreeGaussian[s, x0, k0, m, h]["sigma_k"]', g.sigma_k, **packet)
row('PacketsFreeGaussian[s, x0, k0, m, h]["phi", k, t]', g.phi(1.1, 0.6), **packet, k="11/10", t="3/5")
row('FourierBox[a]["psi", {-2, 1/4, 1}]', qm.fourier.box(0.7).psi(np.array([-2, 0.25, 1])), a="7/10")
c = [0.3, 0, 1j, -0.5]
sup = qm.superpose(qm.wells.infinite(2.0, 1.5, 0.8), c)
made = 'Superpose[WellsInfinite[2, 3/2, 4/5], {3/10, 0, I, -1/2}]'
row(made + '["psi", x, t]', sup.psi(0.7, 0.9), x="7/10", t="9/10")
row(made + '["density", x, t]', sup.density(0.7, 0.9), x="7/10", t="9/10")
row(made + '["psi_map", {1/2, 7/10, 1}, {0, 9/10}]', sup.psi_map(np.array([0.5, 0.7, 1]), np.array([0, 0.9])))
row(made + '["beat_period", 1, 3]', sup.beat_period(1, 3))
row(made + '["coeffs"]', sup.coeffs)
row(made + '["probabilities"]', sup.probabilities)
row(made + '["energies"]', sup.energies)

# -- grids, stepping, eigenstates: arithmetic on the same arrays --
P, D, G = qm.Grid.periodic(32, 10, 1), qm.Grid.dirichlet(40, -3, 4), qm.Grid2D.periodic((16, 8), (8, 6), (0.5, 0))
wave, drum, flat = np.exp(-P.x**2 + 1j * P.x), D.x * np.exp(-D.x**2), G.product(np.exp(-G.x**2 + 1j * G.x), np.exp(-G.y**2 / 2))
grids = 'Module[{p = GridPeriodic[32, 10, 1], d = GridDirichlet[40, -3, 4], g = Grid2DPeriodic[{16, 8}, {8, 6}, {1/2, 0}], w, u, f}, ' \
        'w = Exp[-p["x"]^2 + I p["x"]]; u = d["x"] Exp[-d["x"]^2]; f = g["product", Exp[-g["x"]^2 + I g["x"]], Exp[-g["y"]^2/2]]; %s]'
vals = lambda d, *names: [d[n] for n in names]
three = ("norm", "mean", "sigma")
row(grids % '{p["x"], p["k"], p["dx"], p["dk"], d["x"], d["dx"], g["x"], g["y"], g["dA"], g["dx"], g["dy"], g["nx"], g["ny"], g["shape"]}',
    [P.x, P.k, P.dx, P.dk, D.x, D.dx, G.x, G.y, G.dA, G.dx, G.dy, G.nx, G.ny, list(G.shape)])
row(grids % '{p["integrate", w], p["norm", w], p["normalize", w], p["overlap", w, w^2], p["coverage", -1/3, 2], p["to_k", w], p["from_k", w]}',
    [P.integrate(wave), P.norm(wave), P.normalize(wave), P.overlap(wave, wave**2), P.coverage(-1 / 3, 2), P.to_k(wave), P.from_k(wave)])
row(grids % '{Values[p["moments", w]], Values[p["moments_k", p["to_k", w]]]}', vals(P.moments(wave), *three) + vals(P.moments_k(P.to_k(wave)), *three))
row(grids % '{d["integrate", u], d["norm", u], d["normalize", u], d["overlap", u, u^2], d["coverage", -1/3, 2], Values[d["moments", u]]}',
    [D.integrate(drum), D.norm(drum), D.normalize(drum), D.overlap(drum, drum**2), D.coverage(-1 / 3, 2)] + vals(D.moments(drum), *three))
five = ("norm", "mean_x", "sigma_x", "mean_y", "sigma_y")
row(grids % '{f, g["integrate", f], g["norm", f], g["normalize", f], g["overlap", f, f^2], Values[g["marginals", f]], Values[g["moments", f]]}',
    [flat, G.integrate(flat), G.norm(flat), G.normalize(flat), G.overlap(flat, flat**2)] + vals(G.marginals(flat), "x", "y") + vals(G.moments(flat), *five))
mask1, mask2 = qm.evolve1d.absorbing_mask(P, 2), qm.evolve2d.absorbing_mask(G, (2, 1.5))
tube = qm.evolve2d.flux_tube(G, 0.3, 1, (0.2, 0.1), 1.3)
row(grids % '{Evolve1DAbsorbingMask[p, 2], Evolve2DAbsorbingMask[g, {2, 3/2}], Evolve2DFluxTube[g, 3/10, 1, {1/5, 1/10}, 13/10]}', [mask1, mask2, *tube])
one = qm.evolve1d.split_step(P, P.x**2, 0.02, 0.7, 1.3, mask1)
row(grids % 'Evolve1DSplitStep[p, p["x"]^2, 1/50, 7/10, 13/10, Evolve1DAbsorbingMask[p, 2]]["step", w, 20]', one.step(wave, 20))
hill = G.x[:, None]**2 + G.y[None, :]**2
lost = np.zeros(G.shape)
two = qm.evolve2d.split_step(G, hill, 0.02, 0.7, 1.3, mask2, tube).step(flat, 20, lost)
row(grids % 'Evolve2DSplitStep[g, Outer[Plus, g["x"]^2, g["y"]^2], 1/50, 7/10, 13/10, Evolve2DAbsorbingMask[g, {2, 3/2}], '
    'Evolve2DFluxTube[g, 3/10, 1, {1/5, 1/10}, 13/10]]["step", f, 20, 0 Abs[f]]', [two, lost])
row(grids % 'PhaseSpaceWigner[w, p, {-1, 0, 3/2}, 13/10]', qm.phase_space.wigner(wave, P, np.array([-1, 0, 1.5]), 1.3))
found = qm.solve1d.eigen(D.x**2, D, 0.7, 1.3, 3)
row(grids % '{#["energies"], #["states"]} &[Solve1DEigen[d["x"]^2, d, 7/10, 13/10, 3]]', [found["energies"], *found["states"]], 1e-9)
ring = 2 - np.abs(np.hypot(G.x[:, None], G.y[None, :]) - 1)
found = qm.solve2d.eigen(hill, G, ring, 0.7, 1.3, 3)
row(grids % '{#["energies"], #["states"]} &[Solve2DEigen[Outer[Plus, g["x"]^2, g["y"]^2], g, Outer[2 - Abs[Sqrt[#1^2 + #2^2] - 1] &, g["x"], g["y"]], 7/10, 13/10, 3]]',
    [found["energies"], *found["states"]], 1e-9)
shot = qm.solve1d.shoot(D.x**2, D, 2.1, 0.7, 1.3)
row(grids % '{#["psi"], #["mismatch"]} &[Solve1DShoot[d["x"]^2, d, 21/10, 7/10, 13/10]]', [shot["psi"], shot["mismatch"]], 1e-10)

# -- the cat and hydrogen --
cat = qm.phase_space.cat(1.1 + 0.4j, 0.6, 0.3, 1.4, 0.7, 1.3)
made, kitten = 'PhaseSpaceCat[a + I b, f, k, w, m, h]', dict(a="11/10", b="2/5", f="3/5", k="3/10", w="7/5", m="7/10", h="13/10")
row(made + '["amplitude", t]', cat.amplitude(0.8), **kitten, t="4/5")
row(made + '["coherence", t]', cat.coherence(0.8), **kitten, t="4/5")
row(made + '["x0"]', cat.x0, **kitten)
H = qm.hydrogen(2, 0.7, 1.1, 1.3)
atom = dict(z="2", m="7/10", k="11/10", h="13/10")
row('Hydrogen[z, m, k, h]["psi", {3, 2, -1}, x, y, u]', H.psi((3, 2, -1), 0.4, -0.3, 0.8), **atom, x="2/5", y="-3/10", u="4/5")
row('Hydrogen[z, m, k, h]["a"]', H.a, **atom)
row('Hydrogen[z, m, k, h]["r_matrix", 3, 2, 2, 1]', H.r_matrix(3, 2, 2, 1), **atom)
row('Hydrogen[z, m, k, h]["position_matrix", {3, 2, 1}, {2, 1, 0}]', H.position_matrix((3, 2, 1), (2, 1, 0)), **atom)

# -- spins, Bell, the eraser --
row('QubitBloch[a + I b, c]', qm.qubit.bloch(0.3 + 0.4j, 0.9), a="3/10", b="2/5", c="9/10")
row('QubitP1[{x, y, z}]', qm.qubit.p1((0.1, 0.2, 0.3)), x="1/10", y="1/5", z="3/10")
row('BellCorrelation[a, b, v]', qm.bell.correlation(0.3, 1.1, 0.9), a="3/10", b="11/10", v="9/10")
chances = qm.bell.probabilities(0.3, 1.1, 0.9)
row('Lookup[BellProbabilities[a, b, v], {"pp", "pm", "mp", "mm"}]', vals(chances, "pp", "pm", "mp", "mm"), a="3/10", b="11/10", v="9/10")
row('BellChsh[{a, b, c, d}]', qm.bell.chsh([0.7, -0.6, 0.65, 0.71]), a="7/10", b="-3/5", c="13/20", d="71/100")
counts = [[10, 40, 42, 9], [38, 11, 12, 41], [9, 44, 39, 10], [12, 40, 41, 8]]
E = qm.bell.estimate(counts)
row('Lookup[BellEstimate[{{10, 40, 42, 9}, {38, 11, 12, 41}, {9, 44, 39, 10}, {12, 40, 41, 8}}], {"E", "sigma_E", "S", "sigma_S"}]', vals(E, "E", "sigma_E", "S", "sigma_S"))
slits = qm.eraser.slits(3, 0.8, 0.5, 2)
row('EraserSlits[d, b, l, z]["total", x]', slits.total(0.3), d="3", b="4/5", l="1/2", z="2", x="3/10")
row('EraserSlits[d, b, l, z]["fringe"]', slits.fringe, d="3", b="4/5", l="1/2", z="2")
row('EraserVisibility[q, c]', qm.eraser.visibility(0.4, 0.8), q="2/5", c="4/5")
row('EraserDistinguishability[q]', qm.eraser.distinguishability(0.4), q="2/5")

# -- pairs of particles --
rects = [[-0.8, -0.2, -1.1, 0.9], [0.1, 1, -0.3, 0.4]]
for name in ("entangled", "classical", "thermal"):
    pair = getattr(qm.ghost, name)(0.4, 0.8)
    made = f"Ghost{name.capitalize()}[2/5, 4/5]"
    row(f'{made}["product"]', pair.product)
    for plane in ("position", "momentum"):
        row(f'{made}["beam", "{plane}", {{-1/2, 1/4}}, {{0, 1/3, 1}}]', pair.beam(plane, [-0.5, 0.25], [0, 1 / 3, 1]))
        row(f'{made}["click", "{plane}", {{{{-4/5, -1/5, -11/10, 9/10}}, {{1/10, 1, -3/10, 2/5}}}}]', pair.click(plane, rects))
        row(f'{made}["image", "{plane}", {{{{-4/5, -1/5, -11/10, 9/10}}, {{1/10, 1, -3/10, 2/5}}}}, {{-1/2, 1/4}}, {{0, 1/3, 1}}]',
            pair.image(plane, rects, [-0.5, 0.25], [0, 1 / 3, 1]))
        row(f'{{#["weight"], #["var"], #["cov"]}} & /@ {made}["parts", "{plane}"]', [[p["weight"], p["var"], p["cov"]] for p in pair.parts(plane)])
row('HomVisibility[v, r]', qm.hom.visibility(0.8, 0.3), v="4/5", r="3/10")
row('Lookup[HomProbabilities[v, r, "fermions"], {"coincidence", "first", "second"}]', vals(qm.hom.probabilities(0.8, 0.3, "fermions"), "coincidence", "first", "second"),
    v="4/5", r="3/10")
row('HbtLength[s, t, m, h]', qm.hbt.length(0.4, 3, 0.7, 1.3), s="2/5", t="3", m="7/10", h="13/10")
row('HbtFilling[n, l, 3]', qm.hbt.filling(0.2, 0.9, 3), n="1/5", l="9/10")
row('SpinTwisted[5, q]', qm.spin.twisted(5, 0.3), q="3/10")
row('TeleportFix[{x, y, z}, 2]', qm.teleport.fix((0.1, 0.2, 0.3), 2), x="1/10", y="1/5", z="3/10")
row('TeleportFidelity[q]', qm.teleport.fidelity(0.7), q="7/10")

# -- paths --
free, bent = qm.paths.free(0.8, 0.7, 1.3), qm.paths.kinked(0.8, 1.7, 0.7, 1.3)
row('PathsFree[t, m, h]["action", a, b]', free.action(0.3, -0.9), t="4/5", m="7/10", h="13/10", a="3/10", b="-9/10")
kink = dict(t="4/5", u="17/10", m="7/10", h="13/10")
ends = dict(a="3/10", b="-9/10")
row('PathsKinked[t, u, m, h]["straight", a, b]', bent.straight(0.3, -0.9), **kink, **ends)
row('PathsKinked[t, u, m, h]["action", a, y, b]', bent.action(0.3, 0.5, -0.9), **kink, **ends, y="1/2")
row('PathsKinked[t, u, m, h]["arrow", a, y, b]', bent.arrow(0.3, 0.5, -0.9), **kink, **ends, y="1/2")
row('PathsKinked[t, u, m, h]["zone"]', bent.zone, **kink)
row('PathsAction[{a, 0, b, 1}, t, m, {1, 2, 0, 1}]', qm.paths.action([0.3, 0, -0.9, 1], 0.8, 0.7, [1, 2, 0, 1]), t="4/5", m="7/10", **ends)

# -- the lattice --
L = qm.lattice.optical(7, 1.2, 0.7, 1.3)
X = qm.Grid.periodic(128, 24)
made = 'LatticeOptical[7, 6/5, 7/10, 13/10]'
row('{#["recoil"], #["width"], #["gap"], #["potential", 1/3], #["velocity", {1/2, 4}, 1], #["bloch_period", -2], #["swing", -2], #["zener", -2]} &[' + made + ']',
    [L.recoil, L.width, L.gap, L.potential(1 / 3), L.velocity(np.array([0.5, 4]), 1), L.bloch_period(-2), L.swing(-2), L.zener(-2)], 1e-9)
cloud = L.packet(X, 1, 3, 0.4, 1)
row('With[{l = ' + made + ', g = GridPeriodic[128, 24]}, {l["packet", g, 1, 3, 2/5, 1], l["populations", Exp[-g["x"]^2 + 3 I g["x"]], g, 4]}]',
    [cloud, L.populations(np.exp(-X.x**2 + 3j * X.x), X, 4)], 1e-9)

# -- searching, factoring, gates --
row('{#["angle"], #["best"]} &[GroverSearch[100, 3]]', [qm.grover.search(100, 3).angle, qm.grover.search(100, 3).best])
row('{ShorPower[7, 13, 15], ShorOrder[7, 15], ShorQubits[21], ShorConvergents[853, 11, 21], ShorPeriod[853, 11, 2, 21], ShorFactors[2, 6, 21]}',
    [qm.shor.power(7, 13, 15), qm.shor.order(7, 15), qm.shor.qubits(21), qm.shor.convergents(853, 11, 21), qm.shor.period(853, 11, 2, 21), qm.shor.factors(2, 6, 21)])
R = qm.shor.register(6, 6)
row('With[{r = ShorRegister[6, 6]}, {r["size"], r["teeth", 0], r["teeth", 5], r["probabilities"]}]', [R.size, R.teeth(0), R.teeth(5), R.probabilities()])
gate = qm.ions.gate(0.3, 1.1, 0.4, 0.05)
ion = dict(g="3/10", d="11/10", n="2/5", q="1/20", t="7/5")
for name in ("displacement", "phase", "blur", "fidelity"):
    row(f'IonsGate[g, d, n, q]["{name}", t]', getattr(gate, name)(1.4), **ion)
row('Lookup[IonsGate[g, d, n, q]["populations", t], {"both0", "odd", "both1"}]', vals(gate.populations(1.4), "both0", "odd", "both1"), **ion)
row('{IonsGate[g, d]["radius"], IonsGate[g, d]["loop_time"]}', [gate.radius, gate.loop_time], g="3/10", d="11/10")
row('Lookup[IonsDesign[g, 3], {"detuning", "time"}]', vals(qm.ions.design(0.3, 3), "detuning", "time"), g="3/10")

# -- Zeno, the condensate, Bragg pulses --
z = qm.zeno.decay(1.3, 4, 0.7)
decay = dict(r="13/10", w="4", d="7/10")
row('ZenoDecay[r, w, d]["amplitude", t]', z.amplitude(0.9), **decay, t="9/10")
row('ZenoDecay[r, w, d]["survival", t]', z.survival(0.9), **decay, t="9/10")
row('ZenoDecay[r, w, d]["watched_rate", t]', z.watched_rate(0.3), **decay, t="3/10")
row('{ZenoDecay[r, w, d]["golden"], ZenoDecay[r, w, d]["zeno_time"]}', [z.golden, z.zeno_time], **decay)
T = qm.condensate.trap(5000, 0.4, 1.1, 0.004, 0.9, 1.2)
trap = dict(n="5000", u="2/5", v="11/10", s="1/250", m="9/10", h="6/5")
row('CondensateTrap[n, u, v, s, m, h]["chemical", c]', T.chemical(0.6), **trap, c="3/5")
row('{#["omega"], #["length"], #["kTc"], #["eta"]} &[CondensateTrap[n, u, v, s, m, h]]', [T.omega, T.length, T.kTc, T.eta], **trap)
row('CondensateTrap[n, u, v, s, m, h]["cloud", t, f]', T.cloud(0.7, 1.5), **trap, t="7/10", f="3/2")
row('CondensateTrap[5000, 2/5, 11/10, 1/250, 9/10, 6/5]["core", 7/10, 3/2]', T.core(0.7, 1.5), 1e-8)
row('CondensateTrap[5000, 2/5, 11/10]["fugacity", 7/5]', T.fugacity(1.4), 1e-10)
F = qm.fermi.trap(5000, 0.4, 1.1, 0.9, 1.2)
sea = dict(n="5000", u="2/5", v="11/10", m="9/10", h="6/5")
row('Join[{#["omega"], #["EF"]}, #["edge", f]] &[FermiTrap[n, u, v, m, h]]', [F.omega, F.EF, F.edge(1.5)], **sea, f="3/2")
row('FermiTrap[5000, 2/5, 11/10, 9/10, 6/5]["column", {-1, 0, 2}, {1/2}, 3/10, 3/2]', F.column([-1, 0, 2], [0.5], 0.3, 1.5), 1e-10)
row('FermiTrap[5000, 2/5, 11/10, 9/10, 6/5]["occupation", {1, 20, 40}, 1/20]', F.occupation(np.array([1, 20, 40]), 0.05), 1e-9)
row('FermiIntegral[3, {a, b}]', qm.fermi.integral(3, np.array([-0.5, 4])), a="-1/2", b="4")
B = qm.bragg.pulse(2, 9, 0.4, "sine")
seen = B.trace([-0.1, 0, 0.15], 0.2)["rows"]
row('With[{b = BraggPulse[2, 9, 2/5, "sine"]}, {b["envelope", {0, 1/10, 1}], b["area"], b["start"], b["end"], b["transfer", 1/5], b["trace", {-1/10, 0, 3/20}, 1/5]["rows"]}]',
    [[B.envelope(0), B.envelope(0.1), B.envelope(1)], B.area, B.start, B.end, B.transfer(0.2), seen], 1e-9)
tones = '{{7/10, 13/10, 2/5}, {-3/10, -2, 1}}'
for shape in ("sinc", "reburp"):
    B = qm.bragg.pulse(1, 6, 0.4, shape, zeros=2.3, tones=[(0.7, 1.3, 0.4), (-0.3, -2, 1)])
    row(f'With[{{b = BraggPulse[1, 6, 2/5, "{shape}", 1/20, 23/10, {tones}]}}, {{b["envelope", {{0, 1/10, 1}}], b["drive", {{0, 1/10, 1}}], b["area"], b["start"], b["transfer", 1/5]}}]',
        [B.envelope(np.array([0, 0.1, 1])), B.drive(np.array([0, 0.1, 1])), B.area, B.start, B.transfer(0.2)], 1e-9)
row('BraggPulse[1, r, w, "sinc", 1/20, n, {{s, d, f}}]["drive", t]', qm.bragg.pulse(1, 6, 0.4, "sinc", zeros=2.3, tones=[(0.7, 1.3, 0.4)]).drive(0.1),
    r="6", w="2/5", n="23/10", s="7/10", d="13/10", f="2/5", t="1/10")
row('BraggEffectiveRabi[3, r]', qm.bragg.effective_rabi(3, 0.7), r="7/10")
row('BraggTwoLevel[2, r, t, d]', qm.bragg.two_level(2, 0.7, 5, 0.01), r="7/10", t="5", d="1/100")

# -- small systems; parts and jumps count from 1 in the paclet --
drive, lose, warm = np.array([[0.3, 0.5 - 0.2j], [0.5 + 0.2j, -0.3]]), np.array([[0, 1.0], [0, 0]]), np.array([[0, 0], [0.6, 0]])
H2, up = '{{d/2, 1/2 - I/5}, {1/2 + I/5, -d/2}}', '{{0, 1}, {0, 0}}'
row('Lookup[MatrixEigh[{{3/10, 1/2 - I/5}, {1/2 + I/5, -3/10}}], {"values", "vectors"}]', vals(qm.matrix.eigh(drive), "values", "vectors"))
row(f'MatrixEvolve[{H2}, {{a, I}}, t, h]', qm.matrix.evolve(drive, [0.6, 1j], 1.4, 1.3), d="3/5", a="3/5", t="7/5", h="13/10")
row(f'MatrixKron[{H2}, {{{{0, x}}, {{y, 0}}}}]', qm.matrix.kron(drive, [[0, 2], [0.5, 0]]), d="3/5", x="2", y="1/2")
six, spelt = np.array([1, 2, 3j, 1, 0, 0.5]), '{1, x, 3 I, 1, 0, 1/2}'
row(f'DensityPure[{spelt}]', qm.density.pure(six), x="2")
row(f'{{DensityReduce[{spelt}, {{2, 3}}, 2], DensityPartialTrace[DensityPure[{spelt}], {{2, 3}}, {{1}}], DensityPartialTrace[DensityPure[{spelt}], {{2, 3}}, {{2, 1}}]}}',
    [qm.density.reduce(six, [2, 3], 1), qm.density.partial_trace(qm.density.pure(six), [2, 3], [0]), qm.density.partial_trace(qm.density.pure(six), [2, 3], [1, 0])], x="2")
row(f'{{DensityExpect[{{1, x}}, {{{{0, 1}}, {{I, 2}}}}], DensityExpect[{{{{1, x}}, {{x, 3}}}}, {{{{0, 1}}, {{I, 2}}}}]}}',
    [qm.density.expect([1, 2], [[0, 1], [1j, 2]]), qm.density.expect([[1, 2], [2, 3]], [[0, 1], [1j, 2]])], x="2")
row('{DensityPurity[{{3, x}, {x, 1}}], DensityEntropy[{{3, x}, {x, 1}}, 3], DensityConcurrence[{1, x, 0, 3}]}',
    [qm.density.purity([[3, 0.5], [0.5, 1]]), qm.density.entropy([[3, 0.5], [0.5, 1]], 3), qm.density.concurrence([1, 0.5, 0, 3])], x="1/2")
row(f'LindbladEvolve[{{{{0, 0}}, {{0, 0}}}}, {{Sqrt[g] {up}}}, {{1, 1}}/Sqrt[2], {{0, t}}]', qm.lindblad.evolve(np.zeros((2, 2)), [math.sqrt(0.7) * lose], np.array([1, 1]) / math.sqrt(2), [0, 0.9]),
    g="7/10", t="9/10")
made = '{{3/10, 1/2 - I/5}, {1/2 + I/5, -3/10}}, {{{0, 1}, {0, 0}}, {{0, 0}, {3/5, 0}}}'
row(f'{{LindbladEvolve[{made}, {{{{1, 0}}, {{0, 0}}}}, {{1/2, 2}}, 13/10], LindbladSteady[{made}, 13/10]}}',
    [qm.lindblad.evolve(drive, [lose, warm], np.diag([1, 0]), [0.5, 2], 1.3), qm.lindblad.steady(drive, [lose, warm], 1.3)])
row(f'LindbladSteady[{{{{d, w}}, {{w, -d}}}}/2, {{{up}}}]', qm.lindblad.steady([[0.3, 0.5], [0.5, -0.3]], [lose]), d="3/5", w="1")
row(f'LindbladStepper[{made}, 1/10]["step", {{1, 0}}, 7]', qm.lindblad.stepper(drive, [lose, warm], 0.1).step([1, 0], 7))
draws = [0.62, 0.2, 0.35, 0.93, 0.81, 0.71, 0.5]
run = qm.lindblad.trajectory(drive, [lose, warm], [0.6, 0.8j], [0.5, 4], iter(draws + 9 * [0.0]).__next__, 1.3)
row(f'Module[{{k = 0, draws = {{31/50, 1/5, 7/20, 93/100, 81/100, 71/100, 1/2}}, run}}, run = LindbladTrajectory[{made}, {{3/5, 4 I/5}}, {{1/2, 4}}, (k++; If[k > 7, 0, draws[[k]]]) &, 13/10]; '
    '{run["states"], {#["t"], #["jump"]} & /@ run["clicks"]}]', [run["states"], [[c["t"], c["jump"] + 1] for c in run["clicks"]]], 1e-10)
watch = qm.lindblad.monitor(drive, [lose, warm], 0.1, [0.6, 1], [[[0, 1], [1, 0]]], 1.3)
seen = watch.step([1, 2j], [0.4, -1.1], [0.7])
row(f'With[{{m = LindbladMonitor[{made}, 1/10, {{3/5, 1}}, {{{{{{0, 1}}, {{1, 0}}}}}}, 13/10]}}, {{Lookup[m["step", {{1, 2 I}}, {{2/5, -11/10}}, 7/10], {{"state", "record"}}], m["follow", {{1, 2 I}}, {{1/2, -1}}]}}]',
    [*vals(seen, "state", "record"), watch.follow([1, 2j], [0.5, -1])])
atom = qm.feedback.oscillator(0.3, 0.6, 0.05, 1.3, 0.7, 1.4)
hold, at, keys = atom.control(1.1), atom.thermal(2), ("x", "p", "xx", "pp", "xp")
after = atom.stepper(0.2).step(at, 0.4, 0.5)
row('With[{o = FeedbackOscillator[k, e, h, 13/10, 7/10, 7/5], xs = {"x", "p", "xx", "pp", "xp"}}, {Lookup[o["variances"], xs[[3 ;;]]], o["purity"], o["floor"], o["energy", o["thermal", 2]], '
    'o["control", 11/10]["stiffness"], o["control", 11/10]["energy"], Lookup[o["control", 11/10]["spread"], xs[[3 ;;]]], o["control", 11/10]["force", <|"x" -> 1, "p" -> 2|>], '
    'With[{a = o["stepper", 1/5]["step", o["thermal", 2], 2/5, 1/2]}, {Lookup[a["state"], xs], a["record"]}], Lookup[o["stepper", 1/5]["follow", o["thermal", 2], 3/10], xs]}]',
    [vals(atom.variances, *keys[2:]), atom.purity, atom.floor, atom.energy(at), hold.stiffness, hold.energy, vals(hold.spread, *keys[2:]), hold.force({"x": 1, "p": 2}),
     vals(after["state"], *keys), after["record"], vals(atom.stepper(0.2).follow(at, 0.3), *keys)], k="3/10", e="3/5", h="1/20")
near = qm.fluid.flat(0.05, 1.9, 0.7, 1.3)
row('Values[FluidFlat[a, w, m, h]]', vals(near, "thickness", "strength", "g"), a="1/20", w="19/10", m="7/10", h="13/10")
seen = [{"x": 0, "y": 0, "sign": 1}, {"x": 1, "y": 0.5, "sign": 1}, {"x": 3, "y": 0, "sign": -1}]
row('{FluidLikeness[{<|"x" -> 0, "y" -> 0, "sign" -> 1|>, <|"x" -> 1, "y" -> 1/2, "sign" -> 1|>, <|"x" -> 3, "y" -> 0, "sign" -> -1|>}], FluidLikeness[{}]}', [qm.fluid.likeness(seen), qm.fluid.likeness([])])
fluid, around, wall = qm.fluid.gas(G, 0.9, 0.8, 0.7, 1.3), {"x": 0.7, "y": -0.4, "sign": -1}, qm.fluid.box(G, 5, 2, 0.7)
gas = grids % ('With[{a = FluidGas[g, 9/10, 4/5, 7/10, 13/10], v = <|"x" -> 7/10, "y" -> -2/5, "sign" -> -1|>, w = FluidBox[g, 5, 2, 7/10], q = f + 1/2}, %s]')
bulk = flat + 0.5
row(gas % '{w, a["mu"], a["healing"], a["speed"], a["longest_step"], a["frequency", {0, 3/2}], a["fastest_fading", {0, 3/2, 40}, 1/5], a["energy", q], a["energy", q, w]}',
    [wall, fluid.mu, fluid.healing, fluid.speed, fluid.longest_step, fluid.frequency([0, 1.5]), fluid.fastest_fading([0, 1.5, 40], 0.2), fluid.energy(bulk), fluid.energy(bulk, wall)])
row(gas % 'Values[a["spectra_at", q, {1/2, 9}, w]]', vals(fluid.spectra_at(bulk, [0.5, 9], wall), "k", "vortical", "sound", "pressure", "squeezed"))
row(gas % '{Values[a["spectra", q]], Values[a["flux", q, {1/2, 1}, w, -w^2]], Values[a["vortices", a["imprint", q, {v}, 5]]], a["imprint", q, {v}, 5], a["settle", q, w, 1/2]}',
    [*vals(fluid.spectra(bulk), "k", "vortical", "sound", "pressure", "squeezed"), *vals(fluid.flux(bulk, [0.5, 1], wall, -wall**2), "held", "up", "pressure", "beams", "loop"),
     *[v for one in fluid.vortices(fluid.imprint(bulk, [around], 5)) for v in vals(one, "x", "y", "sign")], fluid.imprint(bulk, [around], 5), fluid.settle(bulk, wall, 0.5)])
watch = fluid.loop(lambda k: 0.3 * math.exp(-k), 0.2, 0.4, 1)
row(gas % 'Module[{l = a["loop", 3/10 Exp[-#] &, 1/5, 2/5, 1], none, first, now}, {none, l} = l["look", w]; {first, l} = l["look", w^2]; {now, l} = l["look", w]; {l["time"], l["most"], l["delay"], none, first, now}]',
    [watch.time, watch.most, watch.delay, watch.look(wall), watch.look(wall**2), watch.look(wall)])
row(grids % 'Evolve2DSplitStep[g, 0 Abs[f], 1/50, 7/10, 13/10, "g" -> 3/5]["potential", Outer[Plus, g["x"]^2, g["y"]^2]]["step", f, 5]', qm.evolve2d.split_step(G, 0 * hill, 0.02, 0.7, 1.3, g=0.6).potential(hill).step(flat, 5))
row('{ConventionsConvert[v, "measurement", "double_commutator", "noise"], ConventionsConvert[v, "measurement", "record", "jump"]}',
    [qm.conventions.convert(0.7, "measurement", "double_commutator", "noise"), qm.conventions.convert(0.7, "measurement", "record", "jump")], v="7/10")
row('{FockLower[4], FockModes[{2, 3}], FockFermions[3]}', [qm.fock.lower(4), *qm.fock.modes([2, 3]), *qm.fock.fermions(3)])
row('{FockPoisson[m, 3], FockPoisson[m, {0, 5}]}', [qm.fock.poisson(1.7, 3), qm.fock.poisson(1.7, [0, 5])], m="17/10")
light = qm.fock.coherent(0.9 - 0.4j, 5)
row('Lookup[FockCoherent[a - 2 I/5, 5], {"psi", "lost"}]', vals(light, "psi", "lost"), a="9/10")
beam = qm.fock.beam_splitter([0.5, 1j, 0, 0, 0.3, 0.7], [2, 3], 0.6, 0.7)
row('Lookup[FockBeamSplitter[{1/2, I, 0, 0, 3/10, 7/10}, {2, 3}, t, f], {"psi", "lost"}]', vals(beam, "psi", "lost"), t="3/5", f="7/10")
atom = qm.cavity.jaynes_cummings(0.7, 0.9, 1.3)
row('{CavityJaynesCummings[g, d, h]["rabi", 3], CavityJaynesCummings[g, d, h]["levels", 3], CavityJaynesCummings[g, d, h]["excited", {1/2, 0, I, 1}, t]}',
    [atom.rabi(3), atom.levels(3), atom.excited([0.5, 0, 1j, 1], 1.1)], g="7/10", d="9/10", h="13/10", t="11/10")
row('{CoolingTrap[d, s, 3/10, 9]["rates", {1, -2, 1/2}, {3/10, 1/10, -2/5}], CoolingTrap[d, s, 3/10, 9]["force", {1, -2, 1/2}, {3/10, 1/10, -2/5}], Lookup[CoolingColdest[s, 2], {"detuning", "kT"}]}',
    [(slow := qm.cooling.trap(-1.2, 0.7, 0.3, 9)).rates([1, -2, 0.5], [0.3, 0.1, -0.4]), slow.force([1, -2, 0.5], [0.3, 0.1, -0.4]), vals(qm.cooling.coldest(0.7, 2), "detuning", "kT")], d="-6/5", s="7/10")

trap, weights = qm.Grid.periodic(16, 8), '{0, 1/2, 1/5, -1, 1/4, 0, 0, 3/10, 1, 0, 2, 1/10, 0, -1/2, 0, 1}'
V = np.array([0, 0.5, 0.2, -1, 0.25, 0, 0, 0.3, 1, 0, 2, 0.1, 0, -0.5, 0, 1])
ground = qm.solve1d.condensate(V, trap, 3, 0.7, 1.3)
row(f'Lookup[Solve1DCondensate[{weights}, GridPeriodic[16, 8], 3, 7/10, 13/10], {{"psi", "mu", "energy", "kinetic", "potential", "interaction"}}]', vals(ground, "psi", "mu", "energy", "kinetic", "potential", "interaction"), 1e-9)
fades = qm.evolve1d.absorbing_mask(trap, 2)
row(f'Evolve1DCoupled[GridPeriodic[16, 8], {{{{{weights}, 1/2 + I/5}}, {{1/2 - I/5, -1}}}}, 1/10, 2, 7/10, 13/10, Evolve1DAbsorbingMask[GridPeriodic[16, 8], 2]]["step", {{{weights}, I Reverse[{weights}]}}, 5]',
    qm.evolve1d.coupled(trap, [[V, 0.5 + 0.2j], [0.5 - 0.2j, -1]], 0.1, 2, 0.7, 1.3, fades).step([V, 1j * V[::-1]], 5))
row('Lookup[SpinMatrices[3/2], {"x", "y", "z"}]', vals(qm.spin.matrices(1.5), "x", "y", "z"))
swing = lambda t: np.array([[0.3, 0.2 - 0.5j * t], [0.2 + 0.5j * t, -t * t]])
row('LevelsEvolve[{{3/10, 1/5 - I #/2}, {1/5 + I #/2, -#^2}} &, {3/5, 4 I/5}, {0, 1/2, 2}, 13/10, "start" -> -1, "step" -> 1/20]', qm.levels.evolve(swing, [0.6, 0.8j], [0, 0.5, 2], 1.3, -1, 0.05), 1e-9)
kept = qm.levels.follow(swing, [-1, 0, 2])
row('Lookup[LevelsFollow[{{3/10, 1/5 - I #/2}, {1/5 + I #/2, -#^2}} &, {-1, 0, 2}], {"values", "vectors"}]', vals(kept, "values", "vectors"))
H0, push = np.diag([0, 1, 1.25, 3]), np.array([[0.5, 0.25, 0, 1j], [0.25, -1, 0.5, 0], [0, 0.5, 0, 0.75], [-1j, 0, 0.75, 1]])
exact = "DiagonalMatrix[{0, 1, 5/4, 3}], {{1/2, 1/4, 0, I}, {1/4, -1, 1/2, 0}, {0, 1/2, 0, 3/4}, {-I, 0, 3/4, 1}}"
near = qm.perturb.expand(H0, push, 1, 5, 0.3)
row(f'With[{{s = PerturbExpand[{exact}, 2, 5, 3/10]}}, {{s["levels"] - 1, s["order"], s["energies"], s["h"], s["states"], s["at", 1/10]["values"], s["at", 1/10, 2]["vectors"]}}]',
    [near.levels, near.order, near.energies, near.h, near.states, near.at(0.1)["values"], near.at(0.1, 2)["vectors"]])
shares = qm.perturb.mixing(H0, push, 1)
row(f'With[{{m = PerturbMixing[{exact}, 2]}}, {{m["levels"] - 1, m["amplitudes"], m["parts"]}}]', vals(shares, "levels", "amplitudes", "parts"))
far = qm.perturb.expand(H0, push, 0, 24).energies
row(f'Lookup[PerturbRadius[PerturbExpand[N[{{{exact}}}[[1]]], N[{{{exact}}}[[2]]], 1, 24]["energies"]], {{"radius", "angle", "error"}}]', vals(qm.perturb.radius(far), "radius", "angle", "error"), 1e-6)
chain = qm.hubbard.chain(2, 3, 0.7, 1.9, True, 1.3)
state = [0.5, 0, 1j, 1, 0.2, 0]
row('HubbardChain[2, 3, 7/10, 19/10, True, 13/10]["states"]', chain.states)
row('Lookup[HubbardChain[2, 3, 7/10, 19/10, True, 13/10]["ground"], {"energy", "psi"}]', vals(chain.ground(), "energy", "psi"))
row('HubbardChain[2, 3, 7/10, 19/10, True, 13/10]["evolve", {1/2, 0, I, 1, 1/5, 0}, {0, 2}]', chain.evolve(state, [0, 2]))
row('With[{chain = HubbardChain[2, 3], psi = {a, 0, I, 1, 1/5, 0}}, {chain["numbers", psi], chain["variance", psi], chain["coherence", psi], chain["momentum", psi, {0, k}]}]',
    [f(state) for f in (chain.numbers, chain.variance, chain.coherence)] + [chain.momentum(state, [0, 0.4])], a="1/2", k="2/5")
row('{HubbardLobe[u], HubbardLobe[{0, 6/5, 3}, 2]}', [qm.hubbard.lobe(0.3), qm.hubbard.lobe([0, 1.2, 3], 2)], u="3/10")

# -- what goes around a formula: units, errors and conventions --
c, u = qm.conventions, qm.units
row('ConventionsConvert[v, "decay", "half_life", "linewidth"]', c.convert(0.7, "decay", "half_life", "linewidth"), v="7/10")
row('ConventionsConvert[{v, 2}, "gaussian_width", "exponent", "fwhm"]', c.convert([0.7, 2], "gaussian_width", "exponent", "fwhm"), v="7/10")
F, own = c.fourier("momentum", 1, 1.3), c.fourier(factor=0.5, scale=3)
row('With[{f = ConventionsFourier["momentum", 1, h]}, {f["factor"], f["scale"], f["inverse"], f["weight"], Values[f["from_core", k, z]], Values[f["to_core", {k, 2}, {z, I}]]}]',
    [F.factor, F.scale, F.inverse, F.weight, *F.from_core(0.4, 2 + 1j).values(), *F.to_core([0.4, 2], [2 + 1j, 1j]).values()], h="13/10", k="2/5", z="2 + I")
row('With[{f = ConventionsFourier["factor" -> 1/2, "scale" -> 3]}, {f["factor"], f["scale"], f["inverse"], f["weight"]}]', [own.factor, own.scale, own.inverse, own.weight])
W = c.infinite_well(1.6, "half_width", 0.7, 1.3)
made = 'ConventionsInfiniteWell[s, "half_width", 7/10, 13/10]'
row(f'{{{made}["k", 3], {made}["energy", 3], {made}["mean_x", 3], {made}["sigma_x", 3], {made}["sigma_p", 3], {made}["x_matrix", 2, 3], {made}["x_matrix", 2, 2]}}',
    [W.k(3), W.energy(3), W.mean_x(3), W.sigma_x(3), W.sigma_p(3), W.x_matrix(2, 3), W.x_matrix(2, 2)], s="8/5")
row(f'{{{made}["psi", 2, {{-2, x, 1/2}}], {made}["left"], {made}["right"], {made}["shift"], {made}["lift"], {made}["core"]["energy", 1]}}',
    [W.psi(2, [-2, 0.3, 0.5]), W.left, W.right, W.shift, W.lift, W.core.energy(1)], s="8/5", x="3/10")
W = c.finite_well(20.0, 1.2, "from_zero", "bottom", 0.7, 1.3)
row('With[{w = ConventionsFiniteWell[20, 6/5, "from_zero", "bottom", 7/10, 13/10]}, {w["energy", 2], w["psi", 2, {-1/2, 3/10, 2}], w["left"], w["right"], w["shift"], w["lift"], w["count"], w["core"]["energy", 1]}]',
    [W.energy(2), W.psi(2, [-0.5, 0.3, 2]), W.left, W.right, W.shift, W.lift, W.count, W.core.energy(1)])
for name, made in (("ATOMIC", "UnitsAtomic"), ("LAB_ATOM", "UnitsLabAtom")):
    row(f'{made} /@ {{"hbar", "h", "c", "m_e", "k_B", "m_u", "scale"}}', [getattr(getattr(u, name), f) for f in ("hbar", "h", "c", "m_e", "k_B", "m_u", "scale")])
for system, made in ((u.relativistic("keV"), 'UnitsRelativistic["keV"]'), (u.scaled(3, 0.7, u.ATOMIC), 'UnitsScaled[3, 7/10, UnitsAtomic]'), (u.recoil(3, 0.7), 'UnitsRecoil[3, 7/10]')):
    row(f'{made} /@ {{"hbar", "h", "c", "m_e", "k_B", "m_u"}}', [getattr(system, f) for f in ("hbar", "h", "c", "m_e", "k_B", "m_u")])
row('UnitsConvert[{v, 2}, "energy", UnitsRelativistic["MeV"], "h kHz"]', u.convert([0.7, 2], "energy", u.relativistic("MeV"), "h kHz"), v="7/10")
row('UncertaintyCovariance[{1/10, 1/5}, {{1, 1/2}, {1/2, 1}}]', qm.uncertainty.covariance([0.1, 0.2], [[1, 0.5], [0.5, 1]]).ravel())
got = qm.uncertainty.propagate(lambda x, y: [x * y, x + y], [3, 2], qm.uncertainty.covariance([0.1, 0.2], [[1, 0.5], [0.5, 1]]))
row('Values[KeyDrop[UncertaintyPropagate[{#1 #2, #1 + #2} &, {3, 2}, {{1/100, 1/100}, {1/100, 1/25}}], {"method", "linear"}]]', [v for k, v in got.items() if k not in ("method", "linear")], 1e-10)

# -- a free field --
f, g = qm.field.scalar(0.7, 1.2, 0.9), qm.Grid.periodic(5, 4, 0.3)
made = dict(m="7/10", c="6/5", h="9/10")
row('With[{f = FieldScalar[m, c, h]}, {f["gap"], f["frequency", {-2, 1/2}], f["velocity", {-2, 1/2}]}]', [f.gap, f.frequency([-2, 0.5]), f.velocity([-2, 0.5])], **made)
row('Module[{f = FieldScalar[7/10, 6/5, 9/10], g = GridPeriodic[5, 4, 3/10], v = {1, -2, 1/2, 3, 0}}, {Values[f["evolve", v, Reverse[v], g, 2]], f["energy", v, Reverse[v], g], f["quanta", v, Reverse[v], g], Values[f["ripple", v + I, g]], '
    'Values[f["particle", v + I, g, 3]], f["correlation", g], f["zero_point", g], f["sample", v, g]}]',
    [*f.evolve(v := np.array([1, -2, 0.5, 3, 0]), v[::-1], g, 2).values(), f.energy(v, v[::-1], g), f.quanta(v, v[::-1], g), *f.ripple(v + 1j, g).values(),
     *f.particle(v + 1j, g, 3).values(), f.correlation(g), f.zero_point(g), f.sample(v, g)])
row('{FieldScalar[]["velocity", {0, 3}], FieldScalar[0, 2]["evolve", {1, 1}, {1/2, 1/2}, GridPeriodic[2, 1], 3]["phi"]}', [0, 1, 2.5, 2.5])

path = pathlib.Path(__file__).with_name("python.json")
if "--check" in sys.argv:
    kept = json.loads(path.read_text())
    ok = [(k["call"], k["with"], k["tol"]) for k in kept] == [(r["call"], r["with"], r["tol"]) for r in rows] and all(
        len(k["expected"]) == len(r["expected"]) and np.allclose(k["expected"], r["expected"], rtol=r["tol"], atol=r["tol"]) for k, r in zip(kept, rows))
    print(f"{len(rows)} calls that Python answers for the paclet's tests:", "as kept" if ok else "NOT as kept, so write python.json again")
    sys.exit(not ok)
path.write_text("[\n" + ",\n".join(json.dumps(r) for r in rows) + "\n]\n")
print(len(rows), "calls,", sum(len(r["expected"]) for r in rows), "numbers")
