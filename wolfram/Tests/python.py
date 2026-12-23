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

path = pathlib.Path(__file__).with_name("python.json")
if "--check" in sys.argv:
    kept = json.loads(path.read_text())
    ok = [(k["call"], k["with"], k["tol"]) for k in kept] == [(r["call"], r["with"], r["tol"]) for r in rows] and all(
        len(k["expected"]) == len(r["expected"]) and np.allclose(k["expected"], r["expected"], rtol=r["tol"], atol=r["tol"]) for k, r in zip(kept, rows))
    print(f"{len(rows)} calls that Python answers for the paclet's tests:", "as kept" if ok else "NOT as kept, so write python.json again")
    sys.exit(not ok)
path.write_text("[\n" + ",\n".join(json.dumps(r) for r in rows) + "\n]\n")
print(len(rows), "calls,", sum(len(r["expected"]) for r in rows), "numbers")
