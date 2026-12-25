// Standard Model Feynman diagrams: quantum numbers, conservation at every vertex, and the QFT amplitudes against closed forms.
//
//     node tests/js/demos/standard-model.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import demo, { Model } from "../../../demos/standard-model.js";
import {
  ALPHA, MH, MZ, PARTICLES, SW2, VERTICES, VEV, Ahalf, AhalfFromIntegral, Aone, betaOf, checkVertex, dsigBhabha, dsigEW,
  dsigBhabhaQED, dsigMuMuQED, evaluate, ewG, gellMannNishijima, gammaHff, gammaHgg, integrate, mandelstam, particleOf, piHatReal, piUehling, rRatio, schwingerAe, chargeSum, MB_MH, thresholdOf, TO_PB,
  schwingerExact, sigmaEW, sigmaKleinNishina, sigmaMuMuQED, thomson,
} from "../../../demos/parts/qft.js";
import { channelOf, compatible, dropOn, inspect, legsOf, loopsOf, magnet, preset, reject, simple } from "../../../demos/parts/feynman-sandbox.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { Run } from "../../../demos/kit/run.js";

const { PI, abs, cos } = Math;
const near = (a, b, tol, words = "") => assert.ok(abs(a - b) <= tol, `${words} got ${a}, wanted ${b} ± ${tol}`);
const own = defaults(demo);
const tell = (more) => {
  const params = settle(demo, more);
  return demo.tell(new Model(params).frame(), params);
};

test("there are seventeen particles, and Gell-Mann–Nishijima holds for every fermion", () => {
  assert.equal(PARTICLES.length, 17);
  assert.deepEqual(PARTICLES.map((p) => p.id), ["u", "d", "e", "nue", "c", "s", "mu", "numu", "t", "b", "tau", "nutau", "gamma", "g", "W", "Z", "H"]);
  for (const p of PARTICLES.filter((it) => ["quark", "lepton", "neutrino"].includes(it.kind))) {
    assert.ok(gellMannNishijima(p), p.id);
    near(p.Q, p.T3 + p.YL / 2, 1e-12, p.id);
  }
  near(particleOf("e").mass, 0.00051099895, 1e-14);
  near(particleOf("W").mass, 80.3692, 1e-9);
  near(particleOf("Z").mass, 91.1880, 1e-9);
  near(particleOf("H").mass, 125.20, 1e-9);
  near(particleOf("t").mass, 172.57, 1e-9);
  near(SW2, 1 - (80.3692 / 91.1880) ** 2, 1e-12);
  near(VEV, 246.22, 0.02);
});

test("every listed vertex conserves Q, T3, B and L", () => {
  assert.equal(VERTICES.length, 19);
  for (const v of VERTICES) {
    const c = checkVertex(v.id, v.sample ?? "e");
    assert.ok(c.ok, `${v.id}: Q=${c.Q} T3=${c.T3} B=${c.B} L=${c.L}`);
  }
  for (const sample of ["e", "mu", "u", "d", "nue", "t", "b"]) {
    assert.ok(checkVertex("ffW", sample).ok, sample);
    assert.ok(checkVertex("ffZ", sample).ok, sample);
  }
});

test("e+e- to mu+mu- meets 4 pi alpha^2 / 3s away from the Z, and peaks on the pole", () => {
  const s = 20 ** 2;
  const analytic = ((4 * PI * ALPHA ** 2) / (3 * s)) * 0.3893793721e9;
  near(sigmaMuMuQED(s, 0), analytic, 1e-6 * analytic, "massless QED");
  near(sigmaEW(s, particleOf("mu")), analytic, 0.002 * analytic, "gamma/Z at 20 GeV is still QED");
  const pole = sigmaEW(MZ ** 2, particleOf("mu"));
  const side = sigmaEW(70 ** 2, particleOf("mu"));
  assert.ok(pole > 8 * side, `Z peak ${pole} pb against ${side} pb at 70 GeV`);
  assert.ok(pole > 1000 && pole < 3000, `pole cross section ${pole} pb`);
  const dsig = dsigEW(s, PI / 2, particleOf("mu"));
  const want = (ALPHA ** 2 / (4 * s)) * 0.3893793721e9;
  near(dsig, want, 0.002 * want, "dσ/dΩ at 90°");
  const num = 2 * PI * integrate((c) => dsigEW(s, Math.acos(c), particleOf("mu")), -1, 1, 64);
  near(num, sigmaEW(s, particleOf("mu")), 1e-6 * num, "Gauss-Legendre phase space");
});

test("Bhabha at 90 degrees is 2.25 alpha^2 / s, and Compton meets Thomson and Klein-Nishina", () => {
  const s = 20 ** 2;
  const want = (2.25 * ALPHA ** 2) / s * 0.3893793721e9;
  near(dsigBhabhaQED(s, PI / 2), want, 1e-8 * want);
  near(dsigBhabha(s, PI / 2), want, 0.03 * want, "Bhabha at 20 GeV is still close to QED");
  assert.ok(dsigBhabha(91.2 ** 2, PI / 2) > 100, "Bhabha at 90° on the Z pole includes Z exchange");
  const sFar = 150 ** 2;
  const theta = (150 * PI) / 180;
  const { t, u } = mandelstam(sFar, theta);
  const Gs = ewG(sFar, particleOf("e"), sFar, true);
  const Gt = ewG(sFar, particleOf("e"), t, false);
  const abs2 = (z) => z[0] ** 2 + z[1] ** 2;
  const like = (a, b) => abs2([a[0] / sFar + b[0] / t, a[1] / sFar + b[1] / t]);
  const unlike = (a, b) => (t * t * abs2(a)) / sFar ** 2 + (sFar * sFar * abs2(b)) / t ** 2;
  const bracket = u * u * (like(Gs.Gll, Gt.Gll) + like(Gs.Grr, Gt.Grr)) + unlike(Gs.Glr, Gt.Glr) + unlike(Gs.Grl, Gt.Grl);
  const wantEW = ((4 * PI * ALPHA) ** 2 * bracket) / (64 * PI * PI * sFar) * TO_PB;
  near(dsigBhabha(sFar, theta), wantEW, 1e-9 * wantEW, "γ/Z Bhabha helicity contraction at 150 GeV and 150°");
  near(dsigBhabha(sFar, theta), 0.35255, 0.0001, "independent value from the helicity sum");
  near(sigmaKleinNishina(1e-6), thomson(), 0.01 * thomson(), "Thomson limit");
  near(sigmaKleinNishina(0.01), evaluate({ process: "compton", energy: 0.01, angle: 90, scale: -1 }).numeric, 0.002 * sigmaKleinNishina(0.01));
});

test("the R-ratio counts open quarks, H to bb is tree-level, H to gamma gamma is the one-loop width", () => {
  const low = rRatio(2 ** 2, { qcd: false });
  near(low.rQED, 3 * ((2 / 3) ** 2 + (1 / 3) ** 2 + (1 / 3) ** 2), 0.05, "u,d,s");
  const mid = rRatio(20 ** 2, { qcd: false });
  assert.ok(mid.open.includes("c") && mid.open.includes("b") && !mid.open.includes("t"));
  near(gammaHff(MB_MH, { qcd: 1.24 }) * 1e3, 2.4, 0.15, "Hbb with m_b(m_H) and the QCD factor");
  near(rRatio(91.2 ** 2).R, 20.8, 0.02 * 20.8, "R on the Z pole");
  const below = rRatio((2 * particleOf("c").mass - 1e-4) ** 2).R;
  const above = rRatio((2 * particleOf("c").mass + 1e-4) ** 2).R;
  near(above, below, 0.02, "charm turns on continuously");
  const g = gammaHgg();
  near(g.width * 1e6, 9.23, 0.05, "keV");
  near(Ahalf(1e-8)[0], 4 / 3, 1e-5);
  near(Aone(1e-8)[0], -7, 1e-5);
  near(AhalfFromIntegral(g.tauT), g.A_t[0], 1e-6, "Feynman parameters vs analytic A_1/2");
  near(AhalfFromIntegral(0.05), Ahalf(0.05)[0], 1e-5);
});

test("Schwinger is alpha/2 pi, and vacuum polarisation meets the Uehling limit", () => {
  near(schwingerAe(), schwingerExact(), 1e-12);
  near(schwingerExact(), ALPHA / (2 * PI), 1e-15);
  const m = particleOf("e").mass;
  near(piHatReal(0, m), 0, 1e-14);
  const q2 = -0.01 * m * m;
  near(piHatReal(q2, m), piUehling(q2, m), 0.02 * abs(piUehling(q2, m)));
  const vac = evaluate({ process: "vacuum", energy: 91.2, angle: 90, scale: -1 });
  near(vac.numeric, vac.analytic, 1e-10);
});

test("the lab is deterministic, and every view says something sound", () => {
  const a = new Run(demo, {}, { seed: 3 });
  const b = new Run(demo, {}, { seed: 3 });
  a.seek(0.4);
  b.seek(0.1);
  b.seek(0.4);
  assert.deepEqual(a.readings, b.readings);
  for (const view of ["particles", "vertices", "processes", "sandbox"]) {
    const said = tell({ view, process: "mumu", energy: 91.2 });
    for (const text of [said.story, said.key, ...said.figure, ...said.rows.flat()]) {
      assert.equal(typeof text, "string");
      assert.doesNotMatch(text, /NaN|undefined|Infinity/);
    }
  }
  const z = tell({ view: "processes", process: "mumu", energy: MZ });
  assert.match(z.figure[1], /pb/);
  const h = tell({ view: "processes", process: "hgg" });
  assert.match(h.figure[1], /H → γγ/);
  const had = evaluate({ process: "hadrons", energy: 91.2, angle: 90, scale: -1 });
  near(had.curveS[40][1], had.R, 0.15, "hadron chart is R(√s)");
  assert.ok(had.R > 20 && had.R < 22, "Z-pole R includes the Z");
  assert.ok(had.rPhoton < 5, "photon-only R stays near 4");
  assert.deepEqual(checkVertex("ffW", "e").pair, ["nue", "e"]);
  assert.deepEqual(evaluate({ process: "compton", energy: 0.01, angle: 90, scale: -1 }).channels.map((c) => c.id), ["compton-s", "compton-u"]);
  const pole = evaluate({ process: "mumu", energy: MZ, angle: 90, scale: -1 });
  near(pole.sigma, pole.numeric, 1e-6 * pole.sigma, "total matches the phase-space integral");
  assert.ok(pole.channels.every((c) => c.note && !("weight" in c)));
  const hadrons = evaluate({ process: "hadrons", energy: 20, angle: 90, scale: -1 });
  const poleHad = evaluate({ process: "hadrons", energy: 91.2, angle: 150, scale: -1 });
  const corr = 1 + poleHad.alphaS / PI;
  const quarkSum = poleHad.open.reduce((sum, id) => {
    const q = particleOf(id);
    return sum + dsigEW(91.2 ** 2, (150 * PI) / 180, q, 3) * thresholdOf(91.2 ** 2, q.mass);
  }, 0) * corr;
  near(poleHad.dsig, quarkSum, 1e-9 * quarkSum, "hadron dσ/dΩ is the sum of the open quark channels");
  const integrated = 2 * PI * integrate((c) => {
    const th = Math.acos(c);
    return poleHad.open.reduce((sum, id) => sum + dsigEW(91.2 ** 2, th, particleOf(id), 3), 0) * corr;
  }, -1, 1, 32);
  near(integrated, poleHad.sigma, 0.02 * poleHad.sigma, "hadron total matches the quark angular sum");
  const wrong = chargeSum([{ Q: -1, B: 0, L: 1 }, { Q: -1, B: 0, L: 1 }, { Q: 0, B: 0, L: 0 }]);
  assert.ok(Math.abs(wrong.Q) > 0.5, "two electrons and a photon do not conserve charge");
  assert.equal(checkVertex("HHH").T3, null);
  const higgs = tell({ view: "vertices", vertex: "HHH" });
  const conserved = higgs.rows.find(([name]) => name === "Conservation")[1];
  assert.match(conserved, /T₃ not used/);
  assert.doesNotMatch(conserved, /T₃ 0/);
  assert.deepEqual(checkVertex("ffH", "nue").pair, ["b", "b"]);
  assert.deepEqual(checkVertex("ffH", "t").pair, ["t", "t"]);
  assert.deepEqual(checkVertex("ffg", "W").pair, ["e", "e"]);
  assert.deepEqual(checkVertex("ffg", "H").pair, ["e", "e"]);
  const higgsCard = tell({ view: "particles", particle: "H" });
  assert.match(higgsCard.story, /unbroken Higgs doublet/);
  assert.doesNotMatch(higgsCard.story, /Q = T₃ \+ Y\/2 holds for this field/);
  assert.match(higgsCard.rows.find(([name]) => name === "Q, T₃, Y_L")[1], /unbroken doublet/);
  const yukawa = tell({ view: "vertices", vertex: "ffH", particle: "nue" });
  near(Number(yukawa.figure[0]), particleOf("b").mass / VEV, 1e-4, "ffH coupling uses the resolved b sample");
  assert.equal(evaluate({ process: "hbb", energy: 125, angle: 90, scale: -1 }).curveS[0][0], 20);
  const photon = { kind: "photon", field: "gamma" };
  const gluon = { kind: "gluon", field: "g" };
  const fin = { kind: "fermion", flow: "in", field: "f", colour: false };
  const fout = { kind: "fermion", flow: "out", field: "f", colour: false };
  const qin = { kind: "fermion", flow: "in", field: "q", colour: true };
  assert.equal(compatible(photon, photon), true);
  assert.match(reject(photon, gluon), /photon|gluon/);
  assert.match(reject(fin, fin), /arrows/);
  assert.equal(compatible(fin, fout), true);
  assert.equal(compatible(qin, fout), true, "a generic f line may be a quark");
  assert.match(reject(qin, { ...fout, lepton: true }), /colour|lepton/);
  assert.match(reject({ kind: "W", field: "W", charge: 1 }, { kind: "W", field: "W", charge: 1 }), /W/);
  assert.equal(compatible({ kind: "W", field: "W", charge: 1 }, { kind: "W", field: "W", charge: -1 }), true);
  const snapped = dropOn({ placed: [{ id: "a", kind: "ffg", x: 100, y: 100 }], links: [] }, { id: "b", kind: "ffg" }, 148, 100);
  assert.equal(snapped.snapped, true);
  assert.equal(snapped.diagram.links.length, 1);
  assert.ok(Math.hypot(snapped.vertex.x - 100, snapped.vertex.y - 100) > 40);
  const pull = magnet({ placed: [{ id: "a", kind: "ffg", x: 100, y: 100 }], links: [] }, { id: "b", kind: "ffg", x: 148, y: 100 });
  assert.equal(pull.ok, true);
  const bad = dropOn({ placed: [{ id: "a", kind: "ffg", x: 100, y: 100 }], links: [] }, { id: "b", kind: "ggg" }, 148, 100);
  assert.equal(Boolean(bad.bounce), true);
  assert.match(bad.why, /colour|gluon|photon|lepton|fermion|boson/);
  assert.equal(channelOf([{ x: 10, y: 10 }, { x: 80, y: 12 }], [{}]), "s");
  assert.equal(channelOf([{ x: 10, y: 10 }, { x: 12, y: 80 }], [{}]), "t");
  const stacked = preset("mumu");
  stacked.placed[1].x = 150;
  stacked.placed[1].y = 260;
  assert.equal(inspect(stacked).layout, "t");
  assert.equal(inspect(stacked).channel, "schematic t");
  assert.equal(loopsOf({ placed: [{ id: "a" }, { id: "b" }, { id: "c" }], links: [{ a: "a", b: "b" }, { a: "b", b: "c" }, { a: "c", b: "a" }] }), 1);
  const mumu = inspect(preset("mumu"));
  assert.equal(mumu.channel, "schematic s");
  assert.equal(mumu.loops, 0);
  assert.equal(mumu.order, "e²");
  assert.match(mumu.amplitude, /ℳ/);
  assert.equal(mumu.conserved, true);
  assert.equal(mumu.external.length, 4);
  const dragged = dropOn(preset("mumu"), { id: "v2", kind: "ffg" }, 105, 120);
  assert.equal(simple(dragged.diagram), true);
  const ends = dragged.diagram.links.flatMap((l) => [`${l.a}:${l.aleg}`, `${l.b}:${l.bleg}`]);
  assert.equal(ends.length, new Set(ends).size);
  const photons = dragged.diagram.links.filter((l) => l.kind === "photon");
  assert.equal(photons.length, 1);
  assert.equal(photons[0].aleg, "boson");
  assert.equal(photons[0].bleg, "boson");
  const rearranged = dropOn(preset("mumu"), { id: "v2", kind: "ffg" }, 250, 220);
  assert.equal(rearranged.diagram.links.length, 1);
  assert.equal(simple(rearranged.diagram), true);
  assert.equal(inspect(rearranged.diagram).loops, 0);
  const compton = inspect(preset("compton"));
  assert.equal(compton.external.filter((k) => k === "photon").length, 2);
  assert.equal(compton.external.filter((k) => k === "fermion").length, 2);
  assert.equal(compton.unassigned.filter((k) => k === "photon").length, 2);
  const hzz = inspect(preset("hzz"));
  assert.deepEqual(hzz.external.slice().sort(), ["Z", "Z", "higgs"]);
  assert.equal(hzz.external.length, 3);
  assert.ok(hzz.unassigned.includes("higgs") || hzz.incoming.includes("higgs") || hzz.outgoing.includes("higgs"));
  const box = { top: 54, bottom: 420, tray: 384, left: 8, right: 632, w: 640 };
  const model = new Model(settle(demo, { view: "sandbox", start: "empty" }));
  model.down(20, 400, box);
  model.up(200, 180, box);
  assert.equal(model.diagram.placed.length, 1);
  model.down(20, 400, box);
  model.move(248, 180);
  model.up(248, 180, box);
  assert.equal(model.diagram.links.length, 1);
  assert.equal(inspect(model.diagram).channel, "schematic s");
  model.diagram.placed[1].y = 280;
  assert.equal(inspect(model.diagram).channel, "schematic t");
  const held = model.diagram.placed[1];
  model.diagram = dropOn(model.diagram, held, held.x + 8, held.y + 40).diagram;
  assert.equal(simple(model.diagram), true);
  assert.equal(model.diagram.links.filter((l) => l.kind === "photon" || l.kind === "fermion").length, model.diagram.links.length);
  const bounce = new Model(settle(demo, { view: "sandbox", start: "empty" }));
  bounce.diagram = { placed: [{ id: "a", kind: "ffg", x: 200, y: 180 }], links: [] };
  bounce.down(160, 400, box);
  bounce.up(248, 180, box);
  assert.equal(bounce.diagram.placed.length, 1);
  assert.match(bounce.note, /colour|gluon|photon|lepton|fermion|boson/);
  bounce.down(20, 400, box);
  bounce.up(20, 400, box);
  assert.equal(bounce.diagram.placed.length, 1);
  assert.match(bounce.note, /gallery/);
  assert.ok(own.view === "particles");
  assert.ok(betaOf(100, 4) > 0);
  assert.ok(cos(0) === 1);
});
