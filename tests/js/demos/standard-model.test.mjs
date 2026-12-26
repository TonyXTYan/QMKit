// The Standard Model lab. The lab works its numbers out from the vertices, so what it is held against here are closed formulas from textbooks, sums that a symmetry says must be
// 0, and measurements. Every formula is written out in this file and shares nothing with the lab's code. tests/symbolic/standard-model.py derives more of them.
//
//     node tests/js/demos/standard-model.test.mjs

import { readFileSync } from "node:fs";
import { test } from "node:test";
import assert from "node:assert/strict";
import demo, { gauge, worth } from "../../../demos/standard-model.js";
import { ALPHA, CKM, FERMIONS, GF, MH, MW, MZ, PARTICLES, PB, VERTICES, anti, balance, charges, colourless, kindOf, particle, strengthOf, strengths, strong } from "../../../demos/parts/standard-model.js";
import { amplitudes, angular, arrows, collide, crossSection, endless, fitting, gauss, helicities, integral, placed, reactionOf, squared, total, width } from "../../../demos/parts/feynman.js";
import { DECAYS, MEASURED, MOMENT, alphaAt, decays, hadronic, hadrons, lightLoops, loop, moment, running, toFermions, toGluons, toPhotons } from "../../../demos/parts/rates.js";
import { GOALS, boardFor, counts, goalOf, join, laidOut, reachOut, read, solve, turn } from "../../../demos/parts/feynman-sandbox.js";
import { ALL, CLASSICS, LEVELS, STARS, aim, drawnOut, hits, levelOf, rateOf, standing, starsFor, starsIn, startOf } from "../../../demos/parts/diagram-levels.js";
import { OPAL, PROCESSES, REACTIONS, arrowsOf, byAngle, cardsOf, curves, namesOf, rate, ratio } from "../../../demos/parts/collisions.js";
import { drawBoard, geometry, under } from "../../../demos/parts/diagram-picture.js";
import { coloursIn, complex, digits, handsOf, numberRows, numbersOf, spinsOf } from "../../../demos/parts/diagram-numbers.js";
import { LAGRANGIAN, equationOf } from "../../../demos/parts/diagram-equation.js";
import { alike } from "../../../demos/parts/equation-sheet.js";
import { needed, termsWith } from "../../../demos/parts/lagrangian.js";
import { besides } from "../../../demos/parts/lagrangian-view.js";
import { SCHEMES, keyHigh, lineIn, termIn, tinted, vertexIn } from "../../../demos/parts/diagram-colours.js";
import { NAMES, galleryPlaces, mapPlaces, processPlaces, room, sandboxPlaces, smooth, tablePlaces } from "../../../demos/parts/standard-model-view.js";
import { COBALT_FASTEST, cosineAt, exists, jarlskog, lean, leftHalf, mirrored, strengthsOf, swapped, withSpin } from "../../../demos/parts/handedness.js";
import { PROGRAMS, expected, handoff, share } from "../../../demos/parts/handoff.js";
import * as nucleons from "../../../demos/parts/nucleons.js";
import { nucleonPlaces } from "../../../demos/parts/nucleon-view.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { still } from "../../../demos/index.js";
import { Run } from "../../../demos/kit/run.js";

const { PI, abs, cos, hypot, log, max, min, sin, sqrt } = Math;
const near = (a, b, share, words = "") => assert.ok(abs(a - b) <= share * abs(b), `${words}: ${a}, wanted ${b} to ${share}`);
const close = (a, b, off, words = "") => assert.ok(abs(a - b) <= off, `${words}: ${a}, wanted ${b} to ${off}`);
const HBAR = 6.582119569e-25;
const CKM_UD = 0.97435;
const angle = 1.1;
const mandelstam = (s) => [(-s / 2) * (1 - cos(angle)), (-s / 2) * (1 + cos(angle))];
const weak = strengths("weak");
const slow = strengths("slow");

test("seventeen particles with the charges that weak isospin and hypercharge give", () => {
  assert.equal(PARTICLES.length, 17);
  assert.equal(new Set(PARTICLES.map((p) => p.id)).size, 17);
  for (const p of PARTICLES.filter((it) => it.spin === 1 / 2)) {
    near(p.Q + 1, p.T3 + p.YL / 2 + 1, 1e-15, `${p.id}, left`);
    if (p.YR !== null) near(p.Q + 1, p.YR / 2 + 1, 1e-15, `${p.id}, right`);
  }
  // With these charges no current is spoilt by a loop: electric charge adds up to 0 over a generation, colours counted.
  for (const gen of [1, 2, 3]) assert.ok(abs(PARTICLES.filter((p) => p.gen === gen).reduce((s, p) => s + p.colours * p.Q, 0)) < 1e-15);
  assert.ok(FERMIONS.every((f) => anti(anti(f)) === f && charges(anti(f)).Q === -charges(f).Q));
});

test("every filling of every vertex keeps charge, colour, and the numbers of quarks and leptons", () => {
  assert.equal(VERTICES.length, 19);
  const fillings = VERTICES.flatMap((v) => v.lines);
  assert.equal(fillings.length, 74); // as in lean/QMKitChecks/StandardModel.lean
  for (const line of fillings) {
    assert.deepEqual(balance(line), { Q: 0, B: 0, L: 0, gen: 0 }, line.join(" "));
    assert.ok(colourless(line), line.join(" "));
  }
  // What the Standard Model does not have is noticed.
  for (const [line, what] of [[["e", "e", "A"], "Q"], [["u", "e~", "W-"], "B"], [["m", "e~", "A"], "gen"], [["u", "u", "g"], "B"]]) assert.notEqual(balance(line)[what], 0, line.join(" "));
  assert.ok(!colourless(["e", "e~", "g"]) && !colourless(["u", "e~", "A"]));
  assert.ok(!VERTICES.some((v) => v.lines.some((l) => l.length === 3 && l.every((c) => c === "A"))), "light does not meet itself");
});

test("the diagrams of a reaction are all found, and each once", () => {
  const count = (ins, outs) => reactionOf(ins, outs).diagrams.length;
  const known = [
    [["e", "e~"], ["m", "m~"], 3], [["e", "e~"], ["e", "e~"], 6], [["e", "A"], ["e", "A"], 2], [["e", "e~"], ["W-", "W+"], 4], [["W+", "W-"], ["Z", "Z"], 4], [["u", "u~"], ["g", "g"], 3],
    [["g", "g"], ["g", "g"], 4], [["m"], ["vm", "e", "ve~"], 1], [["ve", "e"], ["ve", "e"], 2], [["vm", "e"], ["vm", "e"], 1], [["W+", "W-"], ["W+", "W-"], 7], [["g", "g"], ["g", "g", "g"], 25],
  ];
  for (const [ins, outs, n] of known) assert.equal(count(ins, outs), n, `${ins} to ${outs}`);
  assert.equal(count(["e", "e"], ["m", "m"]), 0);
  assert.equal(count(["e", "e~"], ["m", "e~"]), 0);
  assert.equal(count(["A", "A"], ["A", "A"]), 0, "light on light needs a loop");
});

test("|ℳ|² against textbooks: muon and electron pairs, light on electrons, pairs of photons, quarks and gluons", () => {
  const E = 5;
  const s = E * E;
  const [t, u] = mandelstam(s);
  const e4 = (4 * PI * ALPHA) ** 2;
  const g4 = slow.gs ** 4;
  const light = (r) => r.diagrams.map((d) => d.carrier === "A" || kindOf(d.carrier ?? "Z").spin === 1 / 2);
  const M = (ins, outs, energy = E) => {
    const r = reactionOf(ins, outs);
    return total(squared(r, collide(r, energy, angle), slow), light(r));
  };
  // Light only and E ≫ m, so what is left out goes as (m/E)².
  near(M(["e", "e~"], ["e", "e~"]), 2 * e4 * ((s * s + u * u) / (t * t) + (2 * u * u) / (s * t) + (u * u + t * t) / (s * s)), 1e-6, "Bhabha");
  near(M(["e", "e"], ["e", "e"]), 2 * e4 * ((s * s + u * u) / (t * t) + (2 * s * s) / (t * u) + (s * s + t * t) / (u * u)), 1e-6, "Møller");
  near(M(["e", "e~"], ["A", "A"]), 2 * e4 * (t / u + u / t), 1e-6, "into two photons");
  near(M(["e", "e~"], ["m", "m~"], 2000), 2 * e4 * ((t * t + u * u) / (s * s)), 1e-6, "muon pairs");
  // Quarks have masses of a few MeV, hence the higher energy.
  const S = 5000 ** 2;
  const [T, U] = mandelstam(S);
  const strongly = (ins, outs) => {
    const r = reactionOf(ins, outs);
    return total(squared(r, collide(r, 5000, angle), slow), r.diagrams.map((d) => !["A", "Z", "H"].includes(d.carrier) && !d.carrier?.startsWith("W")));
  };
  near(strongly(["u", "u~"], ["g", "g"]), g4 * (((32 / 27) * (T * T + U * U)) / (T * U) - ((8 / 3) * (T * T + U * U)) / (S * S)), 1e-9, "q q̄ → g g");
  near(strongly(["g", "g"], ["u", "u~"]), g4 * (((1 / 6) * (T * T + U * U)) / (T * U) - ((3 / 8) * (T * T + U * U)) / (S * S)), 1e-9, "g g → q q̄");
  near(strongly(["u", "g"], ["u", "g"]), g4 * ((-4 / 9) * ((S * S + U * U) / (S * U)) + (S * S + U * U) / (T * T)), 1e-9, "q g → q g");
  near(strongly(["g", "g"], ["g", "g"]), 4.5 * g4 * (3 - (T * U) / (S * S) - (S * U) / (T * T) - (S * T) / (U * U)), 1e-9, "g g → g g");
  near(strongly(["u", "d"], ["u", "d"]), (4 / 9) * g4 * ((S * S + U * U) / (T * T)), 1e-9, "u d → u d");
});

test("light on an electron is Klein and Nishina's formula at every energy, and Thomson's for soft light", () => {
  const r2 = (ALPHA / particle("e").mass) ** 2 * PB; // classical radius squared
  for (const k of [0.001, 0.05, 0.511, 3, 60]) {
    const x = k / 0.51099895;
    const want = 2 * PI * r2 * (((1 + x) / x ** 3) * ((2 * x * (1 + x)) / (1 + 2 * x) - log(1 + 2 * x)) + log(1 + 2 * x) / (2 * x) - (1 + 3 * x) / (1 + 2 * x) ** 2);
    near(rate("compton", k, [true, true]).value, want, k < 0.01 ? 1e-5 : 2e-4, `${k} MeV`);
  }
  near(rate("compton", 0.001, [true, true]).value * 1e-12, 0.6652 * (1 - (2 * 0.001) / 0.511), 1e-4, "Thomson's 0.6652 barn");
  // The angle that is shown is the one about an electron at rest.
  const { whole } = byAngle("compton", 0.511, [true, true]);
  const y = 0.511 / 0.51099895;
  const kn = (a) => {
    const q = 1 / (1 + y * (1 - cos(a)));
    return 0.5 * r2 * q * q * (q + 1 / q - sin(a) ** 2);
  };
  for (const [deg, v] of whole.filter((_, i) => i % 9 === 4)) near(v, kn((deg * PI) / 180), 1e-3, `at ${deg}°`);
});

test("a photon or gluon that is only its own momentum does nothing, once all diagrams are in", () => {
  const cases = [
    [["e", "A"], ["e", "A"], 1], [["e", "e~"], ["A", "A"], 2], [["u", "u~"], ["g", "g"], 2], [["g", "g"], ["g", "g"], 1], [["u", "g"], ["u", "g"], 1], [["W+", "W-"], ["A", "A"], 2],
    [["u", "d~"], ["W+", "A"], 3], [["W+", "W-"], ["A", "Z"], 2], [["e", "A"], ["ve", "W-"], 1],
  ];
  for (const [ins, outs, at] of cases) {
    const r = reactionOf(ins, outs);
    const table = squared(r, collide(r, 300, angle), weak, { pure: at });
    const most = max(...r.diagrams.map((_, i) => table[i * r.diagrams.length + i]));
    assert.ok(abs(total(table)) < 1e-12 * most, `${ins} to ${outs}: ${total(table) / most}`);
    assert.ok(total(table, r.diagrams.map((_, i) => i > 0)) > 1e-3 * most, "and without one of them it does");
  }
  const goal = goalOf("compton");
  const r = reactionOf(goal.ins, goal.outs);
  assert.equal(gauge(r, 1, [true, true]), 0);
  assert.ok(gauge(r, 1, [true, false]) > 0.1);
  assert.equal(gauge(reactionOf(["e", "e~"], ["m", "m~"]), 1, [true, true, true]), null, "no photon outside, nothing to try");
});

test("W and Z: the growth with energy cancels between the diagrams, and only with the Higgs", () => {
  const r = reactionOf(["W+", "W-"], ["Z", "Z"]);
  // The amplitudes are added before the square is taken: far up there little is left of numbers that are 10⁹ times larger.
  const size = (E, on = r.diagrams.map(() => true)) => {
    const list = arrows(r, collide(r, E, angle), weak, [0, 0, 0, 0]).filter((_, i) => on[i]);
    return hypot(list.reduce((s, a) => s + a[0], 0), list.reduce((s, a) => s + a[1], 0));
  };
  const alone = (id) => r.diagrams.map((d) => d.channel === id);
  const noHiggs = r.diagrams.map((d) => d.carrier !== "H");
  near(size(40000, alone("contact")) / size(20000, alone("contact")), 16, 1e-3, "one alone goes as E⁴");
  near(size(40000, noHiggs) / size(20000, noHiggs), 4, 1e-2, "without the Higgs what is left goes as E²");
  near(size(20000) / size(10000), 1, 1e-2, "with it, as a constant");
  near(size(20000, noHiggs), 20000 ** 2 * Math.SQRT2 * GF, 5e-3, "s/v²");
  // With it, what is left is how the parts of the Higgs field that W and Z have taken up scatter off each other: by the Higgs' potential, and by passing a W.
  const [t, u] = mandelstam(1);
  near(size(20000), abs(MH ** 2 * Math.SQRT2 * GF + (weak.g ** 2 / 4) * ((1 - u) / t + (1 - t) / u)), 2e-3, "the equivalence theorem");
  const pairs = reactionOf(["e", "e~"], ["W-", "W+"]);
  const sigma = (E, on) => total(crossSection(pairs, E, weak, { points: 32 }), on);
  assert.ok(sigma(3000) < sigma(1000) && sigma(1000) < sigma(500) && sigma(500) < sigma(200));
  assert.ok(sigma(3000, pairs.diagrams.map((d) => d.carrier.startsWith("ve"))) > 100 * sigma(3000));
});

test("measured: the muon's life, the Z's width into electrons, its peak, and pairs of W", () => {
  const muon = reactionOf(["m"], ["vm", "e", "ve~"]);
  const tau = HBAR / total(width(muon, weak));
  near(tau, HBAR / ((GF ** 2 * particle("m").mass ** 5) / (192 * PI ** 3)), 3e-4, "the formula of Fermi's theory");
  near(tau, 2.1969811e-6, 6e-3, "2.197 µs");
  const z = reactionOf(["Z"], ["e", "e~"]);
  near(total(width(z, strengths("pole"))), 83.98e-3, 0.01, "Γ(Z → e e)");
  const top = reactionOf(["t"], ["b", "W+"]);
  near(total(width(top, weak)), 1.42, 0.06, "Γ(t)");
  // A peak of 12π Γee Γμμ/(m² Γ²).
  near(rate("muons", MZ, [true, true, true]).whole, ((12 * PI * PB) / MZ ** 2) * (83.4e-3 / 2.4955) ** 2, 0.01, "the top of the Z");
  // Light sent out by the beams is not in the lab, and takes 10 to 25% off. The curve lies above every point, and by no more than that.
  for (const [E, v, err] of OPAL.slice(1)) {
    const it = rate("pairs", E, [true, true, true, true]).whole;
    assert.ok(it > v - 2 * err && it < 1.32 * v + 2 * err, `W pairs at ${E}: ${it} against ${v} ± ${err}`);
  }
  near(rate("muons", 20, [true, true, true]).whole, ((4 * PI * alphaAt(20) ** 2) / (3 * 400)) * PB, 0.01, "4πα²/3s");
  const higgs = reactionOf(["e", "e~"], ["Z", "H"]);
  near(total(crossSection(higgs, 250, weak)), 0.24, 0.02, "Z and Higgs at 250 GeV, some 240 fb");
});

test("the couplings that run", () => {
  near(1 / alphaAt(MZ), 128.95, 1e-3, "1/α at the Z");
  near(1 / alphaAt(1e-6), 137.036, 1e-6);
  const m = particle("e").mass;
  for (const q2 of [-1e-9, -1e-7, 1e-7, 8e-7, -1, 1]) { // the closed form against its integral
    near(loop(q2, m), integral((x) => ((2 * ALPHA) / PI) * x * (1 - x) * log(abs(1 - (x * (1 - x) * q2) / (m * m))), 0, 1, 2000), q2 > 0 ? 0.02 : 1e-5, `q² = ${q2}`);
  }
  near(loop(-1e-12, m), (ALPHA / (15 * PI)) * (1e-12 / (m * m)), 1e-3, "Uehling's α/15π");
  near(hadronic(MZ), 0.0276, 0.02, "what hadrons add");
  near(strong(MZ), 0.118, 1e-12);
  near(strong(particle("l").mass), 0.312, 0.05, "α_s at the τ's mass, measured");
  for (const [mu, nf] of [[3, 4], [20, 5], [500, 6]]) { // two loops, by its own slope
    const h = 1e-4;
    const slope = (strong(mu * (1 + h)) - strong(mu * (1 - h))) / log(((1 + h) / (1 - h)) ** 2);
    const a = strong(mu);
    near(slope, -a * a * ((33 - 2 * nf) / (12 * PI) + ((153 - 19 * nf) / (24 * PI * PI)) * a), 1e-5, `at ${mu} GeV`);
  }
});

test("the electron as a magnet: closer with every loop, and within the errors at five", () => {
  near(moment(1), ALPHA / (2 * PI), 1e-12, "Schwinger");
  // The second as a formula: 197/144 + π²/12 + 3ζ(3)/4 − π² ln 2/2.
  near(MOMENT[1][0], 197 / 144 + PI ** 2 / 12 + 0.75 * 1.2020569031595942 - (PI ** 2 * log(2)) / 2, 1e-11, "Petermann and Sommerfield");
  const gaps = [1, 2, 3, 4, 5].map((n) => abs(moment(n) - MEASURED[0]));
  assert.ok(gaps.every((g, i) => !i || g < gaps[i - 1]));
  assert.ok(gaps[4] < 2.5e-13, `${gaps[4]}`); // α by itself brings an error of 1.8 × 10⁻¹³
  assert.deepEqual(MOMENT.map(([, n]) => n), [1, 7, 72, 891, 12672]);
});

test("hadrons count colours, and the Higgs falls apart as the tables say", () => {
  const all = [true, true];
  near(hadrons(MZ).R, 20.767, 0.005, "R at the Z, measured");
  near(ratio(5, [true, false]).R / ratio(5, [true, false]).more, 10 / 3, 1e-3, "u, d, s, c");
  near(ratio(30, [true, false]).R / ratio(30, [true, false]).more, 11 / 3, 1e-3, "and b");
  assert.deepEqual(ratio(30, all).open.sort(), ["b", "c", "d", "s", "u"]);
  // CERN Yellow Report 4 (2016) for 125.09 GeV: shares in %, and the width.
  const table = { bb: 58.09, WW: 21.52, gg: 8.18, ll: 6.26, cc: 2.88, ZZ: 2.64, AA: 0.227 };
  const { parts, sum } = decays(125.09);
  near(sum, 4.1e-3, 0.02, "4.1 MeV");
  Object.values(table).forEach((want, i) => near((100 * parts[i]) / sum, want, 0.04, DECAYS[i][1]));
  const loops = lightLoops(MH);
  assert.ok(loops[0][0] * loops[1][0] < 0, "W and top pull against each other");
  near(hypot(...loops[0]) / hypot(...loops[1]), 8.32 / 1.84, 0.01, "8.32 and 1.84");
  near(toPhotons(MH), 9.28e-6, 0.03);
  assert.ok(toGluons(MH) > 0 && toFermions("b") > toFermions("l"));
});

test("arrows: what the diagrams add up to is the rate, whichever are left in", () => {
  for (const id of Object.keys(REACTIONS)) {
    const names = namesOf(id);
    const n = names.length;
    assert.equal(cardsOf(id).length, n);
    const x = REACTIONS[id].span[0] * 2;
    const it = rate(id, x, names.map(() => true));
    near(it.value, it.whole, 1e-12, id);
    const { now, alone, whole } = curves(id, names.map((_, i) => i !== 0));
    assert.equal(now.length, whole.length);
    assert.equal(alone.length, n);
    assert.ok(whole.every(([, v]) => v >= 0 && Number.isFinite(v)));
    const [first] = arrowsOf(id, x, 1).filter(([a, b]) => hypot(a, b) > 1e-9);
    assert.ok(first[0] > 0 && abs(first[1]) < 1e-9 * first[0], "turned so that the first points right");
  }
  // For one choice of helicities the square of the sum of the arrows is |ℳ|², also with colours, where it is one of their many choices.
  const r = reactionOf(["e", "e~"], ["e", "e~"]);
  const p = collide(r, 91, 0.7);
  const spins = [-1, 1, -1, 1];
  const list = arrows(r, p, weak, spins);
  near(hypot(list.reduce((s, a) => s + a[0], 0), list.reduce((s, a) => s + a[1], 0)) ** 2, total(squared(r, p, weak, { only: spins.map((h) => [h]) })), 1e-10);
  const g = reactionOf(["u", "u~"], ["g", "g"]);
  const three = arrows(g, collide(g, 500, 1), weak);
  assert.ok(three.length === 3 && three.filter(([a, b]) => hypot(a, b) > 1e-6).length === 2, "with spins for which it happens the photon-like one is 0");
  assert.ok(hypot(three.reduce((s, a) => s + a[0], 0), three.reduce((s, a) => s + a[1], 0)) > 0.01, "never a choice whose diagrams cancel to nothing");
  assert.equal(amplitudes(r, p, weak).terms.length, 16);
  // More points inside do not change a cross section.
  for (const [ins, outs, E] of [[["e", "e~"], ["W-", "W+"], 3000], [["W+", "W-"], ["Z", "Z"], 3000]]) {
    const q = reactionOf(ins, outs);
    near(total(crossSection(q, E, weak, { points: 16 })), total(crossSection(q, E, weak, { points: 64 })), 1e-3, `${ins} at ${E}`);
  }
  assert.ok(angular(r, 91, 0.7, weak).length === 36);
});

// --- the sandbox ----------------------------------------------------------------------------------------------------------------
const size = [600, 300];
const put = (board, kind, x, y) => {
  const id = `v${board.vertices.length + 1}`;
  return reachOut({ ...board, vertices: [...board.vertices, { id, kind, x, y }] }, id, size);
};
test("the sandbox knows its own diagrams, and lets them be put together by dropping vertices", () => {
  for (const goal of GOALS) {
    const r = reactionOf(goal.ins, goal.outs);
    r.diagrams.forEach((_, i) => {
      const board = laidOut(r, i);
      assert.equal(read(board).index, i, `${goal.id}, ${i}`);
      assert.ok(board.vertices.every((v) => v.x > 0.05 && v.x < 0.95 && v.y > 0.05 && v.y < 0.95));
      // The same vertices, dropped one by one where they stand, find their lines by themselves.
      let mine = boardFor(goal);
      for (const v of board.vertices) mine = put(mine, v.kind, v.x, v.y).board;
      if (r.diagrams[i].channel !== "u") assert.equal(read(mine).index, i, `${goal.id}, ${i}, by hand`);
    });
  }
});

test("lines join only if they are the same, and the sandbox says why when they are not", () => {
  const start = boardFor(goalOf("muons"));
  const wrong = put(start, "ggg", 0.2, 0.3);
  assert.equal(wrong.joined, 0);
  assert.match(wrong.why, /\w/);
  let { board } = put(start, "ffA", 0.3, 0.5);
  assert.equal(board.joins.length, 2, "both electrons");
  board = put(board, "ffZ", 0.7, 0.5).board;
  assert.equal(read(board).complete, false, "a photon does not become a Z");
  const photon = ["v1", 2];
  const z = ["v2", 2];
  const no = join(board, photon, z);
  assert.ok(!no.board && no.why.length > 10, no.why);
  // An arrow has to run through: two ends where it goes in do not join.
  const two = { ...boardFor(null), vertices: [{ id: "v1", kind: "ffA", x: 0.3, y: 0.5 }, { id: "v2", kind: "ffA", x: 0.7, y: 0.5 }] };
  assert.ok(!join(two, ["v1", 0], ["v2", 0]).board);
  const line = join(two, ["v1", 1], ["v2", 0]).board;
  assert.ok(line);
  const ring = join(line, ["v2", 1], ["v1", 0]).board;
  assert.equal(counts(ring).loops, 1);
  assert.equal(counts(line).loops, 0);
  // What flows through keeps its kind: turned into a quark at one end, it is one at the other.
  const quark = turn(line, ["v1", 0]);
  const got = solve(quark);
  assert.equal(kindOf(got.v1[0]).id, kindOf(got.v2[0]).id);
  assert.notEqual(kindOf(got.v1[0]).id, kindOf(solve(line).v1[0]).id);
});

test("what a hand does: drop, move, cut, take back, and be shown one", () => {
  const run = new Run(demo, { goal: "muons" }, { seed: 1 });
  const text = () => {
    const said = demo.tell(run.frame, run.params);
    for (const s of [said.story, said.key, ...(said.figure ?? []), ...(said.rows ?? []).flat()]) if (s !== null && s !== undefined) assert.doesNotMatch(String(s), /NaN|undefined|Infinity|null|\[object/);
    return said;
  };
  assert.equal(run.frame.mine, false);
  run.act("put", "ffA", 0.3, 0.5, size);
  assert.equal(run.frame.mine, true);
  assert.equal(run.frame.board.vertices.length, 1);
  run.act("put", "ffg", 0.85, 0.25, size);
  assert.equal(run.frame.board.vertices.length, 1, "a gluon has nothing to do here, so it goes back");
  assert.ok(text().story.length > 10 && run.frame.note);
  run.act("put", "ffA", 0.7, 0.5, size);
  assert.deepEqual(run.frame.found, [0]);
  assert.match(text().figure[0], /1 of 3/);
  run.advance(3);
  assert.equal(run.frame.board.vertices.length, 0, "the board clears itself for the next");
  run.act("put", "ffZ", 0.3, 0.5, size);
  run.act("cut", 0);
  assert.equal(run.frame.board.joins.length, 1);
  run.act("back");
  assert.equal(run.frame.board.joins.length, 2);
  run.act("remove", run.frame.board.vertices[0].id);
  assert.equal(run.frame.board.vertices.length, 0);
  run.act("show");
  assert.ok(run.frame.showing);
  run.advance(8);
  assert.deepEqual([run.frame.given, run.frame.found, run.frame.showing], [[1], [0], false], "shown is not found");
  run.act("put", "ffH", 0.3, 0.5, size);
  run.act("put", "ffH", 0.7, 0.5, size);
  assert.deepEqual(run.frame.found, [0, 2]);
  text();
  // Free: a line of matter that comes in, one that leaves, and a photon.
  const free = new Run(demo, { goal: "free" }, { seed: 1 });
  free.act("put", "ffA", 0.4, 0.5, size);
  assert.equal(free.frame.is.vertices, 1);
  demo.tell(free.frame, free.params);
  free.act("clear");
  assert.equal(free.frame.board.vertices.length, 0);
});

test("a mouse finds what it points at, and the tray lies inside the picture at every size", () => {
  const goal = goalOf("muons");
  const board = laidOut(reactionOf(goal.ins, goal.outs), 0);
  for (const [w, h] of [[1000, 640], [600, 460], [360, 520], [440, 260]]) {
    const it = sandboxPlaces({ w, h, head: 50, room: 40, frame: { slots: 3 } });
    for (const [x, y, wide, high] of [it.tray, it.board, it.shelf]) assert.ok(x >= 0 && y >= 0 && x + wide <= w + 1e-9 && y + high <= h + 1e-9, `${w} × ${h}`);
    assert.ok(it.board[1] + it.board[3] <= it.tray[1] && it.board[3] > 60, `${w} × ${h}`);
    const geo = geometry(board, it.board);
    for (const v of board.vertices) assert.equal(under(geo, geo.at[v.id][0] + 3, geo.at[v.id][1] - 3).vertex, v.id);
    const [lx, ly] = geo.lines.find((l) => !l.outer).way.at(0.5);
    assert.equal(typeof under(geo, lx, ly).line, "number");
    assert.equal(under(geo, it.board[0] + it.board[2] / 2, it.board[1] + 4), null);
  }
});

test("lines of a diagram that is laid out stay apart at every vertex", () => {
  for (const goal of GOALS) {
    const r = reactionOf(goal.ins, goal.outs);
    r.diagrams.forEach((_, i) => {
      const geo = geometry(laidOut(r, i), [0, 0, 900, 380]);
      for (const v of geo.board.vertices) {
        const ways = geo.lines.flatMap((l) => (l.a[0] === v.id ? [l.way.at(0)] : []).concat(l.b[0] === v.id ? [l.way.at(1).map((q, k) => (k > 1 ? -q : q))] : [])).map((q) => Math.atan2(q[3], q[2]));
        for (let a = 0; a < ways.length; a++) for (let b = 0; b < a; b++) {
          const apart = abs(((ways[a] - ways[b] + 3 * PI) % (2 * PI)) - PI);
          assert.ok(apart > 0.2, `${goal.id}, ${i}: ${((apart * 180) / PI).toFixed(0)}°`);
        }
      }
    });
  }
});

test("every setting of every view draws and tells something sound", () => {
  const settings = [
    ...GOALS.map((g) => ({ goal: g.id })), { goal: "free" }, ...LEVELS.map((l) => ({ view: "levels", level: l.id })), ...PROCESSES.map(([id]) => ({ view: "processes", process: id })), { view: "processes", process: "bosons", diagrams: "2+3+4+5+6+7" },
    { view: "processes", process: "pairs", diagrams: "none" }, { view: "processes", process: "hadrons", diagrams: "none" }, ...VERTICES.flatMap((v) => (v.legs[0] === "in" ? FERMIONS.map((f) => ({ view: "vertices", vertex: v.id, matter: f })) : [{ view: "vertices", vertex: v.id }])),
    ...PARTICLES.map((p) => ({ view: "particles", particle: p.id })), ...Object.values(demo.presets),
  ];
  for (const more of settings) {
    const run = new Run(demo, more, { seed: 1 });
    run.seek(4);
    const said = demo.tell(run.frame, run.params);
    const words = [said.story, said.key, ...said.figure, ...said.rows.flat().filter((s) => s !== null && s !== undefined)].join(" · ");
    assert.doesNotMatch(words, /NaN|undefined|Infinity|null|\[object/, JSON.stringify(more));
    assert.doesNotMatch(words, /—/);
    assert.doesNotMatch(words, /\de-\d|Γ alone/, "powers of ten are written out, and a photon stays a small letter");
    for (const picture of ["stage", "chart"]) {
      const svg = still(demo, { params: more, picture, time: 4, width: picture === "stage" ? 700 : 300, height: picture === "stage" ? 480 : 130 });
      assert.doesNotMatch(svg.replace(/base64,[^"]*/g, ""), /NaN|undefined|Infinity|null/, JSON.stringify(more));
    }
  }
});

test("curves that are drawn finer go through their points and never past them", () => {
  const points = [[1, 5], [2, 3], [3, 80], [4, 900], [5, 30], [8, 2]];
  const fine = smooth(points);
  for (const [x, y] of points) assert.ok(fine.some(([a, b]) => abs(a / x - 1) < 1e-9 && abs(b / y - 1) < 1e-9));
  assert.ok(max(...fine.map((p) => p[1])) <= 900 * (1 + 1e-9) && min(...fine.map((p) => p[1])) >= 2 * (1 - 1e-9));
  const c = new Recorder("t-");
  drawBoard(c, geometry(laidOut(reactionOf(["e", "e~"], ["m", "m~"]), 0), [0, 0, 300, 200]), themes.dark);
  assert.match(c.svg(300, 200, { title: "", paper: themes.dark.paper }), /<path/);
});

test("quark mixing is unitary, has the measured sizes, and lets quarks that differ cancel", () => {
  const [ups, downs] = [["u", "c", "t"], ["d", "s", "b"]];
  const V = (u, d) => CKM[u + d];
  const product = (pairs) => pairs.reduce(([re, im], [[a, b], [c, d]]) => [re + a * c + b * d, im + b * c - a * d], [0, 0]); // Σ x y*
  for (const x of ups) for (const y of ups) near(hypot(...product(downs.map((d) => [V(x, d), V(y, d)]))) + 1, x === y ? 2 : 1, 1e-14, `rows ${x} ${y}`);
  for (const x of downs) for (const y of downs) near(hypot(...product(ups.map((u) => [V(u, x), V(u, y)]))) + 1, x === y ? 2 : 1, 1e-14, `columns ${x} ${y}`);
  // The sizes that the Particle Data Group gives for the whole fit, 2024
  const sizes = { ud: 0.97435, us: 0.22501, ub: 0.003732, cd: 0.22487, cs: 0.97349, cb: 0.04183, td: 0.00858, ts: 0.04111, tb: 0.999118 };
  for (const [name, size] of Object.entries(sizes)) near(hypot(...CKM[name]), size, 1e-3, name);
  // Im(V_us V_cb V_ub* V_cs*), the size of what tells matter from antimatter
  const times = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
  const conj = ([a, b]) => [a, -b];
  near(times(times(CKM.us, CKM.cb), times(conj(CKM.ub), conj(CKM.cs)))[1], 3.12e-5, 0.01, "Jarlskog");
  // Without a photon or a Z that could turn one quark into another, d, s and b in the middle have to cancel by themselves, or the rate grows as the fourth power of the energy
  const one = (ins, E) => {
    const r = reactionOf(ins, ["W+", "W-"]);
    const table = squared(r, collide(r, E, PI / 2), fitting(r, E), { only: [[-1], [1], [0], [0]] });
    return total(table) / table.reduce((s, _, i) => s + (i % (r.diagrams.length + 1) ? 0 : table[i]), 0);
  };
  assert.ok(one(["u", "c~"], 5000) < 1e-9 && one(["c", "t~"], 5000) < 1e-6);
  assert.ok(one(["d", "s~"], 5000) < 1e-4 && one(["d", "s~"], 20000) < one(["d", "s~"], 5000) / 10, "the top is heavy, so what it leaves takes longer to go");
});

test("hadrons with both switches off, and a join that reuses an end", () => {
  const empty = ratio(91.1879, [false, false]);
  assert.equal(empty.R, null);
  assert.equal(empty.total, 0);
  assert.equal(empty.muons, 0);
  const board = laidOut(reactionOf(["e", "e~"], ["m", "m~"]), 0);
  const again = join(board, ...board.joins[0]);
  assert.equal(again.board, undefined);
  assert.match(again.why, /already joined/);
});

const CODES = PARTICLES.flatMap((p) => (p.id === "W" ? ["W+", "W-"] : p.spin === 1 / 2 ? [p.id, `${p.id}~`] : [p.id]));
test("the best rate of every level is the best of all that it allows", () => {
  const golden = (f, a, b) => { // the top of f near a point of a grid, in the logarithm
    let [x, y] = [a ** 0.618 * b ** 0.382, a ** 0.382 * b ** 0.618];
    let [p, q] = [f(x), f(y)];
    for (let i = 0; i < 24; i++) {
      if (p > q) [b, y, q, x] = [y, x, p, a ** 0.618 * y ** 0.382], (p = f(x));
      else [a, x, p, y] = [x, y, q, x ** 0.382 * b ** 0.618], (q = f(y));
    }
    return max(p, q);
  };
  for (const level of LEVELS) {
    let best = [0, ""];
    for (const ins of level.from) {
      const ends = CODES.flatMap((a, i) => CODES.slice(i).map((b) => [a, b]));
      if (ins[0] === "m" && ins.length === 1) ends.push(["vm", "e", "ve~"]);
      if (ins[0] === "l" && ins.length === 1) ends.push(["vt", "e", "ve~"]);
      for (const outs of ends) {
        if (!hits(level, outs)) continue;
        if (!reactionOf(ins, outs).diagrams.some((d) => !level.parts || d.vertices.every((v) => level.parts.includes(v)))) continue;
        const f = (E) => rateOf(ins, outs, E);
        let top = 0;
        if (!level.span) top = f(null);
        else {
          const [a, b] = level.span;
          const xs = [...Array.from({ length: 41 }, (_, i) => a * (b / a) ** (i / 40)), MW, MZ, MH].filter((E) => E >= a && E <= b);
          const at = xs.reduce((p, q) => (f(q) > f(p) ? q : p));
          const step = level.id === "needle" ? (b / a) ** (1 / 400) : (b / a) ** (1 / 40);
          top = f(at) && max(f(at), golden(f, max(a, at / step), min(b, at * step)));
        }
        if (top > best[0]) best = [top, `${ins} > ${outs}`];
      }
    }
    const [ins, outs, E, rate] = level.best;
    assert.equal(best[1].split(" > ")[0], String(ins), level.id);
    assert.deepEqual(best[1].split(" > ")[1].split(",").sort(), [...outs].sort(), level.id);
    near(best[0], rate, 1e-3, level.id);
    near(rateOf(ins, outs, E), rate, 1e-3, `${level.id} at its best energy`);
  }
});

test("what the levels say of physics", () => {
  near(rateOf(["A", "A"], ["e", "e~"], 0.0014337) * 1e-12, 0.17, 0.005, "Breit and Wheeler, barn");
  const beta = sqrt(1 - (2 * 0.51099895e-3 / 0.0014337) ** 2); // their formula, with r_e² = 0.0794 barn
  near(rateOf(["A", "A"], ["e", "e~"], 0.0014337) * 1e-12, (PI / 2) * 0.0794079 * (1 - beta ** 2) * ((3 - beta ** 4) * log((1 + beta) / (1 - beta)) - 2 * beta * (2 - beta ** 2)), 1e-3);
  near(HBAR / rateOf(["W-"], ["e", "ve~"]), 2.9e-24, 0.02);
  near(rateOf(["e", "ve~"], ["m", "vm~"], MW), 5.4e4, 0.02, "Glashow's resonance: 24π B(e)B(μ)/m_W², pb");
  near(rateOf(["e", "ve~"], ["m", "vm~"], MW), (24 * PI * PB * (rateOf(["W-"], ["e", "ve~"]) / 2.085) ** 2) / MW ** 2, 0.02);
  const E = 80.3;
  near(rateOf(["u", "d~"], ["c", "s~"], E) / rateOf(["u", "d~"], ["u", "s~"], E), (0.97349 / 0.22501) ** 2, 0.01, "charm against up beside a strange quark");
  assert.ok(LEVELS.every((l) => l.ask && l.won && (!l.span || (l.start > l.span[0] && l.start < l.span[1]))));
});

test("a level: draw, choose, tune, and collect stars", () => {
  const play = (level, more = {}) => new Run(demo, { view: "levels", level, ...more }, { seed: 1 });
  const plain = ({ frame }) => frame.name.normalize("NFC");
  const run = play("heavy");
  assert.equal(run.frame.state, "empty");
  run.act("put", "ffA", 0.3, 0.5, size);
  assert.equal(run.frame.state, "one");
  run.act("put", "ffA", 0.7, 0.5, size);
  assert.deepEqual([run.frame.state, plain(run), run.frame.rate], ["made", "e⁻ e⁺ → t t̄", 0], "a top comes out by itself, but there is not enough energy");
  assert.match(demo.tell(run.frame, run.params).story, /not enough energy/);
  run.set({ ...run.params, tune: 420 });
  assert.equal(run.frame.stars, 1);
  run.act("feed", 3);
  assert.deepEqual([plain(run), run.frame.stars], ["u ū → t t̄", 3], "the diagram stays when something else goes in");
  run.act("feed", 0);
  assert.equal(run.frame.stars, 1);
  assert.equal(run.frame.won.stars, 3, "the best is kept");
  run.act("back");
  run.act("clear");
  assert.equal(run.frame.state, "empty");
  run.set({ ...run.params, level: "quick" });
  assert.equal(run.frame.all.heavy.stars, 3);
  for (const [i, kind, stars] of [[4, "ffW", 3], [3, "ffZ", 2], [2, "ffH", 1]]) {
    run.act("clear");
    run.act("feed", i);
    run.act("put", kind, 0.5, 0.5, size);
    assert.equal(run.frame.stars, stars, kind);
    if (i > 2) run.act("clear");
  }
  // Any end can be made another particle, and then it is no longer what was asked for, or it is worth less.
  const strange = play("strange", { tune: 80.4 });
  strange.act("feed", 1);
  assert.equal(strange.frame.target, "s~", "from an up quark and an antidown only a strange antiquark can come");
  strange.act("put", "ffW", 0.3, 0.5, size);
  strange.act("put", "ffW", 0.7, 0.5, size);
  assert.deepEqual([plain(strange), strange.frame.stars], ["u d̄ → u s̄", 1]);
  const end = strange.frame.shown.joins.find((j) => j[1][0].startsWith("q") && strange.frame.shown.ports.find((p) => p.id === j[1][0]).code === "u")[0];
  for (let i = 0; i < 6 && strange.frame.stars < 3; i++) strange.act("turn", end);
  assert.deepEqual([plain(strange), strange.frame.stars], ["u d̄ → c s̄", 3]);
  assert.deepEqual([0, 1e-9, STARS[0], STARS[1], 1].map(starsFor), [0, 1, 2, 3, 3]);
});

test("every level can be won with what is on its tray, and shows how", () => {
  for (const level of LEVELS) {
    const run = new Run(demo, { view: "levels", level: level.id, ...(level.span ? { tune: level.best[2] } : {}) }, { seed: 1 });
    run.act("show");
    assert.equal(run.frame.stars, 0);
    run.seek(1.5);
    assert.ok(run.frame.showing && run.frame.shown.vertices.length, level.id);
    const kinds = laidOut(reactionOf(level.best[0], level.best[1]), reactionOf(level.best[0], level.best[1]).diagrams.findIndex((d) => !level.parts || d.vertices.every((v) => level.parts.includes(v)))).vertices;
    run.seek(20);
    assert.ok(!run.frame.showing);
    for (const { kind, x, y } of kinds) run.act("put", kind, x, y, size);
    if (level.id !== "strange") assert.equal(run.frame.stars, 3, `${level.id}: ${run.frame.state} ${run.frame.name}`);
    const board = run.frame.board;
    assert.equal(drawnOut(board).ports.length, board.ports.length + run.frame.outs.length);
  }
  assert.equal(standing(startOf(levelOf("peak"), 0), levelOf("peak")).state, "empty");
});

test("a neutron lasts as long as measured, and what it shares out adds up", () => {
  const { AXIAL, GAP, LIFE, betaAt, betaRate } = nucleons;
  near(1 / betaRate(), LIFE[0], 0.003, "the neutron's life");
  // The integral once more, by a plain sum over the electron's total energy and with Fermi's function written out.
  const [me, n] = [0.51099895, 20000];
  let f = 0;
  for (let i = 0; i < n; i++) {
    const E = me + ((GAP - me) * (i + 0.5)) / n;
    const p = sqrt(E * E - me * me);
    const x = (2 * PI * E) / 137.036 / p;
    f += (x / (1 - Math.exp(-x))) * p * E * (GAP - E) ** 2 * ((GAP - me) / n);
  }
  near(f / me ** 5, 1.6887, 0.003, "the size of the room, as in the literature");
  near(betaRate(), ((1.1663788e-11 ** 2 * CKM_UD ** 2 * (1 + 3 * AXIAL ** 2) * 1.03947) / (2 * PI ** 3) / (HBAR * 1e3)) * f, 1e-3, "the rate");
  assert.equal(betaRate(0.5), 0);
  assert.equal(betaAt(0.8), 0);
  assert.ok(betaAt(0.4) > 0 && betaRate(1) < betaRate(1.2));
  // Room for much more energy than the electron's mass: Sargent's rule of the fifth power.
  near(Math.log2(betaRate(200) / betaRate(100)), 5, 0.01, "the fifth power");
});

test("a proton catches antineutrinos as Strumia and Vissani have it", () => {
  const { CATCH, caught } = nucleons;
  near(CATCH, 1.806, 1e-3, "the least energy");
  assert.equal(caught(1.8), 0);
  for (const E of [2.5, 3, 4, 5, 6, 8]) {
    const [out, L] = [E - 1.293, log(E)];
    near(caught(E), 1e-43 * out * sqrt(out * out - 0.511 ** 2) * E ** (-0.07056 + 0.02018 * L - 0.001953 * L ** 3), 0.01, `${E} MeV`);
  }
  const [at] = nucleons.peakOf((E) => nucleons.reactor(E) * caught(E), CATCH, 9);
  assert.ok(at > 3.5 && at < 4, `most are caught at ${at} MeV`);
});

test("an electron on a proton: Mott's and Dirac's formulas without structure, and less with it", () => {
  const { MOMENTS, forms, passed, thrown } = nucleons;
  const M = 0.93827209;
  for (const [E, deg] of [[0.02, 30], [0.55, 60], [2, 120]]) {
    const theta = (deg * PI) / 180;
    const [s, c] = [sin(theta / 2) ** 2, cos(theta / 2) ** 2];
    const { Q2, keeps } = passed(E, theta);
    near(Q2, 4 * E * E * keeps * s, 1e-12, "Q²");
    near(E - keeps * E, Q2 / (2 * M), 1e-9, "what the proton takes"); // it was at rest and is as heavy afterwards
    const mott = ((ALPHA * 0.1973269804) ** 2 * c * keeps) / (4 * E * E * s * s) / 100;
    near(thrown(E, theta, "point"), mott * (1 + (Q2 / (2 * M * M)) * (s / c)), 1e-6, "Dirac's");
    assert.ok(thrown(E, theta, "n") > 0 && forms(Q2, "p").charge < 1);
  }
  near(thrown(0.001, 0.5, "p"), thrown(0.001, 0.5, "point"), 1e-4, "from far away a proton is a point");
  assert.ok(thrown(1, 2, "p") < 0.5 * thrown(1, 2, "point"));
  assert.deepEqual([forms(0, "p").charge, forms(0, "p").magnet, forms(0, "n").magnet], [1, MOMENTS.p, MOMENTS.n]);
  assert.ok(abs(forms(0, "n").charge) < 1e-12);
  near(nucleons.reach(139.5704), 1.414, 1e-3, "how far a pion reaches");
});

test("quark lines keep charge at every point, and the quarks of each nucleon add up to its charge", () => {
  const Q = { p: 1, n: 0 };
  for (const [event] of nucleons.EVENTS) for (const target of ["p", "n"]) for (const struck of [1, 2, 3]) {
    const it = nucleons.quarkLines(event, { target, struck });
    // From left to right at any time, what is there has the same charge.
    const ends = [0, 1].map((side) => it.lines.reduce((sum, l) => sum + (l.ends?.[side] ? charges(l.ends[side]).Q : 0), 0));
    assert.ok(abs(ends[0] - ends[1]) < 1e-9, `${event}: ${ends}`);
    for (const [name, side, top, low] of it.groups) {
      const mine = it.lines.filter((l) => l.ends?.[side] && l.path.at(-side)[0] === side && l.path.at(-side)[1] >= top - 1e-9 && l.path.at(-side)[1] <= low + 1e-9);
      assert.equal(mine.length, 3, `${event} ${name}`);
      assert.ok(abs(mine.reduce((sum, l) => sum + charges(l.ends[side]).Q, 0) - Q[name]) < 1e-9, `${event}: ${name}`);
      assert.deepEqual(mine.map((l) => l.ends[side]).sort(), nucleons.quarksOf(name).sort());
    }
    // Every spot is where lines meet, and what enters it adds up to nothing.
    for (const [x, y] of it.spots) {
      const at = (p) => hypot(p[0] - x, p[1] - y) < 1e-9;
      const codes = it.lines.flatMap(({ code, path }) => [...(at(path.at(-1)) ? [code] : []), ...(at(path[0]) ? [anti(code)] : [])]);
      if (codes.length === 3) assert.ok(abs(balance(codes).Q) < 1e-9 && balance(codes).B === 0 && balance(codes).L === 0, `${event}: ${codes}`);
    }
  }
  const run = new Run(demo, { view: "nucleons", event: "hit" }, { seed: 1 });
  near(run.frame.sum, 1, 1e-12, "a proton");
  assert.ok(abs(new Run(demo, { view: "nucleons", event: "hit", target: "n" }, { seed: 1 }).frame.sum) < 1e-12);
});

test("a press picks an event, a quark or a level, and nothing stands outside the picture", () => {
  const { hand } = demo.pictures.stage;
  for (const [w, h] of [[990, 820], [700, 420], [390, 560], [560, 250]]) {
    const run = new Run(demo, { view: "nucleons", event: "hit" }, { seed: 1 });
    const state = { w, h, head: 50, room: 40, frame: run.frame, params: run.params, keep: {} };
    const it = nucleonPlaces(besides(state).inner);
    for (const [x, y, wide, high] of [...it.cards, it.picture, it.chart]) assert.ok(x >= 0 && y >= 50 && x + wide <= w && y + high <= h - 40 && wide > 0 && high > 0, `${w} × ${h}`);
    const got = {};
    const view = { set: (p) => Object.assign(got, p) };
    if (it.cards.length) hand.down({ x: it.cards[3][0] + 9, y: it.cards[3][1] + 9 }, state, view);
    const [x, y, wide, high] = it.picture;
    hand.down({ x: x + wide / 2, y: y + 0.86 * high }, state, view);
    assert.deepEqual(got, { ...(it.cards.length ? { event: "pion" } : {}), struck: 3 });
    const gallery = galleryPlaces({ ...state, params: { view: "vertices", vertex: "ffW" } });
    assert.equal(gallery.cells.length, h > 300 ? VERTICES.length : 0);
    assert.equal(new Set(gallery.cells.map(([id]) => id)).size, gallery.cells.length);
    for (const [id, [a, b, c, d]] of gallery.cells) assert.ok(a >= 0 && b >= 50 && a + c <= w && b + d <= h - 40 && c > 20 && d > 15, `${id} at ${w} × ${h}`);
  }
  const run = new Run(demo, { view: "levels" }, { seed: 1 });
  const state = { w: 990, h: 820, head: 50, room: 40, frame: run.frame, params: run.params, keep: {} };
  const map = mapPlaces(state);
  assert.deepEqual(map.map(([id]) => id), LEVELS.map((l) => l.id));
  let got = null;
  hand.down({ x: map[4][1][0] + 5, y: map[4][1][1] + 5 }, state, { set: (p) => (got = p), act: () => assert.fail("nothing on the board") });
  assert.deepEqual(got, { level: LEVELS[4].id });
  assert.equal(mapPlaces({ ...state, w: 390 }).length, 0);
});

test("the sandbox's sums are those of the core", () => {
  const goal = goalOf("muon");
  const r = reactionOf(goal.ins, goal.outs);
  near(total(worth(r, null).width), total(width(r, fitting(r, 0.1, running))), 1e-9);
  assert.equal(worth(reactionOf(["e"], ["m", "ve", "vm~"]), null)?.width.reduce((a, b) => a + b, 0) ?? 0, 0, "an electron does not fall apart");
});

// --- the equation beside the diagram ----------------------------------------------------------------------------------------------
const written = (e) => e.pieces.map((p) => p.text ?? `${p.pre ?? ""}{${p.top}}{${p.low}}`).join(" ");
const free = (kinds, joins, pins = {}) => ({ ports: [], pins, vertices: kinds.map((kind, i) => ({ id: `v${i + 1}`, kind, x: (i + 1) / (kinds.length + 1), y: 0.5 })), joins });

test("the equation of a diagram, piece by piece", () => {
  const { ins, outs } = goalOf("muons");
  const r = reactionOf(ins, outs);
  const light = equationOf(laidOut(r, 0));
  assert.equal(written(light), "v̄(p₂) (i e γ^μ) u(p₁) {−i g_μν}{q²} ū(p₃) (i e γ^ν) v(p₄)");
  assert.deepEqual([light.n, light.of, light.done, light.where.map((q) => q.text)], [1, 3, true, ["q = p₁ + p₂"]]);
  // Every line and every vertex has its factor, and says so, in every diagram that the lab knows. Their numbers are checked in tests/symbolic/standard-model-equations.py.
  for (const g of GOALS) {
    const reaction = reactionOf(g.ins, g.outs);
    reaction.diagrams.forEach((d, i) => {
      const board = laidOut(reaction, i);
      const e = equationOf(board);
      const higgs = board.joins.filter(([a, b]) => [a, b].some(([id]) => board.ports.find((p) => p.id === id)?.code === "H")).length;
      assert.equal(new Set(e.pieces.filter((p) => p.of?.vertex).map((p) => p.of.vertex)).size, board.vertices.length);
      assert.equal(new Set(e.pieces.filter((p) => p.of && "line" in p.of).map((p) => p.of.line)).size, board.joins.length - higgs, `${g.id} ${i}`);
      assert.equal(e.n, i + 1);
      assert.equal(e.pieces.some((p) => p.why === "swap"), d.sign !== reaction.diagrams[0].sign);
      assert.equal(Object.keys(e.momenta.lines).length, board.joins.length);
    });
  }
});
test("an equation grows with the drawing, and what is loose has no factor", () => {
  const start = boardFor(goalOf("muons"));
  const none = equationOf(start);
  assert.ok(!none.done && none.pieces.length === 4 && none.pieces.every((p) => p.wait));
  const one = reachOut({ ...start, vertices: [{ id: "v1", kind: "ffZ", x: 0.3, y: 0.5 }] }, "v1", [600, 300]).board;
  const e = equationOf(one);
  assert.equal(written({ pieces: e.pieces.filter((p) => !p.wait) }), "v̄(p₂) (−i (g/cos θ) γ^μ (−½ P_L + sin²θ)) u(p₁)");
  assert.equal(e.pieces.filter((p) => p.wait).length, 2);
  assert.ok(!e.done && e.open === 1);
  const lone = equationOf({ ...boardFor(goalOf("glue")), vertices: [{ id: "v1", kind: "ffA", x: 0.5, y: 0.5 }] });
  assert.equal(lone.pieces.filter((p) => p.text === "…").length, 2, "both ends of a line of matter are open");
});
test("loops: integrals, signs, and lines that can change places", () => {
  const of = (board, left = ["v1"]) => equationOf(board, ([id]) => (left.includes(id) ? "in" : "out"));
  const twice = [[["v1", 0], ["v2", 0]], [["v1", 1], ["v2", 1]]];
  const share = (e) => +(e.pieces.find((p) => p.why === "same")?.low ?? 1);
  assert.equal(share(of(free(["ggg", "ggg"], twice))), 2);
  assert.ok(of(free(["ggg", "ggg"], twice)).ghosts);
  assert.equal(share(of(free(["HHH", "HHH"], twice))), 2);
  assert.equal(share(of(free(["ZZH", "ZZH"], twice))), 2);
  assert.equal(share(of(free(["WWH", "WWH"], [[["v1", 0], ["v2", 1]], [["v1", 1], ["v2", 0]]]))), 1);
  assert.equal(share(of(free(["HHHH", "HHHH"], [0, 1, 2].map((i) => [["v1", i], ["v2", i]])))), 6);
  assert.equal(share(of(free(["ZZHH", "ZZHH"], [0, 1, 2].map((i) => [["v1", i], ["v2", i]])))), 2);
  const pair = of(free(["ffA", "ffA"], [[["v1", 0], ["v2", 1]], [["v1", 1], ["v2", 0]]]));
  assert.equal(share(pair), 1);
  assert.match(written(pair), /^∫\{d⁴ℓ\}\{\(2π\)⁴\} \(−1\) Tr \[ \(i e γ\^μ\) .* \] /u);
  assert.deepEqual([pair.loops, pair.closed, pair.where.map((q) => q.text)], [1, 1, ["q = ℓ − p₁"]]);
  assert.equal(written(of(free(["ggg", "ggg"], twice))).match(/f\^/gu).length, 2);
});
test("the Lagrangian grows as terms are used, and has 25", () => {
  assert.equal(LAGRANGIAN.length, 25);
  assert.equal(new Set(LAGRANGIAN.map((t) => t.id)).size, 25);
  const model = demo.simulate({ ...new Run(demo, { view: "sandbox", goal: "muons" }).params });
  assert.deepEqual(model.frame().used.terms, [], "what the lab shows by itself is not yours");
  model.put("ffA", 0.3, 0.5, [600, 300]);
  assert.deepEqual([...model.frame().used.terms].sort(), ["A", "f", "ffA"]);
  model.clear();
  model.put("ffZ", 0.3, 0.5, [600, 300]);
  assert.deepEqual([...model.frame().used.terms].sort(), ["A", "Z", "f", "ffA", "ffZ"]);
  assert.deepEqual(model.frame().used.matter, ["e", "m"]);
});
test("the sheet stands beside the board or under it, and pointing at a piece finds its line", () => {
  const params = { ...new Run(demo, { view: "sandbox", goal: "pairs" }).params };
  for (const [w, h] of [[1300, 760], [1000, 640], [760, 560], [390, 470], [340, 420]]) {
    const model = demo.simulate(params);
    model.seek(0.1);
    model.take();
    const board = laidOut(reactionOf(["e", "e~"], ["W-", "W+"]), 1);
    model.board = board;
    model.move(board.vertices[0].id, board.vertices[0].x, board.vertices[0].y, [600, 300]);
    const state = { frame: model.frame(), params, t: 0.2, w, h, theme: themes.light, keep: {}, hands: true, still: false, head: 0, room: 0, ratio: 1 };
    const it = sandboxPlaces(state);
    assert.ok(it.paper[0] >= 0 && it.paper[0] + it.paper[2] <= w && it.paper[1] + it.paper[3] <= it.tray[1] && it.board[2] > 0.5 * min(w, 700) && it.board[3] > 100, `${w} × ${h}: ${it.board}`);
    demo.pictures.stage.draw?.(new Recorder("t"), state);
    demo.pictures.stage.still(new Recorder("t"), state);
    const { sheet } = state.keep;
    for (const [[x, y, wide, high]] of sheet) assert.ok(x >= it.paper[0] - 1 && x + wide <= it.paper[0] + it.paper[2] + 1 && y >= it.paper[1] - 1 && y + high <= it.paper[1] + it.paper[3] + 1, `${w} × ${h}`);
    assert.equal(new Set(sheet.filter(([, of]) => of.vertex).map(([, of]) => of.vertex)).size, 2, `${w} × ${h}: all of the equation is there`);
    const { hand } = demo.pictures.stage;
    const [box, of] = sheet.find(([, q]) => q.vertex === board.vertices.find((v) => v.kind === "WWZ").id);
    const p = { x: box[0] + box[2] / 2, y: box[1] + box[3] / 2 };
    assert.ok(hand.over(p, state) && !hand.over(p, state));
    assert.deepEqual(state.keep.over, of);
    const geo = geometry(state.frame.board, it.field);
    assert.deepEqual([...alike(of, geo).terms], ["WWZ"]);
    assert.ok(hand.down(p, state, { act: assert.fail, set: assert.fail }));
    assert.deepEqual(state.keep.pick, of);
    // and the other way round
    const [x, y] = geo.lines.find((l) => !l.outer).way.at(0.5);
    hand.over({ x, y }, state);
    assert.equal(state.keep.over.line, geo.lines.find((l) => !l.outer).n);
    assert.ok(hand.leave(null, state) && !state.keep.over);
    if (it.beside) assert.equal(new Set(sheet.filter(([, q]) => q.term).map(([, q]) => q.term)).size, 25, `${w} × ${h}`);
    else {
      const page = sheet.find(([, q]) => q.page === "lagrangian")[0];
      hand.down({ x: page[0] + 5, y: page[1] + 5 }, state, { act: assert.fail, set: assert.fail });
      demo.pictures.stage.still(new Recorder("t"), state);
      assert.equal(new Set(state.keep.sheet.filter(([, q]) => q.term).map(([, q]) => q.term)).size, 25, `${w} × ${h}, open`);
    }
  }
});

// --- the Lagrangian in the other views --------------------------------------------------------------------------------------------
const ids = LAGRANGIAN.map((t) => t.id);
const lagrangianOf = (params) => {
  const { frame } = new Run(demo, params, { seed: 1 });
  assert.deepEqual(JSON.parse(JSON.stringify(frame.lagrangian)), frame.lagrangian, "plain data");
  return frame.lagrangian;
};
test("every view says which terms of the Lagrangian it needs", () => {
  for (const [process] of demo.params.process.options) {
    const { now, had } = lagrangianOf({ view: "processes", process, loops: 3 });
    assert.ok(now.length > 2 && now.every((id) => ids.includes(id) && had.includes(id)), process);
  }
  assert.deepEqual(lagrangianOf({ view: "processes", process: "muons" }).now, ["A", "f", "Z", "H", "ffA", "ffZ", "ffH"]);
  const light = lagrangianOf({ view: "processes", process: "muons", diagrams: "1" });
  assert.deepEqual([light.now, light.had.length, light.matter], [["A", "f", "ffA"], 7, ["e", "m"]]);
  assert.deepEqual(lagrangianOf({ view: "processes", process: "muons", diagrams: "none" }).now, []);
  // Quantum electrodynamics is all that the loops need, however many there are. The boards of the same diagrams say so too.
  for (const loops of [1, 2, 5]) assert.deepEqual(lagrangianOf({ view: "loops", loops }).now, ["A", "f", "ffA"]);
  assert.match(lagrangianOf({ view: "loops", loops: 5 }).note, /all 12,672/);
  for (const event of ["beta", "catch"]) assert.deepEqual(lagrangianOf({ view: "nucleons", event }).now, ["f", "W", "ffW"]);
  assert.deepEqual(lagrangianOf({ view: "nucleons", event: "hit" }).now, ["A", "f", "ffA"]);
  assert.deepEqual(lagrangianOf({ view: "nucleons", event: "pion" }).now, ["g", "f", "ffg", "ggg", "gggg"]);
  for (const v of VERTICES) assert.ok(lagrangianOf({ view: "vertices", vertex: v.id }).now.includes(v.id));
  assert.deepEqual(lagrangianOf({ view: "vertices", vertex: "WWA" }).now, ["A", "W", "WWA"]);
  assert.deepEqual(termsWith("ve"), ["f", "ffZ", "ffW"], "a neutrino meets only the weak force");
  assert.deepEqual(termsWith("g"), ["g", "ffg", "ggg", "gggg"]);
  assert.deepEqual([...new Set(["u", "e", "A", "g", "W", "Z", "H"].flatMap(termsWith))].sort(), [...ids].sort(), "together all 25");
  assert.equal(needed({ view: "sandbox" }, {}, NAMES), null, "the sandbox has a sheet of its own");
  assert.equal(new Run(demo, { view: "particles", equation: "off" }, { seed: 1 }).frame.lagrangian, undefined);
});

test("the Lagrangian stands beside or under a view, takes nothing from it, and answers a press", () => {
  const { hand, still: paint } = demo.pictures.stage;
  const middle = ([x, y, w, h]) => ({ x: x + w / 2, y: y + h / 2 });
  for (const view of ["processes", "loops", "nucleons", "vertices", "particles"]) for (const [w, h] of [[1300, 760], [1000, 560], [700, 640], [390, 560], [390, 420], [560, 250]]) {
    const run = new Run(demo, { view, colours: w === 1000 || h === 560 ? "particles" : "plain" }, { seed: 1 });
    const state = { w, h, head: 40, room: 40, t: 0.2, theme: themes.light, still: true, ratio: 1, frame: run.frame, params: run.params, keep: {} };
    const { inner, box, beside } = besides(state);
    paint(new Recorder("t"), state);
    assert.equal(Boolean(state.keep.sheet), Boolean(box));
    if (!box) {
      assert.ok(w < 900 && h < 460, `${view} at ${w} × ${h} has room for it`);
      continue;
    }
    assert.ok(beside ? inner.w <= box[0] : h - inner.room - 10 - inner.key <= box[1], "the two stand apart");
    assert.ok(box[0] + box[2] <= w && box[1] + box[3] <= h - 40);
    const terms = () => new Set(state.keep.sheet.filter(([, of]) => of.term).map(([, of]) => of.term));
    assert.equal(terms().size, beside ? 25 : run.frame.lagrangian.now.length, `${view} at ${w} × ${h}`);
    for (const [[x, y, a, b]] of state.keep.sheet) assert.ok(x >= box[0] - 1 && y >= box[1] - 1 && x + a <= box[0] + box[2] + 1 && y + b <= box[1] + box[3] + 1, `${view} at ${w} × ${h}`);
    if (!beside) { // a strip opens to the whole of it, and closes again
      const head = () => middle(state.keep.sheet.find(([, of]) => of.page)[0]);
      assert.ok(hand.down(head(), state, {}));
      paint(new Recorder("t"), state);
      assert.equal(terms().size, 25);
      assert.ok(hand.down(head(), state, {}));
      paint(new Recorder("t"), state);
      assert.ok(terms().size < 25);
    }
    let got = null;
    const [spot, of] = state.keep.sheet.find(([, q]) => VERTICES.some((v) => v.id === q.term));
    assert.ok(hand.over(middle(spot), state));
    assert.deepEqual(state.keep.over, { term: of.term });
    paint(new Recorder("t"), state);
    hand.down(middle(spot), state, { set: (p) => (got = p) });
    assert.deepEqual([got.view, got.vertex], ["vertices", of.term]);
  }
  // Pointing at a thing lights its terms, and its presses land where it now stands.
  const run = new Run(demo, { view: "processes" }, { seed: 1 });
  const state = { w: 1300, h: 760, head: 40, room: 40, t: 0, frame: run.frame, params: run.params, keep: {} };
  const { cards, cell } = processPlaces(besides(state).inner);
  const p = { x: cards[0] + 1.5 * cell[0], y: cards[1] + 0.5 * cell[1] };
  assert.ok(hand.over(p, state));
  assert.deepEqual(state.keep.over.terms.toSorted(), ["Z", "f", "ffZ"]);
  let got = null;
  hand.down(p, state, { set: (q) => (got = q) });
  assert.equal(got.diagrams, "1+3+4+5+6+7");
  const table = { ...state, params: { ...run.params, view: "particles", particle: "e" }, keep: {} };
  const [, higgs] = tablePlaces(besides(table).inner).cells.find(([id]) => id === "H");
  assert.ok(hand.over(middle(higgs), table));
  assert.deepEqual(table.keep.over.terms, termsWith("H"));
});

test("a level has the equation and the Lagrangian too, and they are whole once the level is", () => {
  const run = new Run(demo, { view: "levels" }, { seed: 1 });
  const state = () => ({ w: 1300, h: 760, head: 40, room: 40, t: run.t, theme: themes.light, still: true, ratio: 1, frame: run.frame, params: run.params, keep: {} });
  const seen = () => {
    const s = state();
    demo.pictures.stage.still(new Recorder("t"), s);
    return s.keep.sheet.map(([, of]) => of);
  };
  assert.equal(new Set(seen().filter((of) => of.term).map((of) => of.term)).size, 25);
  assert.equal(seen().filter((of) => of.vertex).length, 0);
  run.act("put", "ffA", 0.3, 0.5);
  run.act("put", "ffA", 0.7, 0.5);
  assert.equal(run.frame.state, "made", run.frame.note);
  assert.equal(new Set(seen().filter((of) => of.vertex).map((of) => of.vertex)).size, 2);
  assert.deepEqual([...run.frame.used.terms].sort(), ["A", "f", "ffA"]);
  const e = equationOf(run.frame.shown);
  assert.ok(e.done && e.of > 1 && e.loops === 0);
  for (const [w, h] of [[390, 560], [390, 470], [700, 420]]) {
    const it = sandboxPlaces({ ...state(), w, h });
    assert.ok(it.board[3] > 100 && it.paper[1] + it.paper[3] <= it.tray[1], `${w} × ${h}: ${it.board}`);
  }
});

// --- the colours -----------------------------------------------------------------------------------------------------------------
test("each scheme colours a line, a vertex and a term by the same thing", () => {
  const { matter, carriers, steps, bar, ink, soft, strong } = themes.dark;
  assert.equal(tinted(themes.dark, "plain"), themes.dark);
  const of = (scheme) => {
    const it = tinted(themes.dark, scheme);
    assert.equal(tinted(themes.dark, scheme), it, "made once");
    assert.deepEqual([lineIn(it, soft, "u"), vertexIn(it, soft, "ffg"), termIn(it, soft, "g")], [soft, soft, soft], "what does not count stays faint");
    return (codes) => codes.split(" ").map((code) => lineIn(it, ink, code));
  };
  assert.deepEqual(of("particles")("u b~ e l~ ve vt~ A g W- Z H"), [matter[0], matter[0], matter[1], matter[1], matter[2], matter[2], carriers[0], carriers[1], carriers[2], carriers[2], carriers[3]]);
  assert.deepEqual(of("forces")("u e ve A g W+ Z H"), [ink, ink, ink, ...[0, 1, 2, 2, 3].map((i) => carriers[i])]);
  assert.deepEqual(of("charge")("ve A g Z H d s~ u t~ e W-"), [...Array(5).fill(bar), steps[0], steps[0], steps[1], steps[1], steps[2], steps[2]]);
  assert.deepEqual(of("generation")("u d e ve c s m vm t b l vt W+"), [...Array(4).fill(matter[0]), ...Array(4).fill(matter[1]), ...Array(4).fill(matter[2]), ink]);
  // Which force acts at each vertex: as the couplings in its rule say
  const forces = tinted(themes.dark, "forces");
  for (const { id, sector } of VERTICES) {
    const force = { qed: 0, qcd: 1, weak: 2, higgs: 3 }[sector] ?? (["WWA", "WWAA"].includes(id) ? 0 : 2);
    assert.equal(vertexIn(forces, strong, id), carriers[force], id);
    assert.equal(termIn(forces, strong, id), carriers[force], id);
  }
  assert.deepEqual(["A", "g", "W", "Z", "H", "f"].map((id) => termIn(forces, ink, id)), [...[0, 1, 2, 2, 3].map((i) => carriers[i]), ink]);
});
test("a scheme shows in every view and both styles with its key, and leaves room for all that was there", () => {
  const board = laidOut(reactionOf(["e", "e~"], ["W-", "W+"]), 1);
  for (const [scheme] of SCHEMES) for (const theme of Object.values(themes)) for (const view of ["sandbox", "levels", "processes", "loops", "nucleons", "vertices", "particles"]) for (const [w, h] of [[1100, 640], [360, 460], [480, 270]]) {
    const params = { ...new Run(demo, { view, colours: scheme, ...(view === "sandbox" ? { goal: "pairs" } : {}) }).params };
    const model = demo.simulate(params);
    model.seek(0.1);
    if (view === "sandbox") {
      model.take();
      model.board = board;
      model.move(board.vertices[0].id, board.vertices[0].x, board.vertices[0].y, [600, 300]);
    }
    const state = { frame: model.frame(), params, t: 0.2, w, h, theme, keep: {}, hands: true, still: false, head: 0, room: 0, ratio: 1 };
    const c = new Recorder("t");
    demo.pictures.stage.still(c, state);
    const svg = c.svg(w, h, { title: "t", paper: theme.paper });
    const what = `${scheme}, ${theme.name}, ${view}, ${w} × ${h}`;
    const here = [...theme.matter, ...theme.carriers, ...theme.steps].filter((hue) => svg.includes(hue));
    if (scheme === "plain") {
      assert.deepEqual(here, [], what);
      continue;
    }
    const { key } = tinted(theme, scheme).hue;
    for (const [hue, name] of key) assert.ok(svg.includes(hue) && svg.includes(`>${name}<`), `${what}: ${name}`);
    assert.ok(key.some(([hue]) => svg.split(hue).length > 2), `${what}: only the key has a colour`);
    assert.equal(here.length, key.filter(([hue]) => hue !== theme.bar).length, `${what}: colours of another scheme`);
    const [, y, , high] = room(state);
    assert.ok(high > 0.8 * h - 20 && y + high + keyHigh(scheme, w) <= h, what);
    if (view !== "sandbox" || !state.keep.sheet) continue;
    assert.equal(new Set(state.keep.sheet.filter(([, of]) => of.vertex).map(([, of]) => of.vertex)).size, 2, `${what}: all of the equation is there`);
  }
});
test("on a very small picture the key gives way, and as much is drawn as without colours", () => {
  const { stage } = demo.pictures;
  for (const view of ["sandbox", "levels", "processes", "loops", "nucleons", "vertices", "particles"]) for (const [w, h, head] of [[320, 120, 0], [240, 120, 0], [320, 160, 0], [320, 200, 0], [390, 300, 40]]) {
    const drawn = SCHEMES.map(([colours]) => {
      const run = new Run(demo, { view, colours }, { seed: 1 });
      const c = new Recorder("t");
      const state = { w, h, head, room: 50, t: 0.2, theme: themes.dark, still: true, ratio: 1, frame: run.frame, params: run.params, keep: {} };
      stage.still(c, state);
      const [, , , high] = room(state);
      assert.ok(high >= min(160, h - head - 70), `${view}, ${colours}, ${w} × ${h}: ${high}`);
      return (c.svg(w, h, { title: "t", paper: themes.dark.paper }).match(/<path/g) ?? []).length;
    });
    for (const n of drawn) assert.ok(n >= drawn[0], `${view} at ${w} × ${h}: ${drawn}`);
  }
});

// --- found in review -------------------------------------------------------------------------------------------------------------
test("a decay that sends out light has no rate, and says so", () => {
  for (const [a, ...outs] of [["Z", "e", "e~", "A"], ["Z", "u", "u~", "g"], ["W+", "e~", "ve", "A"], ["t", "b", "W+", "A"], ["H", "b", "b~", "g"]]) {
    const r = reactionOf([a], outs);
    assert.ok(r.diagrams.length && endless(r), `${a} → ${outs}`);
    assert.throws(() => width(r, strengths("W")), /no bound/);
    assert.equal(worth(r, null), null);
  }
  for (const [a, ...outs] of [["Z", "e", "e~"], ["m", "vm", "e", "ve~"], ["t", "b", "W+"]]) assert.ok(!endless(reactionOf([a], outs)));
  assert.equal(endless(reactionOf(["e", "A"], ["e", "A"])), false, "two that meet are another matter");
  // Too heavy to happen at all is 0, and not without end
  assert.equal(total(worth(reactionOf(["H"], ["W+", "W-", "A"]), null).width), 0);
  // On the free board and in a level
  const r = reactionOf(["Z"], ["e", "e~", "A"]);
  const params = { ...new Run(demo, { view: "sandbox", goal: "free" }).params };
  const is = { ins: r.ins, outs: r.outs, of: 2, index: 0, complete: true, vertices: 2, loops: 0, inner: 1 };
  const said = demo.tell({ mine: true, is, note: "" }, params);
  assert.match(said.story, /Only loops put a bound to it/);
  assert.ok(said.rows.every(([name, v]) => !/together|alone/.test(name) || v === null));
  const level = levelOf("quick");
  const model = demo.simulate({ ...new Run(demo, { view: "levels", level: "quick" }).params });
  model.feed(level.from.findIndex(([a]) => a === "Z"));
  const board = { ...model.board, vertices: [{ id: "v1", kind: "ffZ", x: 0.3, y: 0.5 }, { id: "v2", kind: "ffA", x: 0.6, y: 0.4 }], joins: [[[model.board.ports[0].id, 0], ["v1", 2]], [["v1", 1], ["v2", 0]]] };
  assert.equal(standing(aim(board, level), level).state, "soft");
});
test("a decay by way of a line that can be real: steps do not matter, and it is the product of the two", () => {
  const k = fitting(reactionOf(["t"], ["b", "W+"]), particle("t").mass);
  const parts = total(width(reactionOf(["t"], ["b", "W+"]), k)) * (total(width(reactionOf(["W+"], ["e~", "ve"]), k)) / particle("W").width);
  for (const outs of [["b", "e~", "ve"], ["e~", "b", "ve"], ["ve", "e~", "b"]]) {
    const r = reactionOf(["t"], outs);
    const [few, many] = [16, 64].map((points) => total(width(r, fitting(r, particle("t").mass), { points })));
    near(few, many, 1e-3, `${outs}`);
    near(many, parts, 0.03, "a W is made, and then falls apart");
  }
});
test("picking all helicities that come in is the same as picking none", () => {
  for (const [ins, outs] of [[["e", "e~"], ["m", "m~"]], [["e", "A"], ["e", "A"]], [["ve", "e"], ["ve", "e"]], [["u", "u~"], ["g", "g"]]]) {
    const r = reactionOf(ins, outs);
    const k = fitting(r, 150);
    const at = collide(r, 150, 1.1);
    const whole = total(squared(r, at, k));
    const all = ins.map((c) => helicities(c));
    near(total(squared(r, at, k, { only: all })), whole, 1e-12);
    // and the average of the single ones
    const single = all[0].flatMap((a) => all[1].map((b) => total(squared(r, at, k, { only: [[a], [b]] }))));
    near(single.reduce((a, b) => a + b) / single.length, whole, 1e-12);
    if (all[0].length > 1) near(all[0].reduce((s, a) => s + total(squared(r, at, k, { only: [[a]] })), 0) / all[0].length, whole, 1e-12);
  }
});
test("an equation never runs out of letters: each index stands at one end, or at the two that it joins", () => {
  const chain = (kind, n, [left, right]) => ({
    ports: [], pins: {}, vertices: Array.from({ length: n }, (_, i) => ({ id: `v${i + 1}`, kind, x: (i + 1) / (n + 1), y: 0.5 })),
    joins: Array.from({ length: n - 1 }, (_, i) => [[`v${i + 1}`, right], [`v${i + 2}`, left]]),
  });
  for (const [kind, legs, side] of [["ggg", 3, [0, 2]], ["gggg", 4, [0, 3]]]) for (const n of [2, 5, 6, 12]) {
    const e = equationOf(chain(kind, n, side), ([id, i]) => (id === "v1" && i !== side[1] ? "in" : "out"));
    assert.ok(e.done, `${n} × ${kind}`);
    const all = e.pieces.map((p) => `${p.text ?? p.top} `).join("").replaceAll("g_s", "");
    const letters = (set) => {
      const seen = new Map();
      for (const [, group] of all.matchAll(/[_^]([\p{L}′]+)/gu)) for (const [one] of group.matchAll(/\p{L}′*/gu)) if (set.test(one)) seen.set(one, (seen.get(one) ?? 0) + 1);
      return seen;
    };
    const lorentz = letters(/^[α-ω]/u);
    assert.equal(lorentz.size, legs * n, `${n} × ${kind}: a letter for each end`);
    if (kind === "ggg") assert.ok([...lorentz.values()].every((v) => v === 2), `${[...lorentz]}`);
    const colours = letters(/^[a-z]/);
    // One for each gluon, and with four lines one more inside each vertex
    assert.equal(colours.size, legs * n - (n - 1) + (kind === "gggg" ? n : 0), `${n} × ${kind}: a colour for each gluon`);
  }
});
test("a decay takes as long however what falls apart is turned", () => {
  for (const [a, ...outs] of [["Z", "e", "e~"], ["W+", "e~", "ve"], ["t", "b", "W+"], ["m", "vm", "e", "ve~"], ["H", "Z", "e", "e~"]]) {
    const r = reactionOf([a], outs);
    const k = fitting(r, particle(kindOf(a).id).mass);
    const whole = total(width(r, k));
    for (const h of helicities(a)) near(total(width(r, k, { only: [[h]] })), whole, 1e-12, `${a} with ${h}`);
    // What comes out can still be picked, and the parts make the whole
    const parts = helicities(outs[0]).map((h) => total(width(r, k, { only: [null, [h]] })));
    near(parts.reduce((x, y) => x + y), whole, 1e-12, `${a}, by the helicity of ${outs[0]}`);
  }
  // Turned by hand: the rate into every direction for one spin of a Z, added up over the sphere, is the same for all three
  const r = reactionOf(["Z"], ["e", "e~"]);
  const k = fitting(r, MZ);
  const p = MZ / 2;
  const q = Math.sqrt(p * p - particle("e").mass ** 2);
  const each = helicities("Z").map((h) => integral((c) => {
    const s = Math.sqrt(1 - c * c);
    return total(squared(r, [[MZ, 0, 0, 0], [p, q * s, 0, q * c], [p, -q * s, 0, -q * c]], k, { only: [[h]] })) / 2;
  }, -1, 1, 8) * q / (8 * PI * MZ * MZ));
  for (const v of each) near(v, total(width(r, k)), 1e-9, "over the sphere");
});

// --- amplitudes as numbers ------------------------------------------------------------------------------------------------------
test("one amplitude for each choice of spins is what helicity formulas say: muon pairs, Møller, light on electrons, annihilation, and a muon with its spin set", () => {
  const theta = 1.1;
  const [c, x] = [cos(theta), (1 + cos(theta)) / 2]; // x = −u/s for masses that do not count, and −t/s = 1 − x
  const size = ([a, b]) => hypot(a, b);
  const at = (ins, outs, E, spins) => numbersOf(ins, outs, { E, angle: theta, spins });
  const muons = (spins, E = 40) => at(["e", "e~"], ["m", "m~"], E, spins);
  const r = reactionOf(["e", "e~"], ["m", "m~"]);
  const k = fitting(r, 40, running);
  const e2 = k.e * k.e * (k.run?.(1600) ?? 1); // the charge at this energy
  near(muons("LRLR").list[0][0], e2 * (1 + c), 1e-4, "e²(1 + cos θ), hand kept");
  near(muons("RLRL").list[0][0], e2 * (1 + c), 1e-4);
  near(size(muons("LRRL").list[0]), e2 * (1 - c), 1e-4, "e²(1 − cos θ), hand changed");
  near(size(muons("LRLL").list[0]), e2 * sin(theta) * (2 * particle("m").mass / 40), 1e-4, "a muon's mass turns one hand over: e² sin θ 2m/E");
  assert.ok(size(muons("LLLR").sum) < 1e-4 * e2, "light and Z make pairs of opposite hands only");
  // The Z beside the photon: g_L² s/(s − m² + i m Γ) against e², with T₃ − Q sin²θ for the strengths.
  for (const E of [40, MZ, 150]) {
    const q = fitting(r, E, running);
    const strength = (hand) => q.gz * ((hand === "L" ? -0.5 : 0) + q.s2);
    for (const spins of ["LRLR", "RLRL", "LRRL"]) {
      const { list } = muons(spins, E);
      const [a, b] = [E * E - MZ * MZ, MZ * particle("Z").width];
      const by = (strength(spins[0]) * strength(spins[2]) * E * E) / (q.e ** 2 * (q.run?.(E * E) ?? 1) * (a * a + b * b));
      const [re, im] = [list[1][0] / list[0][0], list[1][1] / list[0][0]];
      near(re + 1, by * a + 1, 1e-3, `${spins} at ${E}, real part`);
      near(im - 1, -by * b - 1, 1e-3, `${spins} at ${E}, imaginary part`);
    }
  }
  const alike = at(["e", "e"], ["e", "e"], 2, "LLLL");
  const f = fitting(reactionOf(["e", "e"], ["e", "e"]), 2, running);
  const f2 = (q2) => f.e ** 2 * (f.run?.(q2) ?? 1);
  const [t, u] = [alike.list[0][0], alike.list[3][0]];
  assert.ok(t / u > 0, "Møller: the two add for hands that are alike");
  near(t, (2 * f2(-4 * (1 - x))) / (1 - x), 1e-5, "2e² s/|t|");
  near(u, (2 * f2(-4 * x)) / x, 1e-5, "2e² s/|u|");
  // Light: |ℳ|² is 4e⁴ (−s/u) for hands that are alike and 4e⁴ (−u/s) for those that are not.
  const e4 = (4 * PI * ALPHA) ** 2;
  near(size(at(["e", "A"], ["e", "A"], 5, "LLLL").sum) ** 2, 4 * e4 / x, 1e-5, "Compton, alike");
  near(size(at(["e", "A"], ["e", "A"], 5, "LRLR").sum) ** 2, 4 * e4 * x, 1e-5, "Compton, not alike");
  const flash = ["LRLR", "LRRL"].map((s) => size(at(["e", "e~"], ["A", "A"], 5, s).sum) ** 2);
  near(flash[0] * flash[1], 16 * e4 * e4, 1e-5, "annihilation: 4e⁴ u/t and 4e⁴ t/u");
  near(max(...flash), 4 * e4 * max(x / (1 - x), (1 - x) / x), 1e-5);
  // A muon at rest with its spin up or down z: 64 G_F² ((p − m s)·p_ν̄)(p_e·p_ν).
  const m = particle("m").mass;
  const p = placed(reactionOf(["m"], ["vm", "e", "ve~"]), null, theta);
  const dot = (a, b) => a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3];
  for (const [hand, up] of [["L", -1], ["R", 1]]) {
    near(size(numbersOf(["m"], ["vm", "e", "ve~"], { angle: theta, spins: `${hand}LLR` }).sum) ** 2, 64 * GF ** 2 * dot([m, 0, 0, -m * up], p[3]) * dot(p[2], p[1]), 1e-3, `a muon with its spin ${up}, but for the width of the W, 0.07%`);
  }
});

test("the numbers of all spins together are the |ℳ|² that the rates are made of, and momenta are kept", () => {
  for (const [ins, outs, E] of [[["e", "e~"], ["e", "e~"], 91], [["e", "e~"], ["W-", "W+"], 200], [["W+", "W-"], ["Z", "Z"], 500], [["t"], ["b", "W+"], null], [["e", "ve~"], ["m", "vm~"], 60], [["m"], ["vm", "e", "ve~"], null], [["e", "e~"], ["m", "m~", "A"], 30]]) {
    const codes = [...ins, ...outs];
    let all = [""];
    for (const code of codes) all = all.flatMap((s) => handsOf(code).map(([letter]) => s + letter));
    const its = all.map((spins) => numbersOf(ins, outs, { E, angle: 0.9, spins }));
    assert.deepEqual(its.map((it) => it.spins.map((h) => (h < 0 ? "L" : h > 0 ? "R" : "0")).join("")), all);
    const share = ins.reduce((s, c) => s * handsOf(c).length * kindOf(c).colours, 1);
    const colours = codes.includes("t") ? 3 : 1; // the numbers are for one of three choices that all give the same
    near((colours * its.reduce((s, it) => s + it.sum[0] ** 2 + it.sum[1] ** 2, 0)) / share, its[0].mean, 1e-9, codes.join(" "));
    assert.ok(its.every((it) => abs(it.mean / its[0].mean - 1) < 1e-12));
    if (its[0].area !== null) near(its[0].area, total(angular(reactionOf(ins, outs), E, 0.9, fitting(reactionOf(ins, outs), E, running))), 1e-12, "dσ/dΩ");
  }
  for (const [ins, outs, E] of [[["m"], ["vm", "e", "ve~"], null], [["e", "e~"], ["u", "g", "u~"], 200], [["H"], ["e", "e~", "m", "m~"], null], [["e", "A"], ["e", "A"], 0.01]]) {
    const p = placed({ ins, outs }, E, 0.8);
    const sum = [0, 1, 2, 3].map((i) => p.reduce((s, q, n) => s + (n < ins.length ? q[i] : -q[i]), 0));
    assert.ok(sum.every((v) => abs(v) < 1e-12 * p[0][0]), `${outs}: ${sum}`);
    p.forEach((q, n) => assert.ok(abs(q[0] ** 2 - q[1] ** 2 - q[2] ** 2 - q[3] ** 2 - kindOf([...ins, ...outs][n]).mass ** 2) < 1e-12 * q[0] ** 2 + 1e-18));
    const first = p[ins.length];
    near(first[3] / hypot(first[1], first[2], first[3]), cos(0.8), 1e-12, "the first at the angle asked for");
  }
  assert.equal(placed({ ins: ["e", "e~"], outs: ["t", "t~"] }, 200, 1), null, "not enough energy");
  assert.equal(numbersOf(["e", "e~"], ["t", "t~"], { E: 200 }), null);
  assert.equal(numbersOf(["g", "g"], ["g", "g", "g"], { E: 200 }), null, "too many colours to go through");
});

test("a number is written with as many digits as it has, and a reader can tell what it is for", () => {
  assert.deepEqual([complex([0.1462, 0]), complex([0, -2.167]), complex([0.146, -2.167]), complex([-7.213e-4, -2e-5]), complex([0, 0]), complex([1387.2, 0]), complex([2.744e-7, 0])],
    ["0.1462", "−2.167 i", "0.146 − 2.167 i", "(−7.213 − 0.200 i) × 10⁻⁴", "0", "1387", "2.744 × 10⁻⁷"]);
  assert.deepEqual([digits(0), digits(4.7189), digits(1.4e-5), digits(16390.4)], ["0", "4.719", "1.4 × 10⁻⁵", "16390"]);
  assert.deepEqual(spinsOf("L0Rx", ["e", "Z", "ve", "A"]), [-1, 0, null, null], "a neutrino has one hand only, and what is no letter is left open");
  assert.deepEqual(handsOf("W+").map(([letter]) => letter).join(""), "L0R");
  const it = numbersOf(["u", "u~"], ["g", "g"], { E: 500 });
  assert.match(coloursIn(it, ["u", "u~", "g", "g"]), /^u \w+, \S+ anti\w+, gluons \d and \d$/);
  // Interference: what the diagrams make together, over what they would make without knowing of each other.
  const zz = numbersOf(["W+", "W-"], ["Z", "Z"], { E: 1000, spins: "0000" });
  const rows = Object.fromEntries(numberRows(zz, zz.codes, { amount: String }));
  assert.equal(rows["Interference, in this gauge"], "takes away nearly all");
  assert.equal(rows["ℳ₄, contact"], complex(zz.list[3]));
  // Two for two is without a unit, a decay into two is in GeV.
  const top = numbersOf(["t"], ["b", "W+"]);
  assert.match(numberRows(top, top.codes, { amount: String })[0][1], / GeV$/);
});

test("in the sandbox energy, angle and spins are set, and the figures, the picture and the readings follow", () => {
  const run = new Run(demo, { goal: "muons", total: 10, spins: "LRLR" }, { seed: 1 });
  const said = () => Object.fromEntries(demo.tell(run.frame, run.params).rows);
  const before = said();
  assert.ok(before["ℳ₁, γ"] && before["All 3 added"] && before["|ℳ|² over all spins"]);
  run.set({ spins: "LRRL" });
  assert.notEqual(said()["ℳ₁, γ"], before["ℳ₁, γ"]);
  assert.equal(said()["|ℳ|² over all spins"], before["|ℳ|² over all spins"], "all spins are all spins");
  assert.deepEqual(run.readings.amplitudes, run.frame.numbers.list);
  run.set({ total: MZ });
  assert.match(said()["Rate at 91.2 GeV, by all"], /1.98 nb/);
  // By hand: only what is found shows its number.
  run.act("put", "ffA", 0.3, 0.5, [600, 300]);
  assert.ok(!said()["ℳ₁, γ"] && said()["All 3 added"]);
  run.act("put", "ffA", 0.7, 0.5, [600, 300]);
  assert.ok(said()["ℳ₁, γ"] && !said()["ℳ₂, Z"]);
  // Another goal starts with its own energy, and the lab picks the spins.
  run.set({ goal: "compton" });
  assert.deepEqual([run.params.total, run.params.spins, run.params.angle], [0.001, "auto", 60]);
  const places = demo.params.spins.places(run.params, run.frame);
  assert.deepEqual(places.map(([name]) => name), ["e⁻ in", "γ in", "e⁻ out", "γ out"]);
  assert.ok(places.every(([, options, now]) => options.some(([letter]) => letter === now)));
  // On a free board the diagram that somebody draws has them too, once there is energy enough.
  const free = new Run(demo, { goal: "free", total: 100 }, { seed: 1 });
  free.act("put", "ffA", 0.3, 0.5, [600, 300]);
  assert.equal(free.frame.numbers, null, "one vertex by itself keeps no energy and momentum");
  for (const params of [{ goal: "free", total: 100 }, { goal: "free", total: 0.001 }]) {
    const it = new Run(demo, params, { seed: 1 });
    assert.equal(it.frame.numbers === null, params.total < 0.01);
  }
  for (const [w, h] of [[1300, 860], [1000, 640], [390, 640]]) {
    const svg = still(demo, { params: { goal: "muons", total: 10, spins: "LRLR" }, time: 4, width: w, height: h });
    assert.equal(/>Interference</.test(svg), w > 800, `${w} × ${h}: the table stands beside the board where there is room`);
  }
});

test("levels out of the textbooks: ten reactions of the sandbox, with stars for the diagrams that are found", () => {
  assert.equal(CLASSICS.length, 10);
  assert.equal(new Set(ALL.map((l) => l.id)).size, 20);
  for (const level of CLASSICS) {
    assert.ok(goalOf(level.goal) && level.ask && level.won, level.id);
    const run = new Run(demo, { view: "levels", level: level.id }, { seed: 1 });
    const story = () => demo.tell(run.frame, run.params).story;
    assert.equal(story(), level.ask);
    const { diagrams } = reactionOf(goalOf(level.goal).ins, goalOf(level.goal).outs);
    assert.equal(run.frame.slots, diagrams.length);
    assert.equal(run.frame.stars, 0);
    // Shown by the lab, a diagram earns nothing.
    run.act("show");
    run.advance(12);
    assert.deepEqual([run.frame.given.length, run.frame.stars], [1, 0]);
    // By hand: each vertex dropped where it stands in the lab's own drawing.
    diagrams.forEach((_, i) => {
      const board = laidOut(reactionOf(goalOf(level.goal).ins, goalOf(level.goal).outs), i);
      for (const v of board.vertices) run.act("put", v.kind, v.x, v.y, [600, 300]);
      run.advance(2.5);
      run.act("clear");
    });
    const all = diagrams.every((d) => d.channel !== "u"); // a u diagram needs a line pulled across, which dropping alone does not do
    if (all) {
      assert.deepEqual([run.frame.found.length, run.frame.stars], [diagrams.length, 3], level.id);
      assert.equal(story(), level.won);
    } else assert.ok(run.frame.stars > 0, level.id);
    assert.equal(run.frame.all[level.id].share, run.frame.found.length / diagrams.length);
  }
  for (const [name, params] of Object.entries(demo.presets)) if (demo.chapters["Textbook classics"].includes(name)) assert.ok(params.view === "sandbox" && goalOf(params.goal), name);
  assert.equal(demo.chapters["Textbook classics"].length, 10);
  assert.deepEqual([0, 1 / 6, 2 / 6, 3 / 6, 5 / 6, 1].map((share) => starsIn("bhabha", share)), [0, 1, 1, 2, 2, 3]);
  assert.equal(starsIn("peak", 0.34), 2, "the first ten are measured against a rate");
  // From the last level of the first ten to the first of the others, and between the sandbox and a level, a board starts anew.
  const run = new Run(demo, { view: "levels", level: "needle" }, { seed: 1 });
  run.set(demo.buttons.find((b) => b.label === "Next level").set(run.params));
  assert.equal(run.params.level, "muon");
  assert.equal(run.frame.book.index, 11);
  run.set({ view: "sandbox" });
  assert.ok(!run.frame.book && run.frame.title === "e⁻ e⁺ → μ⁻ μ⁺");
});

test("every view stands on one of three shelves, and an address with any of them still leads there", () => {
  const { shelves, params, modes } = demo;
  assert.deepEqual(Object.keys(shelves), ["Build", "Explore", "Reference"]);
  assert.deepEqual(Object.values(shelves).flat().sort(), params[modes].options.map(([v]) => v).sort());
  for (const [view] of params[modes].options) assert.equal(new Run(demo, { view }, { seed: 1 }).params.view, view);
});

test("while the lab draws a free board by itself, the number beside it is of the diagram that is there", () => {
  const run = new Run(demo, { view: "sandbox", goal: "free", total: 100 }, { seed: 1 });
  const seen = new Set();
  for (let t = 0; t < 60; t += 0.5) {
    run.seek(t);
    const { here, is, board, numbers } = run.frame;
    if (here === null) continue;
    seen.add(here);
    assert.equal(here, is.index);
    assert.ok(numbers.list[here]);
    assert.deepEqual(board.vertices.map((v) => v.kind), laidOut(reactionOf(is.ins, is.outs), here).vertices.map((v) => v.kind), `at ${t} s`);
  }
  assert.ok(seen.size > 1, "one after the other");
});

test("left and right: how much of a particle the W meets is in its spinor, and the forces have the lab's strengths", () => {
  const k = strengths("pole");
  for (const f of ["e", "m", "u", "b", "ve"]) {
    for (const { id, left, right } of strengthsOf(f, k.s2)) {
      const boson = { A: k.e, g: k.gs, Z: k.gz, W: k.g / Math.SQRT2 }[id];
      const known = { A: strengthOf("ffA", [f], k), g: k.gs, W: k.g / Math.SQRT2 }[id] ?? strengthOf("ffZ", [f], k);
      close(boson * Math.max(Math.abs(left), Math.abs(right)), known, 1e-12);
      assert.equal(id === "W" && right !== 0, false, "the W has nothing for the right half");
    }
  }
  for (const [speed, side] of [[0.3, "matter"], [0.9, "anti"], [0, "matter"], [0.999, "matter"]]) {
    close(leftHalf("left", side, speed) + leftHalf("right", side, speed), 1, 1e-15);
    close(leftHalf("left", side, speed), leftHalf("right", swapped(side), speed), 1e-15);
  }
  // √(E ± |p|) in the two halves of the spinor that feynman.js gives an electron
  const [m, p] = [particle("m").mass, 0.2];
  const E = Math.hypot(m, p);
  close((E + p) / (2 * E), leftHalf("left", "matter", p / E), 1e-12);
  assert.ok(!exists("ve", "right", "matter") && exists("ve", "right", "anti") && exists("e", "right", "matter"));
});

test("a muon with its spin up sends its electron where the lab's own amplitudes say, and an antimuon the other way", () => {
  const { x: cosines, w: weights } = gauss(8);
  const [M, me] = [particle("m").mass, particle("e").mass];
  /** The rate at an energy share x and an angle to the spin, over all ways that the two neutrinos can go. */
  const rate = (ins, outs, up, x, theta) => {
    const r = reactionOf(ins, outs);
    const Ee = (x * (M * M + me * me)) / (2 * M);
    const pe = Math.sqrt(Ee * Ee - me * me);
    const e = [Ee, pe * Math.sin(theta), 0, pe * Math.cos(theta)];
    const q = [M - e[0], -e[1], -e[2], -e[3]];
    const w = Math.sqrt(q[0] ** 2 - q[1] ** 2 - q[2] ** 2 - q[3] ** 2);
    let sum = 0;
    for (const [i, c] of cosines.entries()) for (let j = 0; j < 8; j++) {
      const phi = (2 * Math.PI * (j + 0.5)) / 8;
      const s = Math.sqrt(1 - c * c);
      const n = [s * Math.cos(phi), s * Math.sin(phi), c].map((v) => (v * w) / 2);
      const along = n[0] * q[1] + n[1] * q[2] + n[2] * q[3];
      const boosted = (sign) => { // from the middle of the two to the muon's rest
        const e0 = (q[0] * (w / 2) + sign * along) / w;
        const f = (e0 + w / 2) / (q[0] + w);
        return [e0, ...n.map((v, i) => sign * v + f * q[i + 1])];
      };
      const table = squared(r, [[M, 0, 0, 0], e, boosted(1), boosted(-1)], strengths("weak"), { only: [[up], null, null, null] });
      sum += weights[i] * total(table);
    }
    return sum * pe;
  };
  for (const [side, ins, outs] of [["matter", ["m"], ["e", "vm", "ve~"]], ["anti", ["m~"], ["e~", "vm~", "ve"]]]) {
    for (const x of [0.3, 0.6, 0.95]) {
      const [along, against] = [rate(ins, outs, 1, x, 0.001), rate(ins, outs, 1, x, Math.PI - 0.001)];
      close((along - against) / (along + against), lean("muon", side, { lined: 1, share: x }), 2e-3);
    }
  }
});

test("the mirror: light and gluons do not mind it, the W does, and with antimatter in it nothing is left to see", () => {
  const usual = { scene: "one", matter: "e", hand: "left", side: "matter", swap: "plain", speed: 0.99, lined: 1, share: 0.9 };
  for (const f of FERMIONS) for (const hand of ["left", "right"]) for (const side of ["matter", "anti"]) {
    const plain = mirrored({ ...usual, matter: f, hand, side });
    assert.ok(!plain.same, f);
    for (const [id, image, nature] of plain.image.rows) if (id === "A" || id === "g") close(image, nature, 1e-15);
    assert.ok(mirrored({ ...usual, matter: f, hand, side, swap: "both" }).same, `${hand} ${side} ${f}`);
    if (kindOf(f).mass) assert.ok(mirrored({ ...usual, matter: f, hand, side, speed: 0 }).same, "at rest a particle has no hand");
  }
  for (const scene of ["cobalt", "muon"]) {
    const it = mirrored({ ...usual, scene, speed: 0.6 });
    assert.ok(!it.same && it.here.lean < 0 && it.image.lean === -it.here.lean && it.image.real === it.here.lean);
    assert.ok(mirrored({ ...usual, scene, speed: 0.6, swap: "both" }).same && mirrored({ ...usual, scene, lined: 0 }).same);
  }
  // Wu's numbers: about 60% lined up and 60% of light's speed
  close(mirrored({ ...usual, scene: "cobalt", speed: 0.6, lined: 0.6 }).here.lean, -0.36, 1e-12);
  close(COBALT_FASTEST, 0.787, 1e-3);
  close(jarlskog(), 3.12e-5, 1e-7);
  // Angles that are drawn come out as they should
  for (const a of [-1, -0.36, 0, 1e-9, 0.8, 1]) {
    const all = Array.from({ length: 2000 }, (_, i) => cosineAt((i + 0.5) / 2000, a));
    assert.ok(all.every((c, i) => c >= -1 - 1e-12 && c <= 1 + 1e-12 && (!i || c > all[i - 1])));
    assert.ok(Math.abs(all.filter((c) => c > 0).length / 2000 - withSpin(a)) < 1e-3);
    assert.ok(Math.abs(all.reduce((s, c) => s + c, 0) / 2000 - a / 3) < 1e-3);
  }
});

test("the mirror view and the table of particles say and draw what hand they show", () => {
  const at = (params) => new Run(demo, { view: "mirror", ...params }, { seed: 1 });
  const told = (run) => demo.tell(run.frame, run.params);
  assert.match(told(at({})).story, /The W hardly feels/);
  assert.match(told(at({ matter: "ve" })).story, /has never been seen/);
  assert.match(told(at({ matter: "ve", hand: "right" })).story, /There is no right-handed electron neutrino/);
  assert.match(told(at({ swap: "both" })).story, /right-handed positron/);
  assert.match(told(at({ speed: 0.2 })).story, /slower than light/);
  assert.match(told(at({ scene: "cobalt" })).story, /Wu and others/);
  assert.match(told(at({ scene: "cobalt", lined: 0 })).story, /nothing odd/);
  assert.equal(demo.readings(at({ matter: "u" }).frame, at({ matter: "u" }).params).nature < 0.01, true);
  for (const params of [{}, { scene: "cobalt" }, { scene: "muon", swap: "both" }, { matter: "ve" }, { side: "anti", matter: "b" }]) for (const [w, h] of [[360, 420], [1000, 640], [640, 220]]) {
    const svg = still(demo, { params: { view: "mirror", ...params }, width: w, height: h });
    assert.ok(!/NaN|undefined/.test(svg), JSON.stringify([params, w, h]));
  }
  const table = (params) => still(demo, { params: { view: "particles", ...params }, width: 1000, height: 640 });
  const marks = (svg) => (svg.match(/>W<\/text>/g) ?? []).length;
  assert.equal(marks(table({ hand: "left" })) - marks(table({ hand: "right" })), 12, "a W stands beside all that it feels");
  assert.equal(marks(table({ hand: "right", side: "anti" })), marks(table({ hand: "left" })));
  assert.equal((table({ hand: "right" }).match(/>not there</g) ?? []).length, 3);
  const weak = (params) => demo.readings({}, { particle: "e", hand: "left", side: "matter", view: "particles", ...params }).weak;
  assert.deepEqual([weak({}), weak({ hand: "right" }), weak({ side: "anti" }), weak({ side: "anti", hand: "right" }), weak({ particle: "u" })], [-0.5, 0, 0, 0.5, 0.5]);
});

test("only the sum of the diagrams is the same in every gauge, and dσ/dΩ of two alike counts either of them", () => {
  // A photon's polarisation with some of its momentum added: the amplitudes are linear in it.
  const reaction = reactionOf(["e", "A"], ["e", "A"]);
  const at = (options) => amplitudes(reaction, collide(reaction, 1, PI / 3), fitting(reaction, 1), options).terms[0];
  const left = { only: [[-1], [-1], [-1], [-1]] };
  const [plain, shift] = [at(left), at({ ...left, pure: 1 })];
  const moved = plain.map((v, i) => v + 2 * shift[i]); // the shift by itself is k over its energy of ½ GeV
  [[plain, [-0.159, -0.053]], [moved, [0.101, -0.312]]].forEach(([it, told]) => told.forEach((v, i) => assert.ok(abs(it[2 * i] - v) < 5e-4, "as the guide tells")));
  assert.ok(abs(plain[0] + plain[2] - moved[0] - moved[2]) < 1e-12 && abs(plain[1] + plain[3] - moved[1] - moved[3]) < 1e-12, "the sum stays");
  assert.ok(plain[0] * plain[2] > 0 && moved[0] * moved[2] < 0, "and what each gives, and the angle between them, does not");
  for (const [ins, outs, times] of [[["e", "e~"], ["m", "m~"], 1], [["e", "e~"], ["A", "A"], 2]]) {
    const r = reactionOf(ins, outs);
    const sphere = 2 * PI * integral((c) => numbersOf(ins, outs, { E: 10, angle: Math.acos(c) }).area, -0.9, 0.9, 24);
    near(sphere, times * total(crossSection(r, 10, fitting(r, 10, running), { cut: 0.9 })), 1e-6, `${outs}`);
    const rows = numberRows(numbersOf(ins, outs, { E: 10 }), [...ins, ...outs], { amount: String }).map(([name]) => name);
    assert.ok(rows.includes(times === 2 ? "dσ/dΩ for either of the two" : "dσ/dΩ at this angle"));
  }
});

test("what is said of antimatter is what the picture shows: charges, where positrons go, and why neither side has a neutrino", () => {
  const row = (params, name) => demo.tell({}, new Run(demo, { view: "particles", ...params }, { seed: 1 }).params).rows.find(([k]) => k === name)[1];
  assert.deepEqual(["Charge", "Lepton number"].map((k) => row({ particle: "e", side: "anti" }, k)), ["+1", "−1"]);
  assert.deepEqual(["Charge", "Lepton number"].map((k) => row({ particle: "e" }, k)), ["−1", "+1"]);
  assert.deepEqual(["matter", "anti"].map((side) => [row({ particle: "u", side }, "Charge"), row({ particle: "u", side }, "Baryon number")]), [["+0.67", "+⅓"], ["−0.67", "−⅓"]]);
  assert.equal(row({ particle: "Z", side: "anti" }, "Charge"), "0");
  const told = (params) => {
    const run = new Run(demo, { view: "mirror", ...params }, { seed: 1 });
    return { ...demo.tell(run.frame, run.params), lean: run.frame.here.lean };
  };
  // The story and the figure name the side that more go to, and what goes there, for every setting.
  for (const scene of ["cobalt", "muon"]) for (const side of ["matter", "anti"]) for (const share of [0.2, 0.9]) for (const swap of ["plain", "both"]) {
    const it = told({ scene, side, share, swap, speed: 0.6, lined: 0.6 });
    const [way, who] = [it.lean > 0 ? "along" : "against", side === "matter" ? "electrons" : "positrons"];
    assert.equal(it.figure[1], `of the ${who} here leave ${way} the spin`);
    assert.ok(parseFloat(it.figure[0]) > 50);
    if (swap === "plain") {
      assert.ok(it.story.includes(`${who} l`) && !it.story.includes(side === "matter" ? "positrons" : "electrons"), it.story);
      assert.ok(it.story.indexOf(way) >= 0 && (scene === "muon" && share < 0.5 || it.story.indexOf(way) < it.story.indexOf(way === "along" ? "against" : "along")), it.story);
    } else assert.ok(it.story.includes(`its ${side === "matter" ? "positrons" : "electrons"}`), it.story);
  }
  assert.match(told({ scene: "muon", side: "matter", share: 0.9, lined: 0 }).story, /point every way/);
  assert.match(told({ scene: "muon", share: 0.5, lined: 1 }).story, /half of the most energy/);
  assert.match(told({ scene: "cobalt", speed: 0, lined: 1 }).story, /slow/);
  assert.match(told({ matter: "ve", hand: "right", swap: "both" }).story, /Nothing stands on either side/);
  assert.match(told({ matter: "ve", hand: "right" }).story, /The mirror shows one that there is/);
});

test("a reaction can be taken to MadGraph and FeynCalc, with the numbers that make them agree", () => {
  // The part of the page that has the file is a grid, which shows even when it is hidden, unless the style says otherwise.
  assert.match(readFileSync(new URL("../../../demos/style.css", import.meta.url), "utf8"), /\.bench\[hidden\][^{}]*\{ display: none; \}/);
  const mad = handoff("madgraph", ["e", "e~"], ["m", "m~"], { E: 91.1879 });
  assert.equal(mad.file, "qmkit_e_ebar_to_mu_mubar.mg5");
  assert.match(mad.text, /^import model sm-full\ngenerate e- e\+ > mu- mu\+ QCD<=99 QED<=99$/m);
  // The W's mass that MadGraph works out from its three numbers is the lab's, and the sum over quarks that mix is right to λ⁴.
  const card = Object.fromEntries([...mad.text.matchAll(/^set param_card (\w+ \d+) (\S+)/gm)].map(([, name, v]) => [name, +v]));
  const [alpha, G, Z] = [1 / card["sminputs 1"], card["sminputs 2"], card["mass 23"]];
  near(Math.sqrt(Z * Z / 2 + Math.sqrt(Z ** 4 / 4 - (alpha * Math.PI * Z * Z) / (G * Math.SQRT2))), MW, 1e-8);
  const [lam, A] = [card["wolfenstein 1"], card["wolfenstein 2"]];
  near(A * lam * lam, CKM.cb[0], 1e-9);
  near(A * lam ** 3 * Math.hypot(card["wolfenstein 3"], card["wolfenstein 4"]), Math.hypot(...CKM.ub), 1e-9);
  // What MadGraph 3.6.3 gives for these files, and its error: tests/symbolic/standard-model-madgraph.mjs holds |ℳ|² itself.
  for (const [ins, outs, E, theirs, error] of [
    [["e", "e~"], ["m", "m~"], 91.1879, 2006, 0.652], [["e", "e~"], ["e", "e~"], 91.1879, 2209, 1.361], [["u", "u~"], ["m", "m~"], 40, 8.74, 0.0037], [["e", "e~"], ["A", "A"], 10, 2660, 1.514],
    [["g", "g"], ["g", "g"], 500, 3448, 3.51], [["u", "u~"], ["g", "g"], 500, 73.64, 0.051], [["e", "e~"], ["W-", "W+"], 200, 19.32, 0.0456], [["m"], ["vm", "e", "ve~"], null, 3e-19, 5.35e-22],
  ]) {
    const it = expected(ins, outs, { E });
    assert.ok(Math.abs((it.sigma ?? it.width) - theirs) < 3 * error, `${ins} > ${outs}: ${it.sigma ?? it.width} and ${theirs}`);
  }
  const calc = handoff("feyncalc", ["t"], ["b", "W+"]);
  assert.match(calc.text, /\{F\[3, \{3\}\]\} -> \{F\[4, \{3\}\], -V\[3\]\}/);
  assert.match(calc.text, /SMP\["V_tb", -I\] -> 0\.999/);
  assert.match(handoff("feyncalc", ["u", "u~"], ["g", "g"], { E: 500 }).text, /DoPolarizationSums\[#, k1, k2\]&/);
  // Every reaction of the sandbox can go to both, and every bracket in the file is closed.
  for (const { ins, outs, E } of GOALS) for (const program of Object.keys(PROGRAMS)) {
    const { text } = handoff(program, ins, outs, { E });
    for (const [open, close] of ["()", "[]", "{}"]) assert.equal(text.split(open).length, text.split(close).length, `${program} ${ins} > ${outs}`);
    assert.doesNotMatch(text, /undefined|NaN|null|Infinity/);
  }
  // Light that goes out with two others has no rate without cuts, so nothing in the file asks for one, and the panel says what comes instead.
  for (const [ins, outs, E, alike] of [[["e", "e~"], ["m", "m~", "A"], 200, 1], [["u", "u~"], ["g", "g", "g"], 800, 6], [["Z"], ["e", "e~", "A"], null, 1]]) {
    const { text, says } = handoff("madgraph", ins, outs, { E });
    assert.match(text, /^output standalone /m);
    assert.doesNotMatch(text, /σ|Γ|no_parton_cut|ebeam/);
    assert.match(says, /no rate/);
    near(+/\|M\|\^2 = (\S+)/.exec(text)[1], expected(ins, outs, { E }).mean / alike, 1e-10);
    assert.equal(text.match(/^#   \S+ +(\S+ +){3}\S+$/gm).length, ins.length + outs.length, "a momentum for each line");
  }
  const many = handoff("feyncalc", ["e", "e~"], ["m", "m~", "A"], { E: 200 });
  assert.doesNotMatch(many.text, /squared|The lab: /);
  assert.match(many.says, /stops before the square/);
  assert.equal(handoff("madgraph", ["e", "e~"], ["W-", "W+"], { E: 100 }), null, "too little energy");
  assert.equal(handoff("madgraph", ["e"], ["m", "A"]), null, "no such diagram");
  assert.deepEqual([["u", "u~"], ["g", "g"], ["g", "g", "g"], ["g", "g", "g", "g"], ["g", "u", "g", "u"]].map(share), [1, 2, 6, 24, 4]);
});
