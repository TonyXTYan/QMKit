// The physics behind demos/, without its page: what the captions claim is what the simulations do.
//
//     node tests/js/demos.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import {
  Atom, BELL, BellRun, CAT, CatState, DoubleSlit, Qubit, Tunnelling, atomicUnits, carpetState, carpetTexture, fringePhase, measure, rabiCurve, ramseyCurve,
  returned, sampleRow, sequence,
} from "../../demos/sim.js";
import * as qm from "../../js/qmkit.js";

const finish = (scene) => {
  while (scene.t < scene.tEnd) scene.advance(20);
  return scene;
};
const total = (a) => a.reduce((s, v) => s + v, 0);
const seeded = (seed) => () => (seed = (seed * 48271) % 2147483647) / 2147483647;

for (const params of [{}, { height: 9, angle: 25 }, { energy: 9, height: 6, size: 1 }, { shape: "double", size: 0.4, energy: 3 }]) {
  test(`tunnelling agrees with the closed form: ${JSON.stringify(params)}`, { concurrency: true }, () => {
    const s = finish(new Tunnelling(params));
    const { before, inside, beyond } = s.shares();
    assert.ok(Math.abs(before + inside + beyond - 1) < 1e-9, "every bit of probability is somewhere");
    assert.ok(Math.abs(beyond - s.expected) < 0.006, `got ${beyond}, closed form ${s.expected}`);
  });
}

test("a pillar scatters without losing probability", () => {
  const s = finish(new Tunnelling({ shape: "pillar", size: 2, height: 14 }));
  assert.ok(Math.abs(total(Object.values(s.shares())) - 1) < 1e-9);
  assert.equal(s.expected, null);
});

test("two slits make fringes at about λD/d, and one slit makes none", () => {
  const both = finish(new DoubleSlit());
  const one = finish(new DoubleSlit({ open: "upper" }));
  const p = both.clicks();
  const { y, ny } = both.grid;
  assert.ok(Math.abs(total(both.absorbed) * both.grid.dA + both.grid.norm(both.psi) ** 2 - 1) < 1e-9);
  const peaks = [];
  for (let j = 1; j < ny - 1; j++) if (Math.abs(y[j]) < 8 && p[j] > p[j - 1] && p[j] >= p[j + 1]) peaks.push(y[j]);
  assert.equal(peaks.length, 3);
  assert.ok(Math.abs(peaks[1]) < both.grid.dy);
  assert.ok(Math.abs(peaks[2] / both.fringe - 1) < 0.15, `spacing ${peaks[2]}, λD/d = ${both.fringe}`);
  const near = (scene, at) => scene.clicks()[scene.grid.y.findIndex((v) => v >= at)];
  assert.ok(near(both, both.fringe / 2) < 0.1 * near(both, 0), "a dark band beside the bright one");
  assert.ok(near(one, both.fringe / 2) > 0.8 * near(one, 0), "which fills in with one slit shut");
});

test("dots follow the probability they are drawn from", () => {
  const random = seeded(5);
  const weights = [0.1, 0, 0.4, 0.2, 0.3];
  const y = [0, 1, 2, 3, 4];
  const n = 40000;
  const seen = [0, 0, 0, 0, 0];
  for (let i = 0; i < n; i++) seen[Math.round(sampleRow(weights, 1, y, 1, random))]++;
  seen.forEach((c, i) => assert.ok(Math.abs(c / n - weights[i]) < 0.01, `row ${i}: ${c / n}`));
  assert.equal(seen[1], 0);
});

test("the carpet revives, and is mirrored at half time", () => {
  const { state, period, kept } = carpetState({ x0: 0.3, sigma: 0.03, momentum: 4 });
  assert.ok(kept > 0.9999);
  assert.ok(Math.abs(returned(state, period) - 1) < 1e-9 && returned(state, period / 2) < 1e-3);
  const n = 200;
  const density = (t) => {
    const d = carpetTexture(state, t, t, 1, n);
    return Array.from({ length: n }, (_, i) => d[2 * i] ** 2 + d[2 * i + 1] ** 2);
  };
  const start = density(0);
  density(period / 2).reverse().forEach((v, i) => assert.ok(Math.abs(v - start[i]) < 1e-3));
  // From the middle of the box only odd levels take part, and the packet is back eight times sooner.
  const middle = carpetState({ x0: 0.5, sigma: 0.04 });
  assert.ok(Math.abs(returned(middle.state, middle.period / 8) - 1) < 1e-6);
});

// --- Aharonov-Bohm ------------------------------------------------------------------------------------------------------------
test("flux the electron never meets moves the fringes by 2πΦ/(h/e), and a whole quantum moves nothing", () => {
  const plain = finish(new DoubleSlit({ flux: 0 }));
  const { y } = plain.grid;
  const before = plain.clicks();
  const peak = Math.max(...before);
  const middle = y.findIndex((v) => v === 0);
  for (const flux of [0.25, 0.5, 1]) {
    const run = finish(new DoubleSlit({ flux }));
    const after = run.clicks();
    const moved = fringePhase(after, before, y, plain.fringe);
    const off = Math.abs(((moved - 360 * flux + 540) % 360) - 180);
    assert.ok(off < 1.5, `flux ${flux}: moved ${moved}°`);
    assert.ok(run.inTube < 1e-6, `chance of being in the field ${run.inTube}`);
    assert.ok(Math.abs(total(after) / total(before) - 1) < 1e-3, "the flux moves the fringes and stops nothing");
    if (flux === 1) after.forEach((v, j) => assert.ok(Math.abs(v - before[j]) < 1e-4 * peak));
    if (flux === 0.5) assert.ok(after[middle] < 1e-3 * before[middle], "the brightest place goes dark");
    // The page's own comparison run is the same thing.
    run.report().without.forEach((v, j) => assert.ok(Math.abs(v - before[j]) < 1e-12));
  }
});

// --- the cat ------------------------------------------------------------------------------------------------------------------
test("the cat loses its interference long before its energy, and ends as an either-or", () => {
  const cat = new CatState({ alpha: 2.5, loss: 0.05 });
  const start = cat.at(0);
  assert.equal(start.coherence, 1);
  assert.ok(start.lowest < -0.7 && Math.abs(start.purity - 1) < 1e-9);
  assert.ok(Math.abs(cat.at(1).energy - 0.95) < 1e-12, "5% of the energy goes each turn");
  const { interference, energy } = cat.halves();
  assert.ok(Math.abs(cat.at(interference).coherence - 0.5) < 1e-9 && Math.abs(cat.at(energy).energy - 0.5) < 1e-9);
  assert.ok(energy / interference > 11 && energy / interference < 13, "about 2|α|² = 12.5 times sooner");
  const end = cat.at(CAT.turns);
  assert.ok(end.lowest > -0.03 && end.coherence < 0.02 && Math.abs(end.purity - 0.5) < 0.01);
  const dA = cat.grid.dx * cat.grid.dy;
  for (const state of [start, end]) assert.ok(Math.abs((total(state.data) * dA) / Math.PI - 1) < 1e-3, "πW adds up to 1 on the map shown");
  // Riding along, the hills stay on the x axis: the picture is even in p.
  const n = CAT.n;
  const { data } = cat.at(1.37, true);
  const peakAt = data.reduce((best, v, q) => (v > data[best] ? q : best), 0) / 2;
  assert.ok(Math.abs(cat.x[peakAt % n]) < cat.grid.dx, "still at p = 0 after 1.37 turns");
  assert.equal(new CatState({ loss: 0 }).halves(), null);
});

// --- hydrogen -----------------------------------------------------------------------------------------------------------------
test("the hydrogen cloud beats at the frequency of the light it can give off", () => {
  const u = atomicUnits();
  assert.ok(Math.abs(u.energy - 27.211386) < 1e-5 && Math.abs(u.length - 0.0529177) < 1e-6 && Math.abs(u.time - 0.0241888) < 1e-6);
  const atom = new Atom({ first: [2, 1, 0], second: [3, 2, 0] });
  const nm = u.hc / (Math.abs(atom.turn) * u.energy);
  assert.ok(Math.abs(nm - 656.11) < 0.05, `Hα without the nucleus's motion: ${nm} nm`);
  assert.ok(Math.abs((atom.period * u.time * 299.792458) / nm - 1) < 1e-9);
  // The mean position from the picture's own tables, by adding up |ψ|² z, against the matrix element.
  const { radius } = atom;
  const [nr, nu] = [1024, 512];
  for (const t of [0, 0.2 * atom.period, 0.5 * atom.period]) {
    const c = Math.cos(atom.turn * t);
    let norm = 0;
    let z = 0;
    for (let i = 0; i < nr; i++) {
      const r = (radius * i) / (nr - 1);
      for (let j = 0; j < nu; j++) {
        const cos = (2 * j) / (nu - 1) - 1;
        const [a, b] = [0, 1].map((k) => atom.radial[2 * i + k] * atom.polar[2 * j + k]);
        const w = (a * a + b * b + 2 * a * b * c) * r * r * (j === 0 || j === nu - 1 ? 0.5 : 1);
        norm += w;
        z += w * r * cos;
      }
    }
    const dV = 2 * Math.PI * (radius / (nr - 1)) * (2 / (nu - 1));
    assert.ok(Math.abs(norm * dV - 1) < 0.004, `the cloud shown holds ${norm * dV}`);
    assert.ok(Math.abs(z * dV - atom.mean(t)[2]) < 0.06, `⟨z⟩ ${z * dV}, matrix element ${atom.mean(t)[2]}`);
  }
  assert.equal(new Atom({ first: [2, 0, 0], second: [2, 1, 0] }).period, null, "equal energies do not beat");
  assert.deepEqual(new Atom({ first: [1, 0, 0], second: [3, 2, 0] }).mean(1), [0, 0, 0], "s and d have no swing between them");
  // m differs by one: the middle of the cloud goes round z instead.
  const round = new Atom({ first: [2, 1, 1], second: [3, 2, 2] });
  const radii = [0, 0.1, 0.35].map((s) => Math.hypot(...round.mean(s * round.period)));
  assert.ok(radii.every((r) => Math.abs(r - radii[0]) < 1e-9 && r > 1));
});
test("the flat slice shows the same ψ as the tables", () => {
  const atom = new Atom({ first: [2, 1, 1], second: [3, 2, 0], share: 0.3 });
  const n = 20;
  const t = 0.3 * atom.period;
  const out = atom.slice(t, n);
  const h = qm.hydrogen();
  const [i, j] = [14, 5]; // z, x
  const [z, x] = [i, j].map((q) => atom.radius * ((2 * q + 1) / n - 1));
  const a = h.psi([2, 1, 1], x, 0, z);
  const b = h.psi([3, 2, 0], x, 0, z);
  const [c, s] = [Math.cos(atom.turn * t), -Math.sin(atom.turn * t)];
  assert.ok(Math.abs(out[2 * (i * n + j)] * atom.scale - (a.re * Math.sqrt(0.7) + b.re * Math.sqrt(0.3) * c)) < 1e-8);
  assert.ok(Math.abs(out[2 * (i * n + j) + 1] * atom.scale - b.re * Math.sqrt(0.3) * s) < 1e-8);
});

// --- the qubit ----------------------------------------------------------------------------------------------------------------
test("stepping the qubit through a pulse sequence lands on the closed forms", () => {
  for (const mode of ["rabi", "ramsey"]) {
    const set = { rabi: 1.3, detuning: -0.45, wait: 1.7, window: 2.2 };
    const plan = sequence(mode, set);
    const qubit = new Qubit();
    for (let piece; (piece = plan.along(qubit.t)); ) qubit.advance(Math.min(0.013, piece.left), { rabi: piece.on ? set.rabi : 0, detuning: set.detuning });
    assert.ok(Math.abs(qubit.t - plan.total) < 1e-9);
    const want = mode === "rabi" ? rabiCurve(set, set.window) : ramseyCurve(set, set.detuning);
    assert.ok(Math.abs(qubit.p1 - want) < 1e-9, `${mode}: ${qubit.p1}, closed form ${want}`);
  }
  assert.ok(Math.abs(measure(0.3, 40000, seeded(7)) - 0.3) < 0.01);
});

// --- the Bell test --------------------------------------------------------------------------------------------------------------
test("simulated pairs reach 2√2, and a hidden direction stops at 2", () => {
  const quantum = new BellRun();
  quantum.fire(40000, seeded(11));
  const q = quantum.estimate();
  assert.ok(Math.abs(quantum.limit - BELL.quantum) < 1e-12);
  assert.ok(Math.abs(q.S - BELL.quantum) < 4 * q.sigmaS && q.S - 2 > 40 * q.sigmaS, `S = ${q.S} ± ${q.sigmaS}`);
  assert.equal(quantum.n, total(quantum.counts.flat()));
  quantum.counts.forEach((row) => assert.ok(Math.abs(total(row) - 10000) < 400, "each pair of settings gets its share"));
  // Neither side can tell what the other chose: each finds + half the time at every setting.
  quantum.counts.forEach(([pp, pm, mp, mm]) => {
    assert.ok(Math.abs((pp + pm) / (pp + pm + mp + mm) - 0.5) < 0.02 && Math.abs((pp + mp) / (pp + pm + mp + mm) - 0.5) < 0.02);
  });

  const local = new BellRun({ source: "local" });
  local.fire(40000, seeded(5));
  const l = local.estimate();
  assert.ok(Math.abs(local.limit - 2) < 1e-12 && Math.abs(l.S - 2) < 4 * l.sigmaS, `S = ${l.S} ± ${l.sigmaS}`);
  local.expected.forEach((e, i) => assert.ok(Math.abs(e - l.E[i]) < 4 * l.sigmaE[i], `correlation ${i}`));

  const noisy = new BellRun({ visibility: 0.5 });
  assert.ok(Math.abs(noisy.limit - Math.SQRT2) < 1e-12);
  const marks = quantum.history.map(([n]) => n);
  assert.ok(marks[0] === 10 && marks.length < 500 && marks.every((n, i) => i === 0 || n > marks[i - 1]));
});
