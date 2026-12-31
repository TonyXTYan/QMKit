// The physics behind demos/, without its page: what the captions claim is what the simulations do.
//
//     node tests/js/demos/sim.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import {
  Atom, BELL, BellRun, CAT, CatState, DoubleSlit, ERASER, EraserRun, GHOST, GhostRun, OBJECTS, Qubit, TESLA, Tunnelling, atomicUnits, carpetState, carpetTexture, fades, fringePhase, measure, rabiCurve, rabiFading, ramseyCurve, ramseyFading,
  returned, sampleRow, sequence,
} from "../../../demos/parts/sim.js";
import * as qm from "../../../js/qmkit.js";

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

test("each way to work the wall out is as far off as the lab says, with the wall that is hardest for it", { concurrency: true }, () => {
  const off = (params) => { const s = finish(new Tunnelling(params)); return Math.abs(s.shares().beyond - s.expected); };
  const [thin, twice] = [{ size: 0.2, height: 16, energy: 7, sigma: 3 }, { shape: "double", height: 12, size: 0.3 }];
  for (const [how, most, params] of [[{ grid: "coarse", steps: 1 }, 0.08, twice], [{ grid: "coarse", steps: 1 }, 0.02, {}], [{ grid: "usual", steps: 2 }, 0.03, thin], [{ grid: "usual", steps: 1 }, 0.016, thin], [{ grid: "fine", steps: 2 }, 0.01, { shape: "double", size: 0.2, height: 16, gap: 3, sigma: 1, energy: 9 }]]) {
    const found = off({ ...params, ...how });
    assert.ok(found < most && found > most / 3, `${JSON.stringify({ ...params, ...how })}: ${found} of the wave, and the lab says ${most}`);
  }
});

test("the closed form for two walls finds resonances far narrower than its steps", () => {
  // The exact shares, from a sum over a million wave numbers. 1200 of them, evenly spaced, gave 0.0076 for the first.
  for (const [params, share] of [[{ energy: 9, height: 16, size: 1, gap: 5, sigma: 1 }, 0.0026154], [{ energy: 2.92, height: 9, size: 0.8, gap: 3, sigma: 1.5 }, 0.0081839]]) assert.ok(Math.abs(new Tunnelling({ shape: "double", ...params }).expected - share) < 3e-5, JSON.stringify(params));
});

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

test("how fine the steps are changes neither the screen nor the edges", () => {
  // The mask that absorbs acts once in a step. If each took the same, however short, a grid twice as fine would have a screen twice as strong, and other fringes on it.
  const share = (p) => p.map((v) => v / total(p));
  const [usual, ...shorter] = [1, 0.5, 0.25].map((steps) => finish(new DoubleSlit({ grid: "coarse", steps })).clicks());
  for (const other of shorter) {
    const [a, b] = [share(other), share(usual)];
    const elsewhere = total(a.map((v, j) => Math.abs(v - b[j]))) / 2;
    assert.ok(elsewhere < 0.01, `${(100 * elsewhere).toFixed(2)} dots in 100 land elsewhere`);
    assert.ok(Math.abs(total(other) / total(usual) - 1) < 0.01, "as many get through");
  }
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

// --- the quantum eraser ----------------------------------------------------------------------------------------------------------
/** χ² per bin of counts against what they tend to, over the bins that expect at least five. */
const misfit = (counted, expected) => {
  const use = [...counted.keys()].filter((i) => expected[i] >= 5);
  return use.reduce((s, i) => s + (counted[i] - expected[i]) ** 2 / expected[i], 0) / use.length;
};

test("sorted by the partner's answer the dots make fringes and anti-fringes, which add back to none", () => {
  const run = new EraserRun({ separation: 0.35, turn: 30, phase: 70, coherence: 0.9 });
  run.fire(40000, { random: seeded(11) });
  const { sorted, all } = run.contrast();
  assert.ok(Math.abs(run.visibility - 0.9 * Math.sin(Math.PI / 3)) < 1e-12);
  assert.ok(Math.abs(sorted.value - run.visibility) < 4 * sorted.error && sorted.error < 0.01, `${sorted.value} ± ${sorted.error}`);
  assert.ok(Math.abs(all.value) < 4 * all.error, `${all.value} ± ${all.error}`);
  run.all.forEach((v, i) => assert.equal(v, run.sorted[0][i] + run.sorted[1][i]));
  const step = (2 * ERASER.reach) / ERASER.bins;
  const fine = Float64Array.from({ length: ERASER.bins * 20 }, (_, i) => ((i + 0.5) * step) / 20 - ERASER.reach);
  const c = run.curves(fine, run.n);
  const perBin = (v) => Float64Array.from({ length: ERASER.bins }, (_, i) => total(v.subarray(20 * i, 20 * i + 20)) / 20);
  for (const [counted, curve] of [[run.all, c.all], [run.sorted[0], c.plus], [run.sorted[1], c.minus]]) {
    const off = misfit(counted, perBin(curve));
    assert.ok(off > 0.5 && off < 1.6, `χ² per bin ${off}`);
  }
});

test("every signal lands before its partner is asked anything, so no question moves a dot", () => {
  const landed = [[0, 0], [45, 0], [45, 180], [20, 77]].map(([turn, phase]) => {
    const run = new EraserRun({ turn, phase });
    run.fire(3000, { later: true, random: seeded(5) });
    return run;
  });
  for (const run of landed) assert.deepEqual(run.x, landed[0].x);
  // The same dots, asked for the path or for the phase: only their sorting differs.
  const [run] = landed;
  run.ask(45, 90);
  const before = run.x.slice(0, run.kept);
  assert.deepEqual([run.waiting, run.kept, run.n], [3000, 3000, 3000]);
  run.measure(seeded(9));
  assert.equal(run.waiting, 0);
  assert.deepEqual(run.x.slice(0, run.kept), before);
  const { sorted, all } = run.contrast();
  assert.ok(Math.abs(sorted.value - 1) < 4 * sorted.error + 0.02 && Math.abs(all.value) < 4 * all.error);
  assert.deepEqual(total(run.all), 3000);
  run.fire(100, { later: true });
  run.ask(0, 0);
  assert.deepEqual([run.waiting, run.kept, total(run.all)], [100, 100, 100], "answered pairs are spent, waiting ones stay");
});

test("with the path only copied, or read, nothing brings the fringes out", () => {
  for (const settings of [{ coherence: 0, turn: 45 }, { coherence: 1, turn: 0 }, { coherence: 1, turn: 90 }]) {
    const run = new EraserRun(settings);
    run.fire(20000, { random: seeded(21) });
    const { sorted } = run.contrast();
    assert.ok(run.visibility < 1e-12 && Math.abs(sorted.value) < 4 * sorted.error, JSON.stringify(settings));
  }
});

test("partners wait only while there is room for them", () => {
  const run = new EraserRun();
  run.fire(ERASER.room + 500, { later: true });
  assert.deepEqual([run.n, run.kept, run.waiting], [ERASER.room, ERASER.room, ERASER.room]);
  run.measure();
  run.fire(500);
  assert.deepEqual([run.n, run.kept, run.waiting], [ERASER.room + 500, ERASER.room, 0], "counted, though no longer kept one by one");
});

// --- ghost imaging -----------------------------------------------------------------------------------------------------------------
for (const [source, plane] of [["entangled", "position"], ["entangled", "momentum"], ["classical", "position"], ["classical", "momentum"], ["thermal", "position"], ["thermal", "momentum"]]) {
  test(`ghost imaging counts what the closed form expects: ${source}, ${plane}`, () => {
    const run = new GhostRun({ source, plane, delta: 0.2 });
    run.fire(source === "thermal" ? 1500000 : 120000, seeded(31));
    assert.ok(Math.abs(run.clicks / run.sent - run.chance) < 4 * Math.sqrt(run.chance / run.sent));
    const { counted, expected } = run.columns();
    const off = misfit(counted, expected);
    assert.ok(off > 0.5 && off < 1.7, `χ² per column ${off}`);
    // How much more light the camera keeps where the object is open than the beam alone would put there.
    const { pixels } = GHOST;
    const inside = (x, y) => OBJECTS.F.some(([x0, x1, y0, y1]) => x > x0 && x < x1 && y > y0 && y < y1);
    const share = (image, way) => {
      let part = 0;
      run.centres.forEach((x, i) => run.centres.forEach((y, j) => (part += inside(way * x, way * y) ? image[i * pixels + j] : 0)));
      return part / total(image);
    };
    const gain = (way) => share(run.kept, way) / share(run.every, way);
    const [upright, inverted] = [gain(1), gain(-1)];
    if (plane === "momentum" && source === "entangled") assert.ok(inverted > 3 && upright < inverted / 2 && run.upsideDown);
    else if (plane === "momentum" && source === "classical") assert.ok(Math.abs(upright - 1) < 0.05 && Math.abs(inverted - 1) < 0.05 && run.genuine === 0);
    else if (source === "thermal") {
      // Every kept photon counts here, most of them by chance, so the image is a few per cent on top of the beam.
      const beam = run.pairs.beam(plane, run.centres.map((v) => v / run.lens), run.centres.map((v) => v / run.lens));
      const should = share(run.expected, 1) / share(beam, 1);
      assert.ok(Math.abs(upright - should) < 0.012 && should > 1.05 && should < 1.2, `gain ${upright}, expected ${should}`);
      assert.ok(run.genuine > 0.02 && run.genuine < 0.1 && !run.upsideDown);
      const extra = run.picture(true);
      const [on, off] = [true, false].map((want) => {
        const all = [];
        run.centres.forEach((x, i) => run.centres.forEach((y, j) => Math.hypot(x, y) < 1.4 && inside(x, y) === want && all.push(extra[i * pixels + j])));
        return total(all) / all.length;
      });
      assert.ok(on > 4 * Math.abs(off), `less chance: ${on} where it is open and ${off} where it is not`);
    } else assert.ok(upright > 3 && run.genuine === 1);
  });
}

test("only entanglement beats the bound that a sharp image in both planes sets", () => {
  assert.ok(Math.abs(new GhostRun({ source: "entangled", delta: 0.1 }).pairs.product - 0.05) < 1e-12);
  for (const source of ["classical", "thermal"]) assert.ok(new GhostRun({ source, delta: 0.1 }).pairs.product > 1 - 1e-12);
  const [near, far] = ["position", "momentum"].map((plane) => new GhostRun({ plane }));
  assert.ok(Math.abs(near.blur - far.blur) < 1e-12 && Math.abs(near.chance - far.chance) < 1e-12, "the lens keeps the two pictures alike");
});

test("a dip in the ground lets through what its closed form says", { concurrency: true }, () => {
  const s = finish(new Tunnelling({ shape: "well", height: 12, size: 0.5, energy: 2 }));
  assert.ok(s.expected < 0.9, "some of it is turned back");
  assert.ok(Math.abs(s.shares().beyond - s.expected) < 0.008, `got ${s.shares().beyond}, closed form ${s.expected}`);
});
test("several slits stand evenly round the middle", () => {
  assert.deepEqual(new DoubleSlit({ count: 3, separation: 4, width: 1 }).slits, [[3.5, 4.5], [-0.5, 0.5], [-4.5, -3.5]]);
  assert.deepEqual(new DoubleSlit({ open: "upper", count: 5 }).slits, new DoubleSlit({ open: "upper" }).slits);
});

test("spins that go unseen take S down as Garg and Mermin have it, and give no model of fixed answers more than 2", () => {
  for (const [params, seed] of [[{ missed: 0.1 }, 3], [{ missed: 0.3, wrong: 0.05, visibility: 0.9 }, 4], [{ missed: 0.3, source: "local" }, 5]]) {
    const run = new BellRun(params, { random: seeded(seed) });
    for (const p of run.chances) assert.ok(Math.abs(total(p) - 1) < 1e-12);
    run.fire(200000);
    const { S, sigmaS } = run.estimate();
    assert.ok(Math.abs(S - run.limit) < 4.5 * sigmaS, `${S} against ${run.limit}`);
  }
  const limit = (missed, source) => new BellRun({ missed, source }).limit;
  const least = 1 - 2 / (1 + Math.SQRT2);
  assert.ok(Math.abs(limit(least) - 2) < 1e-12);
  assert.ok(limit(least - 0.01) > 2 && limit(least + 0.01) < 2 && limit(0.4, "local") <= 2);
});

test("a qubit that fades: T₁ and Tφ by themselves, and curves that join the exact ones as both grow long", () => {
  const p = { rabi: 0.7, detuning: 0.3, wait: 2, window: 4 };
  assert.equal(fades(p), false);
  const slow = { ...p, t1: 99.9, tphi: 99.9 };
  assert.ok(fades(slow));
  for (const [t, p1] of rabiFading(slow)) assert.ok(Math.abs(p1 - rabiCurve(p, t)) < 0.05);
  const q = new Qubit();
  q.v = [0.6, 0, -0.8];
  for (let i = 0; i < 100; i++) q.fade(0.02, { t1: 3, tphi: 5 });
  assert.ok(Math.abs(q.p1 - 0.9 * Math.exp(-2 / 3)) < 1e-12 && Math.abs(q.v[0] - 0.6 * Math.exp(-2 / 6 - 2 / 5)) < 1e-12);
  // Driven on resonance with Tφ alone, x stays 0 and z swings as a damped oscillator: z″ + z′/Tφ + Ω²z = 0.
  const [omega, g] = [2 * Math.PI * 0.7, 1 / 4];
  const w = Math.sqrt(omega ** 2 - g ** 2);
  for (const [t, p1] of rabiFading({ ...p, detuning: 0, tphi: 2 })) {
    const z = Math.exp(-g * t) * (Math.cos(w * t) + (g / w) * Math.sin(w * t));
    assert.ok(Math.abs(p1 - (1 - z) / 2) < 1e-3, `${t}: ${p1}`);
  }
  const half = ramseyFading({ rabi: 50, wait: 2, tphi: 2 }, 0);
  assert.ok(Math.abs(half - (1 + Math.exp(-1)) / 2) < 5e-3, `Ramsey's contrast falls as e^(−t/Tφ): ${half}`);
});

test("a carpet whose energies bend does not come back, and a magnetic field turns two states of one level", () => {
  const [straight, bent] = [0, 2e-5].map((bend) => carpetState({ sigma: 0.025, bend }));
  assert.ok(Math.abs(returned(straight.state, straight.period) - 1) < 1e-9);
  assert.ok(returned(bent.state, bent.period) < 0.9);
  assert.equal(bent.period, straight.period);
  const still = new Atom({ first: [2, 1, 0], second: [2, 1, 1] });
  const turning = new Atom({ first: [2, 1, 0], second: [2, 1, 1], larmor: 10 * TESLA });
  assert.equal(still.period, null);
  const { time } = atomicUnits();
  assert.ok(Math.abs(turning.period * time - 7144.8) < 5, `h/μ_B·10 T is 7.145 ps, got ${turning.period * time} fs`);
});

test("false clicks behind the object keep photons at random, and as many as expected", () => {
  const run = new GhostRun({ dark: 0.2 }, { random: seeded(11) });
  run.fire(60000);
  const { clicks, sent, counted, expected, genuine } = { ...run.frame() };
  assert.ok(Math.abs(clicks / sent - run.chance) < 4 * Math.sqrt(0.25 / sent));
  assert.ok(Math.abs(total(counted) / total(expected) - 1) < 0.03);
  assert.ok(genuine < 0.7 && new GhostRun().frame().genuine === 1);
});
