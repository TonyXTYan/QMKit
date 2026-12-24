// Feedback cooling: what the demo says is what it does.
//
//     node tests/js/demos/feedback-cooling.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { RANGE, STEPS, Watching, bestStrength, momentsOf, settled, watched } from "../../../demos/feedback-cooling.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { PlaneMap } from "../../../demos/parts/phase-space.js";

const settings = (more = {}) => ({ ...defaults(find("feedback-cooling")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const mean = (a) => a.reduce((s, v) => s + v, 0) / a.length;

test("steered, the atom settles at the energy that the demo names, also far from the best strength", () => {
  for (const more of [{}, { strength: 2, gain: 0.8 }, { strength: 0.05, efficiency: 90, heat: 0.1 }]) {
    const p = settings({ wait: 0, ...more });
    const all = [];
    for (let seed = 0; seed < 12; seed++) {
      const run = new Watching(p, { random: randomFrom(seed) });
      run.advance(12);
      for (let i = 0; i < 400; i++) {
        run.advance(0.25);
        all.push(run.atom.energy(run.now));
      }
    }
    near(mean(all) / settled(p), 1, 0.05, JSON.stringify(more));
  }
});
test("left alone, the hills of many runs add up to the wide one of whoever has no record, heated as the settings say", () => {
  const p = settings({ steer: "off", warmth: 3, strength: 1, heat: 0.5 });
  const energies = Array.from({ length: 4000 }, (_, seed) => {
    const run = new Watching(p, { random: randomFrom(seed) });
    run.advance(1.5);
    return run.atom.energy(run.now);
  });
  near(mean(energies), 3.5 + 1.5 * (1 + 0.5), 0.2);
});
test("a cat and an exact number go on as a hill only once they are one", () => {
  for (const [start, more] of [["cat", {}], ["fock", {}], ["cat", { efficiency: 100, heat: 0 }], ["fock", { strength: 0.1, efficiency: 30 }]]) {
    const p = settings({ start, ...more });
    const run = new Watching(p, { random: randomFrom(5) });
    let last = null;
    for (let i = 0; run.rho && i < 12 * STEPS; i++) {
      last = run.rho;
      run.advance(1 / STEPS);
    }
    assert.ok(!run.rho && run.count > 6, `${start}: a hill after ${run.count} steps`);
    // One step before, its map is that of the hill with the same middle and widths to within a few percent of the peak.
    const it = momentsOf(last);
    near(it.pure / it.like, 1, 0.02, start);
    const map = new PlaneMap({ reach: 6, points: 60 });
    const det = it.xx * it.pp - it.xp ** 2;
    const top = 1 / (2 * Math.sqrt(det));
    map.wigner(last).forEach((w, q) => {
      const [u, v] = [map.x[Math.floor(q / 60)] - it.x, map.x[q % 60] - it.p];
      near(w, top * Math.exp(-(it.pp * u * u - 2 * it.xp * u * v + it.xx * v * v) / (2 * det)), 0.06 * top, `${start} at ${u}, ${v}:`);
    });
  }
});
test("its moments are those of the states it starts from", () => {
  const cat = new Watching(settings({ start: "cat", alpha: 2 }), { random: randomFrom(1) });
  near(cat.now.x, 0, 1e-12);
  near(cat.now.pure, 1, 1e-9);
  const share = Math.exp(-2 * 4);
  near(cat.now.xx, 0.5 + (2 * 4) / (1 + share), 1e-6); // two places 2√2·α apart
  const five = new Watching(settings({ start: "fock", quanta: 5 }), { random: randomFrom(1) });
  near(five.now.xx, 5.5, 1e-9);
  near(five.now.pp, 5.5, 1e-9);
  assert.ok(five.frame().lowest < -0.3 && cat.frame().lowest < -0.5);
});
test("there is a best strength once something else heats too, and none but the least without", () => {
  const p = settings();
  const at = bestStrength(p);
  assert.ok(at > 4 * RANGE[0] && at < RANGE[1] / 4, `${at}`);
  for (const by of [0.7, 1.4]) assert.ok(settled(p, at * by) > settled(p, at));
  const quiet = settings({ efficiency: 100, heat: 0, gain: 2 });
  near(bestStrength(quiet), RANGE[0], 1e-6);
  near(settled(quiet, RANGE[0]), 0.5, 0.01);
  near(watched(quiet).purity, 1, 1e-12);
});
test("pushes by hand add energy or take it, and a run left to heat starts again before it leaves the picture", () => {
  const run = new Run(find("feedback-cooling"), { steer: "hand", warmth: 1, strength: 0.05 }, { seed: 2 });
  run.advance(1);
  const before = run.readings.energy;
  run.act("push", 1);
  run.advance(0.5);
  assert.equal(run.readings.force, 0.9);
  run.act("push", 0);
  run.advance(0.1);
  assert.equal(run.readings.force, 0);
  assert.ok(Math.abs(run.readings.energy - before) > 0.3);
  const hot = new Watching(settings({ steer: "off", strength: 10, heat: 3 }), { random: randomFrom(3) });
  for (let i = 0; i < 60; i++) {
    hot.advance(0.5);
    assert.ok(hot.frame().energy < 75);
  }
});
test("strength changes in its stride, and a change of the start starts again", () => {
  const run = new Run(find("feedback-cooling"), {}, { seed: 2 });
  run.advance(3);
  assert.equal(run.set({ strength: 1 }), "kept");
  assert.equal(run.set({ below: "best" }), "look");
  assert.equal(run.set({ start: "cat" }), "fresh");
});
