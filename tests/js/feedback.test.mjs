// Feedback cooling and Calming a condensate: what each demo says is what it does.
//
//     node tests/js/feedback.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../demos/all.js";
import { Calming, Rest, STEPS as PICTURES, energyOf, lightOf } from "../../demos/calm-condensate.js";
import { RANGE, STEPS, Watching, bestStrength, momentsOf, settled, watched } from "../../demos/feedback-cooling.js";
import { defaults } from "../../demos/kit/define.js";
import { Run, randomFrom } from "../../demos/kit/run.js";
import { PlaneMap } from "../../demos/parts/phase-space.js";

const settings = (name, more = {}) => ({ ...defaults(find(name)), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const mean = (a) => a.reduce((s, v) => s + v, 0) / a.length;

// --- one atom -------------------------------------------------------------------------------------------------------------------------
test("steered, the atom settles at the energy that the demo names, also far from the best strength", () => {
  for (const more of [{}, { strength: 2, gain: 0.8 }, { strength: 0.05, efficiency: 90, heat: 0.1 }]) {
    const p = settings("feedback-cooling", { wait: 0, ...more });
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
  const p = settings("feedback-cooling", { steer: "off", warmth: 3, strength: 1, heat: 0.5 });
  const energies = Array.from({ length: 4000 }, (_, seed) => {
    const run = new Watching(p, { random: randomFrom(seed) });
    run.advance(1.5);
    return run.atom.energy(run.now);
  });
  near(mean(energies), 3.5 + 1.5 * (1 + 0.5), 0.2);
});
test("a cat and an exact number go on as a hill only once they are one", () => {
  for (const [start, more] of [["cat", {}], ["fock", {}], ["cat", { efficiency: 100, heat: 0 }], ["fock", { strength: 0.1, efficiency: 30 }]]) {
    const p = settings("feedback-cooling", { start, ...more });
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
  const cat = new Watching(settings("feedback-cooling", { start: "cat", alpha: 2 }), { random: randomFrom(1) });
  near(cat.now.x, 0, 1e-12);
  near(cat.now.pure, 1, 1e-9);
  const share = Math.exp(-2 * 4);
  near(cat.now.xx, 0.5 + (2 * 4) / (1 + share), 1e-6); // two places 2√2·α apart
  const five = new Watching(settings("feedback-cooling", { start: "fock", quanta: 5 }), { random: randomFrom(1) });
  near(five.now.xx, 5.5, 1e-9);
  near(five.now.pp, 5.5, 1e-9);
  assert.ok(five.frame().lowest < -0.3 && cat.frame().lowest < -0.5);
});
test("there is a best strength once something else heats too, and none but the least without", () => {
  const p = settings("feedback-cooling");
  const at = bestStrength(p);
  assert.ok(at > 4 * RANGE[0] && at < RANGE[1] / 4, `${at}`);
  for (const by of [0.7, 1.4]) assert.ok(settled(p, at * by) > settled(p, at));
  const quiet = settings("feedback-cooling", { efficiency: 100, heat: 0, gain: 2 });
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
  const hot = new Watching(settings("feedback-cooling", { steer: "off", strength: 10, heat: 3 }), { random: randomFrom(3) });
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

// --- a condensate ---------------------------------------------------------------------------------------------------------------------
test("with next to no light the slosh and the breathing go on for ever, at the frequencies the loop takes them to have", () => {
  const p = settings("calm-condensate", { steer: "off", light: 0.0003, shake: 0, slosh: 1.5, breath: -5, atoms: 200 });
  const run = new Calming(p, { random: randomFrom(1) });
  const start = { ...run.now };
  const [X, b] = [[], []];
  for (let i = 0; i < 12 * PICTURES; i++) {
    run.advance(1 / PICTURES);
    X.push(run.now.X);
    b.push(run.now.b);
  }
  near(run.now.slosh, start.slosh, 0.03 * start.slosh);
  near(run.now.over, start.over, 0.03 * start.over + 0.01);
  // From one upward crossing to the next.
  const turns = (list) => {
    const ups = list.flatMap((v, i) => (i && list[i - 1] < 0 && v >= 0 ? [i - v / (v - list[i - 1])] : []));
    return ((ups.length - 1) * PICTURES) / (ups.at(-1) - ups[0]);
  };
  near(turns(X), 1, 0.002);
  near(turns(b.map((v) => v - mean(b))), run.rest.breath, 0.02);
  assert.ok(run.rest.breath > 1.73 && run.rest.breath < 1.8, "near √3 for atoms that push hard");
  near(new Rest({ push: 0, blur: 0.35 }).breath, 2, 1e-6, "2 for atoms that ignore each other,");
});
test("the light gives each atom the quanta that the setting says, and the shaking its own", () => {
  const heat = (more, turns) => mean(Array.from({ length: 24 }, (_, seed) => {
    const run = new Calming(settings("calm-condensate", { steer: "off", slosh: 0, breath: 0, shake: 0, light: 0.0003, ...more }), { random: randomFrom(seed) });
    run.advance(turns);
    return run.now.over;
  }));
  near(heat({ light: 0.2 }, 4), 0.8, 0.05);
  near(heat({ light: 0.2, push: 0, blur: 0.6 }, 4), 0.8, 0.09);
  near(heat({ shake: 0.3 }, 4), 1.2, 0.6);
});
test("the loop is as unsure as it says it is", () => {
  const off = [];
  const swollen = [];
  for (let seed = 0; seed < 30; seed++) {
    const run = new Calming(settings("calm-condensate", { steer: "off", light: 0.01, slosh: 1, breath: -10 }), { random: randomFrom(seed) });
    run.advance(5);
    off.push(((run.now.X - run.slosh.x) ** 2) / run.slosh.xx);
    swollen.push(((run.now.b - run.breath.x) ** 2) / run.breath.xx);
  }
  near(mean(off), 1, 0.8);
  assert.ok(Math.sqrt(mean(swollen)) < 2.5, `${mean(swollen)}`); // the breathing is only nearly an oscillator, so it is further off than it thinks
});
test("steering calms what it steers: tilting the slosh, squeezing the breathing, and too much light spoils it", () => {
  const after = (more) => {
    const all = Array.from({ length: 6 }, (_, seed) => {
      const run = new Run(find("calm-condensate"), more, { seed });
      const out = [];
      for (let t = 9; t <= 14; t += 0.5) {
        run.seek(t);
        out.push(run.readings);
      }
      return out;
    }).flat();
    return Object.fromEntries(["energy", "slosh", "breath", "ripples"].map((k) => [k, mean(all.map((r) => r[k]))]));
  };
  const [none, tilt, both, much] = [{ steer: "off" }, { steer: "tilt" }, {}, { light: 1 }].map(after);
  assert.ok(none.slosh > 3 && none.breath > 0.2, JSON.stringify(none));
  assert.ok(tilt.slosh < 0.2 && tilt.breath > 0.12, JSON.stringify(tilt));
  assert.ok(both.slosh < 0.2 && both.breath < 0.03 && both.energy < 0.4, JSON.stringify(both));
  assert.ok(much.slosh < 0.5 && much.energy > 8, JSON.stringify(much));
});
test("the energy of a condensate at rest is that of the library, and moving it adds what a swing has", () => {
  const { grid, psi, found, square } = new Rest(settings("calm-condensate"));
  const still = energyOf({ re: psi, im: new Float64Array(psi.length) }, grid, 40);
  near(still.all, found.energy, 1e-4);
  near(still.square, square, 1e-9);
  const k = 2;
  const it = energyOf({ re: psi.map((v, i) => v * Math.cos(k * grid.x[i])), im: psi.map((v, i) => v * Math.sin(k * grid.x[i])) }, grid, 40);
  near(it.P, k, 2e-3);
  near(it.all - still.all, (k * k) / 2, 5e-3);
  assert.ok(lightOf(0.01, new Rest(settings("calm-condensate"))) > 0);
});
