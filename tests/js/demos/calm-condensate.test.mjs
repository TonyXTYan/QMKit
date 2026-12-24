// Calming a condensate: what the demo says is what it does.
//
//     node tests/js/demos/calm-condensate.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { Calming, Rest, STEPS as PICTURES, energyOf, lightOf } from "../../../demos/calm-condensate.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";

const settings = (more = {}) => ({ ...defaults(find("calm-condensate")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const mean = (a) => a.reduce((s, v) => s + v, 0) / a.length;

test("with next to no light the slosh and the breathing go on for ever, at the frequencies the loop takes them to have", () => {
  const p = settings({ steer: "off", light: 0.0003, shake: 0, slosh: 1.5, breath: -5, atoms: 200 });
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
    const run = new Calming(settings({ steer: "off", slosh: 0, breath: 0, shake: 0, light: 0.0003, ...more }), { random: randomFrom(seed) });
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
    const run = new Calming(settings({ steer: "off", light: 0.01, slosh: 1, breath: -10 }), { random: randomFrom(seed) });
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
  const { grid, psi, found, square } = new Rest(settings());
  const still = energyOf({ re: psi, im: new Float64Array(psi.length) }, grid, 40);
  near(still.all, found.energy, 1e-4);
  near(still.square, square, 1e-9);
  const k = 2;
  const it = energyOf({ re: psi.map((v, i) => v * Math.cos(k * grid.x[i])), im: psi.map((v, i) => v * Math.sin(k * grid.x[i])) }, grid, 40);
  near(it.P, k, 2e-3);
  near(it.all - still.all, (k * k) / 2, 5e-3);
  assert.ok(lightOf(0.01, new Rest(settings())) > 0);
});
