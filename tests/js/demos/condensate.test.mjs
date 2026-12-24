// A condensate that is cooled and let go: what the demo says is what it does.
//
//     node tests/js/demos/condensate.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { ATOMS, Cooling, trapOf } from "../../../demos/condensate.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";

const settings = (more = {}) => ({ ...defaults(find("condensate")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);

test("the landscape holds every atom, and its colour is the condensed share", () => {
  for (const push of ["yes", "no"]) {
    const run = new Cooling(settings({ push }), { random: randomFrom(1) });
    run.advance(0.8);
    const { data, grid, half, share } = run.frame();
    const cell = ((2 * half) / grid.nx) ** 2;
    let [all, cold] = [0, 0];
    for (let i = 0; i < data.length; i += 2) {
      all += data[i] ** 2 * run.peak * cell;
      cold += data[i] ** 2 * run.peak * cell * data[i + 1];
    }
    near(all / ATOMS, 1, 0.01);
    near(cold / ATOMS, share, 0.01);
  }
});
test("cooling grows the peak, and a flight turns the condensate inside out but leaves the thermal cloud round", () => {
  const cool = new Run(find("condensate"), {}, { seed: 1 });
  const seen = [0.1, 0.4, 0.7, 1].map((t) => {
    cool.seek(t);
    return cool.readings.fraction;
  });
  assert.ok(seen[0] === 0 && seen[1] > 0 && seen[2] > seen[1] && seen[3] > 0.95, `${seen}`);
  const fly = new Run(find("condensate"), { mode: "fly", temperature: 40, flight: 20 }, { seed: 1 });
  near(fly.readings.core, 5, 1e-9);
  fly.seek(1);
  assert.ok(fly.readings.core < 0.4 && Math.abs(fly.readings.cloud - 1) < 0.01, JSON.stringify(fly.readings));
  // A share of the critical temperature of about a microkelvin.
  near(trapOf(settings()).kTc / 1.380649e-23, 0.84e-6, 0.02e-6);
});
