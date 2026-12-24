// Hanbury Brown and Twiss: what the demo says is what it does.
//
//     node tests/js/demos/hanbury-brown-twiss.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { BINS, REACH, Shots, inBin } from "../../../demos/hanbury-brown-twiss.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import * as qm from "../../../js/qmkit.js";

const settings = (more = {}) => ({ ...defaults(find("hanbury-brown-twiss")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

for (const [words, more] of [["as it starts", {}], ["with a condensate", { four: "condensate" }], ["with a blurred detector", { blur: 300 }]]) {
  test(`atoms drawn from the many-atom state pair up as g⁽²⁾ says, ${words}`, () => {
    const p = settings(more);
    const run = new Shots(p, { random: randomFrom(4) });
    run.advance(220);
    for (const kind of ["four", "three"]) {
      const statistics = kind === "three" ? "fermions" : p.four === "condensate" ? "coherent" : "bosons";
      const g = (d) => qm.hbt.g2(d, { length: run.length[kind], statistics, blur: p.blur / 1000, axes: 2 });
      const measured = run.measured(kind);
      const misfit = total(measured.map((m, i) => ((m.value - inBin(g, i)) / m.error) ** 2)) / BINS;
      assert.ok(misfit > 0.15 && misfit < 2.6, `${kind}: χ² per bin ${misfit}`); // bins share their atoms, so it scatters more than usual
      near(run.tally[kind].atoms / run.done, run.mean[kind], 3.5);
    }
  });
}
test("the atoms of a slow shot arrive all over the detector, and not from one side to the other", () => {
  const run = new Shots(settings(), { random: randomFrom(9) });
  for (const kind of ["four", "three"]) {
    let [early, late] = [[], []];
    for (let k = 0; k < 40; k++) {
      const x = run.shot[kind].map(([v]) => v / run.side);
      const half = x.length >> 1;
      early.push(...x.slice(0, half));
      late.push(...x.slice(-half));
      run.advance(1);
    }
    near(total(early) / early.length, 0.5, 0.05, `${kind}, the first half:`);
    near(total(late) / late.length, 0.5, 0.05, `${kind}, the second half:`);
  }
});
test("helium-3 knows of itself over 4/3 of the length of helium-4, as in the experiment", () => {
  const { length, side } = new Shots(settings(), { random: randomFrom(1) });
  near(length.three / length.four, 4 / 3, 0.01);
  near(length.four, 0.56, 0.09, "Jeltes and others: 0.56 ± 0.08 mm,");
  near(length.three, 0.75, 0.13, "0.75 ± 0.07 mm,");
  assert.ok(side > 2 * REACH, "no pair is counted round the back");
});
