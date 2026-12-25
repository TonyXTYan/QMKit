// Hong, Ou and Mandel: what the demo says is what it does.
//
//     node tests/js/demos/hong-ou-mandel.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { BINS, PairCount, chances, delayOf } from "../../../demos/hong-ou-mandel.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";

const settings = (more = {}) => ({ ...defaults(find("hong-ou-mandel")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

for (const [kind, middle] of [["bosons", 0], ["fermions", 1], ["laser", 0.25]]) {
  test(`${kind}: counted pairs follow the closed form, with ${middle} at zero delay`, () => {
    const p = settings({ kind, rate: 20000 });
    near(chances(p, 0)[0], middle, 1e-12);
    near(chances(p, 300)[0], 0.5, 1e-4);
    const run = new PairCount(p, { random: randomFrom(3) });
    run.advance(480000); // two sweeps
    const f = run.frame();
    const misfit = total(f.measured.map((m, i) => ((m.value - f.expected[i]) / m.error) ** 2)) / BINS;
    assert.ok(misfit > 0.4 && misfit < 1.7, `χ² per delay ${misfit}`);
    assert.ok(f.measured.every((m) => m.total > 5000), "the sweep is even");
    assert.equal(total(f.measured.map((m) => m.total)), f.n);
  });
}
test("chances add up to one, and distinguishable photons make no dip", () => {
  for (const kind of ["bosons", "fermions", "laser"]) {
    for (const reflectivity of [10, 50, 80]) {
      for (const bin of [0, 13, 20]) near(total(chances(settings({ kind, reflectivity }), delayOf(bin))), 1, 1e-12);
    }
  }
  near(chances(settings({ angle: 90 }), 0)[0], 0.5, 1e-12);
  near(chances(settings({ purity: 60 }), 0)[0], 0.5 * (1 - 0.6), 1e-12);
});
test("setting the delay by hand keeps the counts and adds to that delay alone", () => {
  const run = new Run(find("hong-ou-mandel"), {}, { seed: 1 });
  run.advance(3000);
  const before = run.frame.measured.map((m) => m.total);
  assert.equal(run.set({ scan: "hold", delay: -45 }), "kept");
  run.advance(500);
  const after = run.frame.measured.map((m) => m.total);
  const at = (-45 + 300) / 15;
  assert.deepEqual(after.map((n, i) => n - before[i]), before.map((_, i) => (i === at ? 500 : 0)));
  assert.equal(run.set({ purity: 50 }), "fresh");
});

test("other spectra give the dip their own shape, equally wide lines and the same depth", () => {
  const usual = defaults(find("hong-ou-mandel"));
  const dip = (more, delay) => 1 - 2 * chances({ ...usual, ...more }, delay)[0]; // how alike the two are
  const wide = 2 * Math.sqrt(2 * Math.log(2)) * usual.sigma;
  for (const delay of [0, 40, 137, 266.8]) {
    near(dip({ line: "decay" }, delay), Math.exp(-wide * delay), 1e-12);
    // The square of the Fourier transform of a square line, summed up.
    let re = 0;
    for (let i = 0; i < 2000; i++) re += Math.cos(wide * ((i + 0.5) / 2000 - 0.5) * delay) / 2000;
    near(dip({ line: "square" }, delay), re * re, 1e-6);
  }
  for (const line of ["gauss", "square", "decay"]) {
    near(dip({ line, purity: 60 }, 0), 0.6, 1e-6, `${line}: the depth is the purity`);
    near(dip({ line, angle: 90 }, 0), 0, 1e-12);
    assert.ok(dip({ line, purity: 60 }, 150) > dip({ line }, 150), "jitter makes the dip wider");
  }
});
