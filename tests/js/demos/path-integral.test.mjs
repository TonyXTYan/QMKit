// The path integral: what the demo says is what it does.
//
//     node tests/js/demos/path-integral.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { KinkSum, RandomPaths } from "../../../demos/path-integral.js";

const settings = (more = {}) => ({ ...defaults(find("path-integral")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);

const finish = (run) => {
  run.seek(run.end);
  return run.frame();
};
for (const hbar of [0.05, 0.3, 1]) {
  test(`arrows of one kink add up to the propagator, ħ = ${hbar}`, () => {
    for (const detector of [-2.5, 0.8]) {
      const f = finish(new KinkSum(settings({ hbar, detector })));
      near(Math.hypot(f.sum[0] - f.goal[0], f.sum[1] - f.goal[1]), 0, 0.004, "against the closed form of the same reach");
      // What is still missing falls as one over the reach, counted in zones: 1/(√2 π x) at each end.
      near(Math.hypot(f.sum[0] - f.whole[0], f.sum[1] - f.whole[1]), 0, (0.33 * f.zone) / 4);
      near(Math.hypot(...f.whole), 1, 1e-12);
      near(Math.hypot(...f.chain.at(-1)), Math.hypot(...f.sum), 1e-9);
    }
  });
}
test("slits: the arrows give the brightness of the closed form, and two slits make bands of the right spacing", () => {
  for (const paths of ["one", "two"]) {
    for (const detector of [-1.3, 0, 0.8]) {
      const f = finish(new KinkSum(settings({ paths, detector })));
      near(f.sum[0] ** 2 + f.sum[1] ** 2, f.brightness, 0.002);
      const at = f.pattern.reduce((a, b) => (Math.abs(b[0] - detector) < Math.abs(a[0] - detector) ? b : a));
      near(at[1], f.brightness, 1e-9);
    }
  }
  const { pattern } = new KinkSum(settings({ paths: "two", separation: 2, width: 0.1, hbar: 0.3 }));
  const peaks = pattern.filter(([, v], i) => v > (pattern[i - 1]?.[1] ?? Infinity) && v > (pattern[i + 1]?.[1] ?? Infinity)).map((p) => p[0]);
  near((peaks.at(-1) - peaks[0]) / (peaks.length - 1), (2 * Math.PI * 0.3) / 2, 0.04, "λL/d, which is 2πħ/d here,");
});
test("random paths tend to 2^(−K/4), and need twice as many for every two kinks more", () => {
  for (const kinks of [1, 6, 14]) {
    const run = new RandomPaths(settings({ kinks }), { random: randomFrom(8) });
    run.advance(20000);
    const f = run.frame();
    near(f.limit, 2 ** (-kinks / 4), 1e-12);
    near(Math.hypot(f.sum[0] / f.n - f.expected[0], f.sum[1] / f.n - f.expected[1]), 0, 3 / Math.sqrt(20000));
    assert.ok(f.chain.length <= 702 && f.lines.length <= 90);
  }
});
