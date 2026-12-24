// Bloch oscillations: what the demo says is what it does.
//
//     node tests/js/demos/bloch-oscillations.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { Tilted } from "../../../demos/bloch-oscillations.js";

const settings = (more = {}) => ({ ...defaults(find("bloch-oscillations")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

test("the packet swings out by width/force, comes back, and stays in its band", () => {
  const run = new Tilted(settings());
  run.advance(0.5);
  near(run.frame().place, run.swing, 0.05 * run.swing);
  assert.equal(run.frame().crossed, null);
  run.advance(0.5);
  const f = run.frame();
  near(f.place, 0, 0.03 * run.swing);
  assert.ok(f.left > 0.999 && f.crossed < 1e-3 && f.rows === 61);
  near(run.path[32], run.swing, 1e-9);
});
test("a strong force tunnels out as Landau and Zener say", () => {
  for (const [depth, force] of [[1, 0.2], [2, 0.5]]) {
    const run = new Tilted(settings({ depth, force }));
    run.advance(1);
    const f = run.frame();
    near(f.crossed, f.zener, 0.012, `${depth}, ${force}:`);
    assert.ok(f.zener > 0.04);
  }
});
test("a packet of one well breathes in place", () => {
  const run = new Tilted(settings({ width: 0.2 }));
  const spread = () => {
    const { shown } = run.frame();
    const w = shown.map(([, re, im]) => re * re + im * im);
    const mean = total(shown.map(([x], i) => x * w[i])) / total(w);
    return [mean, Math.sqrt(total(shown.map(([x], i) => (x - mean) ** 2 * w[i])) / total(w))];
  };
  const before = spread();
  run.advance(0.5);
  const half = spread();
  assert.ok(half[1] > 2.5 * before[1] && Math.abs(half[0]) < 0.2 * run.swing, `${before} to ${half}`);
  run.advance(0.5);
  near(spread()[1], before[1], 0.1);
});
