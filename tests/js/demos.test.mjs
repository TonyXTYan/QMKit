// The physics behind demos/, without its page: what the captions claim is what the simulations do.
//
//     node tests/js/demos.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { DoubleSlit, Tunnelling, carpetState, carpetTexture, returned, sampleRow } from "../../demos/sim.js";

const finish = (scene) => {
  while (scene.t < scene.tEnd) scene.advance(20);
  return scene;
};
const total = (a) => a.reduce((s, v) => s + v, 0);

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
  let seed = 5;
  const random = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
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
