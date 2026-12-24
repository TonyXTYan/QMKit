// Quantum reference frames: what the demo says is what it does.
//
//     node tests/js/demos/reference-frames.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { BINS as DISTANCES, Frames, carry, eased, lumps } from "../../../demos/reference-frames.js";

const settings = (more = {}) => ({ ...defaults(find("reference-frames")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

test("a jump is a third of a turn, and its picture ends where the library's change of frame puts the state", () => {
  for (const at of [[1.2, -0.7], [-2, 3]]) {
    const [a, b] = at;
    carry(at, 1).forEach((v, i) => near(v, [b - a, -a][i], 1e-12));
    carry(at, 3).forEach((v, i) => near(v, at[i], 1e-12));
    carry(carry(at, 0.37), -0.37).forEach((v, i) => near(v, at[i], 1e-12));
  }
  for (const [t, s] of [[0, 0], [0.4, 0], [1, 1], [1.3, 1], [3, 3]]) near(eased(t), s, 1e-12);
  const p = settings();
  const run = new Frames(p, { random: randomFrom(1) });
  const { x, n } = run.grid;
  // The state in A's frame at a point, from the lumps as the picture draws them, against the relabelled array.
  for (const [i, j] of [[95, 92], [80, 68], [103, 90]]) {
    const [a, b] = carry([x[i], x[j]], -1);
    let [re, im] = [0, 0];
    for (const l of lumps(p)) {
      const g = Math.exp(-((a - l.a) ** 2) / (4 * p.sharp ** 2) - (b - l.b) ** 2 / (4 * p.wide ** 2)) / Math.sqrt(2 * Math.PI * p.sharp * p.wide);
      re += (l.z[0] * g) / Math.SQRT2;
      im += (l.z[1] * g) / Math.SQRT2;
    }
    near(run.states[1].re[i * n + j], re, 1e-9);
    near(run.states[1].im[i * n + j], im, 1e-9);
  }
});
test("which frame sees entanglement is as the words say", () => {
  const terms = (more) => new Frames(settings(more), { random: randomFrom(1) }).terms;
  const [split, together, both] = ["split", "together", "both"].map((state) => terms({ state }));
  near(split[0], 1, 1e-9);
  assert.ok(split[1] > 1.95 && split[1] < 2.4, `A's view of A split: ${split[1]}`);
  near(together[0], 2, 1e-3);
  assert.ok(together[1] < 1.15, `A's view of A and B together: ${together[1]}`);
  near(both[0], 1, 1e-9);
  assert.ok(both[1] > 1.9 && both[2] > 1.5);
  // What is left for B comes from B's own spread, and fades as B gets sharper than A.
  assert.ok(split[2] > 2 && terms({ wide: 0.12, sharp: 0.5 })[2] < 1.05);
});
test("both frames measure the same distances", () => {
  for (const state of ["split", "together", "both"]) {
    const { distance, exact } = new Frames(settings({ state }), { random: randomFrom(4) }).frame();
    const [lab, own] = distance;
    near(lab.mean, own.mean, 4 * Math.hypot(lab.spread, own.spread) / Math.sqrt(3000));
    near(total(exact.p), 1, 1e-9);
    let [sum, bins] = [0, 0];
    for (let i = 0; i < DISTANCES; i++) {
      if (lab.bins[i] + own.bins[i] < 10) continue;
      sum += (lab.bins[i] - own.bins[i]) ** 2 / (lab.bins[i] + own.bins[i]);
      bins++;
    }
    assert.ok(sum / bins < 1.9, `χ² per bin ${sum / bins}`);
  }
});
