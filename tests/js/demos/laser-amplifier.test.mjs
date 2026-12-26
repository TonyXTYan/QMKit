// The laser amplifier: pulses of light photon by photon against the chances worked out for them, and the lab.
//     node tests/js/demos/laser-amplifier.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import * as A from "../../../demos/parts/amplify.js";
import demo, { Lab, advice, layout } from "../../../demos/laser-amplifier.js";
import { mount } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";

const { atoms: N, chance: Q } = A.FIELD;
const near = (a, b, to, why) => assert.ok(Math.abs(a - b) <= to, `${why ?? ""} ${a} is not ${b} within ${to}`);
const moments = (p) => {
  const m = p.reduce((s, v, n) => s + v * n, 0);
  return { whole: p.reduce((s, v) => s + v, 0), mean: m, spread: p.reduce((s, v, n) => s + v * (n - m) ** 2, 0) };
};
const only = (n) => Array.from({ length: n + 1 }, (_, k) => (k === n ? 1 : 0));
const CASES = [[1, { share: 0.5 }], [0, { share: 0.6 }], [40, { share: 0.8 }], [5, { share: 0.3, passes: 3 }], [3, { share: 0.5, passes: 4 }], [10, { share: 0.5, greedy: true }], [10, { share: 0.8, passes: 2, greedy: true }], [30, { share: 0.2, greedy: true }]];

test("ten thousand pulses scatter as the chances say", () => {
  const random = randomFrom(5);
  for (const [n, how] of CASES) {
    const want = moments(A.odds(only(n), how));
    near(want.whole, 1, 1e-9);
    const all = Array.from({ length: 10000 }, () => A.shoot(n, how, random)[0]);
    const mean = all.reduce((s, v) => s + v) / all.length;
    const spread = all.reduce((s, v) => s + (v - mean) ** 2, 0) / all.length;
    near(mean, want.mean, 4.5 * Math.sqrt(want.spread / all.length) + 0.003 * want.mean, `${n} ${JSON.stringify(how)}`);
    near(spread / want.spread, 1, 0.09, `${n} ${JSON.stringify(how)}, spread`);
  }
});
test("and so do pulses that run through the picture", () => {
  const random = randomFrom(8);
  for (const [n, how] of [[2, { share: 0.4, passes: 2, greedy: false }], [12, { share: 0.7, passes: 1, greedy: true }]]) {
    const want = moments(A.odds(only(n), how));
    let sum = 0;
    for (let i = 0; i < 400; i++) {
      const it = new A.Amplifier(how, random);
      it.send(n);
      const had = it.lifted + n;
      while (!it.shots.length) it.step(1 / 30);
      sum += it.shots[0][1];
      assert.equal(it.lifted + it.shots[0][1], had, "each photon that is gained costs a lifted atom");
    }
    near(sum / 400, want.mean, 4.5 * Math.sqrt(want.spread / 400) + 0.01 * want.mean);
  }
});
test("weak light: the mean, the scatter and the least noise that there can be, as a birth and death process has them", () => {
  // With a chance so small that the atoms do not run out: n G + (G − 1) s, and n G(G − 1)(2s − 1) + N(N + 1) with N = s(G − 1). Here by small steps of the master equation.
  const [a, b, n0] = [1.1, 0.4, 4];
  let p = Float64Array.from({ length: 400 }, (_, n) => (n === n0 ? 1 : 0));
  const steps = 4000;
  for (let i = 0; i < steps; i++) {
    const next = p.slice();
    p.forEach((v, n) => {
      const [up, down] = [(a * (n + 1) * v) / steps, (b * n * v) / steps];
      if (n < 399) { next[n] -= up; next[n + 1] += up; }
      next[n] -= down;
      if (n) next[n - 1] += down;
    });
    p = next;
  }
  const { mean, spread } = moments(Array.from(p));
  const [g, s] = [Math.exp(a - b), a / (a - b)];
  const own = s * (g - 1);
  near(mean, n0 * g + own, 0.01);
  near(spread, n0 * g * (g - 1) * (2 * s - 1) + own * (own + 1), 0.03);
  // The figure of the lab: 1/G + 2s(G − 1)/G, at least 2 − 1/G.
  for (const share of [0.55, 0.7, 0.9]) assert.ok(A.figure(A.gain(share, true), A.spill(share, 1, true)) > A.figure(A.gain(share), A.spill(share)));
  near(A.figure(1000, 999), 2, 0.002);
  near(A.spill(0.5 + 1e-7, 2, true), A.spill(0.5, 2, true), 1e-4, "no jump where the glass is clear");
});
test("strong light: Frantz and Nodvik's formula, and never more than there was", () => {
  for (const [share, greedy] of [[0.3, false], [0.6, false], [0.9, false], [0.7, true]]) {
    for (const n of [30, 60]) {
      const full = 1 / (greedy ? 2 * Q : Q);
      const formula = A.emptied(n, A.gain(share, greedy), full);
      const { out } = A.mean(n, { share, greedy });
      near(out / formula, 1, 0.07, `${share} ${n}`); // the formula leaves out the light that comes by chance
      assert.ok(out < n + N * share);
    }
  }
  near(A.emptied(1e-6, 12, 30) / 1e-6, 12, 1e-3);
  near(A.emptied(3000, 12, 30), 3000 + 30 * Math.log(12), 1e-6);
});
test("greedy atoms: half of them lifted lets light by unchanged, and fewer swallow it", () => {
  near(A.gain(0.5, true), 1, 1e-12);
  assert.ok(A.mean(1000, { share: 0.9, greedy: true }).out < 1000 + 0.45 * N, "strong light leaves half of them lifted");
  assert.ok(A.mean(30, { share: 0.3, greedy: true }).out < 15);
  assert.ok(A.mean(30, { share: 0.7, greedy: true }).out > 52);
});
test("the numbers from a laser scatter by the root of their mean", () => {
  const { whole, mean, spread } = moments(A.poisson(12));
  near(whole, 1, 1e-6); near(mean, 12, 1e-6); near(spread, 12, 1e-4);
});

const lab = (more = {}, seconds = 0, seed = 1) => {
  const it = new Lab({ ...defaults(demo), ...more }, { random: randomFrom(seed) });
  it.advance(seconds);
  return it;
};
test("the lab counts its pulses, and starts to count anew with new settings", () => {
  const it = lab({}, 40);
  const f = it.frame();
  assert.ok(f.seen.shots > 5 && f.seen.shots === f.seen.each.reduce((s, v) => s + v));
  assert.equal(f.dots.length, f.seen.shots);
  it.many();
  assert.equal(it.frame().rested.shots, 100);
  assert.deepEqual(it.frame().seen, f.seen, "those sent at once are counted apart");
  near(it.frame().rested.average, f.expects, 4);
  it.set({ ...it.p, photons: 9 }, ["photons"]);
  assert.deepEqual([it.frame().seen.shots, it.frame().rested.shots], [0, 0]);
  assert.ok(it.frame().dots.length > 100, "the dots of another number stay on the graph");
  it.set({ ...it.p, pump: 60 }, ["pump"]);
  assert.equal(it.frame().dots.length, 0);
});
test("a pulse on its way when the settings change is not counted", () => {
  const it = lab({ auto: "off" });
  it.send();
  it.advance(1);
  assert.equal(it.frame().pulses.length, 1);
  it.set({ ...it.p, pump: 80 }, ["pump"]);
  it.advance(4);
  assert.equal(it.frame().seen.shots, 0);
  assert.ok(it.frame().last);
  it.send();
  it.advance(4);
  assert.equal(it.frame().seen.shots, 1);
});
test("without a rest the atoms run out", () => {
  const [slow, fast, sent] = [6, 0.1, 0.1].map((rest, k) => { const it = lab({ pump: 60, photons: 12, rest }, 120); it.many(); const f = it.frame(); return k < 2 ? f.seen.average : f.rested.average; });
  assert.ok(fast < 0.6 * slow, `${fast} against ${slow}`);
  assert.ok(sent > 0.9 * slow, "but not for those sent at once");
});
test("each story is told where it belongs", () => {
  const says = (more, words) => { const it = lab(more, 1); assert.match(advice(it.frame(), it.p), words); };
  says({ below: "take", pump: 30 }, /shrinks/);
  says({ below: "take", pump: 50 }, /clear/);
  says({ pump: 0 }, /nothing happens/);
  says({ photons: 0 }, /Nothing goes in/);
  says({ photons: 35, pump: 60 }, /saturated/);
  says({ photons: 2, pump: 20 }, /chance rules/);
  says({ photons: 12, pump: 60, rest: 0.3 }, /no time/);
  says({ photons: 12, pump: 10 }, /Each photon/);
});
test("a tap on the atoms sends a pulse", async () => {
  parse('<body><div id="a"></div></body>');
  const view = mount($("a"), demo, { seed: 2, buttons: true, params: { auto: "off" } });
  settle([$("a")]);
  await pass(5);
  const { canvas } = view.main;
  const { strip: [x, y, w, h] } = layout({ w: canvas.clientWidth, h: canvas.clientHeight, room: view.main.room });
  const tap = async (cx, cy) => { const at = { clientX: cx, clientY: cy, pointerId: 1, pointerType: "mouse", button: 0 }; canvas.fire("pointerdown", at); canvas.fire("pointerup", at); await pass(3); };
  assert.equal(view.shown.frame.pulses.length, 0);
  await tap(x + w / 2, y + h / 2);
  assert.equal(view.shown.frame.pulses.length, 1);
  await tap(x + w / 2, canvas.clientHeight - 5);
  assert.equal(view.shown.frame.pulses.length, 1);
});
test("the buttons on the picture cover neither graph", () => {
  for (const [w, h] of [[390, 420], [730, 360], [900, 750]]) {
    const bottom = (at) => Math.max(...layout(at).graphs.map(([, y, , high]) => y + high));
    assert.ok(bottom({ w, h, room: 50 }) <= h - 56, `${w} × ${h}`); // 44 px high, 12 px over the edge
    assert.ok(bottom({ w, h }) > h - 6);
  }
});
