// The EPR argument: the widths against sums over the pair's own wave function, the runs against the widths, and values from the start against both.
//
//     node tests/js/demos/epr.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { Run } from "../../../demos/kit/run.js";
import { still } from "../../../demos/kit/still.js";
import { LEAST, PASS, Pairs, pair } from "../../../demos/parts/epr.js";

const near = (a, b, by, words = "") => assert.ok(Math.abs(a - b) <= by, `${words} got ${a}, wanted ${b} to ${by}`);
const chance = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
const run = (params, pairs, seed = 5) => {
  const it = new Pairs({ source: "entangled", dx: 0.25, dp: 0.25, measure: "chance", check: "same", ...params }, { random: chance(seed) });
  it.advance(pairs);
  return it.frame();
};
/** Mean and spread of the odds |f|² on the places q. */
const hill = (q, f) => {
  const w = f.map(([re, im]) => re * re + im * im);
  const all = w.reduce((s, v) => s + v, 0);
  const mean = w.reduce((s, v, i) => s + v * q[i], 0) / all;
  return [mean, Math.sqrt(w.reduce((s, v, i) => s + v * (q[i] - mean) ** 2, 0) / all)];
};
const line = (n, reach) => Array.from({ length: n }, (_, i) => reach * ((2 * i + 1) / n - 1));

test("what a reading on I tells of II is what the wave function of the pair says, for x and for p", () => {
  for (const [dx, dp] of [[0.25, 0.25], [0.15, 0.6], [1, 1], [0.8, 0.3]]) {
    const psi = (a, b) => Math.exp(-((a - b) ** 2) / (4 * dx * dx) - (dp * dp * (a + b) ** 2) / 4);
    const it = pair({ dx, dp });
    const x = line(500, 9 * Math.max(it.x.size, dx));
    const p = line(161, 5 * it.p.size);
    const inP = (f) => p.map((k) => f.reduce(([re, im], [a, b], i) => {
      const [c, s] = [Math.cos(k * x[i]), Math.sin(k * x[i])];
      return [re + a * c + b * s, im + b * c - a * s];
    }, [0, 0]));
    // Position 0.7 found on I: II's wave function is the pair's with x₁ put in.
    const [mean, spread] = hill(x, x.map((b) => [psi(0.7, b), 0]));
    near(mean, it.x.slope * 0.7, 1e-6);
    near(spread, it.x.left, 1e-6);
    near(hill(p, inP(x.map((b) => [psi(0.7, b), 0])))[1], it.p.size, 1e-4, "its momentum stays as wide as it was:");
    // Momentum 0.9 found on I: the pair's, summed over x₁ with e^{−ipx₁}.
    const after = x.map((b) => x.reduce(([re, im], a) => [re + psi(a, b) * Math.cos(0.9 * a), im - psi(a, b) * Math.sin(0.9 * a)], [0, 0]));
    const [turned, thin] = hill(p, inP(after));
    near(turned, it.p.slope * 0.9, 2e-4);
    near(thin, it.p.left, 2e-4);
    near(hill(x, after)[1], it.x.size, 1e-5);
  }
});

test("the product is q/(1 + q²), and 1/2 only without entanglement", () => {
  for (const dx of [0.15, 0.4, 1]) for (const dp of [0.15, 0.7, 1]) {
    const q = dx * dp;
    const it = pair({ dx, dp });
    near(it.product, q / (1 + q * q), 1e-12);
    near(it.x.left * it.p.size, LEAST, 1e-12, "after x₁ II has a wave function of least uncertainty:");
    near(it.x.size * it.p.left, LEAST, 1e-12, "and after p₁:");
    assert.ok(it.product <= LEAST + 1e-12 && (q === 1 || it.product < LEAST));
  }
  for (const dx of [0.15, 0.25, 0.6, 1]) assert.ok(pair({ source: "classical", dx, dp: 0.25 }).product > LEAST);
  assert.ok(pair({ dx: 0.25, dp: 0.25, error: 0.47 }).product < LEAST && pair({ dx: 0.25, dp: 0.25, error: 0.48 }).product > LEAST);
});

test("an error of the detectors widens the readings, and not the state of II before it is measured", () => {
  const it = pair({ dx: 1, dp: 1, error: 1 }); // not entangled, so a reading on I changes nothing
  for (const of of ["x", "p"]) {
    near(it[of].size, Math.sqrt(1.5), 1e-12);
    near(it[of].true.size, Math.SQRT1_2, 1e-12);
    near(it[of].true.known, Math.SQRT1_2, 1e-12);
  }
  // By Bayes's rule: II's place given a reading of 0.7 with an error of 0.4, summed over where I was.
  const [dx, dp, error] = [0.25, 0.4, 0.4];
  const state = pair({ dx, dp, error });
  const x = line(700, 12);
  const odds = x.map((b) => x.reduce((s, a) => s + Math.exp(-((a - b) ** 2) / (2 * dx * dx) - (dp * dp * (a + b) ** 2) / 2 - (0.7 - a) ** 2 / (2 * error * error)), 0));
  const [mean, spread] = hill(x, odds.map((v) => [Math.sqrt(v), 0]));
  near(mean, state.x.slope * 0.7, 1e-9);
  near(spread, state.x.true.known, 1e-9);
  near(state.x.left, Math.hypot(state.x.true.known, error), 1e-12);
});

test("a long run finds these widths, with and without errors, and for pairs that only start together", () => {
  for (const params of [{}, { dx: 0.8, dp: 0.15 }, { error: 0.4 }, { source: "classical" }]) {
    const { found, state, product, sigma } = run(params, 60000);
    near(found.x.left / state.x.left, 1, 0.015);
    near(found.p.left / state.p.left, 1, 0.015);
    near(product, state.product, 4 * sigma);
  }
});

test("each question is asked when the particle gets there, and what is asked of I moves nothing on II", () => {
  const it = new Pairs({ dx: 0.25, dp: 0.25, measure: "x", check: "same" }, { random: chance(2) });
  it.advance(PASS.first - 0.01);
  assert.equal(it.frame().pair.first, null);
  it.ask({ measure: "p", check: "same" }); // a change of mind in flight
  it.advance(0.02);
  assert.equal(it.frame().pair.first.of, "p");
  assert.equal(it.frame().pair.second, null);
  it.advance(0.5);
  assert.equal(it.frame().pair.second.of, "p");
  // The same luck with either question: what II carries is the same, and every result is that value.
  const [x, p] = ["x", "p"].map((measure) => run({ measure, check: "same" }, 40.9));
  assert.deepEqual(x.pair.values, p.pair.values);
  assert.equal(x.pair.second.value, x.pair.values.x[1]);
  assert.equal(p.pair.second.value, p.pair.values.p[1]);
});

test("nobody at II can tell what was asked at I", () => {
  // Position is measured on II, after position or after momentum on I: the same spread.
  const spread = (measure, check) => {
    const it = new Pairs({ dx: 0.25, dp: 0.25, measure, check }, { random: chance(9) });
    let sum = 0;
    it.advance(0.9);
    for (let i = 0; i < 20000; i++, it.advance(1)) sum += it.frame().pair.second.value ** 2;
    return Math.sqrt(sum / 20000);
  };
  near(spread("x", "same"), pair({ dx: 0.25, dp: 0.25 }).x.size, 0.04);
  near(spread("p", "other"), pair({ dx: 0.25, dp: 0.25 }).x.size, 0.04);
});

test("a run does not depend on how it is stepped, and only the state of the pairs starts it anew", () => {
  const demo = find("epr");
  const [a, b] = [new Run(demo, {}, { seed: 3 }), new Run(demo, {}, { seed: 3 })];
  a.seek(25.3);
  for (let i = 0; i < 253; i++) b.advance(0.1);
  assert.deepEqual(a.frame.pair, b.frame.pair);
  assert.deepEqual(a.frame.found, b.frame.found);
  const counted = a.frame.counted;
  assert.ok(counted >= 24);
  a.set({ measure: "x", check: "other", rate: 1000, carry: "values" });
  assert.equal(a.frame.counted, counted, "a new question keeps the count");
  a.set({ dx: 0.5 });
  assert.equal(a.frame.counted, 0, "new pairs do not");
});

test("every story has its picture, on a phone, a laptop and a slide", () => {
  for (const params of [{}, { carry: "values" }, { check: "other", measure: "p" }, { source: "classical" }, { dx: 1, dp: 1 }, { dx: 0.15, dp: 0.15, error: 1 }]) {
    for (const [width, height] of [[380, 640], [900, 600], [440, 260]]) {
      for (const time of [0, 0.3, 0.6, 300.9]) {
        const svg = still(find("epr"), { params, time, width, height });
        assert.ok(!/NaN|undefined|Infinity/.test(svg), `${JSON.stringify(params)} at ${time}`);
      }
    }
  }
});

test("the live story follows separability and the expected Reid criterion, not the source selector alone", () => {
  const demo = find("epr");
  for (const check of ["same", "other"]) for (const carry of ["state", "values"]) {
    const story = (params) => {
      const r = new Run(demo, { check, carry, ...params }, { seed: 1 });
      return [r.frame.state.product, demo.tell(r.frame, r.params).story];
    };
    const [separable, independent] = story({ dx: 1, dp: 1 });
    near(separable, LEAST, 1e-12);
    assert.match(independent, /separable and independent/);
    const [noisy, broad] = story({ dx: 0.25, dp: 0.25, error: 0.5 });
    assert.ok(noisy > LEAST);
    assert.match(broad, /do not demonstrate the Reid EPR criterion/);
    assert.doesNotMatch(broad, /sharper than any wave function allows/);
    const [pure, sharp] = story({ dx: 0.25, dp: 0.25, error: 0 });
    assert.ok(pure < LEAST);
    assert.match(sharp, /multiply to less than 0.5/);
    assert.match(story({ source: "classical" })[1], /not entangled/);
  }
});
