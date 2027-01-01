// Shor's algorithm: what the demo says is what it does.
//
//     node tests/js/demos/shor.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { randomFrom } from "../../../demos/kit/run.js";
import { PARTS, Runs, baseFor, bases, chances, verdict } from "../../../demos/shor.js";
import * as qm from "../../../js/qmkit.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);

const taking = (base) => (base === 1 ? { draw: "each" } : { draw: "one", a: base }); // as one slider had it once

test("a run splits its number as often as the exact chances say", () => {
  for (const [modulus, base] of [[15, 7], [21, 2], [21, 4], [35, 1]]) {
    const run = new Runs({ modulus, ...taking(base) }, { random: randomFrom(4) });
    const n = 1500;
    run.advance(n);
    const all = chances(modulus);
    const chance = base === 1 ? all.reduce((s, v) => s + v.chance, 0) / all.length : all.find((v) => v.base === base).chance;
    assert.equal(run.done, n);
    near(run.hits / n, chance, 3.5 * Math.sqrt((chance * (1 - chance)) / n), `${modulus} with ${base}`);
  }
  near(chances(15).find((v) => v.base === 7).chance, 0.5, 1e-12);
});
test("the bases, the factors and the reasons are right", () => {
  assert.deepEqual(bases(15), [2, 4, 7, 8, 11, 13]);
  assert.deepEqual([1, 2, 3, 6, 89].map((base) => baseFor({ modulus: 21, ...taking(base) })), [null, 2, 4, 8, 19]);
  for (const modulus of [15, 21, 35, 55, 91]) {
    const run = new Runs({ modulus, ...taking(1) }, { random: randomFrom(modulus) });
    const seen = new Set();
    for (let i = 0; i < 150; i++) {
      const f = run.frame();
      const why = verdict(f);
      seen.add(why);
      let r = 1;
      for (let v = f.base; v !== 1; v = (v * f.base) % modulus) r++;
      assert.equal(f.period, r);
      if (f.factors.length) assert.equal(f.factors[0] * f.factors[1], modulus);
      else if (f.read === r && r % 2 === 0) assert.equal(why, "minus");
      if (why === "missed") assert.notEqual(f.read, r);
      run.advance(1);
    }
    assert.ok(seen.has("factors") && seen.size > 1, `${modulus}: ${[...seen]}`);
  }
  const order = Object.values(PARTS);
  assert.deepEqual(order, order.toSorted((a, b) => a - b));
});
test("the readings pile up where the closed form has its peaks", () => {
  const run = new Runs({ modulus: 21, ...taking(2) }, { random: randomFrom(6) });
  run.advance(300);
  const p = qm.shor.register({ period: 6, qubits: 9 }).probabilities();
  const close = (c) => Math.min(...[0, 1, 2, 3, 4, 5, 6].map((s) => Math.abs(c - (s * 512) / 6))) < 1;
  const share = p.reduce((s, v, c) => s + (close(c) ? v : 0), 0);
  near(run.earlier[2].filter(close).length / 300, share, 0.09);
});
