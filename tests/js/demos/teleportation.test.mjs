// Teleportation: what the demo says is what it does.
//
//     node tests/js/demos/teleportation.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { STEPS, Teleporting, arrowOf } from "../../../demos/teleportation.js";

const settings = (more = {}) => ({ ...defaults(find("teleportation")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

for (const [more, want] of [[{}, 1], [{ quality: 60 }, 0.8], [{ bits: "ignore" }, 0.5], [{ quality: 0 }, 0.5]]) {
  test(`runs that pass: ${JSON.stringify(more)}`, () => {
    const run = new Teleporting(settings({ rate: 2000, ...more }), { random: randomFrom(9) });
    run.advance(20000);
    const f = run.frame();
    assert.equal(f.runs, 20000);
    assert.equal(f.expected, want);
    near(f.share, want, 4 * f.error);
    f.answers.forEach((v) => near(v / 20000, 0.25, 0.013)); // whatever is sent
  });
}
test("one run: Bob has no arrow, then four that cancel out, and at the end Alice's", () => {
  const p = settings();
  const v = arrowOf(p);
  for (const seed of [1, 2, 3, 4, 5, 6]) {
    const run = new Teleporting(p, { random: randomFrom(seed) });
    assert.deepEqual([run.frame().held, run.frame().answer], [null, null]);
    run.advance(STEPS.send + 0.01);
    const f = run.frame();
    assert.ok(f.answer !== null && f.held === null);
    [0, 1, 2].forEach((k) => near(total(f.arrows.map((a) => a[k])), 0, 1e-15));
    run.advance(0.95 - STEPS.send - 0.01);
    run.frame().held.forEach((x, k) => near(x, v[k], 1e-12));
  }
});
test("the story of one run promises Bob no more than the pair gives him", () => {
  const demo = find("teleportation");
  const said = (quality, s, seed) => {
    const p = settings({ quality });
    const run = new Teleporting(p, { random: randomFrom(seed) });
    run.advance(s);
    const frame = run.frame();
    return { story: demo.tell(frame, p).story, held: frame.held && Math.hypot(...frame.held), expected: frame.expected };
  };
  const answers = new Set();
  for (let seed = 1; seed <= 24; seed++) {
    for (const [quality, words] of [[100, /the one that Alice had|the state that Alice had/], [50, /points as Alice's did, but it has only 50% of the length/], [0, /no arrow, and the check is a coin toss/]]) {
      const { story, held, expected } = said(quality, 0.95, seed);
      assert.match(story, words);
      assert.equal(/(one|state) that Alice had/.test(story), quality === 100);
      near(held, quality / 100, 1e-12);
      near(expected, (1 + quality / 100) / 2, 1e-12);
      answers.add(/say (\d\d)/.exec(story)[1]);
    }
  }
  assert.equal(answers.size, 4, "every answer has been heard");
  // White noise leaves the pair entangled only while more than a third of its correlation is left.
  for (const [quality, words] of [[100, /half of an entangled pair/], [34, /still entangled/], [33, /too worn to be entangled/], [0, /nothing but noise/]]) assert.match(said(quality, 0.1, 1).story, words);
  assert.match(said(0, STEPS.ask + 0.05, 1).story, /still has no arrow/);
});
