// The Galton board, against closed forms and sums over every path.
//
//     node tests/js/demos/galton.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { LANDS, Board, binomial, bins, roughness, spread, walk } from "../../../demos/galton.js";
import { run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { Recorder } from "../../../demos/kit/draw.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { themeOf } from "../../../demos/kit/style.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const sum = (a) => a.reduce((s, v) => s + v, 0);
const own = (name) => defaults(run(name).demo);

/** The same board by adding up all 2ⁿ paths one by one: 1/√2 at every peg, and i more at every turn back. */
function byPaths(rows, way) {
  const out = Array.from({ length: rows + 1 }, () => [[0, 0], [0, 0]]); // for each bin, what comes from its left and its right
  for (const start of [0, 1]) {
    for (let path = 0; path < 1 << rows; path++) {
      let [turns, going, right] = [0, start, 0];
      for (let row = 0; row < rows; row++) {
        const next = (path >> row) & 1;
        turns += next !== going;
        right += next;
        going = next;
      }
      const size = 2 ** (-rows / 2);
      const [c, s] = [[1, 0], [0, 1], [-1, 0], [0, -1]][turns % 4];
      const [a, b] = way[start];
      out[right][going][0] += size * (a * c - b * s);
      out[right][going][1] += size * (a * s + b * c);
    }
  }
  return out.map((z) => sum(z.map(([a, b]) => a * a + b * b)));
}
const h = Math.SQRT1_2;
const BOTH = [[h, 0], [h, 0]];
test("an unwatched board adds up all its paths", () => {
  for (const rows of [1, 2, 5, 9]) {
    for (const way of [BOTH, [[0, 0], [1, 0]], [[h, 0], [0.3 * h, Math.sqrt(1 - 0.09) * h]]]) {
      const got = bins(walk({ rows, watched: 0, way }).at(-1));
      byPaths(rows, way).forEach((v, k) => near(got[k], v, 1e-12, `row ${rows}, bin ${k}`));
    }
  }
});
test("a board that is always watched is an ordinary one, and between the two every chance stays one", () => {
  for (const rows of [2, 12, 20]) {
    const got = bins(walk({ rows, watched: 1, way: BOTH }).at(-1));
    binomial(rows).forEach((v, k) => near(got[k], v, 1e-12));
    near(spread(got), Math.sqrt(rows) / 2, 1e-12);
  }
  let last = Infinity;
  for (const watched of [0, 0.05, 0.15, 0.4, 1]) {
    const stages = walk({ rows: 12, watched, way: BOTH });
    for (const { p, a } of stages) {
      near(sum(p), 1, 1e-12);
      p.forEach((v, i) => assert.ok(a[i][0] ** 2 + a[i][1] ** 2 <= v + 1e-12, "the unseen part is no more than the whole"));
    }
    near(sum(stages.at(-1).a.map(([x, y]) => x * x + y * y)), (1 - watched) ** 12, 1e-12);
    const now = spread(bins(stages.at(-1)));
    assert.ok(now < last, `${watched}: ${now}`);
    last = now;
    const all = bins(stages.at(-1));
    all.forEach((v, k) => near(v, all[12 - k], 1e-12, "both sides alike"));
  }
});
test("a few watched rows match a sum over who saw what", () => {
  // Three rows, each watched or not: the board's answer has to be the average over the eight cases.
  const watched = 0.3;
  const step = (rho, seen) => { // one row on a list of [weight, amplitudes]
    const next = rho.map(([w, a]) => {
      const b = Array.from({ length: a.length + 2 }, () => [0, 0]);
      for (let j = 0; j < a.length / 2; j++) {
        const [l, r] = [a[2 * j], a[2 * j + 1]];
        b[2 * j] = [h * (l[0] - r[1]), h * (l[1] + r[0])];
        b[2 * j + 3] = [h * (r[0] - l[1]), h * (r[1] + l[0])];
      }
      return [w, b];
    });
    return seen ? next.flatMap(([w, b]) => b.map((z, i) => [w, b.map((_, k) => (k === i ? z : [0, 0]))])) : next;
  };
  const want = new Array(8).fill(0);
  for (let cases = 0; cases < 8; cases++) {
    let rho = [[1, BOTH]];
    let weight = 1;
    for (let row = 0; row < 3; row++) {
      const seen = (cases >> row) & 1;
      weight *= seen ? watched : 1 - watched;
      rho = step(rho, seen);
    }
    for (const [w, a] of rho) a.forEach(([x, y], i) => (want[i] += weight * w * (x * x + y * y)));
  }
  walk({ rows: 3, watched, way: BOTH }).at(-1).p.forEach((v, i) => near(v, want[i], 1e-12));
});
test("at 90° the whole wave starts out to one side", () => {
  const { p } = walk({ rows: 1, watched: 0, way: [[h, 0], [0, h]] }).at(-1);
  near(Math.max(...bins({ p })), 1, 1e-12);
});
test("balls land at the end of each drop and follow the chances, however time is cut", () => {
  const board = () => new Board({ ...own("galton"), rate: 1000 }, { random: randomFrom(5) });
  const [a, b] = [board(), board()];
  a.advance(LANDS - 0.01);
  assert.equal(a.n, 0);
  a.advance(0.02);
  assert.equal(a.n, 1000);
  a.advance(39);
  for (let i = 0; i < 400; i++) b.advance((LANDS + 39.01) / 400);
  assert.deepEqual(a.piles, b.piles);
  assert.equal(sum(a.piles), a.n);
  a.odds.forEach((p, k) => near(a.piles[k] / a.n, p, 4.5 * Math.sqrt((p * (1 - p)) / a.n) + 1e-9, `bin ${k}`));
});

test("pegs that differ: nothing is lost, watching wipes it out, and only the same phases one above another hold the wave", () => {
  const way = [[Math.SQRT1_2, 0], [Math.SQRT1_2, 0]];
  const mean = { true: 0, false: 0 };
  for (const column of [true, false]) {
    for (let seed = 1; seed <= 30; seed++) {
      const rough = roughness({ rows: 16, most: Math.PI, column, random: randomFrom(seed) });
      const odds = bins(walk({ rows: 16, watched: 0, way, rough }).at(-1));
      near(odds.reduce((s, v) => s + v), 1, 1e-12);
      mean[column] += spread(odds) / 30;
      if (seed === 1) bins(walk({ rows: 16, watched: 1, way, rough }).at(-1)).forEach((v, k) => near(v, binomial(16)[k], 1e-12, "watched"));
    }
  }
  assert.ok(mean.true < 0.85 * mean.false, `${mean.true} against ${mean.false}`);
  near(mean.false, 2, 0.2, "with a phase of its own at every peg it spreads like an ordinary ball");
});

test("the light on the board is that of the board in play, also where only its pegs have changed", () => {
  const { demo } = run("galton");
  const keep = {};
  const picture = (params, seed) => {
    const board = new Board(params, { random: randomFrom(seed) });
    demo.pictures.stage.still(new Recorder(320, 400), { frame: board.frame(), params, theme: themeOf("dark"), w: 320, h: 400, t: 0.5, room: 0, keep });
    return Array.from(keep.light.re);
  };
  const rough = { ...own("galton"), rough: 60 };
  const [plain, one, other, none] = [picture(own("galton"), 1), picture(rough, 1), picture(rough, 2), picture({ ...rough, along: "none" }, 2)];
  assert.notDeepEqual(one, plain);
  assert.notDeepEqual(other, one, "another sample");
  assert.notDeepEqual(none, other);
});
