// The loops of the Standard Model lab: all diagrams of the electron's magnetism, their numbers, and what the seven with two loops give. tests/symbolic/two-loops.py derives the formulas.
//
//     node tests/js/demos/loops.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { SEVEN, TWO, count, diagrams, digits, kindOfTwo, seven, spelled, turning } from "../../../demos/parts/loops.js";
import { MOMENT } from "../../../demos/parts/rates.js";
import { TALL, gridFor, laid, loopPlaces, packed, pressLoops, risen, sevenPlaces } from "../../../demos/parts/loops-view.js";
import { besides } from "../../../demos/parts/lagrangian-view.js";
import { magnetOn, tellMagnet } from "../../../demos/parts/loops-told.js";
import { EMPTY } from "../../../demos/parts/feynman-sandbox.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { Run } from "../../../demos/kit/run.js";
import demo from "../../../demos/standard-model.js";
import { still } from "../../../demos/index.js";

const { abs, hypot, log, max, min } = Math;
const sum = (a) => a.reduce((x, y) => x + y, 0);

test("as many diagrams are drawn as there are, and no two are alike", () => {
  const wanted = [[1, 1], [7, 6], [72, 50], [891, 518], [12672, 6354]];
  wanted.forEach(([all, single], i) => {
    const list = diagrams(i + 1);
    assert.equal(list.length, all);
    assert.equal(list.filter((d) => !d.rings.length).length, single, "along one electron line");
    assert.equal(count(i + 1), all);
    assert.equal(MOMENT[i][1], all);
    assert.ok(list.findIndex((d) => d.rings.length) === single || !i, "those with closed loops come last");
    if (i < 4) assert.equal(new Set(list.map((d) => `${d.at} ${spelled(d)}`)).size, all);
  });
});

test("each diagram is whole: every photon has two ends, the magnet one, and no closed loop an odd number", () => {
  for (const n of [1, 2, 3, 4]) {
    for (const { line, rings, at, to } of diagrams(n)) {
      assert.equal(to.length, 2 * n + 1);
      to.forEach((j, i) => assert.ok(i === at ? j === -1 : j !== i && to[j] === i));
      assert.ok(rings.every((k) => k % 2 === 0) && line % 2 === 1);
      assert.equal(line + sum(rings), 2 * n + 1);
    }
  }
});

test("the same diagrams by another way: every pairing of all vertices is tried, and those that hang together are counted", () => {
  // Along one electron line, a photon structure is one-particle irreducible if no cut of the line has all photons to one side.
  const irreducible = (n) => {
    let found = 0;
    const size = 2 * n + 1;
    const go = (to, i) => {
      while (i < size && to[i] !== undefined) i++;
      if (i === size) {
        for (let c = 0; c + 1 < size; c++) if (!to.some((j, k) => j >= 0 && k <= c && j > c)) return;
        found++;
        return;
      }
      for (let j = i + 1; j < size; j++) {
        if (to[j] !== undefined) continue;
        const next = to.slice();
        [next[i], next[j]] = [j, i];
        go(next, i + 1);
      }
    };
    for (let at = 0; at < size; at++) {
      const to = Array(size).fill(undefined);
      to[at] = -1;
      go(to, 0);
    }
    return found;
  };
  assert.deepEqual([1, 2, 3, 4].map(irreducible), [1, 6, 50, 518]);
});

test("counts far out: whole numbers of the literature, then twice as many again for each half loop", () => {
  assert.deepEqual([6, 7, 8, 9, 10].map(count), [202770, 3602880, 70425747, 1503484416, 34845294582]);
  for (const n of [5, 50, 119]) assert.ok(abs(digits(n) - Math.log10(count(n))) < 1e-9);
  const step = (n) => 10 ** (digits(n + 1) - digits(n));
  assert.ok(abs(step(119) - step(118) - (step(200) - step(199))) < 0.01, "the rule that takes over goes on as the numbers do");
  // The turning point is where one more loop brings π/α times as many diagrams.
  for (const a of [1 / 137.036, 0.05, 0.2]) {
    const n = turning(a);
    const term = (k) => digits(k) + k * Math.log10(a / Math.PI);
    assert.ok(term(n) <= term(n + 2) && term(n) <= term(max(n - 2, 1)), `1/${1 / a} turns at ${n}`);
  }
});

test("the seven of two loops: every kind is there, and only their sum is the same in every gauge", () => {
  assert.deepEqual(diagrams(2).map(kindOfTwo).sort(), ["corner", "corner", "crossed", "ladder", "pair", "self", "self"]);
  assert.ok(abs(TWO - MOMENT[1][0]) < 1e-12);
  for (const xi of [-1, 0, 1, 2.5, 3, 4]) for (const m of [1e-6, 1e-3, 1e-2]) {
    const v = seven(xi, m);
    assert.ok(abs(sum(v) - TWO) < 1e-12);
    const by = Object.fromEntries(SEVEN.map((s, i) => [s.kind, v[i]]));
    const feynman = Object.fromEntries(SEVEN.map((s, i) => [s.kind, seven(1, m)[i]]));
    assert.ok(abs(by.crossed + by.ladder - feynman.crossed - feynman.ladder) < 1e-12);
    assert.ok(abs(by.corner + by.self - feynman.corner - feynman.self) < 1e-12);
    if (xi !== 1) assert.ok(abs(by.crossed - feynman.crossed) > 0.1);
  }
  const [soft, softer] = [seven(3, 1e-2), seven(3, 1e-6)];
  soft.forEach((v, i) => assert.ok(abs(v - softer[i]) < 1e-12, "no soft photons in Yennie's gauge"));
  assert.ok(abs(seven(1, 1e-3)[2] - seven(1, 1e-2)[2] - log(10) / 2) < 1e-12);
});

test("every diagram stays inside its box, with its vertices apart", () => {
  for (const n of [1, 2, 3, 4]) {
    for (const d of diagrams(n)) {
      const { photons, rings, spots } = laid(d);
      const points = [...spots, ...photons.flatMap(({ path: [p, q, r] }) => [p, r, p.map((v, k) => (v + 2 * q[k] + r[k]) / 4)]), ...rings.flatMap(([x, y, R]) => [[x - R, y - R], [x + R, y + R]])];
      for (const [x, y] of points) assert.ok(x > -0.01 && x < 1.01 && y > -0.01 && y < TALL + 0.01, `${spelled(d)}: ${x}, ${y}`);
      for (let i = 0; i < spots.length; i++) for (let j = 0; j < i; j++) assert.ok(hypot(spots[i][0] - spots[j][0], spots[i][1] - spots[j][1]) > 0.02, `${spelled(d)}: vertices ${i} and ${j}`);
      assert.equal(photons.length, n + 1);
    }
  }
});

const room = (w, h, more = {}) => ({ w, h, head: 40, room: 40, params: { loops: 5, view: "loops", ...more } });
test("nothing stands on anything else, on a phone, a laptop and a slide", () => {
  for (const [w, h] of [[390, 560], [340, 480], [700, 420], [1150, 720], [1600, 900], [420, 250]]) {
    for (const loops of [1, 2, 3, 5]) {
      const state = room(w, h, { loops });
      const { tabs, main, lens, chart } = loopPlaces(state);
      const boxes = [...tabs, main, ...(lens ? [lens] : []), chart];
      boxes.forEach(([x, y, a, b], i) => {
        assert.ok(x >= 0 && y >= 0 && x + a <= w + 0.5 && y + b <= h + 0.5 && a > 0 && b > 0, `${w}×${h}, ${loops} loops: box ${i}`);
        for (const [p, q, c, d] of boxes.slice(0, i)) assert.ok(x >= p + c - 0.5 || p >= x + a - 0.5 || y >= q + d - 0.5 || q >= y + b - 0.5, `${w}×${h}, ${loops} loops: box ${i} on another`);
      });
      const cells = sevenPlaces(main);
      assert.equal(cells.length, 8);
      for (const [x, y, a, b] of cells) assert.ok(x >= main[0] - 1 && x + a <= main[0] + main[2] + 1 && y + b <= main[1] + main[3] + 1 && a > 0);
      const [cols, rows, each] = packed(12672, main[2], main[3]);
      assert.ok(cols * rows >= 12672 && cols * each <= main[2] + 1e-6 && rows * each * TALL <= main[3] + 1e-6);
    }
  }
});

test("the wall fills up, a little faster all the time, and always has room for what is up", () => {
  for (const [n, all] of [[3, 72], [4, 891], [5, 12672]]) {
    let last = 0;
    for (let u = 0; u < 8; u += 0.05) {
      const up = risen(n, all, u);
      assert.ok(up >= last && up >= 1 && up <= all && gridFor(up, all) >= up);
      last = up;
    }
    assert.equal(last, all);
  }
});

test("the view: a press picks the number of loops, leaves one of the seven out, or picks from the wall", () => {
  const run = new Run(demo, { view: "loops" });
  assert.equal(run.params.loops, 2);
  assert.ok(abs(run.readings.sum - TWO) < 1e-12);
  run.set({ diagrams: "1+2+3+4+5+6" });
  assert.match(demo.tell(run.frame, run.params).story, /same in every gauge/);
  run.set({ diagrams: "2+3+4+5+6+7", gauge: 0 });
  assert.match(demo.tell(run.frame, run.params).story, /moves with the gauge/);
  const state = { ...room(1150, 720, run.params), frame: run.frame, keep: {} };
  const asked = [];
  const view = { set: (p) => asked.push(p), act: (...a) => asked.push(a) };
  const middle = ([x, y, w, h]) => ({ x: x + w / 2, y: y + h / 2 });
  const { inner } = besides(state); // what the Lagrangian leaves to it
  const it = loopPlaces(inner);
  assert.ok(demo.pictures.stage.hand.down(middle(it.tabs[4]), state, view), "a press on the picture gets there");
  assert.deepEqual(asked.pop(), { loops: 5 });
  assert.ok(pressLoops(middle(sevenPlaces(it.main)[0]), state, view));
  assert.deepEqual(asked.pop(), { diagrams: "1+2+3+4+5+6+7" });
  assert.equal(pressLoops(middle(sevenPlaces(it.main)[7]), state, view), false);
  run.set({ loops: 5 });
  run.seek(run.t + 30);
  assert.equal(run.frame.up, 12672);
  const all = { ...room(1150, 720, run.params), frame: run.frame, keep: {} };
  assert.ok(pressLoops(middle(loopPlaces(all).main), all, view));
  const [name, i] = asked.pop();
  assert.ok(name === "pick" && i > 0 && i < 12672);
  run.act("pick", i);
  assert.equal(run.frame.pick, i);
  run.set({ strength: 1 });
  assert.match(demo.tell(run.frame, run.params).story, /further loop no longer/);
});

test("every number of loops draws, at every size and in both looks", () => {
  for (const loops of [1, 2, 3, 4]) for (const [width, height] of [[390, 560], [1150, 720], [420, 250]]) for (const theme of ["dark", "light"]) for (const picture of ["stage", "chart"]) {
    const svg = still("standard-model", { params: { view: "loops", loops }, width, height, theme, picture });
    assert.ok(svg.length > 400 && !/NaN|undefined|Infinity/.test(svg));
  }
});

/** As strict as a real canvas, which takes no radius below nothing and no number that is none. */
class Strict extends Recorder {
  ellipse(...given) {
    assert.ok(given[2] >= 0 && given[3] >= 0 && given.slice(0, 7).every(Number.isFinite), `a circle of ${given.slice(0, 4)}`);
    super.ellipse(...given);
  }
}
test("a very small view, with room kept for its buttons, asks a canvas for nothing that it cannot draw", () => {
  const { stage } = demo.pictures;
  for (const loops of [1, 2, 3, 4, 5]) {
    const run = new Run(demo, { view: "loops", loops });
    for (let i = 0; i < 40; i++) run.step(0.1);
    for (const [w, h] of [[320, 120], [240, 120], [120, 120], [600, 120], [320, 160], [320, 200], [320, 279], [200, 290], [390, 300]]) for (const [head, buttons] of [[0, 50], [40, 50], [0, 0]]) {
      const c = new Strict("t");
      stage.still(c, { ...run, frame: run.frame, params: run.params, t: 1, w, h, theme: themes.dark, keep: {}, still: true, room: buttons, head, ratio: 1 });
    }
  }
  const cells = sevenPlaces(loopPlaces({ w: 320, h: 120, head: 0, room: 50, params: { loops: 2 } }).main);
  for (const [, , w, h] of cells) assert.ok(w > 10 && h > 10);
  const svg = still("standard-model", { params: { view: "loops", loops: 2 }, width: 320, height: 120 });
  assert.ok(svg.includes("−0.3285"), "the sum still stands there");
});

/** A diagram as a board of the sandbox, with its vertices called in another order. */
const boardOf = ({ line, rings, to }, step = 1) => {
  const n = to.length;
  const id = (i) => `v${((i * step) % n) + 1}`;
  const joins = Array.from({ length: line - 1 }, (_, i) => [[id(i), 1], [id(i + 1), 0]]);
  rings.reduce((from, k) => {
    for (let i = 0; i < k; i++) joins.push([[id(from + i), 1], [id(from + ((i + 1) % k)), 0]]);
    return from + k;
  }, line);
  to.forEach((j, i) => j > i && joins.push([[id(j), 2], [id(i), 2]]));
  const vertices = Array.from({ length: n }, (_, i) => ({ id: id(i), kind: "ffA", x: (i + 0.5) / n, y: 0.5 })).sort((a, b) => a.id.localeCompare(b.id));
  return { ...EMPTY, vertices, joins };
};
test("the sandbox knows every diagram of the magnetism with up to four loops, however it was put together", () => {
  for (const n of [1, 2, 3, 4]) diagrams(n).forEach((d, i) => assert.equal(magnetOn(boardOf(d, 2)).index, i, spelled(d)));
  const all = diagrams(2).map((d) => magnetOn(boardOf(d, 3)).kind);
  assert.deepEqual(all, diagrams(2).map(kindOfTwo));
});

test("and what is none of them: loops outside, an odd closed loop, another vertex", () => {
  const board = (line, rings, to) => boardOf({ line, rings, to });
  assert.equal(magnetOn(board(3, [], [1, 0, -1])).part, "outside", "a photon on the line that goes out");
  assert.equal(magnetOn(board(1, [2], [1, 0, -1])).part, "outside", "a pair in the magnet's photon");
  assert.equal(magnetOn(board(2, [3], [2, 3, 0, 1, -1])).part, "odd", "three photons on a closed loop");
  const other = boardOf(diagrams(1)[0]);
  assert.equal(magnetOn({ ...other, vertices: other.vertices.map((v, i) => (i ? v : { ...v, kind: "ffZ" })) }), null);
  assert.equal(magnetOn({ ...other, joins: other.joins.slice(1) }), null, "in two pieces, or open");
  const muon = magnetOn({ ...other, pins: { "v1:0": "m" } });
  assert.equal(muon.who, "muon");
});

test("drawn by hand: the ladder gets its number, and the numbers follow the gauge", () => {
  const run = new Run(demo, { view: "sandbox", goal: "free" });
  [0.1, 0.3, 0.5, 0.7, 0.9].forEach((x, i) => run.act("put", "ffA", x, i % 2 ? 0.15 : 0.85, [900, 500]));
  const { board } = run.frame;
  const ids = board.vertices.map((v) => v.id);
  const joined = (a, b) => run.frame.board.joins.some((j) => j.map(String).sort().join() === [a, b].map(String).sort().join());
  for (let n = run.frame.board.joins.length; n > 0; n--) run.act("cut", 0); // whatever has joined by itself
  for (const [a, i, b, j] of [[0, 1, 1, 0], [1, 1, 2, 0], [2, 1, 3, 0], [3, 1, 4, 0], [0, 2, 4, 2], [1, 2, 3, 2]]) {
    run.act("join", [ids[a], i], [ids[b], j]);
    assert.ok(joined([ids[a], i], [ids[b], j]), run.frame.note);
  }
  assert.equal(run.frame.is.magnet.kind, "ladder");
  const told = demo.tell(run.frame, run.params);
  assert.equal(told.figure[0], "0.7775");
  assert.match(told.story, /One of the seven/);
  assert.equal(tellMagnet(run.frame.is.magnet, { gauge: 3, soft: 1e-2 }).figure[0], "−0.1875");
  run.act("cut", run.frame.board.joins.length - 1);
  assert.equal(run.frame.is.magnet, null);
});
