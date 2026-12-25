// Grover's search: what the demo says is what it does.
//
//     node tests/js/demos/grover.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { Hunt, Turned } from "../../../demos/grover.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { still } from "../../../demos/kit/still.js";
import * as qm from "../../../js/qmkit.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const size = ([re, im]) => re * re + im * im;

test("what is said of a look now agrees with its chance", () => {
  const demo = find("grover");
  for (const [items, marked] of [[16, 1], [16, 7], [64, 1], [1024, 1], [1024, 8]]) {
    const run = new Run(demo, { items, marked }, { seed: 3 });
    for (let k = 0; k <= 12 * run.frame.best; k++) {
      run.seek(k / 12);
      const { story } = demo.tell(run.frame, run.params);
      const { success } = run.frame;
      if (/most likely find a wrong one/.test(story)) assert.ok(success < 0.5, `${items}, ${marked}: ${success}`);
      if (/more likely than not/.test(story)) assert.ok(success >= 0.5 && success < run.frame.top, `${items}, ${marked}: ${success}`);
    }
  }
});
test("the columns hold a whole state at every moment, and the best moment is where it says", () => {
  for (const [items, marked] of [[16, 4], [64, 1], [256, 3], [1024, 1]]) {
    const run = new Hunt({ items, marked }, { random: randomFrom(items) });
    assert.equal(new Set(run.places).size, marked);
    let top = 0;
    for (let i = 0; i < 60; i++) {
      const f = run.frame();
      near(marked * size(f.marked) + (items - marked) * size(f.rest), 1, 1e-12);
      near(f.success, marked * size(f.marked), 1e-12);
      if (f.steps <= f.best + 1) top = Math.max(top, f.success);
      run.advance(0.5);
    }
    near(run.frame().top, top, 1e-9);
  }
  // One right place in four is found for certain after a single step.
  near(new Hunt({ items: 16, marked: 4 }).frame().top, 1, 1e-12);
  near(new Hunt({ items: 1024, marked: 1 }).frame().top, 0.99946, 1e-5);
});
test("the chart's curve runs through the state that is shown, between the steps too", () => {
  for (const time of [0.5, 0.8, 1.3, 2.7]) {
    const svg = still(find("grover"), { params: { items: 16, marked: 4 }, picture: "chart", time, width: 400, height: 120, theme: "dark" });
    const numbers = (d) => [...d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)].map((m) => [+m[1], +m[2]]);
    const [curve] = [...svg.matchAll(/<path d="([^"]*)" fill="none"/g)].map((m) => numbers(m[1])).sort((a, b) => b.length - a.length);
    const [, tip] = numbers([...svg.matchAll(/<path d="([^"]*)" fill="none"/g)].at(-1)[1]); // the line up to the present chance
    const i = curve.findIndex(([x]) => x >= tip[0] - 1e-9);
    const [a, b] = [curve[Math.max(i - 1, 0)], curve[i]];
    const s = b[0] === a[0] ? 0 : (tip[0] - a[0]) / (b[0] - a[0]);
    near(a[1] + s * (b[1] - a[1]), tip[1], 0.6, `after ${time} steps`);
  }
});
test("looks find what they should as often as they should, and each one ends its search", () => {
  const run = new Hunt({ items: 64, marked: 2 }, { random: randomFrom(9) });
  let wanted = 0;
  for (let i = 0; i < 3000; i++) {
    run.advance(i % 7);
    wanted += run.frame().success;
    run.look();
    const { found } = run.frame();
    assert.equal(found.hit, run.places.includes(found.place));
    assert.ok(found.place >= 0 && found.place < 64);
    run.look(); // nothing more to see until the next search
    assert.equal(run.looks, i + 1);
    run.advance(run.start - run.t);
    assert.deepEqual([run.frame().found, run.frame().steps], [null, 0]);
  }
  near(run.hits, wanted, 4 * Math.sqrt(3000 / 4));
});

test("with the right turn a whole number of steps never misses, and with half a turn it is Grover's own step", () => {
  const search = qm.grover.search({ items: 64, marked: 3 });
  const same = new Turned(search, Math.PI);
  for (const steps of [0, 0.3, 1, 2.8, 5.5]) {
    for (const part of ["marked", "rest"]) for (const k of ["re", "im"]) near(same.amplitudes(steps)[part][k], search.amplitudes(steps)[part][k], 1e-12);
  }
  assert.equal(same.best, search.best);
  for (const [items, marked] of [[16, 1], [256, 1], [1024, 5]]) {
    const { angle } = qm.grover.search({ items, marked });
    const steps = Math.floor((Math.PI / 2 - angle) / (2 * angle)) + 1;
    const turn = 2 * Math.asin(Math.sin(Math.PI / (4 * steps + 2)) / Math.sin(angle)); // Long's angle
    const it = new Turned(qm.grover.search({ items, marked }), turn);
    near(it.success(steps), 1, 1e-12, `${marked} of ${items}`);
    assert.equal(it.best, steps);
    const { marked: m, rest } = it.amplitudes(1.7);
    near(marked * (m.re ** 2 + m.im ** 2) + (items - marked) * (rest.re ** 2 + rest.im ** 2), 1, 1e-12, "nothing gets lost on the way");
  }
});
