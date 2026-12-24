// Quantum mini golf: against numbers worked out another way, and what a hand does on the green.
//
//     node tests/js/demos/golf.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { GREEN, Golf, HOLES } from "../../../demos/golf.js";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { lay } from "../../../demos/kit/field.js";
import { randomFrom } from "../../../demos/kit/run.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const own = (name) => defaults(run(name).demo);
/** Random numbers that somebody has chosen, and after them a half for ever. */
const chosen = (...list) => () => list.shift() ?? 0.5;

// --- mini golf ---------------------------------------------------------------------------------------------------------------------------
const golf = (more = {}, random = randomFrom(3)) => new Golf({ ...own("golf"), ...more }, { random });
const roll = GREEN.run / GREEN.pace;
test("every hole has its tee and its cup in the open, and its show putt has a chance", () => {
  HOLES.forEach(({ name, tee, cup }, i) => {
    const it = golf({ hole: i + 1 });
    const { grid, V } = it.table;
    for (const [x, y] of [tee, cup]) {
      for (let p = 0, q = 0; p < grid.nx; p++) {
        for (let r = 0; r < grid.ny; r++, q++) if (Math.hypot(grid.x[p] - x, grid.y[r] - y) < 1.4) assert.ok(V[q] < 5, `${name}: ${V[q]} at ${x}, ${y}`);
      }
    }
    it.advance(roll - 0.01);
    assert.ok(it.table.lost > 0.03 && it.table.lost < 0.75, `${name}: ${it.table.lost}`);
    near(it.table.lost + it.table.norm(), 1, 1e-9, "in the cup or on the green");
  });
});
test("the wave gets through the thin wall round the cup, and hardly through a thicker one", () => {
  const { tee, putt, ground } = HOLES[3];
  assert.ok(putt[0] ** 2 / 2 < 16);
  const it = golf({ hole: 4 });
  it.advance(roll - 0.01);
  const thin = it.table.lost;
  const thick = golf({ hole: 4 });
  thick.table.shape((x, y) => Math.max(thick.table.V[0] * 0, Math.abs(Math.hypot(x - 13, y) - 4) < 0.6 ? 16 : 0, Math.abs(x) > 24.5 || Math.abs(y) > 11.5 ? 40 : 0));
  thick.table.throwIn({ x: tee[0], y: tee[1], kx: putt[0], ky: putt[1], sigma: 1.8 });
  thick.advance(roll - 0.01);
  assert.ok(ground(13, 4, 0.08) > 12);
  assert.ok(thin > 15 * thick.table.lost, `${thin} and ${thick.table.lost}`);
});
test("the first putt goes back to the tee and counts one, and the ball is putted from where it was found", () => {
  const it = golf({}, chosen(0.999, 0.5, 0.5, 0.5, 0.5));
  it.advance(1);
  assert.deepEqual([it.show, it.strokes], [true, 0]);
  it.look(); // the show's own look changes nobody's card
  assert.deepEqual(it.card, {});
  const mine = golf({}, () => 0.1); // an early number, so it is found on the green
  mine.putt(3, 0);
  assert.deepEqual([mine.show, mine.strokes, mine.phase, mine.ball], [false, 1, "roll", HOLES[0].tee]);
  mine.putt(3, 0);
  assert.equal(mine.strokes, 1, "one putt at a time");
  mine.advance(1);
  mine.look();
  assert.equal(mine.phase, "found");
  const { at } = mine.event;
  mine.advance(10);
  assert.deepEqual([mine.phase, mine.ball], ["lie", at]);
  const m = mine.table.grid.moments(mine.table.psi);
  near(m.meanX, at[0], 1e-3);
  near(m.meanY, at[1], 1e-3);
  mine.putt(0, 2);
  assert.equal(mine.strokes, 2);
  // The cup: a number beyond everything that is still on the green.
  mine.random = () => 2;
  mine.look();
  assert.deepEqual([mine.phase, mine.card], ["in", { 1: 2 }]);
  mine.advance(50);
  assert.equal(mine.phase, "in", "it waits for the next putt");
  mine.again();
  assert.deepEqual([mine.phase, mine.card, mine.strokes], ["lie", {}, 0]);
});
test("the ball drops as often as the chance says", () => {
  const it = golf({});
  it.advance(roll - 0.01);
  const { table } = it;
  const chance = table.lost;
  const kept = [table.psi.re.slice(), table.psi.im.slice()];
  const random = randomFrom(11);
  let inside = 0;
  const tries = 1500;
  for (let i = 0; i < tries; i++) {
    table.psi.re.set(kept[0]);
    table.psi.im.set(kept[1]);
    table.lost = chance;
    if (!table.find(GREEN.blur, random)) inside++;
  }
  near(inside / tries, chance, 4 * Math.sqrt((chance * (1 - chance)) / tries));
});
test("a ball found in a wall is laid beside it", () => {
  const it = golf({ hole: 2 });
  it.putt(1, 0);
  // Everything that is left is put into the bank, where a blurred find can end up as well.
  it.table.throwIn({ x: -1, y: -9, kx: 0, ky: 0, sigma: 0.3 });
  it.look();
  const [x, y] = it.event.at;
  const { grid, V } = it.table;
  const q = grid.x.indexOf(x) * grid.ny + grid.y.indexOf(y);
  assert.ok(V[q] <= 5);
  assert.ok(Math.abs(x + 1) < 2.5, `${x}, ${y}`);
});

// --- hands -------------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');
const shown = async (n = 3) => {
  settle([$("a")]);
  await pass(n);
};
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
const over = (view) => lay(view.shown.frame.extent, { w: 300, h: 200, room: 50, head: 0 }); // neither has a row of tools
const button = (text) => $("a").querySelectorAll("button").find((b) => b.textContent === text);
test("on the green a pull putts from the ball, and the keys do too", async () => {
  const view = mount($("a"), "golf", { seed: 2, buttons: true, play: false });
  await shown();
  const { canvas } = view.main;
  assert.equal(button("Look now").disabled, true, "nobody looks into the show");
  canvas.fire("pointerdown", spot(over(view).put(-10, 0)));
  canvas.fire("pointermove", spot(over(view).put(-9, 0)));
  canvas.fire("pointerup", spot(over(view).put(-9, 0)));
  await view.settled();
  view.pause();
  assert.deepEqual([view.shown.frame.show, view.readings.strokes, view.shown.frame.phase], [false, 1, "roll"]);
  assert.equal(button("Look now").disabled, false);
  button("Look now").click();
  await view.settled();
  assert.match(view.caption, /^(Not in the cup|In the cup)/);
  button("Next hole").click();
  await view.settled();
  assert.deepEqual([view.params.hole, view.readings.strokes, view.shown.frame.phase], [2, 0, "lie"]);
  for (const key of ["ArrowRight", "ArrowRight", "ArrowUp", "Enter"]) assert.ok(canvas.fire("keydown", { key }).stopped, key);
  await view.settled();
  assert.equal(view.readings.strokes, 1);
  view.destroy();
});
test("a new hole shows its own ground, and after a hole the line starts from the tee again", async () => {
  const view = mount($("a"), "golf", { seed: 2, buttons: true, play: false });
  await shown();
  const { canvas, keep } = view.main;
  const first = keep.shade;
  view.set({ hole: 2 });
  await shown();
  assert.notEqual(keep.shade, first);
  // In the cup from a place on the way, then a tap on the tee: the ball stands still there.
  const { frame } = view.shown;
  Object.assign(frame, { show: false, phase: "in", ball: [-6, 1], event: { kind: "in", chance: 0.5 } });
  const { tee } = HOLES[1];
  canvas.fire("pointerdown", spot(over(view).put(...tee)));
  assert.deepEqual(keep.draft.from, tee);
  canvas.fire("pointerup", spot(over(view).put(...tee)));
  await view.settled();
  assert.equal(view.readings.strokes, 0, "a tap is no putt");
  view.destroy();
});
