// The wave sandbox: what a hand and the keys do on it. table.test.mjs has its physics.
//
//     node tests/js/demos/sandbox.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { mount } from "../../../demos/index.js";
import { lay } from "../../../demos/kit/field.js";
import { SANDBOX } from "../../../demos/sandbox.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);

parse('<body><div id="a"></div></body>');
const shown = async (n = 3) => {
  settle([$("a")]);
  await pass(n);
};
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
test("on the sandbox a drag throws, paints or erases, a press looks, and keys do the same", async () => {
  const view = mount($("a"), "sandbox", { seed: 2, params: { scene: "empty", join: "replace" }, buttons: true });
  await shown();
  view.pause();
  const { canvas } = view.main;
  const on = () => lay(view.shown.frame.extent, { w: 300, h: 200, room: 50, head: 50 });
  const drag = (from, to) => {
    canvas.fire("pointerdown", spot(on().put(...from)));
    canvas.fire("pointermove", spot(on().put(...to)));
    canvas.fire("pointerup", spot(on().put(...to)));
  };
  drag([-5, 2], [-5, 8]);
  await view.settled();
  near(view.readings.energy, (SANDBOX.pull * 6) ** 2 / 2 + 1 / 9, 1e-9, "a pull of 6 upwards");
  drag([-5, 2], [-5.2, 2]);
  await view.settled();
  near(view.readings.energy, 1 / 9, 1e-9, "a tap leaves it standing");
  const button = (text) => $("a").querySelectorAll("button").find((b) => b.textContent === text);
  button("Hill").click();
  assert.equal(view.params.tool, "wall");
  assert.equal(button("Hill").attributes["aria-pressed"], "true");
  drag([0, -6], [0, 6]);
  await view.settled();
  assert.equal(view.shown.frame.undo, 1);
  assert.ok(Math.max(...view.shown.frame.V) > 10);
  button("Undo").click();
  await view.settled();
  assert.equal(Math.max(...view.shown.frame.V), 0);
  assert.equal(button("Undo").disabled, true);
  button("Look").click();
  canvas.fire("pointerdown", spot(on().put(-5, 2)));
  canvas.fire("pointerup", spot(on().put(-5, 2)));
  await view.settled();
  assert.match(view.caption, /^(It was there|Not there)/);
  button("Find it").click();
  await view.settled();
  assert.match(view.caption, /^Found/);
  // Outside the table a press does nothing.
  const { event } = view.shown.frame;
  canvas.fire("pointerdown", spot([2, 2]));
  await view.settled();
  assert.deepEqual(view.shown.frame.event, event);
  button("Throw").click();
  for (const key of ["ArrowUp", "Enter", "ArrowRight", "ArrowRight", "ArrowRight", "Enter"]) assert.ok(canvas.fire("keydown", { key }).stopped, key);
  await view.settled();
  near(view.readings.energy, (SANDBOX.pull * 2.4) ** 2 / 2 + 1 / 9, 1e-9, "three steps to the right");
  assert.ok(!canvas.fire("keydown", { key: "Tab" }).stopped);
  view.destroy();
});
