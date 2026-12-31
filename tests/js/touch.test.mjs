// What a finger does on the pictures of the labs: where it only means to scroll the page it sets nothing, and a tap still does what a press does.
//
//     node tests/js/touch.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "./page.mjs";
import { mount } from "../../demos/index.js";
import { demos } from "../../demos/all.js";
import { gentle } from "../../demos/kit/gentle.js";

parse("<body><section id=\"a\"></section></body>");
const spot = (clientX, clientY) => ({ pointerId: 1, pointerType: "touch", button: 0, clientX, clientY });
const show = async (demo, more) => {
  const view = mount($("a"), demo, { seed: 1, play: false, ...more });
  settle([$("a")]);
  await pass(2);
  const did = [], { act, set, seek } = view;
  view.act = (...a) => (did.push(["act", ...a]), act.apply(view, a));
  view.set = (...a) => (did.push(["set", ...a]), set.apply(view, a));
  view.seek = (...a) => (did.push(["seek", ...a]), seek.apply(view, a));
  return { view, did, canvas: view.main.canvas };
};
/** A finger that lands at a point and goes up the page. Whether the page scrolls, and then the browser takes the stroke away. */
const stroke = (canvas, x, y) => {
  canvas.fire("pointerdown", spot(x, y));
  const scrolls = !canvas.fire("touchstart", { cancelable: true }).stopped;
  if (scrolls) {
    canvas.fire("pointermove", spot(x + 2, y - 6));
    canvas.fire("pointermove", spot(x + 4, y - 14));
    canvas.fire("pointercancel", spot(x + 4, y - 14));
  } else canvas.fire("pointerup", spot(x, y));
  return scrolls;
};
const grid = function* (canvas, step = 23) {
  for (let y = 5; y < canvas.clientHeight; y += step) for (let x = 5; x < canvas.clientWidth; x += step) yield [x, y];
};

for (const demo of demos.filter((it) => it.pictures.stage.hand)) {
  test(`${demo.name}: a finger that scrolls the page over the picture sets nothing, whatever it shows`, async () => {
    const shows = Object.entries(demo.params).filter(([name, it]) => ["show", "view", "chapter", "ask", "game"].includes(name) && it.options);
    for (const params of [{}, ...shows.flatMap(([name, it]) => it.options.map(([id]) => ({ [name]: id })))]) {
      const { view, did, canvas } = await show(demo, { params });
      assert.equal(canvas.style.touchAction, "pan-y");
      for (const at of grid(canvas, 25)) {
        did.length = 0;
        if (stroke(canvas, ...at)) assert.deepEqual(did, [], `${JSON.stringify(params)} at ${at}`);
      }
      view.destroy();
    }
  });
}

for (const name of ["collapse", "bragg", "superposed-bragg", "hofstadter", "perturbation", "bowling", "jaynes-cummings"]) {
  test(`${name}: a tap does what a press does, and a stroke sideways goes on from there`, async () => {
    const { view, did, canvas } = await show(demos.find((it) => it.name === name));
    let [taps, strokes] = [0, 0];
    for (const [x, y] of grid(canvas)) {
      did.length = 0;
      canvas.fire("pointerdown", spot(x, y));
      if (did.length || canvas.fire("touchstart", { cancelable: true }).stopped) { // near the mark: held at once
        canvas.fire("pointerup", spot(x, y));
        continue;
      }
      canvas.fire("pointerup", spot(x + 1, y + 1));
      taps += Boolean(did.length);
      did.length = 0;
      canvas.fire("pointerdown", spot(x, y));
      canvas.fire("pointermove", spot(x + 14, y + 3));
      canvas.fire("pointermove", spot(x + 40, y + 3));
      canvas.fire("pointerup", spot(x + 40, y + 3));
      strokes += did.length > 1;
    }
    assert.ok(taps > 1 && strokes > 1, `${taps} taps and ${strokes} strokes did something`);
    view.destroy();
  });
}

test("a finger that has set out sideways keeps the picture, and does not scroll the page after all", async () => {
  const { view, did, canvas } = await show(demos.find((it) => it.name === "collapse"));
  const stopped = () => canvas.fire("touchmove", { cancelable: true }).stopped;
  const [from] = [...grid(canvas)].filter(([x, y]) => { // and the mark is far from the first of them in the end, at the last
    did.length = 0;
    canvas.fire("pointerdown", spot(x, y));
    const loose = !did.length && !stopped();
    canvas.fire("pointerup", spot(x, y));
    return loose && did.length;
  });
  canvas.fire("pointerdown", spot(...from));
  canvas.fire("pointermove", spot(from[0] + 4, from[1]));
  assert.ok(!stopped());
  canvas.fire("pointermove", spot(from[0] + 15, from[1] + 2));
  assert.ok(stopped());
  canvas.fire("pointermove", spot(from[0] + 15, from[1] + 40));
  assert.ok(stopped());
  canvas.fire("pointerup", spot(from[0] + 15, from[1] + 40));
  assert.ok(!stopped());
  view.destroy();
});
test("a gentle hand holds near its mark at once, waits elsewhere, and is as before for a mouse", () => {
  const heard = [], note = (name) => (p) => (heard.push([name, p?.x]), true);
  const hand = gentle({ down: note("down"), move: note("move"), up: note("up"), cancel: note("cancel") }, { takes: (p) => p.x > 10, near: (p) => p.x > 90 });
  const state = { keep: {} }, go = (...steps) => (heard.length = 0, steps.map(([name, x, y = 0, touch = true]) => hand[name]({ x, y, touch }, state)));
  assert.deepEqual([go(["down", 50, 0, false], ["move", 52, 0, false], ["up", 52, 0, false]), heard.map(([name]) => name)], [[true, true, true], ["down", "move", "up"]]);
  assert.deepEqual([go(["down", 95], ["move", 95, 40], ["up", 95, 40]), heard.map(([name]) => name)], [[true, true, true], ["down", "move", "up"]]);
  assert.deepEqual([go(["down", 50], ["up", 53, 4]), heard], [["loose", true], [["down", 50], ["up", 53]]], "a tap, where it landed");
  assert.deepEqual([go(["down", 50], ["move", 52, 30], ["cancel", 52, 30]), heard], [["loose", true, true], []], "the page's");
  assert.deepEqual([go(["down", 50], ["move", 52, 30], ["up", 52, 30]), heard], [["loose", true, true], []], "and where there is no page to scroll");
  assert.deepEqual([go(["down", 50], ["move", 55, 0], ["move", 70, 2], ["move", 70, 50], ["cancel", 70, 50]), heard.map(([name]) => name)], [["loose", true, "held", true, true], ["down", "move", "move", "cancel"]]);
  assert.deepEqual([go(["down", 20, 20], ["move", 21, 55], ["move", 60, 56], ["move", 20, 21], ["up", 20, 21]), heard], [["loose", true, true, true, true], []], "down the page and back is no tap, nor a stroke sideways");
});

test("a tap still presses where a press is all there is to do", async () => {
  for (const [name, params, wants] of [
    ["laser-amplifier", {}, /act,send/], ["cooling-arcade", {}, /act,begin/], ["number-states", { ask: "you" }, /set,.*period/], ["gravity-entanglement", { show: "where" }, /set,.*mass/],
    ["universe", { show: "groups" }, /act,look/], ["spdc", { show: "tuning" }, /set,/], ["symmetry", { chapter: "eightfold" }, /set,/],
    ["standard-model", { view: "particles" }, /set,.*particle/], ["standard-model", { view: "loops" }, /set,/],
  ]) {
    const { view, did, canvas } = await show(demos.find((it) => it.name === name), { params });
    for (const at of grid(canvas, 17)) {
      canvas.fire("pointerdown", spot(...at));
      canvas.fire("pointerup", spot(...at));
    }
    assert.match(did.map((it) => JSON.stringify(it).replace(/["[\]]/g, "")).join(" "), wants, `${name} ${JSON.stringify(params)}`);
    view.destroy();
  }
});
test("a mouse or a finger over the galaxy finds how far from its middle it is", async () => {
  const { view, canvas } = await show(demos.find((it) => it.name === "universe"), { params: { show: "galaxy" } });
  let found = 0;
  for (const [clientX, clientY] of grid(canvas)) {
    canvas.fire("pointermove", { ...spot(clientX, clientY), pointerType: "mouse" });
    found += view.main.keep.at > 0;
  }
  assert.ok(found > 9, `${found}`);
  view.destroy();
});
