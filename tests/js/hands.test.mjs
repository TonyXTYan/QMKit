// What the page does for hands on every lab, whatever the lab: two fingers, a finger along the time, hints, the way back, and the controls that a finger can hit.
//
//     node tests/js/hands.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, heard, parse, run as pass, settle } from "./page.mjs";
import { mount } from "../../demos/index.js";
import { demos } from "../../demos/all.js";
import { asLink } from "../../demos/kit/advanced.js";
import { controls } from "../../demos/kit/controls.js";
import { read } from "../../demos/kit/given.js";
import { Turntable } from "../../demos/kit/pictures.js";
import { softCloud } from "../../demos/kit/soft.js";

const find = (name) => demos.find((it) => it.name === name);
const open = async (name, more) => {
  parse('<body><section id="a"></section><div id="c"></div></body>');
  const view = mount($("a"), typeof name === "string" ? find(name) : name, { seed: 1, play: false, worker: false, buttons: true, ...more });
  settle([$("a")]);
  await pass(3);
  return { view, canvas: view.main.canvas, table: view.main.table, box: view.main.box };
};
const spot = (clientX, clientY, pointerId = 1, more) => ({ pointerId, pointerType: "touch", button: 0, clientX, clientY, ...more });
/** A picture of its own, with depth, for hands alone: the test page has no graphics card, so the labs' own stand flat in it. */
const ball = (more) => ({ ...find("bloch"), pictures: { ...find("bloch").pictures, stage: { ...find("bloch").pictures.stage, ...more } } });

test("two fingers tip a picture with depth and bring it closer, while one turns it and leaves up and down to the page", async () => {
  const { view, canvas, table } = await open(ball({ closer: true }));
  const { yaw, pitch } = table;
  canvas.fire("pointerdown", spot(100, 100));
  assert.ok(!canvas.fire("touchstart", { cancelable: true, touches: [1] }).stopped, "one finger may scroll");
  canvas.fire("pointermove", spot(120, 105));
  assert.ok(table.yaw < yaw && table.pitch === pitch);
  canvas.fire("pointerdown", spot(160, 100, 2));
  assert.ok(canvas.fire("touchstart", { cancelable: true, touches: [1, 2] }).stopped, "two may not");
  const at = table.yaw;
  canvas.fire("pointermove", spot(120, 125));
  canvas.fire("pointermove", spot(160, 120, 2));
  canvas.fire("pointermove", spot(120, 145));
  canvas.fire("pointermove", spot(160, 140, 2));
  assert.ok(table.pitch > pitch + 0.05 && Math.abs(table.yaw - at) < 1e-9, `${table.pitch - pitch}`);
  const before = table.closer;
  canvas.fire("pointermove", spot(80, 145));
  canvas.fire("pointermove", spot(200, 140, 2));
  assert.ok(table.closer > 2 * before, `${table.closer}`);
  canvas.fire("pointerup", spot(200, 140, 2));
  const rest = { ...table };
  canvas.fire("pointermove", spot(60, 190));
  assert.deepEqual({ ...table }, rest, "the finger that is left begins nothing");
  canvas.fire("pointerup", spot(60, 190));
  assert.ok(table.touched && view.moved);
  view.destroy();
});
test("two fingers on a picture that can't come closer only turn and tip it, and take back a press that was not yet sure", async () => {
  const heard = [], note = (name, gives) => () => (heard.push(name), gives);
  const { view, canvas, table } = await open(ball({ hand: { down: note("down", "loose"), move: note("move", true), up: note("up", true), cancel: note("cancel", true) } }));
  canvas.fire("pointerdown", spot(100, 100));
  canvas.fire("pointerdown", spot(160, 100, 2));
  canvas.fire("pointermove", spot(100, 120));
  canvas.fire("pointermove", spot(220, 120, 2));
  canvas.fire("pointermove", spot(100, 140));
  for (const id of [1, 2]) canvas.fire("pointerup", spot(100, 140, id));
  assert.deepEqual(heard, ["down", "cancel"]);
  assert.equal(table.closer, 1);
  view.destroy();
});
test("keys and a trackpad bring it closer too, and never further than it was or nearer than six times", async () => {
  const { view, canvas, table } = await open(ball({ closer: true }));
  assert.ok(canvas.fire("keydown", { key: "+" }).stopped);
  assert.ok(Math.abs(table.closer - 1.2) < 1e-12);
  canvas.fire("keydown", { key: "-" });
  canvas.fire("keydown", { key: "-" });
  assert.equal(table.closer, 1);
  assert.ok(!canvas.fire("wheel", { deltaY: -100 }).stopped, "the wheel by itself is the page's");
  assert.ok(canvas.fire("wheel", { deltaY: -100, ctrlKey: true }).stopped);
  assert.ok(Math.abs(table.closer - Math.E) < 1e-12);
  for (let i = 0; i < 9; i++) canvas.fire("wheel", { deltaY: -100, ctrlKey: true });
  assert.equal(table.closer, 6);
  view.destroy();
});
test("how close it is goes along in a link and in a picture, and nothing strange in one brings it out of range", async () => {
  const { view, table } = await open(ball({ closer: true }));
  view.look({ closer: 2.5 });
  assert.match(asLink(view), /(^|&)closer=2\.5(&|$)/);
  assert.equal(read(view.demo, `?${asLink(view)}`).options.closer, 2.5);
  view.look({ closer: 1 });
  assert.doesNotMatch(asLink(view), /closer/);
  view.destroy();
  assert.equal(new Turntable({}).angles({ yaw: 0, pitch: 1 }).closer, 1);
  for (const [given, shown] of [[99, 6], [-3, 1], [0, 1], [NaN, 1], [Infinity, 6], [0.2, 1], ["2", 2]]) assert.equal(Object.assign(new Turntable({}), { closer: given }).angles({ yaw: 0, pitch: 1 }).closer, shown);
  const hydrogen = find("hydrogen"), cloud = hydrogen.pictures.stage;
  assert.ok(cloud.closer && find("tunnelling").pictures.stage.closer && !find("bloch").pictures.stage.closer);
  assert.equal(table.closer, 1);
  for (const given of ["0", "-3", "NaN", "Infinity", "1e99", "two"]) {
    const { options } = read(find("bloch"), `?closer=${given}`);
    const it = await open(ball({ closer: true }), options);
    assert.ok(it.table.closer >= 1 && it.table.closer <= 6, given);
    it.view.look({ closer: 1 });
    assert.equal(it.table.angles({ yaw: 0, pitch: 1 }).closer, 1, given);
    it.view.look({ closer: 2 });
    assert.equal(it.table.closer, 2, given);
    it.view.destroy();
  }
});
test("Start over shows too where a link alone has the picture turned or closer", async () => {
  for (const search of ["?closer=2.5&play=off", "?yaw=40", "?pitch=20&play=off", "?above=1"]) {
    const { view, table } = await open(ball({ closer: true, above: true }), read(find("bloch"), search).options);
    controls(view, $("c"));
    const back = press(view, "Start over");
    assert.ok(!back.hidden && view.moved, search);
    back.click();
    assert.ok(back.hidden && !view.moved, search);
    await pass(2);
    assert.deepEqual([table.closer, table.goal], [1, 0]);
    view.destroy();
  }
});
test("a cloud twice as close is the middle of the same cloud, twice as large", () => {
  const n = 24, block = new Float32Array(2 * n ** 3);
  for (let i = 0; i < n ** 3; i++) {
    const [x, y, z] = [i % n, Math.floor(i / n) % n, Math.floor(i / n ** 2)].map((v) => (2 * v) / (n - 1) - 1);
    block[2 * i] = Math.exp(-6 * ((x - 0.2) ** 2 + y * y + z * z));
  }
  const draw = (size, closer) => {
    const out = new Uint8ClampedArray(4 * size * size);
    softCloud(out, { width: size, height: size, block, n, yaw: 0.3, pitch: 0.4, closer });
    return (i, j) => out[4 * (j * size + i)];
  };
  const [far, near] = [draw(96, 1), draw(96, 2)];
  let worst = 0;
  for (let j = 30; j < 66; j += 3) for (let i = 30; i < 66; i += 3) worst = Math.max(worst, Math.abs(near(i, j) - far(Math.round(48 + (i - 48) / 2), Math.round(48 + (j - 48) / 2))));
  assert.ok(worst < 40 && Math.abs(near(20, 48) - far(20, 48)) > 15, `${worst}, ${near(20, 48)} ${far(20, 48)}`);
});

test("a finger drags sideways along the time, and up or down is the page's", async () => {
  const { view, canvas } = await open("carpet");
  const went = [], { seek } = view;
  view.seek = (t) => (went.push(t), seek.call(view, t));
  const [x, y] = [150, 100];
  canvas.fire("pointerdown", spot(x, y));
  canvas.fire("pointermove", spot(x + 2, y + 12));
  canvas.fire("pointermove", spot(x + 60, y + 14));
  assert.ok(!canvas.fire("touchmove", { cancelable: true }).stopped);
  canvas.fire("pointercancel", spot(x + 60, y + 14));
  assert.deepEqual(went, [], "it set out down the page");
  canvas.fire("pointerdown", spot(x, y));
  canvas.fire("pointermove", spot(x + 12, y + 2));
  assert.ok(canvas.fire("touchmove", { cancelable: true }).stopped, "from here on it is the picture's");
  canvas.fire("pointermove", spot(x + 40, y + 30));
  canvas.fire("pointerup", spot(x + 40, y + 30));
  assert.ok(went.length >= 2 && went.every(Number.isFinite), `${went}`);
  view.destroy();
});

test("a picture keeps clear of as many rows of buttons as there are", async () => {
  const { view } = await open("bell");
  view.resize();
  await pass(2);
  assert.equal(view.main.room, 50);
  view.main.row.className = "three rows";
  Object.defineProperty(view.main.row, "offsetHeight", { value: 70 });
  view.resize();
  await pass(2);
  assert.equal(view.main.room, 76);
  Object.defineProperty(view.main, "bar", { value: { offsetHeight: 400 } });
  view.resize();
  await pass(2);
  assert.equal(view.main.head, 80, "but never more than two fifths of the picture");
  view.destroy();
});

test("the choices on a picture have their question before them, once for the eye and once for a screen reader", async () => {
  for (const demo of demos.filter((it) => it.modes && !it.heavy)) {
    const { view, box } = await open(demo);
    const bar = box.querySelector(".qmkit-tools"), ask = bar.querySelector(".qmkit-ask");
    assert.equal(bar.children[0], ask, demo.name);
    assert.equal(ask.textContent, `${bar.attributes["aria-label"]}:`);
    assert.equal(ask.attributes["aria-hidden"], "true");
    assert.doesNotMatch(ask.textContent, /undefined|=>|\$/, demo.name);
    view.destroy();
  }
});

test("the choices on a picture stand there alone, and in the panel where the picture has no buttons or they have a note", async () => {
  const inPanel = () => ["input", "select"].some((kind) => $("c").querySelectorAll(kind).some((it) => it.dataset.param === modes));
  let modes;
  for (const name of ["epr", "quantum-measurement", "standard-model"]) { // the second and the third are compact, so that a long choice is a list that opens
    for (const [buttons, note, there] of [[true, "", false], [true, "A word on it.", true], [false, "", true], [false, "A word on it.", true]]) {
      const { view } = await open(name, { buttons });
      ({ modes } = view.demo);
      const { params } = view.demo;
      const held = params[modes];
      try {
        params[modes] = { ...held, note };
        controls(view, $("c"));
        assert.equal(Boolean(view.main.bar), buttons, name);
        assert.equal(inPanel(), there, `${name}, ${buttons ? "with" : "without"} buttons${note && " and with a note"}`);
      } finally { params[modes] = held; }
      view.destroy();
    }
  }
});

test("a hint says what a hand can do until a hand has done it", async () => {
  const seen = async (name, more) => {
    const { view, canvas, box } = await open(name, { hints: true, ...more });
    return { view, canvas, way: () => box.querySelector(".qmkit-way") };
  };
  const { view, canvas, way } = await seen("collapse");
  assert.equal(way().textContent, find("collapse").pictures.stage.hint);
  let told = 0;
  view.on("hand", () => told++);
  canvas.fire("pointerdown", spot(150, 190)); // a finger that goes on to scroll
  canvas.fire("pointercancel", spot(150, 190));
  assert.equal(told, 0);
  canvas.fire("keydown", { key: "ArrowUp" });
  canvas.fire("keydown", { key: "ArrowUp" });
  assert.equal(told, 1, "told once");
  assert.equal(way().style.opacity, "0");
  await new Promise((done) => setTimeout(done, 450));
  assert.equal(way(), null);
  view.destroy();
  for (const [name, more, words] of [["bloch", {}, /^Drag to turn it\.$/], ["carpet", {}, /pick a time/], ["bell", {}, /^$/], ["symmetry", {}, /^$/], ["number-states", { params: { ask: "you" } }, /comb/], ["number-states", {}, /^$/]]) {
    const it = await seen(name, more);
    assert.match(it.way().textContent, words, name);
    assert.equal(it.way().hidden, !it.way().textContent);
    it.view.destroy();
  }
  const { view: quiet, box } = await open("bloch");
  assert.equal(box.querySelector(".qmkit-way"), null, "only where a page asks for it");
  quiet.destroy();
});
test("a hint comes with the first picture, over as many buttons as there are, and not before", async () => {
  parse('<body><section id="a"></section></body>');
  const view = mount($("a"), find("collapse"), { seed: 1, play: false, worker: false, buttons: true, hints: true });
  const way = $("a").querySelector(".qmkit-way");
  assert.ok(way.hidden && !view.main.draws);
  settle([$("a")]);
  await pass(3);
  assert.deepEqual([way.hidden, way.style.bottom], [false, `${view.main.under + 16}px`]);
  assert.ok(view.main.under >= 44);
  view.destroy();
});
test("every hint is a sentence or two, for every setting of a lab", () => {
  for (const demo of demos) {
    const { hint } = demo.pictures.stage;
    const params = Object.fromEntries(Object.entries(demo.params).map(([k, p]) => [k, p.value]));
    const all = typeof hint !== "function" ? [hint] : [hint(params), ...Object.entries(demo.params).filter(([, p]) => p.kind === "choice").flatMap(([k, p]) => p.options.map(([v]) => hint({ ...params, [k]: v })))];
    for (const words of all) if (words) assert.match(words, /^[A-Z].{10,78}[.]$/, demo.name);
  }
});

function press(view, words) {
  return $("c").querySelectorAll("button").find((b) => b.textContent === words);
}
test("Start over shows once something is changed, and brings back every setting, the view and the start of the run", async () => {
  const { view, table } = await open(ball({ closer: true }));
  controls(view, $("c"));
  const back = press(view, "Start over");
  await pass(1);
  assert.ok(back.hidden && !view.moved);
  const first = { ...view.params }, { yaw } = table;
  view.set({ mode: "hand" });
  await pass(2);
  assert.ok(!back.hidden);
  view.look({ closer: 3, yaw: 1 });
  view.seek(3);
  await view.settled();
  back.click();
  await pass(2);
  assert.deepEqual({ ...view.params }, first);
  assert.deepEqual([table.closer, +table.yaw.toFixed(6), view.probing], [1, +yaw.toFixed(6), null]);
  assert.ok(view.t < 3 && back.hidden);
  view.destroy();
});
test("Start over shows at once when a picture that stands still is turned, by key, hand or button", async () => {
  for (const how of [(it) => it.canvas.fire("keydown", { key: "ArrowRight" }), (it) => it.canvas.fire("wheel", { deltaY: -50, ctrlKey: true }), (it) => it.view.fromAbove(true), (it) => it.view.look({ yaw: 1 }),
    (it) => { it.canvas.fire("pointerdown", spot(100, 100)); it.canvas.fire("pointermove", spot(140, 100)); it.canvas.fire("pointerup", spot(140, 100)); }]) {
    const it = await open(ball({ closer: true, above: true }));
    controls(it.view, $("c"));
    const back = press(it.view, "Start over");
    assert.ok(back.hidden);
    how(it);
    assert.ok(!back.hidden, String(how));
    it.view.look({ yaw: null, pitch: null, above: 0, closer: 1 });
    assert.ok(back.hidden);
    it.view.destroy();
  }
});
test("Start over brings back the usual speed, and shows at once when only that was changed", async () => {
  const { view } = await open("bloch");
  controls(view, $("c"));
  await pass(1);
  const back = press(view, "Start over");
  assert.ok(back.hidden);
  view.speed = 4;
  assert.ok(!back.hidden && view.moved, "with no frame between");
  back.click();
  await pass(2);
  assert.ok(view.speed === 1 && back.hidden && !view.moved);
  view.destroy();
});
test("the sound stays as it is through Start over", async () => {
  const demo = demos.find((it) => it.sound?.setting);
  const { view } = await open(demo, { sound: true });
  const { setting } = demo.sound;
  assert.equal(view.params[setting], "on");
  assert.ok(!view.moved, "the sound alone is no change");
  view.restore();
  assert.equal(view.params[setting], "on");
  view.destroy();
});

test("the same preset once more starts it again", async () => {
  for (const name of ["bloch", "collapse", ...demos.filter((it) => it.compact && Object.keys(it.presets ?? {}).length && !it.heavy).map((it) => it.name)].filter((name) => Object.keys(find(name).presets).length)) {
    const { view } = await open(name);
    controls(view, $("c"));
    const [words, params] = Object.entries(view.demo.presets)[0];
    let starts = 0;
    const { reset } = view;
    view.reset = (...a) => (starts++, reset.apply(view, a));
    const list = $("c").querySelector("select.presets");
    if (list) {
      const once = press(view, "Once more");
      view.set(params);
      await pass(2);
      assert.equal(list.value, words);
      assert.ok(!once.hidden);
      once.click();
    } else {
      press(view, words).click();
      await pass(1);
      const had = starts;
      press(view, words).click();
      assert.equal(starts, had + 1);
    }
    assert.ok(starts >= 1, name);
    assert.ok(view.playing);
    view.destroy();
    view.reset = reset;
  }
});

test("a slider for whole numbers has one down and one up, which stop at its ends, and no other has them", async () => {
  const { view } = await open("number-states", { params: { light: "exact" } });
  controls(view, $("c"));
  const row = $("c").querySelectorAll("input").find((it) => it.dataset.param === "exact").closest(".slide");
  const [less, more] = row.querySelectorAll(".step");
  assert.deepEqual([less.attributes["aria-label"], more.attributes["aria-label"]], ["One down: Photons", "One up: Photons"]);
  more.fire("click");
  assert.equal(view.params.exact, 5);
  for (let i = 0; i < 20; i++) more.click();
  assert.deepEqual([view.params.exact, more.disabled, less.disabled], [15, true, false]);
  for (let i = 0; i < 20; i++) less.click();
  assert.deepEqual([view.params.exact, more.disabled, less.disabled], [0, false, true]);
  const other = $("c").querySelectorAll("input").find((it) => it.dataset.param === "leak").closest(".slide");
  assert.equal(other.querySelector(".step"), null);
  view.destroy();
});
test("one up and one down keep to a slider's own steps, in every lab", async () => {
  let tried = 0;
  for (const demo of demos.filter((it) => !it.heavy)) {
    const view = { demo, params: Object.fromEntries(Object.entries(demo.params).map(([k, p]) => [k, p.value])), on: () => {}, set(now) { this.params = { ...this.params, ...now }; } };
    parse('<body><div id="c"></div></body>');
    controls(view, $("c"));
    for (const b of $("c").querySelectorAll(".step").filter((it) => it.textContent === "+" && !it.disabled)) {
      const name = b.parent.querySelector("input").dataset.param, p = demo.params[name], was = view.params[name];
      b.click();
      const by = view.params[name] - was;
      assert.ok(by > 0 && Number.isInteger(by) && view.params[name] <= p.max, `${demo.name}, ${name}: ${by}`);
      tried++;
    }
  }
  assert.ok(tried > 60, `${tried}`);
});

test("a setting that doesn't count just now has no control, and is never greyed out", async () => {
  for (const demo of demos.filter((it) => !it.heavy)) {
    const { view } = await open(demo);
    controls(view, $("c"));
    controls(view, $("c"), { advanced: true });
    for (const [name, p] of Object.entries(demo.params)) {
      const control = [...$("c").querySelectorAll("input"), ...$("c").querySelectorAll("select")].find((it) => it.dataset.param === name);
      if (!control || !p.off) continue;
      const row = control.closest("fieldset") ?? control.closest(".slide") ?? control.closest(".pick");
      assert.equal(row.hidden, Boolean(p.off(view.params) || (p.when && !p.when(view.params))), `${demo.name}, ${name}`);
      assert.ok(!control.disabled);
    }
    view.destroy();
  }
});

test("what a finger sets on a picture is written beside the finger, and not for a mouse", async () => {
  for (const pointerType of ["touch", "mouse"]) {
    const { view, canvas, box } = await open("collapse");
    const tag = () => box.querySelector(".qmkit-held");
    const was = view.params;
    let seen = 0;
    for (let clientY = 5; clientY < 200; clientY += 23) for (let clientX = 5; clientX < 300; clientX += 46) {
      canvas.fire("pointerdown", spot(clientX, clientY, 1, { pointerType }));
      canvas.fire("pointermove", spot(clientX + 15, clientY, 1, { pointerType }));
      canvas.fire("pointermove", spot(clientX + 20, clientY, 1, { pointerType }));
      await pass(2);
      if (pointerType === "mouse") assert.equal(tag(), null);
      else if (tag()) {
        seen++;
        assert.match(tag().textContent, /\d/);
        assert.ok(parseFloat(tag().style.top) >= 4 && parseFloat(tag().style.left) >= 4);
      }
      canvas.fire("pointerup", spot(clientX + 20, clientY, 1, { pointerType }));
      assert.equal(tag(), null, "gone with the finger");
    }
    assert.notEqual(view.params, was);
    assert.equal(seen > 0, pointerType === "touch");
    view.destroy();
  }
});

test("the usual motion starts again what less of it stopped, and nothing that the reader or a link had stopped", async () => {
  const { page } = await import("../../tools/pages.mjs");
  const { place } = await import("../../demos/page.js");
  const tell = (detail) => dispatchEvent({ type: "physics-kits-motion", detail });
  const go = async (search = "", motion = "usual") => {
    parse(page(find("bell")));
    document.documentElement = { dataset: { motion } };
    location.search = search;
    heard["physics-kits-motion"] = [];
    const view = place(find("bell"), document.querySelector(".demo"));
    settle([document.querySelector(".demo")]);
    await pass(2);
    return view;
  };
  try {
    let view = await go();
    assert.ok(view.playing);
    tell("less");
    assert.ok(!view.playing);
    tell("usual");
    assert.ok(view.playing, "it goes on");
    view.pause();
    for (const it of ["less", "usual"]) tell(it);
    assert.ok(!view.playing, "the reader had stopped it");
    view.play();
    tell("less");
    view.play();
    view.pause();
    tell("usual");
    assert.ok(!view.playing, "and here the reader did after it");
    view.destroy();
    view = await go("", "less");
    assert.ok(!view.playing);
    tell("usual");
    assert.ok(view.playing, "one that opened at rest for that reason alone");
    view.destroy();
    for (const search of ["?play=off", "?time=1"]) for (const motion of ["less", "usual"]) {
      view = await go(search, motion);
      for (const it of ["less", "usual"]) tell(it);
      assert.ok(!view.playing, `${search} with ${motion}`);
      view.destroy();
    }
  } finally {
    delete document.documentElement;
    location.search = "";
  }
});
test("a lab rests where the page has less motion, and plays where it has the usual one, whatever the device says", async () => {
  try {
    for (const [motion, plays] of [["less", false], ["usual", true]]) {
      document.documentElement = { dataset: { motion } };
      const { view } = await open("bell", { play: undefined });
      assert.equal(view.playing, plays);
      view.pause();
      view.restore();
      assert.equal(view.playing, plays, "after Start over too");
      view.destroy();
    }
  } finally {
    delete document.documentElement;
  }
});
