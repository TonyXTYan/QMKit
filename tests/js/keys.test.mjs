// The keys of a lab's page, and that the list of them says what they do, on every lab that hears keys of its own.
//
//     node tests/js/keys.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { heard, parse, run as pass, settle } from "./page.mjs";
import { demos } from "../../demos/all.js";
import { page } from "../../tools/pages.mjs";

const { place } = await import("../../demos/page.js");
Object.defineProperty(globalThis, "localStorage", { value: { kept: {}, getItem(k) { return this.kept[k] ?? null; }, setItem(k, v) { this.kept[k] = v; } }, configurable: true });

const $ = (selector) => document.querySelector(selector);
let view = null;
const open = async (name) => {
  view?.destroy();
  for (const type of ["keydown", "keyup", "pointerdown"]) heard[type] = [];
  sessionStorage.kept = {}; // nothing from the lab before
  const demo = demos.find((it) => it.name === name);
  parse(page(demo));
  view = place(demo, $(".demo"));
  settle([$(".stage")]);
  await pass(5);
  return view;
};
/** A key as a browser tells of it: the element that has the focus first, then all that it is in, then the document. */
const key = (it, name, more) => {
  const e = it.fire("keydown", { key: name, constructor: function Event(type, from) { Object.assign(this, { key: from.key }); this.type = type; }, ...more });
  for (const f of heard.keydown) f(e);
  return e;
};
const button = (words) => $(".demo").querySelectorAll("button").find((b) => b.textContent === words && !b.hidden);
const list = async () => {
  const part = $("details.shortcuts");
  part.open = true;
  part.fire("toggle");
  await pass(1);
  return Object.fromEntries(part.querySelectorAll("dl div").map((row) => [row.querySelector("kbd").textContent, row.querySelector("dd").textContent]));
};

test("P pauses, R starts again and the space bar sends a pulse, as soon as the lab is there", async () => {
  await open("quantum-measurement");
  const { body } = document, count = () => view.shown.frame.record.length;
  const plays = view.playing;
  key(body, "p");
  assert.equal(view.playing, !plays);
  key(body, "P");
  assert.equal(view.playing, plays);
  assert.ok(key(body, " ").defaultPrevented, "and the page does not scroll");
  await view.settled();
  await pass(5);
  assert.equal(count(), 1);
  key(body, " ", { repeat: true });
  await pass(5);
  assert.equal(count(), 1, "a key held down counts once");
  key(body, "r");
  await view.settled();
  await pass(5);
  assert.equal(count(), 0);
  const { Space, P, R } = await list();
  assert.deepEqual([Space, P, R], ["Send a pulse", "Pause or play", "Start again"]);
  view.set({ runMode: "continuous" });
  await view.settled();
  await pass(10);
  assert.equal((await list()).Space, "Pause or play", "where there is nothing to send");
});

test("O optimises the next pulse of the measurement lab, and says why where it can't", async () => {
  await open("quantum-measurement");
  const { body } = document, calm = async () => (await view.settled(), await pass(5));
  const hint = () => view.main.box.querySelectorAll(".qmkit-hint").at(-1)?.textContent ?? "";
  assert.equal((await list()).O, "Optimise");
  const it = button("Optimise");
  assert.equal(it.getAttribute("aria-disabled"), "false");
  key(body, " ");
  await calm();
  key(body, "o");
  await calm();
  const { phase, angle, applies } = view.params;
  assert.ok(phase > 0.1, "stronger than the first pulse, for atoms that are narrower now");
  assert.equal(applies, "next");
  assert.match(hint(), new RegExp(`^Next pulse: strength ${phase.toFixed(2)}, read at ${angle}°. It tells about 1.\\d\\d bits.$`));
  const { frame } = view.shown;
  assert.deepEqual([frame.record.length, frame.record[0].phase, frame.ahead], [1, 0.05, true], "and nothing has been sent");
  view.set({ detector: "count" });
  await calm();
  assert.equal(it.getAttribute("aria-disabled"), "true");
  it.click();
  await calm();
  assert.match(hint(), /Set Read to A quadrature first/);
  assert.equal(view.params.phase, phase);
  view.set({ runMode: "continuous" });
  await calm();
  assert.ok(it.hidden);
  assert.equal((await list()).O, undefined);
});

test("keys are left to whoever is typing, to a button that the Tab key came to, and to the browser", async () => {
  await open("quantum-measurement");
  const plays = view.playing, is = () => assert.equal(view.playing, plays);
  const field = document.createElement("input");
  field.type = "number";
  $(".controls").append(field);
  key(field, "p");
  key($("select.presets"), "p");
  for (const it of ["ctrlKey", "metaKey", "altKey"]) key(document.body, "p", { [it]: true });
  key($("footer"), "p");
  is();
  const again = button("Start again");
  key(again, "Tab");
  assert.ok(!key(again, " ").defaultPrevented, "it is pressed by itself");
  for (const f of heard.pointerdown) f({});
  let sent = 0;
  button("Send a pulse").addEventListener("click", () => sent++);
  assert.ok(key(again, " ").defaultPrevented);
  assert.equal(sent, 1, "after a click on another button the space bar still sends a pulse");
  key($(".controls").querySelector("[data-param]"), "p");
  assert.equal(view.playing, !plays, "the lab has the focus");
});

test("with the switch off, keys count only while the lab has the focus", async () => {
  await open("bloch");
  await list();
  const tick = $("details.shortcuts").querySelector("input");
  assert.ok(tick.checked);
  tick.checked = false;
  tick.fire("input");
  const plays = view.playing;
  key(document.body, "p");
  assert.equal(view.playing, plays);
  key(view.main.canvas, "p");
  assert.equal(view.playing, !plays);
  tick.checked = true;
  tick.fire("input");
  key(document.body, "p");
  assert.equal(view.playing, plays);
});

test("where a picture takes one of these keys for itself the list says so, and it hears them from anywhere", async () => {
  const hands = demos.filter((it) => it.pictures.stage.hand?.key);
  assert.ok(hands.length > 20);
  for (const { name, pictures: { stage: { hand } } } of hands) {
    await open(name);
    const own = hand.keys ?? {};
    const all = await list();
    const { canvas } = view.main;
    for (const it of [" ", "p", "r", "s", "f"]) {
      const took = view.main.canvas.fire("keydown", { key: it }).defaultPrevented;
      await pass(2);
      const words = all[it === " " ? "Space" : it.toUpperCase()];
      if (took && !(it in own)) assert.equal(words, button("Bowl")?.textContent ?? button("Send an atom")?.textContent, `${name}: what ${JSON.stringify(it)} does there is in \`keys\` of its hand`);
      if (it in own) assert.equal(words, own[it], name);
    }
    for (const it of Object.keys(own)) {
      let times = 0;
      canvas.addEventListener("keydown", () => times++);
      assert.ok(key(document.body, it).defaultPrevented);
      assert.equal(times, 1, `${name}: ${it}`);
      assert.equal(document.activeElement, canvas);
      break;
    }
  }
});

test("every lab has the list, with no key twice and words for each", async () => {
  for (const { name } of demos.filter((it) => !it.heavy)) {
    await open(name);
    const all = await list();
    assert.ok(all.P && all.Space, name);
    assert.doesNotMatch(Object.entries(all).flat().join(" "), /undefined|\$|\[object/, name);
  }
});
