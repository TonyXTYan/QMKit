// What every demo promises to whoever uses it elsewhere: that it runs without a page, does the same every time for a seed, draws a
// still of each of its pictures, and leaves nothing behind. A new demo is checked as soon as it is in demos/all.js.
//
//     node tests/js/kit.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import vm from "node:vm";
import { $, frames, observers, parse, run as pass, settle } from "./page.mjs";
import { choice, define, demos, draw, mount, range, run, still } from "../../demos/index.js";
import { serve } from "../../demos/kit/worker.js";
import { component } from "../../demos/texcast.js";

const root = fileURLToPath(new URL("../..", import.meta.url));
/** A time soon after the start, in units of the demo's own, that is quick to get to. */
const soon = (demo) => (demo.heavy ? 0.04 : Math.min(400, Number.isFinite(run(demo).end) ? run(demo).end / 5 : demo.clock.unit === "pairs" ? 400 : 2));

/** Every text and number in what a demo says, with none of the signs of a sum gone wrong. */
const sound = (demo, it) => {
  const { frame, params } = it;
  const told = demo.tell(frame, params);
  const texts = [told.story ?? "", told.key ?? "", ...(told.figure ?? []), ...(told.rows ?? []).flat().filter((t) => t !== null)];
  for (const text of texts) {
    assert.equal(typeof text, "string", `${demo.name} says ${text}`);
    assert.doesNotMatch(text, /NaN|undefined|Infinity|\[object/, demo.name);
  }
  for (const [k, v] of Object.entries(it.readings)) assert.ok(v === null || Number.isFinite(v) || Array.isArray(v), `${demo.name}: ${k} is ${v}`);
};

for (const demo of demos) {
  test(`${demo.name}: the same seed and time give the same, however the time was cut`, { concurrency: true }, () => {
    const to = soon(demo);
    const whole = run(demo, {}, { seed: 7 });
    whole.seek(to);
    const cut = run(demo, {}, { seed: 7 });
    for (const share of [0.13, 0.131, 0.5, 0.77]) cut.seek(share * to);
    cut.seek(to);
    assert.ok(Math.abs(cut.t - to) < 1e-9 * Math.max(to, 1));
    const close = (a, b, at) => {
      if (typeof a !== "number") {
        assert.equal(typeof a, typeof b, at);
        if (a && typeof a === "object") for (const k of Object.keys(a)) close(a[k], b[k], `${at}.${k}`);
        return;
      }
      assert.ok(Object.is(a, b) || Math.abs(a - b) <= 1e-9 * Math.max(1, Math.abs(a)), `${at}: ${a} and ${b}`);
    };
    close(whole.readings, cut.readings, demo.name);
    cut.seek(to / 2);
    cut.seek(to); // back and forth again
    close(whole.readings, cut.readings, demo.name);
  });

  test(`${demo.name}: every setting, from end to end`, () => {
    for (const [name, p] of Object.entries(demo.params)) {
      if (name === "backend") continue; // backends.test.mjs has that
      const it = run(demo, {}, { seed: 1 });
      const values = p.kind === "range" ? p.limits?.(it.params) ?? [p.min, p.max] : p.options.map(([v]) => v).filter((v) => v !== "finest"); // for a graphics card
      it.advance(soon(demo) / 8);
      for (const value of values) {
        it.set({ [name]: String(value) }); // as text, the way a slide gives it
        assert.equal(it.params[name], value);
        it.advance(soon(demo) / 8);
        sound(demo, it);
        assert.equal(typeof (typeof p.label === "function" ? p.label(it.params) : p.label), "string");
        assert.equal(typeof p.text(value, it.params), "string");
      }
    }
  });

  for (const picture of Object.keys(demo.pictures)) {
    test(`${demo.name}: a still of its ${picture}, on both themes`, () => {
      const [dark, light] = ["dark", "light"].map((theme) => still(demo, { picture, theme, time: soon(demo), width: 200, height: 120 }));
      for (const svg of [dark, light]) {
        assert.match(svg, /^<svg [^>]*width="200" height="120"/);
        assert.doesNotMatch(svg.replace(/base64,[^"]*/g, ""), /NaN|undefined|Infinity|null/);
        const open = [];
        for (const [, end, tag, self] of svg.matchAll(/<(\/?)([a-zA-Z]+)[^>]*?(\/?)>/g)) {
          if (end) assert.equal(open.pop(), tag);
          else if (!self) open.push(tag);
        }
        assert.deepEqual(open, []);
        if (!(demo.heavy && picture === "chart")) assert.ok(svg.length > 1000, "there is something in it"); // no dots there this soon
      }
      assert.notEqual(dark, light);
      assert.doesNotMatch(light, /#fff"|#000"/, "colours come from the theme");
    });
  }
}

test("stills and runs need nothing from a page, also as one plain script, and the script registers with TeXCast", () => {
  const names = [];
  const bare = vm.createContext({ TeXCast: { component: (name, it) => names.push([name, it]) } });
  vm.runInContext(readFileSync(`${root}/dist/qmkit-demos.js`, "utf8"), bare);
  assert.deepEqual(names.map(([name]) => name), demos.map((d) => `qmkit-${d.name}`));
  const bell = names.find(([name]) => name === "qmkit-bell")[1];
  const svg = bell.svg({ time: 300, a: "10", theme: "dark" }, { width: 80, height: 50 });
  assert.match(svg, /^<svg [^>]*width="80mm" height="50mm" viewBox="0 0 352 220"/);
  assert.equal(svg, component(demos.find((d) => d.name === "bell")).svg({ time: 300, a: 10, theme: "dark" }, { width: 80, height: 50 }));
  vm.runInContext(readFileSync(`${root}/dist/qmkit.js`, "utf8"), bare);
  assert.equal(vm.runInContext("QMKit.version", bare), draw && run("bell").demo && "0.1.0");
});

test("a wrong name or value is refused with what would be right", () => {
  assert.throws(() => run("nothing"), /no demo called "nothing": there are tunnelling/);
  assert.throws(() => run("bell", { angle: 3 }), /angle is not one of its settings, which are source, rate/);
  assert.throws(() => run("bell", { a: "wide" }), /must be a number, not "wide"/);
  assert.throws(() => run("bell", { source: "x" }), /can be quantum, local/);
  assert.equal(run("bell", { a: 900 }).params.a, 180);
  assert.throws(() => still("bell", { theme: "blue" }), /theme can be dark or light/);
  assert.throws(() => define({ name: "x", title: "X" }), /it needs params/);
});

// --- in a page ----------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div><div id="b"></div><div id="c"></div></body>');
const shown = async (n = 3) => {
  settle(["a", "b", "c"].map($));
  await pass(n);
};

test("several demos run side by side, each at its own pace, and leave nothing behind", async () => {
  const one = mount($("a"), "bell", { seed: 1, buttons: true, caption: true });
  const two = mount($("b"), "bell", { seed: 1, params: { rate: 200 }, theme: "light" });
  const three = mount($("c"), "cat", { units: 440 });
  await shown(50);
  assert.ok(two.readings.n > 9 * one.readings.n && one.readings.n > 90);
  assert.equal(new Set([one, two, three].map((v) => v.main.canvas)).size, 3);
  assert.match($("a").textContent, /Start again.*Each pair leaves/);
  assert.equal(three.main.box.style["--qmkit-size"], (300 / 440).toFixed(4), "words shrink with a picture laid out wider than it is");
  one.pause();
  const { n } = one.readings;
  await pass(5);
  assert.equal(one.readings.n, n);
  for (const v of [one, two, three]) v.destroy();
  one.destroy(); // twice does no harm
  for (const id of ["a", "b", "c"]) assert.deepEqual([$(id).children.length, $(id).style.cssText], [0, "{}"]);
  assert.deepEqual([observers.length, frames.size], [0, 0]);
});

test("it stands at a time, keeps it through a change of settings, steps, and plays on from there", async () => {
  const view = mount($("a"), "bell", { time: 500, seed: 3 });
  await shown();
  assert.deepEqual([view.playing, view.t, view.readings.n], [false, 500, 500]);
  view.set({ quality: 60 });
  await view.settled();
  assert.deepEqual([view.t, view.readings.limit.toFixed(3)], [500, (0.6 * 2 * Math.SQRT2).toFixed(3)]);
  await view.step(-100);
  assert.equal(view.t, 400);
  await view.step(1);
  assert.equal(view.t, 401);
  view.set({ quality: 100 }, { time: 500 });
  await view.settled();
  const again = run("bell", {}, { seed: 3 });
  again.seek(500);
  assert.deepEqual(view.readings, again.readings);
  view.play();
  await pass(20);
  assert.ok(view.t > 510 && view.t < 560, `${view.t}`);
  assert.match(view.still({ width: 300, height: 200 }), /^<svg/);
  view.destroy();
});

test("a demo with an end rests there and starts over; a slow one goes to a time in pieces, and the last wish wins", async () => {
  const cat = mount($("a"), "cat", { params: {} });
  await shown();
  await cat.seek(7.99);
  await pass(5);
  assert.equal(cat.t, 8);
  await pass(20);
  assert.ok(cat.t < 1);
  cat.destroy();
  const slow = mount($("a"), "tunnelling", { time: 0.9 });
  await shown(4);
  assert.ok(slow.t > 0 && slow.t < 0.9);
  const there = slow.seek(0.05);
  await pass(8);
  await there;
  assert.equal(slow.t, 0.05);
  slow.destroy();
});

test("a frame of a heavy demo survives the way from a worker", async () => {
  for (const demo of demos.filter((d) => d.heavy)) {
    const sent = [];
    const scope = { postMessage: (message, transfer) => sent.push(structuredClone(message, { transfer })) };
    serve(scope);
    scope.onmessage({ data: { open: { name: demo.name, params: {}, seed: 1 }, seek: 0.02 } });
    scope.onmessage({ data: { set: {} } }); // nothing new, but the frame before was given away
    for (let i = 0; sent.length < 2 && i < 100; i++) await new Promise((done) => setTimeout(done, 5));
    assert.equal(sent.length, 2);
    const direct = run(demo, {}, { seed: 1 });
    direct.seek(0.02);
    const { spare, ...frame } = direct.frame;
    assert.ok(spare.length);
    for (const message of sent) assert.deepEqual(message.frame, frame);
  }
});

test("on a TeXCast slide it follows the steps, turns when dragged, and goes when the slide does", async () => {
  const box = { width: 80, height: 50 };
  const it = component(demos.find((d) => d.name === "cat")).mount($("a"), { time: 0, alpha: "2", yaw: -30 }, box);
  await shown();
  assert.deepEqual([it.view.playing, it.view.t, it.view.params.alpha, it.view.theme.name], [false, 0, 2, "light"]);
  for (let i = 1; i <= 10; i++) { // TeXCast moves a value a little on every frame
    it.update({ time: i / 10, alpha: "2", yaw: -30 });
    await pass(1);
  }
  await it.view.settled();
  assert.equal(it.view.t, 1);
  it.update({ time: 1, alpha: 3, yaw: -30 });
  await it.view.settled();
  assert.deepEqual([it.view.t, it.view.shown.params.alpha], [1, 3]);
  assert.equal(typeof it.drag, "function");
  it.update({ time: 1, alpha: 3, yaw: -30, theme: "dark", above: 1 });
  assert.equal(it.view.theme.name, "dark");
  assert.throws(() => it.update({ time: 1, alpha: 3, wrong: 1 }), /not one of its settings/);
  it.destroy();
  assert.equal($("a").children.length, 0);
  const free = component(demos.find((d) => d.name === "bell")).mount($("a"), {}, box);
  await shown(20);
  assert.ok(free.view.playing && free.view.t > 20, "without a time it plays");
  assert.equal(free.drag, undefined);
  free.update({ play: "off" });
  assert.equal(free.view.playing, false);
  free.destroy();
});

test("a time and a setting that glide together on a slide are both followed on the way", async () => {
  const { view, update, destroy } = component(demos.find((d) => d.name === "tunnelling")).mount($("a"), { time: 0, angle: 0 }, { width: 80, height: 50 });
  await shown();
  const seen = new Set();
  view.on("frame", () => seen.add(view.t.toFixed(3)));
  for (let i = 1; i <= 20; i++) {
    update({ time: i / 200, angle: 0, yaw: i });
    await pass(1);
  }
  assert.ok(seen.size > 10, `${[...seen]}`);
  await view.settled();
  assert.equal(view.t, 0.1);
  destroy();
  const cat = component(demos.find((d) => d.name === "cat")).mount($("a"), { time: 0, alpha: 1 }, { width: 80, height: 50 });
  await shown();
  for (let i = 1; i <= 20; i++) {
    cat.update({ time: i / 20, alpha: 1 + i / 10 });
    cat.update({ time: i / 20, alpha: 1 + i / 10 + 0.05 }); // more often than it answers
    await pass(1);
    assert.ok(cat.view.t > (i - 3) / 20, `${cat.view.t} at ${i}`);
  }
  await cat.view.settled();
  assert.deepEqual([cat.view.t, cat.view.shown.params.alpha], [1, 3]);
  cat.destroy();
});

test("a demo of one's own needs no more than this", async () => {
  const mine = define({
    name: "mine",
    title: "Mine",
    params: { speed: range("Speed", [0, 5, 1], 1), way: choice("Way", [["up", "Up"], ["down", "Down"]], "up") },
    clock: { unit: "s", pace: () => 1 },
    simulate: () => ({ t: 0, advance(by) { this.t += by; }, frame() { return { t: this.t }; } }),
    pictures: { stage: { live: () => ({ draw() {}, destroy() {} }), still() {} } },
  });
  const view = mount($("a"), mine);
  await shown(10);
  assert.ok(view.t > 0.8 && view.caption === "Mine");
  view.destroy();
});
