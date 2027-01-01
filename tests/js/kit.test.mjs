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
import { defaults } from "../../demos/kit/define.js";
import { component } from "../../demos/texcast.js";
import { Gathered } from "../../demos/kit/gathered.js";
import { within } from "../../demos/kit/pictures.js";
import { Recorder, layer, lowestOf, signed, stamps, themes } from "../../demos/kit/draw.js";
import { panel } from "../../demos/kit/panel.js";

const root = fileURLToPath(new URL("../..", import.meta.url));
const named = (name) => demos.find((demo) => demo.name === name);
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
  assert.throws(() => run("nothing"), /no lab called "nothing": there are tunnelling/);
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

test("on the way back through a deck a lab is as it was: its settings, whether it plays, its angles, and the view that scripts get", async () => {
  const box = { width: 80, height: 50 }, cat = demos.find((d) => d.name === "cat"), usual = defaults(cat).alpha;
  const it = component(cat).mount($("a"), {}, box);
  await shown();
  assert.ok(it.view.playing);
  it.update({ time: 1, alpha: 3 });
  await it.view.settled();
  assert.deepEqual([it.view.playing, it.view.t, it.view.params.alpha], [false, 1, 3]);
  it.update({});
  await it.view.settled();
  assert.deepEqual([it.view.playing, it.view.params.alpha], [true, usual]);
  it.update({ time: 1 });
  it.update({ play: "off" });
  assert.equal(it.view.playing, false, "unless the slide says that it rests");
  const first = it.view;
  it.update({ play: "off", seed: 2 });
  await shown();
  assert.ok(first.gone && it.view !== first && !it.view.gone);
  it.update({ play: "off", seed: 2, yaw: 40 });
  const turned = it.view;
  it.update({ play: "off", seed: 2 });
  assert.notEqual(it.view, turned, "it looks from where it did at first");
  it.destroy();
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

test("dots of another run are never taken for the ones that are there, however many they are", () => {
  const dots = new Gathered();
  const run = (from, count) => Float32Array.from({ length: 3 * count }, (_, i) => from + i / 7);
  const [one, other] = [run(0, 900), run(1, 900)];
  assert.equal(dots.known(one, 300), 0);
  assert.equal(dots.known(one, 300), 300);
  assert.equal(dots.known(one, 900), 300);
  for (const count of [900, 901, 40]) {
    dots.known(one, 900);
    assert.equal(dots.known(run(1, count), count), 0);
    assert.equal(dots.known(run(1, count), count), count);
  }
  const late = Float32Array.from(other); // the same but for one in the middle
  dots.known(other, 900);
  late[1500] += 1;
  assert.equal(dots.known(late, 900), 0);
});

test("an error in a simulation is told, and the next settings go on from there", async () => {
  const mine = define({
    name: "mine",
    title: "Mine",
    params: { speed: range("Speed", [0, 5, 1], 1) },
    clock: { unit: "s", pace: () => 1 },
    simulate: (params) => ({
      t: 0, params, set(p) { this.params = p; return true; }, advance(by) { this.t += by; },
      frame() { if (this.params.speed === 3) throw new Error("not at 3"); return { t: this.t }; },
    }),
    pictures: { stage: { live: () => ({ draw() {}, destroy() {} }), still() {} } },
  });
  const view = mount($("a"), mine);
  await shown(5);
  assert.throws(() => { view.set({ speed: 3 }); }, /not at 3/);
  view.set({ speed: 2 });
  const before = view.t;
  await shown(20);
  assert.ok(view.t > before + 0.2 && view.shown.params.speed === 2, `${before} to ${view.t}`);
  assert.throws(() => view.act("nothing"));
  const then = view.t;
  await shown(20);
  assert.ok(view.t > then + 0.2);
  view.destroy();
});

test("what counts is a whole number, also in an address or halfway through a glide", () => {
  for (const [name, params] of [["zeno", { looks: 4.5 }], ["squeezing", { atoms: 20.5 }], ["qubit-decoherence", { qubits: 5.5 }], ["path-integral", { paths: "wild", kinks: 6.5 }], ["number-states", { light: "exact", exact: 4.5 }]]) {
    const it = run(name, params, { seed: 1 });
    it.advance(0.1);
    sound(it.demo, it);
    for (const [k, v] of Object.entries(params)) if (typeof v === "number") assert.ok(Number.isInteger(it.params[k]), name);
  }
});

test("the trapped-ion gate stands an error that takes away all of the detuning", () => {
  for (const params of [{ strength: 1, off: -2 }, { strength: 1.5, off: -3 }, { strength: 2, off: -4 }, { strength: 1, loops: 4, off: -4 }]) {
    const it = run("ion-gate", params);
    it.seek(it.end);
    sound(it.demo, it);
    // Without detuning the loop is a straight line, and next to that it is nearly one.
    const close = run("ion-gate", { ...params, off: params.off + 1e-4 });
    close.seek(close.end);
    assert.ok(Math.abs(it.readings.fidelity - close.readings.fidelity) < 1e-3);
    still("ion-gate", { params });
    still("ion-gate", { params, picture: "chart" });
  }
});

test("Hong, Ou and Mandel: what the words say of the dip is what the numbers say", () => {
  const told = (params) => {
    const it = run("hong-ou-mandel", { scan: "hold", delay: 0, ...params }, { seed: 1 });
    it.seek(5e4);
    return it.demo.tell(it.frame, it.params).story;
  };
  assert.match(told({}), /at zero delay they always do/);
  assert.match(told({ reflectivity: 20 }), /68.0% of the pairs.*only 36.0% still split up/); // R² + T², and (T − R)²
  assert.match(told({ angle: 75 }), /only 46.7% still split up/); // (1 − cos²75°)/2
  assert.match(told({ kind: "fermions", angle: 90 }), /the peak is gone/);
  assert.match(told({ kind: "laser", angle: 90 }), /there is no dip/);
});

test("a slider says its name and its value, which the label around it gives to the number beside it", async () => {
  const view = mount($("a"), "bell");
  const made = panel(view, $("b"));
  await shown(5);
  const sliders = [];
  const look = (e) => (e.type === "range" && sliders.push(e), e.children?.forEach(look));
  look($("b"));
  assert.ok(sliders.length > 2);
  for (const it of sliders) assert.ok(it.attributes["aria-label"] && it.attributes["aria-valuetext"], it.dataset.param);
  made?.destroy?.();
  view.destroy();
});

test("a picture of a very wide screen is as large as a film can be, and small numbers have no stray sign", () => {
  assert.deepEqual(within(5120, 1786), { width: 4096, height: 1428 });
  assert.deepEqual(within(1200, 800), { width: 1200, height: 800 });
  assert.deepEqual([signed(-0.0004, 2), signed(0, 2, "+"), signed(-0.5, 1), signed(0.5, 1, "+")], ["0.00", "0.00", "−0.5", "+0.5"]);
  assert.deepEqual([lowestOf(-1e-5), lowestOf(-0.003), lowestOf(-0.4)], ["nowhere negative", "−0.003", "−0.40"]);
});
test("a promise is kept while a demo plays that needs all its time, and by a view that is gone", async () => {
  parse('<body><div id="s"></div></body>');
  const slow = { ...named("tunnelling"), heavy: true }; // each answer comes a moment later, and by then more time is owed
  const view = mount($("s"), slow, { seed: 1, worker: false });
  settle([$("s")]);
  const within = (promise) => Promise.race([promise.then(() => "kept"), pass(60).then(() => "not kept")]);
  assert.equal(view.playing, true);
  assert.equal(await within(view.settled()), "kept");
  assert.equal(await within(view.seek(0.01)), "kept");
  view.destroy();
  assert.equal(await within(view.settled()), "kept");
  assert.equal(await within(view.seek(0.5)), "kept");
  await assert.rejects(mountAndGo(), /destroyed before it had a picture/);
  async function mountAndGo() {
    const it = mount($("s"), slow, { seed: 1, worker: false });
    const picture = it.picture();
    it.destroy();
    await picture;
  }
});
test("time goes on while a hand moves on the picture or a slider is drawn, however often they say so", async () => {
  parse('<body><div id="s"></div></body>');
  const slow = { ...named("quantum-fluid"), clock: { unit: "ms", pace: () => 1, step: 1, most: 0.05 } }; // each answer comes a moment later
  slow.simulate = () => ({ t: 0, at: null, advance(by) { this.t += by; }, frame() { return { at: this.at }; }, hold(at) { this.at = at; }, set: () => true });
  slow.pictures = { stage: { live: () => ({ flat: false, draw() {}, destroy() {} }) } };
  for (const move of [(view, i) => view.act("hold", i), (view, i) => view.set({ rate: 20 + 10 * (i % 50) })]) {
    const view = mount($("s"), slow, { worker: false });
    settle([$("s")]);
    await pass(3);
    const from = view.t;
    // A pointer tells of its moves faster than the run answers, so something new is always waiting.
    for (let i = 0; i < 40; i++) {
      move(view, i);
      await pass(1);
      move(view, i + 0.5);
    }
    assert.ok(view.t > from + 0.5, `only from ${from} to ${view.t}`);
    await view.settled();
    view.destroy();
  }
});
test("a time far away is reached in pieces that leave the page its turns, however many they are", async () => {
  parse('<body><div id="s"></div></body>');
  for (const [name, t] of [["starlight", 900], ["zeno", 4000]]) {
    const view = mount($("s"), name, { seed: 1, time: 0 });
    settle([$("s")]);
    await pass(3);
    await view.seek(t);
    assert.ok(Math.abs(view.t - t) < 1e-6, `${name} ${view.t}`);
    view.destroy();
  }
});
test("a picture has the colours of its theme before its first frame, and says so when that takes a while", async () => {
  parse('<body><div id="s"></div></body>');
  const demo = { ...named("bragg"), heavy: true };
  const view = mount($("s"), demo, { seed: 1, theme: "light", worker: false });
  assert.equal(view.main.box.style.background, themes.light.paper);
  assert.equal(view.main.notice.hidden, true);
  view.main.wait(); // as after 400 ms
  assert.deepEqual([view.main.notice.hidden, view.main.notice.textContent], [false, "Working it out…"]);
  settle([$("s")]);
  await view.settled();
  await pass(3);
  assert.equal(view.main.notice.hidden, true);
  view.destroy();
});

test("a layer is painted once and then copied, until its key, its size or its colours change", () => {
  parse("<body></body>");
  const c = document.createElement("canvas").getContext("2d");
  const keep = {};
  let painted = 0;
  const go = (key, { at = [10, 10, 50, 20], theme = themes.dark, ratio = 2 } = {}) => {
    c.setTransform(ratio, 0, 0, ratio, 0, 0);
    layer(c, { at, keep, key, theme }, () => painted++);
    return painted;
  };
  assert.deepEqual([go("a"), go("a"), go("b"), go("b", { theme: themes.light }), go("b", { theme: themes.light, ratio: 1 }), go("b", { theme: themes.light, ratio: 1 })], [1, 1, 2, 3, 4, 4]);
  assert.equal(c.images.length, 6);
  stamps(c, [[1, 2], [3, 4], [5, 6]], { half: [4, 4], keep: {}, key: 1, theme: themes.dark }, () => painted++);
  assert.deepEqual([painted, c.images.length], [5, 9]);
  const still = new Recorder();
  layer(still, { at: [0, 0, 9, 9], keep, key: "b", theme: themes.light }, (on) => on === still && painted++);
  stamps(still, [[1, 2], [3, 4]], { half: [4, 4], keep: {}, key: 1, theme: themes.dark }, (on) => on === still && painted++);
  assert.equal(painted, 8, "a still has every line");
});

test("laser preset selections preserve the explicit chart through the mounted run", async () => {
  parse('<body><div id="s"></div><div id="controls"></div></body>');
  const view = mount($("s"), "laser", { seed: 1, time: 0, worker: false });
  panel(view, $("controls"), { more: false });
  settle([$("s")]);
  await view.settled();
  const pick = $("controls").querySelector("select.presets");
  for (const preset of ["Green light from Nd:YAG", "Green pulses, half of the light", "Green light from Nd:YAG", "Green pulses, half of the light"]) {
    pick.value = preset;
    pick.fire("change");
    await view.settled();
    assert.equal(view.params.graph, "double");
    assert.equal(view.shown.params.graph, "double", preset);
    assert.equal(view.shown.frame.graph, "double", preset);
  }
  view.set({ pulse: "none" }); // a manual choice may still bring a different chart
  await view.settled();
  assert.equal(view.shown.frame.graph, "trace");
  view.destroy();
});

test("the calculation is a row of buttons that stand for advanced settings, and says how far off each is", async () => {
  parse('<body><div id="s"></div><div id="controls"></div></body>');
  const view = mount($("s"), "double-slit", { seed: 1, time: 0, worker: false });
  panel(view, $("controls"), { more: false });
  settle([$("s")]);
  await view.settled();
  const row = [...$("controls").querySelectorAll("fieldset")].find((it) => it.querySelector("legend").textContent === "Calculation");
  const inputs = [...row.querySelectorAll("input")], words = [...row.querySelectorAll("span")].map((it) => it.textContent);
  const down = () => words.filter((_, i) => inputs[i].checked), says = () => row.querySelector("small").textContent;
  assert.deepEqual([words, down()], [["Automatic", "Fastest", "Faster", "Finer"], ["Automatic"]]);
  const heard = new Set([says()]);
  for (const [i, settings] of [[1, { grid: "coarse", steps: 1 }], [2, { grid: "usual", steps: 2 }], [0, { grid: "auto", steps: 1 }]]) {
    inputs[i].fire("input");
    await view.settled();
    assert.deepEqual([{ grid: view.params.grid, steps: view.params.steps }, down()], [settings, [words[i]]]);
    heard.add(says());
  }
  assert.equal(heard.size, 3, "each says something of its own");
  assert.doesNotMatch(says(), /too few/);
  view.set({ width: 0.5 });
  await view.settled();
  assert.match(says(), /Slits this narrow let far too few through/);
  view.set({ steps: 0.5 }); // under Advanced, or from a link
  await view.settled();
  assert.deepEqual([down(), says()], [[], "As set under Advanced."]);
  view.destroy();
});

test("both crystal labs show the shared model-domain caveat in their mounted panel, on both themes", async () => {
  for (const theme of ["light", "dark"]) {
    for (const [name, preset, expected] of [
      ["spdc", "Tuned by heat", /Outside the recorded index-fit range; not a validated prediction/],
      ["laser", "Green light from Nd:YAG", /Nominal wavelengths within the recorded index-fit range; not a validated spectrum/],
    ]) {
      parse('<body><div id="s"></div><div id="details"></div></body>');
      const demo = named(name);
      const view = mount($("s"), demo, { seed: 1, time: 0, worker: false, theme, params: demo.presets[preset] });
      const details = panel(view, $("details"), { more: false });
      settle([$("s")]);
      await view.settled();
      await pass(3);
      assert.match(details.textContent, expected);
      assert.match(details.textContent, /Kato and Takaoka/);
      assert.match(details.textContent, /absolute matching temperature is not calibrated to a specimen/);
      assert.match(details.textContent, /No quantified uncertainty bound; lossless idealisation/);
      view.destroy();
    }
  }
});

test("a picture counts once it is drawn, and not while the graphics card is gone", async () => {
  parse('<body><div id="a"></div></body>');
  const view = mount($("a"), "bell", {});
  const shown = async () => { settle([$("a")]); await pass(4); };
  await shown();
  const had = view.main.draws;
  assert.ok(had > 0);
  const { drawn } = view.main;
  view.main.drawn = { ...drawn, draw: () => [], lost: true };
  view.theme = "light";
  await shown();
  assert.equal(view.main.draws, had);
  view.main.drawn = drawn;
  view.theme = "dark";
  await shown();
  assert.ok(view.main.draws > had);
  view.destroy();
});
