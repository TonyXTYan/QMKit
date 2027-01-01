// The level that a picture is drawn on: what each means, what automatic makes of computers of several speeds, and what a page keeps of it.
//
//     node --test tests/js/quality.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, clock, frames, heard, parse, settle } from "./page.mjs";
import { LEVELS, Load, Pace, drawn } from "../../demos/kit/quality.js";
import { keep, remembered } from "../../demos/kit/graphics.js";
import { mount } from "../../demos/kit/mount.js";
import { find } from "../../demos/all.js";

performance.now = () => clock.now;

test("medium is what the labs have always been drawn with, and words are never coarser than a pixel to a point", () => {
  for (const screen of [0.8, 1, 1.5, 2, 3]) {
    for (const dense of [1.25, 2]) {
      for (const words of [true, false]) {
        assert.equal(drawn("medium", { screen, dense, words }).pixels, Math.min(screen, dense));
        const all = LEVELS.map((level) => drawn(level, { screen, dense, words }).pixels);
        assert.deepEqual(all, [...all].sort((a, b) => a - b), "each level has as many pixels as the one below it, or more");
        if (words) assert.ok(all[0] >= Math.min(screen, 1));
      }
    }
  }
  assert.deepEqual(drawn("lowest", { screen: 2 }), { pixels: 0.5, coarse: true });
  for (const dense of [1.25, 2]) assert.equal(drawn("high", { screen: 3, dense }).pixels, 3, "all that the screen has");
});

/** Plays a picture for `seconds` on a computer that needs `cost(level)` ms for a frame, on a screen that shows one every `beat` ms. Says which levels it had, in order. */
function play({ cost, beat = 1000 / 60, seconds = 60, screen = 2, words = false, ...more }) {
  const pace = new Pace({ same: (a, b) => JSON.stringify(drawn(a, { screen, words })) === JSON.stringify(drawn(b, { screen, words })), ...more });
  const had = [pace.level];
  for (let t = 0, i = 0; t < 1000 * seconds; i++) {
    const wobble = 1 + 0.1 * Math.sin(12.9898 * i);
    const ms = beat * Math.ceil((cost(pace.level) * wobble) / beat - 1e-6);
    t += ms;
    if (pace.frame(ms)) had.push(pace.level);
  }
  return { had, pace };
}
const pixels = (screen) => (level) => drawn(level, { screen }).pixels ** 2;

test("a computer that keeps up stays as it is, and a phone with time to spare gets all of its pixels", () => {
  assert.deepEqual(play({ cost: () => 5 }).had, ["medium"]);
  assert.deepEqual(play({ cost: () => 3, screen: 3, beat: 1000 / 120 }).had, ["medium", "high"]);
});

test("a computer too slow for its pixels settles on the level that it can show, and does not flicker", () => {
  const per = pixels(2);
  assert.deepEqual(play({ cost: (level) => 12 * per(level), seconds: 20 }).had, ["medium", "low"]);
  const weak = play({ cost: (level) => 60 * per(level), seconds: 20 });
  assert.deepEqual(weak.had, ["medium", "low", "lowest"]);
  assert.ok(weak.pace.settled);
  const long = play({ cost: (level) => 12 * per(level), seconds: 900 }).had;
  assert.ok(long.length <= 7, `${long.length - 1} changes in a quarter of an hour: ${long}`);
  assert.equal(long.at(-1), "low");
});

test("it is quick about it at 5 frames a second", () => {
  const { had } = play({ cost: (level) => 50 * pixels(2)(level), seconds: 6 });
  assert.equal(had.at(-1), "lowest");
});

test("less than a frame a second is a slow computer and no hidden page", () => {
  const { had, pace } = play({ cost: (level) => 300 * pixels(2)(level), beat: 1, seconds: 40 });
  assert.deepEqual([had, pace.settled], [["medium", "low", "lowest"], true]);
});

test("where something else than the picture sets the pace, it goes back to look its best, and remembers that", () => {
  for (const cost of [90, 33]) { // sums that take long, and a phone that saves its battery
    const { had, pace } = play({ cost: () => cost, seconds: 60 });
    assert.deepEqual(had, ["medium", "low", "lowest", "medium"]);
    assert.ok(pace.settled && pace.vain > 25);
    assert.deepEqual(play({ cost: () => cost, vain: pace.vain, level: pace.level }).had, ["medium"], "and does not try again on the next visit");
  }
});

test("a lab that began lower because another one did gets its best look back where its sums are the slow part", () => {
  assert.deepEqual(play({ cost: () => 90, level: "low" }).had, ["low", "lowest", "medium"]);
});

test("a finer picture that comes too late goes back at once, and is counted as that level's", () => {
  const { had, pace } = play({ cost: (level) => ({ high: 25 })[level] ?? 20, screen: 3, beat: 1, seconds: 400 });
  assert.deepEqual([had, pace.level], [["medium", "high", "medium", "high", "medium"], "medium"]);
});

test("levels that look the same on a screen are never changed between", () => {
  assert.deepEqual(play({ cost: () => 90, screen: 1, words: true }).had, ["medium"]);
  const { had } = play({ cost: (level) => 40 * pixels(1)(level), screen: 1 });
  assert.deepEqual([had[1], had.at(-1)], ["lowest", "lowest"], "medium and low are both a pixel to a point there");
  assert.ok(had.length <= 5, `${had}`);
});

test("a finer picture that costs frames goes back, also where 120 a second become 60", () => {
  const { had } = play({ cost: (level) => 0.95 * pixels(3)(level), screen: 3, beat: 1000 / 120, level: "medium", seconds: 300 });
  assert.equal(had.at(-1), "medium");
  assert.ok(had.length <= 5, `${had}`);
});

test("a hidden page, one late moment and a change of settings say nothing about the computer", () => {
  const pace = new Pace({ same: (a, b) => ![a, b].some((it) => LEVELS.indexOf(it) < 2) });
  for (let i = 0; i < 100; i++) pace.frame(17);
  for (let k = 0; k < 20; k++) {
    pace.frame(3_600_000);
    for (let i = 0; i < 40; i++) assert.equal(pace.frame(17), false);
    pace.pause(400);
    for (let i = 0; i < 3; i++) assert.equal(pace.frame(130), false);
  }
  assert.equal(pace.level, "medium");
});

test("whether the sums or the drawing take the time is measured, on the page's thread and in a worker", () => {
  const after = ({ work, draw, apart, seconds = 6 }) => {
    const load = new Load();
    let changes = 0;
    if (apart) {
      const turn = Math.max(1000 / 60, draw);
      let [t, done] = [0, work];
      let last = 0;
      while (t < 1000 * seconds) {
        t += turn;
        load.turn(turn);
        if (t < done) continue;
        changes += load.news(t - last, work, true);
        [last, done] = [t, t + work];
      }
    } else {
      const ms = Math.max(1000 / 60, work + draw);
      for (let t = 0; t < 1000 * seconds; t += ms) {
        load.turn(ms);
        changes += load.news(ms, work, false);
      }
    }
    return [load.sums, changes];
  };
  for (const apart of [false, true]) {
    assert.deepEqual(after({ work: 120, draw: 5, apart }), [true, 1], "heavy sums");
    assert.deepEqual(after({ work: 5, draw: 120, apart }), [false, 0], "a heavy picture");
    assert.deepEqual(after({ work: 4, draw: 4, apart }), [false, 0], "neither");
  }
  assert.deepEqual(after({ work: 60, draw: 60, apart: false }), [false, 0], "with both, fewer pixels still help");
  // An hour in which nothing new came says nothing about the turns since, and costs nothing to look through.
  const load = new Load(), from = performance.now();
  for (let i = 0; i < 2; i++) {
    for (let i = 0; i < 216000; i++) load.turn(1000 / 60);
    for (let i = 0; i < 480; i++) load.turn(120);
    for (let i = 0; i < 3; i++) load.news(300, 250, true);
  }
  assert.equal(load.sums, false, "the drawing is slow by now");
  assert.ok(performance.now() - from < 1000);
  // One judgement before a pause and one after it are no two in a row.
  const paused = new Load(), slow = () => { for (let i = 0; i < 3; i++) { for (let j = 0; j < 18; j++) paused.turn(1000 / 60); paused.news(300, 250, true); } };
  for (let i = 0; i < 3; i++) {
    paused.clear();
    slow();
  }
  assert.equal(paused.sums, false);
  slow();
  assert.equal(paused.sums, true);
});

test("a lab that keeps up again forgets that a coarser picture was no help", () => {
  const pace = new Pace({ vain: 60 });
  const run = (ms, n) => { for (let i = 0; i < n; i++) pace.frame(ms); };
  run(60, 60);
  assert.deepEqual([pace.settled, pace.level, pace.vain], [true, "medium", 60]);
  run(16, 200);
  assert.deepEqual([pace.settled, pace.level, pace.vain], [true, "medium", 0]);
});

// --- in a page ----------------------------------------------------------------------------------------------------------------
globalThis.localStorage = { kept: {}, getItem(k) { return this.kept[k] ?? null; }, setItem(k, v) { this.kept[k] = v; } };
const pass = async (n, ms) => {
  for (let i = 0; i < n; i++) {
    clock.now += typeof ms === "function" ? ms() : ms;
    const due = [...frames.values()];
    frames.clear();
    for (const f of due) f(clock.now);
    await new Promise((done) => setTimeout(done, 0));
  }
};
/** A lab whose picture has no words, so that it has all four levels. */
const deep = () => {
  const demo = find("double-slit");
  return { ...demo, name: "deep", pictures: { stage: { label: "A box", live: () => ({ draw() {}, destroy() {} }), still() {} } } };
};
const begin = (demo = deep(), options = {}) => {
  parse('<body><div id="a"></div></body>');
  const view = mount($("a"), demo, { worker: false, buttons: true, ...options });
  settle([$("a")]);
  return view;
};
const slow = (view) => () => ({ medium: 200, low: 120, lowest: 40 })[view.level];

test("a slow computer gets a coarser canvas, a word that says so once, and the same on the next visit", async () => {
  devicePixelRatio = 2;
  const { quality, known } = remembered("QMKit", deep());
  assert.deepEqual([quality, known], ["auto", { level: "medium" }]);
  const view = begin(deep(), { quality, known });
  keep("QMKit", view);
  await pass(5, 17);
  assert.deepEqual([view.main.canvas.width, view.found], [600, null]);
  await pass(120, slow(view));
  assert.equal(view.level, "lowest");
  assert.equal(view.main.canvas.width, 150);
  assert.deepEqual(view.main.usual, [600, 400], "a picture to keep is as large as ever");
  assert.match($("a").textContent, /Drawn more simply, to keep up on this computer\. The physics is the same\./);
  assert.deepEqual(remembered("QMKit", deep()).known, view.found);
  assert.equal(remembered("QMKit", { ...deep(), name: "other" }).known.level, "low", "a lab with the same sort of picture begins lower, and can still tell whether that helps it");
  assert.equal(remembered("QMKit", find("bell")).known.level, "medium", "and one with words in its picture does not");
  view.destroy();
  const again = begin(deep(), remembered("QMKit", deep()));
  await pass(60, slow(again));
  assert.equal(again.level, "lowest");
  assert.doesNotMatch($("a").textContent, /more simply/);
  again.destroy();
});

test("a lab that is open can forget what was found, and finds its level anew", async () => {
  const view = begin(deep(), { quality: "auto", known: { level: "medium", vain: 200 } });
  await pass(60, 200);
  assert.deepEqual([view.level, view.found], ["medium", { level: "medium", vain: 200 }], "it was no help on the old card, so it isn't tried");
  view.forget();
  assert.deepEqual([view.level, view.found], ["medium", null]);
  await pass(120, slow(view));
  assert.equal(view.level, "lowest");
  view.quality = "high";
  view.forget();
  assert.deepEqual([view.level, view.quality], ["high", "high"]);
  view.destroy();
});

test("what an open lab found on one graphics card isn't written down under another", async () => {
  const KEY = "physics-kits-graphics", kept = () => JSON.parse(localStorage.kept[KEY]), was = localStorage.kept[KEY];
  localStorage.kept[KEY] = JSON.stringify({ on: navigator.userAgent, choice: "auto", card: "Small", labs: { "QMKit/deep": { level: "medium", vain: 100 } } });
  const view = begin(deep(), remembered("QMKit", deep()));
  keep("QMKit", view);
  localStorage.kept[KEY] = JSON.stringify({ on: navigator.userAgent, choice: "auto", card: "Large" }); // by another page, whose word hasn't arrived here yet
  await pass(40, 100);
  assert.equal(kept().labs?.["QMKit/deep"]?.vain, undefined);
  assert.equal(kept().card, "Large");
  await pass(120, slow(view));
  assert.deepEqual([view.level, kept().labs["QMKit/deep"].level], ["lowest", "lowest"], "and it finds its level anew");
  view.destroy();
  if (was === undefined) delete localStorage.kept[KEY]; else localStorage.kept[KEY] = was;
});

test("a level that somebody chose holds for every lab, and no slow frame changes it", async () => {
  const view = begin(deep(), remembered("QMKit", deep()));
  keep("QMKit", view);
  labGraphics.set("medium");
  await pass(120, 200);
  assert.deepEqual([view.level, view.quality, view.found, view.main.canvas.width], ["medium", "medium", null, 600]);
  assert.equal(remembered("SRKit", find("bell")).quality, "medium");
  // Chosen on another page while this one was put aside or in another tab.
  const elsewhere = (choice) => (localStorage.kept["physics-kits-graphics"] = JSON.stringify({ ...JSON.parse(localStorage.kept["physics-kits-graphics"]), choice }));
  elsewhere("high");
  dispatchEvent({ type: "pageshow", persisted: false });
  assert.equal(view.quality, "medium", "a page that opens has read it already");
  dispatchEvent({ type: "pageshow", persisted: true });
  assert.deepEqual([view.quality, view.level], ["high", "high"]);
  elsewhere("low");
  dispatchEvent({ type: "storage", key: "physics-kits-graphics" });
  assert.equal(labGraphics.get(), "low");
  labGraphics.set("auto");
  assert.equal(labGraphics.now(), "lowest", "it goes on from what it had found");
  await pass(150, slow(view));
  assert.equal(labGraphics.now(), "lowest");
  view.destroy();
  assert.throws(() => mount($("a"), find("bell"), { quality: "best" }), /quality can be auto, lowest, low, medium, high, not "best"/);
});

test("where the sums are the slow part, automatic leaves the picture alone, and the menu says why it has no levels", async () => {
  delete localStorage.kept["physics-kits-graphics"];
  let work = 90;
  const demo = deep();
  const slowly = { ...demo, simulate: (...its) => {
    const sim = demo.simulate(...its);
    const { advance } = sim;
    sim.advance = (by) => ((clock.now += work), advance.call(sim, by));
    return sim;
  } };
  const view = begin(slowly);
  keep("QMKit", view);
  assert.equal(labGraphics.why(), "");
  const levels = new Set();
  view.on("quality", () => levels.add(view.level));
  await pass(60, 10);
  assert.deepEqual([[...levels], view.settledBy], [["medium"], "sums"]);
  assert.match(labGraphics.why(), /the calculation is the slow part/);
  labGraphics.set("low");
  assert.equal(labGraphics.why(), "", "a level that was chosen can be changed back");
  labGraphics.set("auto");
  work = 0;
  await pass(200, 17);
  assert.deepEqual([view.settledBy, labGraphics.why()], [null, ""], "and with sums that are quick again the levels are back");
  view.destroy();
  devicePixelRatio = 1;
  const flat = begin(find("bell"));
  keep("QMKit", flat);
  assert.match(labGraphics.why(), /every level is the same for this lab on this screen/);
  flat.destroy();
  devicePixelRatio = 2;
});

test("a lab that a computer is too weak for stops, says so once, and goes on if the reader wants", async () => {
  delete localStorage.kept["physics-kits-graphics"];
  let work = 2400;
  const demo = { ...deep(), limit: 1000 }, { simulate } = demo;
  demo.simulate = (...its) => {
    const sim = simulate.call(demo, ...its), { advance } = sim;
    sim.advance = (by) => ((clock.now += work), advance.call(sim, by));
    return sim;
  };
  const words = () => $("a").textContent;
  const view = begin(demo);
  await pass(20, 10);
  assert.equal(view.playing, false);
  assert.match(words(), /slow for this lab: a new moment of it takes about 2 seconds\. What it shows is still right\.Go on anyway/);
  const t = view.t;
  await pass(20, 10);
  assert.equal(view.t, t, "it stands still until somebody says something");
  $("a").querySelector(".qmkit-slow button").click();
  await pass(30, 10);
  assert.ok(view.playing && view.t > t);
  assert.doesNotMatch(words(), /slow for this lab/, "and asks no second time");
  view.destroy();
  for (const [ms, more, options] of [[600, {}, {}], [2400, { limit: undefined }, {}], [2400, {}, { buttons: false }]]) {
    work = ms;
    const other = begin({ ...demo, ...more }, options);
    await pass(30, 10);
    assert.ok(other.playing, JSON.stringify([ms, more, options]));
    assert.doesNotMatch(words(), /slow for this lab/);
    other.destroy();
  }
});

test("a page that was hidden says nothing by it, and a visible one with a frame every 1.2 seconds does", async () => {
  delete localStorage.kept["physics-kits-graphics"];
  const view = begin();
  await pass(100, 17);
  for (let k = 0; k < 12; k++) {
    for (const f of heard.visibilitychange) f();
    await pass(1, 1200);
    await pass(5, 17);
  }
  assert.equal(view.level, "medium");
  await pass(12, () => ({ medium: 1200, low: 300, lowest: 80 })[view.level]);
  assert.notEqual(view.level, "medium");
  view.destroy();
  assert.deepEqual(heard.visibilitychange, [], "and nothing goes on listening");
});

test("what was found on another graphics card is forgotten, and what somebody chose is not", () => {
  const KEY = "physics-kits-graphics", kept = () => JSON.parse(localStorage.kept[KEY]);
  const was = Object.fromEntries(["sessionStorage", "OffscreenCanvas", "requestIdleCallback"].map((name) => [name, Object.getOwnPropertyDescriptor(globalThis, name)]));
  const put = (name, value) => Object.defineProperty(globalThis, name, { value, configurable: true, writable: true });
  let card = "Small", asked = 0, forgot = 0;
  /** A page that is opened in a new tab, or in the same one. */
  const visit = (anew = true) => {
    if (anew) { const tab = {}; put("sessionStorage", { getItem: (k) => tab[k] ?? null, setItem: (k, v) => (tab[k] = v) }); }
    keep("QMKit", { on() {}, quality: "low", demo: deep(), forget: () => forgot++ });
  };
  put("requestIdleCallback", (f) => f());
  put("OffscreenCanvas", class { getContext() { asked++; return { RENDERER: 1, getExtension: (name) => (name.startsWith("WEBGL_debug") ? { UNMASKED_RENDERER_WEBGL: 2 } : null), getParameter: (what) => (what === 2 ? card : "masked") }; } });
  try {
    localStorage.kept[KEY] = JSON.stringify({ on: navigator.userAgent, choice: "low", labs: { "QMKit/a": { level: "low" } }, last: { deep: "low" } });
    visit();
    assert.deepEqual([kept().card, kept().labs, kept().choice], ["Small", { "QMKit/a": { level: "low" } }, "low"], "the first time it is only written down");
    assert.equal(forgot, 0);
    card = "Large";
    visit(false);
    assert.deepEqual([kept().card, asked], ["Small", 1], "a tab asks once");
    visit();
    assert.deepEqual([kept().card, kept().labs, kept().last, kept().choice, forgot], ["Large", {}, {}, "low", 1], "and the lab that is open forgets it too");
    // Another lab that is open meanwhile hears of it from the page that noticed.
    const first = forgot;
    localStorage.kept[KEY] = JSON.stringify({ ...kept(), card: "Third" });
    dispatchEvent({ type: "storage", key: KEY });
    assert.ok(forgot > first);
    const then = forgot;
    dispatchEvent({ type: "storage", key: KEY });
    assert.equal(forgot, then, "once");
    localStorage.kept[KEY] = JSON.stringify({ ...kept(), card: "Large" });
    put("OffscreenCanvas", undefined);
    visit();
    assert.equal(kept().card, "Large", "a browser that says nothing changes nothing");
  } finally {
    for (const [name, it] of Object.entries(was)) it ? Object.defineProperty(globalThis, name, it) : delete globalThis[name];
    delete localStorage.kept[KEY];
  }
});

test("with no storage, or something strange in it, a lab opens as before", () => {
  localStorage.kept["physics-kits-graphics"] = '{"choice":"huge","labs":3,"on":""}';
  assert.deepEqual(remembered("QMKit", deep()), { quality: "auto", known: { level: "medium" } });
  localStorage.kept["physics-kits-graphics"] = JSON.stringify({ on: navigator.userAgent, labs: 3, last: "x" });
  assert.deepEqual(remembered("QMKit", deep()).known, { level: "medium" });
  localStorage.getItem = () => { throw new Error("blocked"); };
  assert.deepEqual(remembered("QMKit", deep()), { quality: "auto", known: { level: "medium" } });
});
