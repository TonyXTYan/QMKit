// A lab as part of a TeXCast slide: where its words are, its colours, what a hand on it tells the deck, and the slide that it comes with.

import assert from "node:assert/strict";
import { test } from "node:test";
import { $, parse, run as pass, settle as sized } from "./page.mjs";
import { demos } from "../../demos/all.js";
import { deckOf, inverted, slideOf, style, turned } from "../../demos/kit/deck.js";
import { component, placed } from "../../demos/kit/slide.js";
import { still } from "../../demos/kit/still.js";
import { taking, word } from "../../demos/kit/words.js";

const box = { width: 88, height: 50 };
const ready = demos.filter((demo) => demo.slide);
const find = (name) => demos.find((demo) => demo.name === name);
const given = (tex) => Object.fromEntries(/params=\{(.*?)\}/.exec(tex)[1].split(",").map((it) => it.split("=")));
const texts = (svg) => [...svg.matchAll(/<text [^>]*>([^<]*)</g)].map((it) => it[1]);

parse('<body><div class="slide" id="s"><div id="a"></div></div></body>');
sized([$("a")]);

test("words are written as ever unless somebody takes them, and then only those that they want", () => {
  const wrote = [], c = { textAlign: "left", textBaseline: "middle", globalAlpha: 0.5, fillText: (...it) => wrote.push(it) };
  word(c, "x", "x", 1, 2);
  const took = {};
  const it = { size: 9, has: (name) => name === "x", take: (name, where) => (took[name] = where) };
  assert.equal(taking(it, () => (word(c, "x", "x", 3, 4, { clear: 0.5 }), word(c, "y", "y", 5, 6), 7)), 7);
  assert.deepEqual(wrote, [["x", 1, 2], ["y", 5, 6]]);
  assert.deepEqual(took, { x: { text: "x", x: 3, y: 4, align: "left", line: "middle", clear: 0.25 } });
  assert.throws(() => taking(it, () => { throw new Error("no"); }), /no/);
  word(c, "x", "x", 1, 2);
  assert.equal(wrote.length, 3, "and after a picture that failed they are written again");
});

for (const demo of ready) {
  test(`${demo.name}: the slide that it comes with is one that TeXCast can build, and LaTeX has its words`, () => {
    const tex = slideOf(demo, { kit: "qmkit", script: "x.js", placed: placed(demo) });
    const { look, ...params } = given(tex);
    assert.equal(look, "deck");
    const it = component(demo);
    const [own, deck] = [it.svg(params, box), it.svg({ ...params, look }, box)];
    const names = Object.keys(demo.slide.words);
    assert.equal(texts(own).length - texts(deck).length, Object.values(it.anchors({ ...params, look }, box)).filter(([, , clear]) => clear > 0).length, "each word that LaTeX has is not in the picture");
    for (const [name, [x, y, clear]] of Object.entries(it.anchors({ ...params, look }, box))) {
      assert.ok(names.includes(name) && x >= 0 && x <= box.width && y >= 0 && y <= box.height && clear >= 0 && clear <= 1, `${name} at ${x}, ${y}`);
      assert.ok(tex.includes(`]{${demo.name}}{${name}}{\\footnotesize `));
    }
    assert.deepEqual(it.anchors(params, box), {}, "without look=deck there are none");
    for (const name of Object.keys(demo.slide.controls ?? {})) assert.ok(name in params, `its control ${name} finds its setting`);
    assert.doesNotMatch(tex.replaceAll("\\%", ""), /%|undefined|NaN|\[object/);
    for (const [open, close] of ["{}", "[]"]) assert.equal(tex.split(open).length, tex.split(close).length, `as many ${open} as ${close}`);
    assert.match(deckOf(tex, { kit: "QMKit", title: demo.title }), /\\begin\{document\}\n\\begin\{tcslide\}[^]*\\end\{tcslide\}\n\\end\{document\}\n$/);
  });
}
test("a slide that names a word which its picture never has is refused", () => {
  const bloch = find("bloch");
  assert.throws(() => slideOf({ ...bloch, slide: { ...bloch.slide, words: { ...bloch.slide.words, w: "$w$" } } }, { kit: "qmkit", script: "x.js", placed: placed({ ...bloch, slide: { words: { zero: "", one: "", x: "", y: "", w: "" } } }) }), /its slide sets w, which the picture doesn't have/);
});

test("without look=deck a slide draws what it always did", () => {
  for (const demo of ready) assert.equal(component(demo).svg({ time: 1 }, { width: 100, height: 50 }).replace(/ (width|height)="[^"]*"/g, ""), still(demo, { time: 1, width: 440, height: 220 }).replace(/ (width|height)="[^"]*"/g, ""));
  assert.throws(() => component(find("bloch")).svg({ look: "wide" }, box), /look can be deck or own/);
});

test("it takes the deck's paper and ink, and in dark mode what TeXCast turns those into", () => {
  const svg = component(find("bell")).svg({ look: "deck", paper: "fff8e7", ink: "13232C", time: 100 }, box);
  assert.match(svg, /<rect width="387.2" height="220" fill="#fff8e7"\/>/);
  assert.match(svg, /#13232c/);
  assert.equal(style({}).name, "light");
  assert.equal(style({}, true).name, "dark");
  assert.deepEqual(turned([255, 255, 255]), [0, 0, 0]);
  const dark = style({ paper: "FFF8E7" }, true);
  assert.ok(parseInt(dark.paper.slice(1, 3), 16) < 40, dark.paper);
  assert.equal(style({ paper: "FFF8E7" }, true), dark, "the same one each time, since pictures keep what they drew by it");
  assert.throws(() => style({ paper: "cream" }), /six hex digits/);
});

test("on a slide it turns over with dark mode by itself, and what a hand sets the deck hears of", async () => {
  const slide = $("s"), element = $("a"), calls = [], told = [];
  element.dataset.component = "one";
  let user = {}, it;
  const values = () => ({ look: "deck", time: 40, a: 0, source: "quantum", ...user.one });
  globalThis.TeXCast = { dark: { on: false }, deck: { slides: [slide], user: () => user, setUser: (i, now) => (calls.push([i, now]), (user = now), it.update(values())) } };
  addEventListener("texcast:param", (e) => told.push(e.detail.slide));
  it = component(find("bell")).mount(element, values(), box);
  await it.view.settled();
  assert.equal(it.view.theme.light, true);
  assert.equal(inverted(element), false);
  TeXCast.dark.on = true;
  dispatchEvent(new CustomEvent("texcast:dark"));
  assert.deepEqual([it.view.theme.light, element.style.filter], [false, "invert(1) hue-rotate(180deg)"]);
  TeXCast.dark.on = false;
  dispatchEvent(new CustomEvent("texcast:dark"));
  assert.deepEqual([it.view.theme.light, element.style.filter], [true, ""]);

  it.view.main.busy = true; // a hand has hold of an arm
  it.view.set({ a: 30 });
  await pass(3);
  it.view.main.busy = false;
  await it.view.settled();
  await pass(3);
  assert.deepEqual(user, { one: { a: 30 } }, "the setting, and no time on the way there");
  assert.ok(calls.length >= 1 && calls.every(([i]) => i === 0) && told.length === calls.length);
  const before = calls.length;
  user = {};
  it.update(values());
  await it.view.settled();
  await pass(3);
  assert.deepEqual([it.view.params.a, it.view.t, calls.length], [0, 40, before], "the next step takes it back, and that is no hand");
  it.destroy();
  TeXCast.dark.on = true;
  dispatchEvent(new CustomEvent("texcast:dark")); // nobody listens any more
  delete globalThis.TeXCast;
});

test("a slide that leaves the deck's look in dark mode, or goes, leaves no turned colours behind", async () => {
  const element = $("a"), back = "invert(1) hue-rotate(180deg)", bell = component(find("bell"));
  const values = (look) => ({ look, time: 40, a: 0, source: "quantum" });
  globalThis.TeXCast = { dark: { on: true }, deck: { slides: [$("s")], user: () => ({}), setUser() {} } };
  for (const [own, turned] of [["", back], ["blur(1px)", `blur(1px) ${back}`]]) {
    element.style.filter = own;
    const it = bell.mount(element, values("deck"), box);
    const seen = () => [element.style.filter, it.view.theme.light];
    assert.deepEqual(seen(), [turned, false]);
    it.update(values("own"));
    assert.deepEqual(seen(), [own, true], "in its own look it is as without the deck's");
    TeXCast.dark.on = false;
    dispatchEvent(new CustomEvent("texcast:dark"));
    TeXCast.dark.on = true;
    dispatchEvent(new CustomEvent("texcast:dark"));
    assert.deepEqual(seen(), [own, true], "and dark mode is not its matter");
    it.update(values("deck"));
    assert.deepEqual(seen(), [turned, false]);
    it.destroy();
    assert.equal(element.style.filter, own);
    const next = bell.mount(element, values("own"), box); // another one in the same place
    assert.deepEqual([element.style.filter, next.view.theme.light], [own, true]);
    next.destroy();
  }
  element.style.filter = "";
  delete globalThis.TeXCast;
});

test("the deck hears of a hand that has let go before the picture has moved on, and of a key", async () => {
  const element = $("a"), bell = find("bell"), pair = { time: 40, a: 0, source: "quantum" };
  const tap = { down: () => true, up: (_, __, view) => (view.set({ a: 30 }), true) }; // it sets something only as it lets go
  const click = { down: (_, __, view) => (view.seek(20), true), up: () => true }; // and this goes to a time at once, and then nothing more comes
  const by = (hand) => ({ ...bell, pictures: { ...bell.pictures, stage: { ...bell.pictures.stage, hand } } });
  element.dataset.component = "one";
  for (const [name, demo, values, setting] of [["a drag", bell, pair, "a"], ["a tap", by(tap), pair, "a"], ["a click", by(click), pair, "time"], ["a key", find("cooling-arcade"), { time: 0 }, "power"], ["a finger on the time", find("carpet"), { time: 0.1 }, "time"]]) {
    let user = {}, it;
    const now = () => ({ look: "deck", ...values, ...user.one });
    globalThis.TeXCast = { dark: { on: false }, deck: { slides: [$("s")], user: () => user, setUser: (_, next) => ((user = next), it.update(now())) } };
    it = component(demo).mount(element, now(), box);
    await it.view.settled();
    const { canvas } = it.view.main, at = () => (setting === "time" ? it.view.t : it.view.params[setting]), before = at(), r = canvas.getBoundingClientRect();
    const spot = (x, y) => ({ pointerId: 1, pointerType: "mouse", button: 0, clientX: r.left + x * r.width, clientY: r.top + y * r.height });
    if (name === "a finger on the time") canvas.fire("click", { ...spot(0.5, 0.5), pointerType: "touch" }); // as a tap comes
    else if (name !== "a key") {
      canvas.fire("pointerdown", spot(0.131, 0.096));
      canvas.fire("pointermove", spot(0.21, 0.2));
      canvas.fire("pointerup", spot(0.21, 0.2)); // all before a frame
    } else canvas.fire("keydown", { key: "w" });
    await it.view.settled();
    await pass(3);
    assert.notEqual(at(), before, `${name}: the hand did something`);
    assert.equal(user.one?.[setting], at(), `${name}: and the deck knows`);
    user = {};
    it.update(now());
    await it.view.settled();
    await pass(3);
    assert.deepEqual([at(), user], [before, {}], `${name}: the next step takes it back`);
    it.destroy();
  }
  delete globalThis.TeXCast;
});

test("what a hand still had to say is not said for a later view, after the slide has gone, or for a later hand", async () => {
  const element = $("a"), slow = { ...find("bell"), heavy: true }, calls = []; // heavy: what is asked of it comes later, and a new view of it is at time 0 until then
  const later = (ms = 30) => new Promise((done) => setTimeout(done, ms));
  let user = {}, it;
  const values = (more) => ({ look: "deck", time: 40, a: 0, source: "quantum", ...user.one, ...more });
  globalThis.TeXCast = { dark: { on: false }, deck: { slides: [$("s")], user: () => user, setUser: (_, next) => (calls.push(next.one), (user = next), it.update(values())) } };
  element.dataset.component = "one";
  const begin = async () => {
    user = {};
    calls.length = 0;
    it = component(slow).mount(element, values(), box);
    await it.view.settled();
  };
  for (const leave of [() => it.update(values({ look: "own" })), () => it.update(values({ points: 5 })), () => it.update(values({ time: 60 })), () => it.destroy()]) {
    await begin();
    it.view.seek(20);
    leave();
    await later();
    assert.deepEqual([calls, user], [[], {}]);
    it.destroy();
  }
  await begin();
  it.view.set({ a: 30 });
  it.view.seek(20); // before that has settled
  await later();
  assert.deepEqual(user.one, { a: 30, time: 20 }, "a setting, and then a time");
  it.view.set({ a: 50 });
  await later();
  assert.deepEqual([user.one, it.view.t], [{ a: 50, time: 20 }, 20]);
  assert.ok(calls.every((one) => one.time === undefined || one.time === 20), "no time that it was only on its way through");
  it.destroy();
  delete globalThis.TeXCast;
});
