// The demos' site as tools/pages.mjs writes it, run without a browser: page.mjs stands in for the DOM, with no WebGL 2 and no workers,
// so a page falls back on its plain pictures and its own thread. It checks what the pages do, not how they look.
//
//     node tests/js/gallery.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import vm from "node:vm";
import { gzipSync } from "node:zlib";
import { $, all, clock, frames, heard, observers, parse, run, settle } from "./page.mjs";
import { demos, find } from "../../demos/all.js";
import { KINDS, choice, define, defaults } from "../../demos/kit/define.js";
import { knows } from "../../demos/kit/known.js";
import { serve } from "../../demos/kit/worker.js";
import { open as byName } from "../../demos/open.js";
import { ahead } from "../../tools/ahead.mjs";
import { COURSES } from "../../tools/courses.mjs";
import { explanation, embed, forward, grid, lineOf, LINKS, XR, page, PAGES, reading, recorded } from "../../tools/pages.mjs";
import { bounded, settings } from "../../tools/pages/explained.mjs";
import { html as written } from "../../demos/kit/tex.js";
import { proofs } from "../../tools/proofs.mjs";
import { version } from "../../tools/pages/dates.mjs";
import { about, known } from "../../tools/pages/parts.mjs";
import { changed } from "../../tools/pages/take.mjs";
import { fresh } from "../../tools/fresh.mjs";
import { stripComments } from "../../tools/strip_comments.mjs";
import { parse as parseJS } from "../../tools/vendor/acorn.mjs";
import { guideOf } from "../../tools/guides.mjs";
import { page as filmPage } from "../../tools/film_page.mjs";
import { FOLDERS, media } from "../../tools/media.mjs";

const root = fileURLToPath(new URL("../..", import.meta.url));

const NAMES = Object.keys(KINDS).flatMap((kind) => demos.filter((demo) => demo.kind === kind)).map((demo) => demo.name); // as on the site
const CARDS = [...demos, ...PAGES].map((it) => it.name); // with the pages that are not demos
const views = new Map(); // the one that is open
/** Goes to a demo's page, as following a link does: everything of the page before is gone. */
const open = (name) => {
  for (const view of views.values()) view.destroy();
  views.clear();
  parse(page(find(name)));
  assert.equal(document.querySelector("body").dataset.demo, name);
  views.set(name, place(find(name), document.querySelector(".demo")));
};
const section = (name) => (assert.ok(views.has(name), `${name} is open`), document.querySelector(".demo"));
/** The parts of a demo's panel, by what they say. */
const figure = (name) => section(name).querySelector(".figure b").textContent;
const beside = (name) => section(name).querySelector(".figure span").textContent;
const row = (name, title) => section(name).querySelectorAll("dl div").find((e) => e.children[0].textContent === title).children[1].textContent;
const button = (name, text) => section(name).querySelectorAll("button").find((e) => e.textContent === text);
const paragraphs = (name) => section(name).querySelector(".words").textContent;
const slider = (name, param) => section(name).querySelector(`[data-param="${param}"]`);
const canvases = (name) => section(name).querySelectorAll("canvas");
const drawing = (name, i = 0) => canvases(name)[i].context;
const lit = (canvas) => canvas.context.put.data.some((v, i) => i % 4 < 3 && v > 60);
const number = (text) => Number(text.replace("−", "-").replace(/[^\d.-]/g, ""));
const pairs = (name) => number(/from ([\d,]+)/.exec(beside(name))[1]);
/** Opens a demo's page if it is not open, and scrolls so that only one part of it shows. */
const show = (name, part = ".stage") => {
  if (!views.has(name)) open(name);
  settle([section(name).querySelector(part)]);
};
/** Changes a control as a hand would. */
const change = (name, param, value) => {
  const inputs = section(name).querySelectorAll(`[data-param="${param}"]`);
  const input = inputs.length > 1 ? inputs.find((e) => e.value === String(value)) : inputs[0];
  if (input.type === "radio") input.checked = true;
  else input.value = String(value);
  input.fire("input");
  input.fire("change");
};

const { place } = await import("../../demos/page.js");

// --- what it should do ------------------------------------------------------------------------------------------------------
test("every demo's page runs its own demo and no other, with its title, notes and links to the rest", async () => {
  for (const demo of demos) {
    open(demo.name);
    assert.equal(document.querySelector("title").textContent, `${demo.title} · QMKit labs`);
    assert.deepEqual(section(demo.name).querySelectorAll("h1").map((e) => e.textContent), [demo.title]);
    assert.equal(all().filter((e) => e.tag === "h1").length, 1);
    assert.ok([".labbar a", ".read-more a"].every((its) => document.querySelectorAll(its).some((e) => e.attributes.href === "explained/")), "what explains it is a page of its own");
    const skip = document.querySelector(".skip");
    assert.ok($(skip.attributes.href.slice(1)).querySelectorAll(".demo").length === 1 && skip === document.querySelectorAll("a")[0], "the first key press can pass the links to the other demos");
    assert.deepEqual(document.querySelectorAll(".labbar a").filter((e) => !/\bread\b/.test(e.attributes.class)).map((e) => e.attributes.href), ["../"], "one way back, to all labs");
    const related = document.querySelectorAll(".related .card").map((e) => e.attributes.href);
    assert.ok(related.length && !related.includes(`../${demo.name}/`) && related.every((to) => NAMES.includes(to.slice(3, -1))), `${demo.name}: ${related}`);
    settle([section(demo.name)]);
    await run(3);
    assert.equal(observers.length, 1);
    assert.equal(frames.size, 1);
    assert.ok(canvases(demo.name).every((c) => c.context && c.width > 1), demo.name);
  }
});

test("no page of a lab has a formula left between dollar signs, in a heading either", () => {
  for (const demo of demos) {
    const [left] = page(demo).replace(/<(script|style)[^]*?<\/\1>/g, "").match(/.{0,40}\$[^${}]{1,80}\$.{0,20}/) ?? [];
    assert.equal(left, undefined, demo.name);
  }
});

test("the page's own script starts the demo that the page names", async () => {
  for (const view of views.values()) view.destroy();
  views.clear();
  parse(page(find("cat")));
  await import("../../demos/main.js");
  assert.equal(document.querySelector(".title h1").textContent, "A cat state fading");
});

test("a demo that does not come or does not start says so on its page", async () => {
  for (const demo of ["bell", "nothing"]) {
    parse(page(find("bell")).replace('data-demo="bell"', `data-demo="${demo}"`));
    const visit = import(`../../demos/main.js?${demo}`);
    if (demo === "bell") await visit;
    else await assert.rejects(visit, /nothing\.js/);
    assert.equal(document.querySelector(".failed").hidden, demo === "bell");
  }
  assert.match(document.querySelector(".failed").textContent, /^Bell test did not load\./);
  for (const html of [page(find("bell")), embed(find("bell"), "../../lab/")]) assert.match(html, /<script type="module" src="[^"]*" onerror="[^"]*\.failed[^"]*"/, "nor does it stay blank without its scripts");
});

test("every demo opens by its name, from a file of that name, as the one that is in the list", async () => {
  for (const demo of demos) {
    assert.equal(await byName(demo.name), demo);
    assert.ok(knows(demo));
  }
  await assert.rejects(byName("nothing"));
  assert.ok(!knows({ ...find("bell") }), "a worker would not know somebody else's demo of the same name");
});

test("a worker gets the demo that it is asked for", async () => {
  const said = [];
  const scope = { postMessage: (message) => said.push(message) };
  serve(scope);
  scope.onmessage({ data: { open: { name: "bell", seed: 1, params: { rate: 200 } } } });
  scope.onmessage({ data: { seek: 50 } });
  for (let i = 0; i < 200 && said.length < 2; i++) await new Promise((done) => setTimeout(done, 5));
  assert.deepEqual(said.map((m) => m.t), [0, 50], "in turn, though the demo comes later than both messages");
  assert.equal(said[1].params.rate, 200);
});

test("dots build up while only the double slit's numbers are on screen", async () => {
  show("double-slit", ".numbers");
  await run(3);
  assert.equal(figure("double-slit"), "0");
  assert.equal(beside("double-slit"), "dots from 1,000 fired, the latest still in flight");
  await run(600, () => number(figure("double-slit")) > 50);
  assert.ok(number(figure("double-slit")) > 50, `${figure("double-slit")} dots`);
  assert.equal(beside("double-slit"), "dots from 1,000 fired");
});

test("without WebGL 2 the double slit still draws its wave, and one mark for each dot", async () => {
  button("double-slit", "Pause").click(); // hold it still, so the count and the picture are of the same moment
  await run(3);
  const [wave, dots] = drawing("double-slit").images.slice(-2);
  assert.ok(lit(wave));
  assert.equal(dots.context.rects, number(figure("double-slit")));
  assert.match(section("double-slit").querySelector(".qmkit-notice").textContent, /WebGL 2/);
  assert.equal(button("double-slit", "From above"), undefined);
});

test("clearing the screen clears the dots drawn on it", async () => {
  button("double-slit", "Clear the screen").click();
  await run(3);
  assert.equal(figure("double-slit"), "0");
  assert.equal(drawing("double-slit").images.at(-1).context.rects, 0);
  button("double-slit", "Play").click();
});

test("tunnelling runs from its numbers alone, and is drawn", async () => {
  show("tunnelling", ".numbers");
  await run(400, () => number(figure("tunnelling")) > 5);
  assert.ok(number(figure("tunnelling")) > 5);
  assert.equal(row("tunnelling", "Closed form for this packet"), "44.0%");
  assert.ok(lit(drawing("tunnelling").images.at(-1)));
  change("tunnelling", "shape", "pillar");
  await run(3);
  assert.equal(beside("tunnelling"), "past the pillar");
  assert.equal(slider("tunnelling", "size").parentElement.children[0].textContent, "Pillar radius");
  assert.ok(section("tunnelling").querySelectorAll("dl div")[0].hidden, "there is no closed form for a pillar");
});

test("the carpet runs from its numbers alone, is drawn, and goes to where it is pressed", async () => {
  show("carpet", ".numbers");
  await run(5);
  assert.ok(Number(slider("carpet", "time").value) > 0);
  assert.ok(lit(drawing("carpet").images.at(-1)));
  assert.equal(section("carpet").querySelector(".qmkit-notice").hidden, true, "it looks the same, so there is nothing to explain");
  const canvas = canvases("carpet")[0];
  canvas.fire("pointerdown", { clientX: 200, clientY: 80, pointerId: 1 });
  await run(3);
  const at = Number(slider("carpet", "time").value);
  assert.ok(at > 0.3 && at < 0.7, `${at}`);
  await run(3);
  assert.equal(Number(slider("carpet", "time").value), at, "it waits while it is held");
  canvas.fire("pointerup");
  await run(3);
  assert.ok(Number(slider("carpet", "time").value) > at);
});

test("a clock never runs backwards, even when a frame is stamped before it was asked for", async () => {
  settle([]);
  const before = Number(slider("carpet", "time").value);
  clock.now += 500;
  show("carpet");
  clock.now -= 480;
  await run(1);
  assert.ok(Number(slider("carpet", "time").value) >= before);
});

test("the coil's page shows the shift it computes", async () => {
  show("aharonov-bohm", ".numbers");
  await run(1);
  assert.equal(row("aharonov-bohm", "Phase between the paths, 2πeΦ/h"), "180°");
  assert.equal(row("aharonov-bohm", "Fringe shift in the simulation"), "after one pass");
  const view = views.get("aharonov-bohm");
  await view.seek(1); // a whole pass at once, as fast as it goes
  await run(1);
  assert.equal(row("aharonov-bohm", "Fringe shift in the simulation"), "180°");
  assert.match(row("aharonov-bohm", "Chance of being in the field"), /less than/);
  assert.ok(number(figure("aharonov-bohm")) > 50);
});

test("the cat's interference fades and its map is drawn", async () => {
  show("cat", ".numbers");
  await run(2);
  const early = number(figure("cat"));
  await run(120);
  assert.ok(early > 95 && number(figure("cat")) < early - 10, `${early}% then ${figure("cat")}`);
  assert.ok(number(row("cat", "Energy above the ground state left")) > 90);
  assert.ok(lit(drawing("cat").images.at(-1)));
  assert.deepEqual(section("cat").querySelectorAll(".qmkit-pin").map((e) => e.textContent), ["x", "p"]);
});

test("hydrogen says what its two states do", async () => {
  show("hydrogen");
  await run(3);
  assert.equal(row("hydrogen", "Light of the same frequency"), "656 nm");
  assert.equal(figure("hydrogen"), "2.19");
  assert.ok(lit(drawing("hydrogen").images.at(-1)));
  assert.match(section("hydrogen").querySelector(".qmkit-pin").style.top, /, 200px \+/, "its letter stays under the notice");
  change("hydrogen", "second", "none");
  await run(2);
  assert.equal(figure("hydrogen"), "still");
  assert.equal(row("hydrogen", "Swing of the mean position"), "none");
  assert.equal(slider("hydrogen", "share").closest("label").hidden, true, "what doesn't count has no control");
  change("hydrogen", "second", "2s");
  await run(2);
  assert.match(paragraphs("hydrogen"), /same energy/);
  assert.equal(row("hydrogen", "Swing of the mean position"), "none, it stays 3.00 a0 off centre"); // ⟨2s|z|2p₀⟩ = −3 a₀
});

test("the qubit runs its sequences, and turns only while a hand is on the button", async () => {
  show("bloch", ".numbers");
  await run(8);
  assert.ok(number(figure("bloch")) > 5);
  change("bloch", "mode", "ramsey");
  await run(3);
  assert.equal(slider("bloch", "wait").closest("label").hidden, false);
  assert.equal(button("bloch", "Hold: drive about x").hidden, true);
  change("bloch", "mode", "hand");
  assert.equal(button("bloch", "Hold: drive about x").hidden, false);
  await run(5);
  assert.equal(number(figure("bloch")), 0, "left alone, state 0 stays put");
  button("bloch", "Pause").click();
  button("bloch", "Hold: drive about x").fire("pointerdown");
  await run(5);
  assert.ok(number(figure("bloch")) > 5, "held, it runs even while the rest stands still");
  button("bloch", "Hold: drive about x").fire("pointerup");
  await run(1);
  const held = figure("bloch");
  await run(5);
  assert.equal(figure("bloch"), held);
});

test("the Bell test counts pairs and gives S with its error", async () => {
  show("bell", ".numbers");
  await run(100);
  assert.ok(Math.abs(pairs("bell") - 200) <= 3, `${pairs("bell")} pairs in ten seconds at 20 a second`);
  const S = number(figure("bell"));
  const error = Number(/± ([\d.]+)/.exec(beside("bell"))[1]);
  assert.ok(Math.abs(S - 2.83) < 5 * error && error > 0.15 && error < 0.25, `${S} ± ${error}`);
  assert.equal(row("bell", "S these settings tend to"), "2.828");
  assert.ok(drawing("bell").words.some((w) => w.includes("2√2")));
  change("bell", "a", 40);
  await run(2);
  assert.ok(pairs("bell") < 10, "another setting is another count");
  button("bell", "Best angles for S").click();
  assert.equal(slider("bell", "a").value, 0);
});

const sorted = () => number(figure("eraser"));
test("the eraser's sorted dots have fringes, and all of them together have none", async () => {
  show("eraser", ".numbers");
  await run(100);
  const n = () => number(row("eraser", "Pairs so far"));
  assert.ok(Math.abs(n() - 2000) < 40, `${n()} pairs in ten seconds at 200 a second`);
  assert.ok(sorted() > 88);
  const [value, error] = row("eraser", "Contrast in all the dots together").replace("−", "-").split("±").map(parseFloat);
  assert.ok(Math.abs(value) < 4.5 * error && error < 5);
  assert.equal(row("eraser", "Answer names the right slit"), "50.0%");
  change("eraser", "turn", 0);
  await run(50);
  assert.equal(row("eraser", "Answer names the right slit"), "100.0%");
  assert.ok(sorted() < 25 && n() > 900 && n() < 1100, "a new question starts a new count");
  assert.match(paragraphs("eraser"), /names the slit/);
});

test("dots whose partners wait stay while the question changes, and sort when the partners are measured", async () => {
  const waiting = () => number(row("eraser", "Partners still waiting"));
  const measure = button("eraser", "Measure the partners");
  assert.equal(measure.hidden, true);
  const dots = canvases("eraser")[0].context.images.at(-3).context; // the row of all of them
  const drawn = dots.rects;
  change("eraser", "when", "later");
  assert.equal(measure.hidden, false);
  await run(50);
  button("eraser", "Pause").click();
  await run(1);
  const n = waiting();
  assert.ok(n > 900 && n === number(row("eraser", "Pairs so far")));
  assert.equal(figure("eraser"), "–");
  assert.equal(dots.rects - drawn, n, "a dot for each pair, drawn once");
  change("eraser", "turn", 45);
  change("eraser", "phase", 90);
  await run(1);
  assert.equal(waiting(), n);
  measure.click();
  await run(1);
  assert.deepEqual([waiting(), number(row("eraser", "Pairs so far")), measure.disabled], [0, n, true]);
  assert.ok(sorted() > 85);
  change("eraser", "coherence", 0);
  button("eraser", "Play").click();
  await run(50);
  measure.click();
  await run(1);
  assert.ok(sorted() < 25);
  assert.match(paragraphs("eraser"), /two copies/);
});

test("the ghost image is there with a click, and says what kind of light made it", async () => {
  show("ghost", ".numbers");
  await run(50);
  const clicks = number(figure("ghost"));
  assert.ok(Math.abs(pairs("ghost") - 5000) < 150 && clicks > 700 && clicks < 1300);
  assert.deepEqual([row("ghost", "Δ(x1−x2)⋅Δ(k1+k2)"), row("ghost", "Kept photons that carry the image")], ["0.06", "100%"]);
  const bright = drawing("ghost").images.at(-1).context.put.data.filter((v, i) => i % 4 === 0 && v > 100).length;
  assert.ok(bright > 100 && bright < 700, `${bright} bright pixels, the object's own number being about 310`);
  assert.match(paragraphs("ghost"), /shape/);
  change("ghost", "source", "classical");
  change("ghost", "plane", "momentum");
  await run(2);
  assert.deepEqual(["Blur of the image", "Kept photons that carry the image", "Δ(x1−x2)⋅Δ(k1+k2)"].map((t) => row("ghost", t)), ["no image", "0%", "1.00"]);
  change("ghost", "source", "thermal");
  const before = pairs("ghost");
  change("ghost", "show", "less");
  await run(2);
  assert.ok(pairs("ghost") >= before, "another way of showing it is not another count");
  assert.match(section("ghost").querySelector(".key").textContent, /less those expected by chance/);
});

test("a figure that goes by another name for another choice takes its place in the list, and the old one goes", async () => {
  show("hong-ou-mandel");
  await run(3);
  const names = () => section("hong-ou-mandel").querySelectorAll("dl div").filter((e) => !e.hidden).map((e) => e.children[0].textContent);
  const wanted = (one) => ["Expected at this delay", "How alike the two are here", one, "Pairs counted at this delay", "Pairs in all"];
  assert.deepEqual(names(), wanted("Depth of the dip"));
  for (const [kind, one] of [["fermions", "Height of the peak"], ["bosons", "Depth of the dip"], ["fermions", "Height of the peak"]]) {
    change("hong-ou-mandel", "kind", kind);
    await run(2);
    assert.deepEqual(names(), wanted(one));
  }
});

test("the settings stand beside the picture, and a demo's own tools after them, with the view to work on", () => {
  open("bell");
  let given;
  const it = { ...find("bell"), shape: "full", tools: (view, element) => (given = [view, element]) };
  parse(page(find("bell")));
  const view = place(it, document.querySelector(".demo"));
  const names = (selector) => document.querySelector(selector).children.map((e) => e.className);
  assert.deepEqual(names(".split"), ["stage full", "beside"]);
  assert.deepEqual(names(".beside"), ["panel column", "under"]);
  assert.deepEqual(names(".column"), ["title", "blocked", "controls", "tools", "numbers"]);
  assert.deepEqual(given, [view, document.querySelector(".tools")]);
  view.destroy();
});

/** Another window, empty as a browser opens it. */
const another = () => {
  const [html, head, body] = ["html", "head", "body"].map((tag) => document.createElement(tag));
  html.append(head, body);
  const window = { closed: false, on: {}, document: { documentElement: html, head, body, importNode: (it) => Object.assign(document.createElement(it.tag), { was: it }) } };
  window.addEventListener = (type, f) => (window.on[type] = f);
  window.close = () => (window.closed = true);
  return window;
};
test("the settings go to a window of their own, go on working there, and come back however it ends", async (t) => {
  t.after(() => heard.pagehide.forEach((f) => f({}))); // so that nothing goes on waiting for a window
  const root = document.createElement("html");
  root.dataset.theme = "light";
  Object.defineProperty(document, "documentElement", { value: root, configurable: true });
  let window;
  let asked = 0;
  globalThis.open = () => (asked++, window);
  const ways = {
    "its button": () => window.document.body.querySelector(".out").click(),
    "the button on the page": () => document.querySelector(".away button").click(),
    "its window closed": () => ((window.closed = true), window.on.pagehide()),
    "this page left": () => heard.pagehide.forEach((f) => f({})),
  };
  for (const [way, end] of Object.entries(ways)) {
    for (const name of ["bell", "quantum-fluid"]) {
      open(name);
      const demo = section(name);
      const side = document.querySelector(".beside");
      window = null;
      document.querySelector(".out").click();
      assert.match(document.querySelector(".blocked").textContent, /did not let a window open/);
      assert.ok(side.within(demo) && !demo.classList.contains("apart"), "with no window everything stays");
      window = another();
      document.querySelector(".out").click();
      assert.equal(document.querySelector(".beside"), null);
      assert.ok(side.within(window.document.body) && demo.classList.contains("apart"), way);
      assert.equal(window.document.documentElement.dataset.theme, "light");
      assert.equal(window.document.head.children.length, document.querySelectorAll('link[rel="stylesheet"]').length, "with the page's styles");
      const [param, value] = name === "bell" ? ["a", 40] : ["shake", 0.5];
      const slider = side.querySelector(`[data-param="${param}"]`);
      slider.value = String(value);
      slider.fire("input");
      settle([document.querySelector(".stage")]);
      await run(2);
      assert.equal(views.get(name).params[param], value, "a slider there moves what is here");
      assert.match(side.querySelector(".words").textContent, /\w/);
      end();
      assert.ok(side.within(demo) && !demo.classList.contains("apart") && window.closed, way);
      assert.deepEqual(demo.children.map((e) => e.className.split(" ")[0]), ["stage", "beside"]);
      slider.value = String(name === "bell" ? 20 : 0.1);
      slider.fire("input");
      assert.equal(views.get(name).params[param], Number(slider.value), "and it still works here");
    }
  }
  assert.equal(asked, 16);
  delete globalThis.open;
});

test("a demo keeps its settings while you look at another", async () => {
  show("cat");
  change("cat", "loss", 10);
  await run(2);
  open("hydrogen");
  show("cat");
  assert.equal(views.get("cat").params.loss, 10);
  assert.equal(JSON.parse(sessionStorage.getItem("qmkit-cat")).loss, 10);
  show("bloch-oscillations");
  button("bloch-oscillations", "Breathes in place").click(); // a preset changes no control by hand
  await run(5);
  open("cat");
  show("bloch-oscillations");
  assert.equal(views.get("bloch-oscillations").params.width, 0.2);
  sessionStorage.setItem("qmkit-cat", '{"nothing":1}');
  open("hydrogen");
  show("cat");
  assert.equal(views.get("cat").params.loss, 4, "settings of an older page are dropped");
});

test("nothing runs while no demo is on screen", async () => {
  settle([]);
  assert.equal(frames.size, 0);
});

test("the scene from above fits its canvas and keeps its proportions, either way up", async () => {
  const { fromAbove } = await import("../../demos/kit/plain.js");
  const bounds = [-15, 27, -24, 24];
  for (const yaw of [0, -Math.PI / 2]) {
    for (const [width, height] of [[1200, 500], [390, 460]]) {
      const [a, b, c, d, e, f] = fromAbove(bounds, { width, height, yaw });
      const at = (x, y) => [a * x + c * y + e, b * x + d * y + f];
      for (const x of bounds.slice(0, 2)) {
        for (const y of bounds.slice(2)) {
          const [u, v] = at(x, y);
          assert.ok(u > 0 && u < width && v > 0 && v < height, `${u}, ${v} in ${width}×${height}`);
        }
      }
      assert.ok(Math.abs(Math.hypot(a, b) - Math.hypot(c, d)) < 1e-9);
      const [from, to] = [at(0, 0), at(10, 0)];
      if (yaw === 0) assert.ok(to[0] > from[0] && Math.abs(to[1] - from[1]) < 1e-9, "x runs right");
      else assert.ok(to[1] < from[1] && Math.abs(to[0] - from[0]) < 1e-9, "x runs up");
    }
  }
});

// --- the grid, the build and the old addresses ----------------------------------------------------------------------------------
test("the grid has every demo once, with a picture, a line that fits and its page's address", () => {
  const html = grid();
  assert.deepEqual([...html.matchAll(/<a class="card" href="(.*?)"/g)].map((m) => m[1]).sort(), CARDS.map((name) => `${name}/`).sort());
  assert.equal(html.match(/<img /g).length, CARDS.length);
  for (const demo of [...demos, ...PAGES]) {
    assert.match(demo.name, /^[a-z][a-z0-9-]*$/, "a name is an address");
    assert.ok(lineOf(demo).length <= 90, `the line of ${demo.name} is ${lineOf(demo).length} letters long`);
  }
  assert.doesNotMatch(html, /type="module"|\.js"/, "it runs no demo");
});

/** A demo with only what it must have. */
const bare = (more) => define({ name: "bare", title: "Bare", params: { a: choice("A", [[1, "one"]], 1) }, clock: {}, simulate() {}, pictures: { stage() {} }, ...more });
test("the grid has a part for each area of physics that has a demo, and a demo that no list knows yet stands at its end", () => {
  const seen = (html) => [...html.matchAll(/<section id="(.*?)" data-group>([\s\S]*?)<\/section>/g)].map(([, id, its]) => [id, its.match(/class="card"/g).length]);
  assert.deepEqual(seen(grid()).map(([id]) => id), ["waves", "foundations", "qubits-and-information", "light-and-atoms", "atoms", "cold-atoms", "lattices", "fields-and-symmetry", "methods"]);
  assert.deepEqual(seen(grid({ all: [bare(), ...demos] })).at(-1), ["more-labs", 1]);
  const names = [...CARDS, ...XR.scenes.map((d) => `xr/${d.name}`)];
  assert.deepEqual(names.filter((name) => !known("QMKit").includes(name)), [], "every lab has its area, level and tags: kit.json");
  assert.deepEqual(known("QMKit").filter((name) => !names.includes(name)), [], "and nothing is listed that isn't there");
  for (const [name, title] of [...[...demos, ...PAGES].map((d) => [d.name, d.title]), ...XR.scenes.map((d) => [`xr/${d.name}`, d.title])]) assert.equal(about("QMKit", name).title, title, "a lab has the same title in kit.json as in its own code");
});

test("a course's link finds its labs, and nothing on the page speaks of it", () => {
  const front = grid({ xr: XR });
  assert.deepEqual(Object.keys(COURSES), ["course_QM1", "course_QM2"]);
  for (const [label, names] of Object.entries(COURSES)) {
    const found = [...front.matchAll(/<li data-name="([^"]+)"[^>]* data-labels="([^"]*)"/g)].filter(([, , its]) => its.split(" ").includes(label.toLowerCase())).map(([, name]) => name);
    assert.deepEqual(found.sort(), [...names].sort(), label);
  }
  const words = front.replace(/<(script|style)\b[\s\S]*?<\/\1>/g, "").replace(/ data-labels="[^"]*"/g, "");
  assert.doesNotMatch(words, /course_|\bQM ?[12]\b/i);
});

test("the shared parts of the pages are those of the commit that they were taken from", () => assert.deepEqual(changed(), []));

test("a link to a lab opens it as it was, and gives way once something is changed", async () => {
  let link = null, its = null;
  addEventListener("lab-ready", ({ detail }) => (its = detail) && (link = detail.link));
  parse(page(find("double-slit")));
  Object.assign(location, { pathname: "/lab/double-slit/", search: "?separation=8&time=0.4&seed=7&theme=light&nothing=here" });
  const view = place(find("double-slit"), document.querySelector(".demo"));
  settle([document.querySelector(".demo")]);
  await run(20, () => view.seed !== null);
  assert.equal(view.params.separation, 8);
  assert.equal(view.seed, 7);
  assert.match(link(), /^separation=8&.*seed=7/);
  await run(20, () => its.drawn() > 0);
  assert.ok(its.drawn() > 0, "the bar that shows while it loads can go");
  const lab = document.querySelector(".demo"), had = its.drawn();
  lab.hidden = true;
  view.set({ separation: 7 });
  await run(6);
  assert.deepEqual([view.shown.params?.separation ?? view.params.separation, its.drawn()], [7, had], "nothing is drawn where nothing shows, whatever was worked out");
  lab.hidden = false;
  view.set({ separation: 8 });
  settle([lab]);
  await run(20, () => its.drawn() > had);
  assert.ok(its.drawn() > had);
  assert.equal(its.how(), "js", "and the test of all labs says what worked it out");
  view.play();
  const { t } = view;
  assert.ok(its.playing());
  view.t = view.end;
  assert.ok(!its.playing(), "at its end it rests before it starts over");
  view.t = t;
  view.set({ separation: 5 });
  settle([document.querySelector(".demo")]);
  await run(20, () => !location.search);
  assert.equal(location.search, "", "or a reload would bring back what the link had");
  // Where a link can't be copied, the bar puts it in the address, and that one gives way as well.
  location.search = `?${link()}`;
  dispatchEvent(new CustomEvent("lab-linked"));
  view.set({ separation: 6 });
  settle([document.querySelector(".demo")]);
  await run(20, () => !location.search);
  assert.equal(location.search, "");
  view.destroy();
});

test("a kind is one of those there are, educational by itself, and never the old address of a demo", () => {
  assert.equal(bare().kind, "educational");
  assert.throws(() => bare({ kind: "utility" }), /its kind can be educational, games, research, utilities, not "utility"/);
  assert.throws(() => bare({ kind: "toString" }), TypeError);
  for (const kind of Object.keys(KINDS)) {
    assert.ok(!NAMES.includes(kind), `#${kind} would lead to a demo`);
    assert.equal(sent(grid(), `#${kind}`), null);
  }
});

test("a research lab names its model, and says what checks it and where it stops, and no other lab passes for one", () => {
  const research = demos.filter((d) => d.kind === "research");
  assert.deepEqual(research.map((d) => d.name), ["quantum-fluid", "scars"]);
  for (const demo of research) {
    for (const title of ["Checks", "Where it stops being right"]) assert.ok(demo.notes.some(([it]) => it === title), `${demo.name}: ${title}`);
    assert.ok(explanation(demo).includes(`<p>${written(demo.model)}</p>`));
  }
  assert.deepEqual([...grid().matchAll(/<p class="model">/g)].length, research.length);
  assert.throws(() => bare({ kind: "research" }), /`model`/);
  assert.throws(() => bare({ model: "A guess." }), /`model`/);
});

test("where the site has its documentation, every lab's page leads to its part of it, or says that it is only the closest", () => {
  for (const demo of demos) {
    const html = page(demo, "../", "../../docs/");
    const [, more] = /<section class="read-more"(.*?)<\/section>/s.exec(html);
    const links = [...more.matchAll(/href="(.*?)"/g)].map((m) => m[1]);
    const { to, near } = guideOf(demo.name);
    assert.deepEqual(links.slice(0, 2), ["explained/", `../../docs/${to}`]);
    assert.ok(links.includes(`../../docs/settings/#${demo.name}`));
    assert.equal(/is the closest part/.test(more), near);
    assert.ok(html.includes('<a class="read" href="explained/"') && explanation(demo, "../../", "../../../docs/").includes(`<a class="read" href="../../../docs/${to}"`), "the bar leads to what explains it, and from there to the documentation");
    assert.doesNotMatch(page(demo) + explanation(demo), /<dt>(Documentation|Use it)<\/dt>|class="read" href="[^"]*docs/, "and without documentation there is no link to it");
  }
});

test("what Lean has proved about a lab is linked from its page, at a theorem that is there, and nothing is promised where there is none", () => {
  assert.deepEqual(Object.keys(proofs).filter((name) => !demos.some((d) => d.name === name)), []);
  for (const demo of demos) {
    const { lean } = reading(demo, "../../docs/");
    assert.equal(lean.length, proofs[demo.name]?.length ?? 0, demo.name);
    for (const { to } of lean) assert.match(to, /^https:\/\/github\.com\/TonyXTYan\/QMKit\/blob\/main\/lean\/QMKitChecks\/\w+\.lean#L\d+$/);
    const html = page(demo, "../", "../../docs/");
    assert.doesNotMatch(/<div class="head labbar">.*?<\/div>/s.exec(html)[0], /\bLean\b/, "it is told once, under the lab");
    assert.equal(html.includes('<dt>Supported by Lean</dt>') && html.includes('href="../../docs/proofs/"'), lean.length > 0, demo.name);
  }
});

test("every lab has a page that explains it, with each of its notes once, what it leaves out and every setting", () => {
  for (const demo of demos) {
    assert.ok(bounded(demo), `${demo.name}: give it \`leavesOut\`, or a note on where it stops`);
    const made = explanation(demo, "../../", "../../../docs/"), main = /<main[^]*<\/main>/.exec(made)[0];
    assert.equal(made.split("<h1").length, 2);
    const heads = [...main.matchAll(/<h3>(.*?)<\/h3>/g)].map(([, it]) => it).filter((it) => it !== "Under Advanced");
    assert.deepEqual([...heads].sort(), demo.notes.map(([title]) => written(title)).sort(), demo.name);
    assert.equal(main.split("<dt>").length - 1, settings(demo, defaults(demo)).length + [.../<section class="read-more"[^]*/.exec(main)[0].matchAll(/<dt>/g)].length, demo.name);
    assert.doesNotMatch(main.replace(/<[^>]+>/g, " "), /undefined|NaN|\[object|\$|Symbol\(/, demo.name);
    assert.ok(main.includes('<a class="go" href="../">') && !/<script type="module"/.test(made), "it runs nothing and leads back");
  }
});

test("every lab's page says how to cite it, with the commit that it was built from", () => {
  const made = version(join(dirname(fileURLToPath(import.meta.url)), "../.."));
  assert.match(made.commit, /^[0-9a-f]{40}$/);
  for (const demo of demos) assert.ok(page(demo).includes(`QMKit, version ${made.commit.slice(0, 7)} of `) && page(demo).includes(`<a href="https://github.com/TonyXTYan/QMKit/tree/${made.commit}">`), demo.name);
});

test("every demo has a line and a recorded thumbnail", () => {
  assert.deepEqual(demos.filter((d) => !d.line).map((d) => d.name), [], "give these a line");
  assert.deepEqual(demos.filter((d) => !recorded(d)).map((d) => d.name), [], "run node tools/thumbs.mjs for these");
});

test("the thumbnails are on the branch assets-only, and none is in the source", () => {
  const root = join(dirname(fileURLToPath(import.meta.url)), "../..");
  assert.match(readFileSync(join(root, "assets-only.lock"), "utf8"), /^[0-9a-f]{40}\n$/);
  assert.equal(execFileSync("git", ["-C", root, "ls-files", ...FOLDERS], { encoding: "utf8" }), "", "docs/demos.md says where a new one goes");
});

test("a picture plays only while it is on screen, not for someone who asked for less motion, and the button changes that", () => {
  const play = (reduce) => {
    const videos = ["a", "b"].map((name) => {
      const on = {};
      const it = { name, paused: true, shown: false, classList: { add: () => (it.shown = true) }, addEventListener: (what, f) => (on[what] = f), pause: () => (it.paused = true) };
      it.play = () => (it.paused = false, on.playing(), Promise.resolve());
      return it;
    });
    let [press, see, change] = [];
    const button = { addEventListener: (what, f) => (press = f) };
    const dataset = { motion: reduce ? "less" : "usual" }; // as the first script of the page has found out
    const script = grid().split("<script>").at(-1).split("</script>")[0];
    vm.runInNewContext(script, {
      document: { documentElement: { dataset }, querySelector: () => button, querySelectorAll: () => videos },
      addEventListener: (what, f) => what === "physics-kits-motion" && (change = f),
      IntersectionObserver: class { constructor(f) { see = f; } observe() {} },
    });
    return { videos, button, calm: () => { dataset.motion = "less"; change(); }, press: () => press(), see: (i, isIntersecting) => see([{ target: videos[i], isIntersecting }]), playing: () => videos.filter((v) => !v.paused).map((v) => v.name).join("") };
  };
  const it = play(false);
  assert.equal(it.playing(), "", "nothing before it is seen");
  it.see(0, true);
  assert.equal(it.playing(), "a");
  assert.deepEqual(it.videos.map((v) => v.shown), [true, false]);
  it.press();
  assert.equal(it.playing(), "");
  assert.equal(it.button.textContent, "Play the pictures");
  it.see(1, true);
  assert.equal(it.playing(), "");
  it.press();
  assert.equal(it.playing(), "ab");
  it.see(0, false);
  assert.equal(it.playing(), "b");
  it.calm();
  assert.equal(it.playing(), "", "the system was told to move less since");
  assert.equal(it.button.textContent, "Play the pictures");
  const calm = play(true);
  calm.see(0, true);
  assert.equal(calm.playing(), "");
  assert.equal(calm.button.textContent, "Play the pictures");
  calm.press();
  assert.equal(calm.playing(), "a");
});

test("a demo that has neither a line nor a thumbnail still gets a card", () => {
  const it = { title: "X", words: [find("bell").words[0], "It starts here. And goes on."], notes: [] };
  assert.equal(lineOf(it), "It starts here.");
  assert.equal(recorded({ name: "nothing" }), false);
});

/** Where the scripts of a page send an address with this after it, or null. */
const sent = (html, hash, search = "") => {
  let to = null;
  const script = /<head>[\s\S]*?<script>([\s\S]*?)<\/script>/.exec(html)[1];
  vm.runInNewContext(script, { location: { hash, search, replace: (it) => (to = it) } });
  return to;
};
test("old addresses lead to the new pages, from the old folder and on the grid itself", () => {
  for (const name of NAMES) {
    assert.equal(sent(forward("../lab/"), `#${name}`), `../lab/${name}/`);
    assert.equal(sent(forward("../", "../lab/"), `#${name}`), `../lab/${name}/`, "from demos/ to a front page above");
    assert.equal(sent(forward("../", ""), `#${name}`), `${name}/`, "and from lab/");
    assert.equal(sent(grid({ at: "lab/" }), `#${name}`), `lab/${name}/`);
    assert.equal(sent(grid(), `#${name}`), `${name}/`);
  }
  for (const hash of ["", "#games", "#nowhere", "#//elsewhere.example"]) {
    assert.equal(sent(forward("../", "../lab/"), hash), `../${hash}`, "a part of the grid stays in the address, and nothing leads off the site");
    assert.equal(sent(grid(), hash), null);
    assert.equal(sent(forward("../", "../lab/"), hash, "?filter=game"), `../?filter=game${hash}`, "and so does what was chosen in it");
  }
});

test("without a front page, the grid stands beside its demos", { skip: process.platform === "win32" }, () => {
  const site = mkdtempSync(join(tmpdir(), "qmkit-gallery-"));
  try {
    execFileSync("bash", [join(root, "tools/build_gallery.sh"), join(site, "lab"), join(site, "demos")], { stdio: "ignore" });
    const read = (file) => readFileSync(join(site, file), "utf8");
    assert.equal(read("lab/index.html").replace(/\?v=\w{10}/g, ""), grid());
    assert.ok(!existsSync(join(site, "index.html")));
    assert.match(read("lab/bell/index.html"), /<a class="all" href="\.\.\/"[ >]/);
    assert.equal(sent(read("demos/index.html"), "#bell"), "../lab/bell/");
    assert.equal(sent(read("demos/index.html"), ""), "../lab/");
  } finally {
    rmSync(site, { recursive: true });
  }
});

test("a link to another page of the site stands at the top and at the bottom", () => {
  const html = grid({ links: [["docs/", "Documentation"]] });
  assert.match(html, /<a class="link" href="docs\/">Documentation<\/a><\/nav>/);
  assert.match(html, /<footer class="kits">[\s\S]*<a href="docs\/">Documentation<\/a>/);
});

test("the film leads to its live version, at the moment that it is at, and that page leads back", () => {
  const links = (html) => [.../<figure[\s\S]*?<\/figure>|<div id="intro"[\s\S]*?<\/div>/.exec(html)[0].matchAll(/<a href="([^"]*)"( data-at)?[^>]*>([^<]*)<\/a>/g)].map((it) => [it[1], Boolean(it[2]), it[3]]);
  const source = ["https://github.com/TonyXTYan/QMKit/tree/main/examples/texcast/revolutions", false, "What it shows"];
  assert.deepEqual(links(grid({ at: "lab/", links: LINKS, xr: XR })), [["revolutions/", true, "Play with it"], source]);
  assert.deepEqual(links(grid()), [source], "the grid by itself has no such page beside it");
  media();
  const deck = readFileSync(join(root, "films/quantum-revolutions.html"), "utf8");
  const html = filmPage(deck, "../lab/thumbs");
  assert.match(html, /<link rel="home" href="\.\.\/" title="QMKit">/);
  assert.match(html, /<title>[^<]*QMKit<\/title>/);
  assert.ok(html.includes("&quot;../lab/thumbs/quantum-revolutions.mp4&quot;") && existsSync(join(root, "demos/thumbs/quantum-revolutions.mp4")), "a slow computer finds the video");
  assert.ok(!/<(?:script|link)[^>]*(?:src|href)="https?:/.test(html), "it asks no other site for anything");
  assert.throws(() => filmPage("<title>Another</title>", ""), /once/);
});

const MARK = /\?v=\w{10}$/;

test("a page asks for its styles and scripts by an address that changes when any of them does", () => {
  const folder = mkdtempSync(join(tmpdir(), "qmkit-fresh-"));
  try {
    const at = (file) => join(folder, "site", file);
    const built = (colour) => {
      mkdirSync(at("kit"), { recursive: true });
      writeFileSync(at("style.css"), `a { color: ${colour}; }`);
      writeFileSync(at("main.js"), 'import { a } from "./kit/a.js";\nimport "other";\nnew Worker(new URL("./worker.js", import.meta.url));\n');
      writeFileSync(at("kit/a.js"), 'export { b } from "../b.js";\n');
      writeFileSync(at("index.html"), '<link rel="stylesheet" href="https://example.org/a.css"><link rel="stylesheet" href="style.css"><script src="main.js"></script><a href="main.js">main.js</a>');
      writeFileSync(join(folder, "index.html"), '<link rel="stylesheet" href="site/style.css">');
      return fresh(join(folder, "site"), [join(folder, "index.html")]);
    };
    const red = built("red");
    assert.match(red, MARK);
    const read = (file) => readFileSync(join(folder, file), "utf8");
    assert.equal(read("index.html"), `<link rel="stylesheet" href="site/style.css${red}">`);
    assert.equal(read("site/index.html"), `<link rel="stylesheet" href="https://example.org/a.css"><link rel="stylesheet" href="style.css${red}"><script src="main.js${red}"></script><a href="main.js">main.js</a>`);
    assert.equal(read("site/main.js"), `import { a } from "./kit/a.js${red}";\nimport "other";\nnew Worker(new URL("./worker.js${red}", import.meta.url));\n`);
    assert.equal(read("site/kit/a.js"), `export { b } from "../b.js${red}";\n`);
    assert.equal(built("red"), red, "nothing changed, so a browser keeps what it has");
    assert.notEqual(built("blue"), red);
  } finally {
    rmSync(folder, { recursive: true });
  }
});

test("a page names every script it will need, and none that waits to be asked for", () => {
  const folder = mkdtempSync(join(tmpdir(), "qmkit-ahead-"));
  try {
    mkdirSync(join(folder, "kit"));
    mkdirSync(join(folder, "bell"));
    writeFileSync(join(folder, "main.js"), 'import {\n  a,\n} from "./kit/a.js";\nexport const later = () => import("./later.js");\n');
    writeFileSync(join(folder, "kit/a.js"), 'import * as b from "../b.js";\nexport { c } from "./a.js";\n// import "./no.js"\n');
    writeFileSync(join(folder, "b.js"), "");
    writeFileSync(join(folder, "own.js"), 'import "./b.js";\n');
    const html = '<head></head><script type="module" src="../main.js"></script>';
    assert.deepEqual([...ahead(html, join(folder, "bell"), ["../own.js"]).matchAll(/<link rel="modulepreload" href="(.*?)">/g)].map((m) => m[1]),
      ["../main.js", "../kit/a.js", "../b.js", "../own.js"]);
    assert.throws(() => ahead(html, join(folder, "bell"), ["../gone.js"]), /gone\.js/);
  } finally {
    rmSync(folder, { recursive: true });
  }
});

test("published comment removal preserves the programme and its literal text", () => {
  const licence = readFileSync(join(root, "LICENSE"), "utf8").trimEnd().split("\n").map(line => `// ${line}`.trimEnd()).join("\n");
  const before = licence + "\n" + [
    "/*! other notice */",
    "// discard this comment",
    'const url = "https://a/b/*c*/";',
    'const re = /https?:\\/\\/[^/]+/;',
    'const shader = `// keep shader comments\nvoid main() { /* keep this */ } ${1 /* discard inside expression */ + 2}`;',
    "function a() { return /* newline\n */ 42; }",
    "const b = typeof/* separating tokens */ a;",
    "const c = 4 / /* divide, not a regex */ 2;",
  ].join("\n");
  const after = stripComments(before);
  assert.ok(after.startsWith(licence + "\n/*! other notice */"));
  assert.ok(!after.includes("discard"));
  const parsed = source => {
    const tokens = [];
    const tree = parseJS(source, { ecmaVersion: "latest", sourceType: "module", onToken: tokens });
    return { tree: JSON.stringify(tree, (key, value) => key === "start" || key === "end" ? undefined : value),
      tokens: tokens.map(({ start, end }) => source.slice(start, end)) };
  };
  assert.deepEqual(parsed(after), parsed(before));
});

test("tools/build_site.sh writes every file that the pages and scripts need", { skip: process.platform === "win32" }, () => {
  const site = mkdtempSync(join(tmpdir(), "qmkit-site-"));
  try {
    execFileSync("bash", [join(root, "tools/build_site.sh"), site], { stdio: "ignore" });
    const files = readdirSync(site, { recursive: true });
    assert.equal(files.filter((f) => f.endsWith("index.html") && !f.startsWith("docs/")).length, 2 * CARDS.length + 3 * demos.length + XR.scenes.length + 5); // each demo has a page that explains it and one for a frame too, and all but the frame go on from their old addresses; the grid, the two old addresses of it, lab/ and the live film
    assert.ok(files.includes("docs/index.html"), "the documentation, which tests/docs looks into");
    for (const file of files.filter((f) => f.endsWith(".js"))) {
      for (const [, needed] of readFileSync(join(site, file), "utf8").matchAll(/^(?:import|export|}) ?(?:.*?from )?"(.*?)"/gm)) {
        assert.ok(existsSync(join(site, dirname(file), needed.replace(MARK, ""))), `${file} needs ${needed}`);
      }
    }
    for (const file of files.filter((f) => f.endsWith(".html"))) {
      for (const [, needed] of readFileSync(join(site, file), "utf8").matchAll(/ (?:src|href|srcset)="(?!https:|data:|#)([^"#]*)(?:#[^"]*)?"/g)) {
        const path = needed.replace(/\?.*/, "");
        assert.ok(existsSync(join(site, dirname(file), path, path.endsWith("/") ? "index.html" : "")), `${file} needs ${needed}`);
      }
    }
    // Every style and script is asked for with a mark, and the same one all over the demos: two marks would be two copies of a module.
    const asked = (under) => files.filter((f) => /\.(js|html)$/.test(f) && under(f)).flatMap((f) =>
      [...readFileSync(join(site, f), "utf8").matchAll(f.endsWith(".js") ? /"\.\.?\/[\w./-]+\.js(.*?)"/g : /<(?:link|script)\b[^>]*? (?:href|src)="(?!https:)[^"?]+\.(?:css|js)(.*?)"/g)].map((m) => m[1]));
    // The documentation and the WebXR scenes bring all that they load with them, each with a mark of its own.
    for (const under of [(f) => !/^(docs|xr)\//.test(f), (f) => f.startsWith("docs/"), (f) => f.startsWith("xr/")]) {
      const marks = new Set(asked(under));
      assert.equal(marks.size, 1);
      assert.match([...marks][0], MARK);
    }
    // A page loads its own demo and no other, and hears of all its scripts at once.
    for (const { name } of demos) {
      for (const under of ["lab", "embed"]) {
        const at = join(site, under, name);
        const ahead = [...readFileSync(join(at, "index.html"), "utf8").matchAll(/<link rel="modulepreload" href="([^"?]*)/g)].map((m) => join(at, m[1]));
        const own = ahead.map((file) => file.slice(join(site, "lab/").length));
        assert.ok(own.includes(`${name}.js`) && own.includes("qmkit.js"), `${under}/${name}`);
        assert.ok(!own.some((file) => /^(all|qmkit_wasm)\.js$|film|zip|mp4/.test(file)), `${under}/${name} loads what few visits need`);
        const sizes = ahead.reduce((sum, file) => sum + gzipSync(readFileSync(file)).length, 0) / 1024;
        const others = own.filter((file) => demos.some((d) => d.name !== name && file === `${d.name}.js`));
        assert.ok(others.length < 3, `${under}/${name} loads other labs: ${others}`);
        assert.ok(sizes < 320, `${under}/${name} loads ${sizes.toFixed(0)} KB of scripts`);
        if (name === "standard-model") assert.ok(sizes < 310, `${under}/${name} needs 10 KB of headroom`);
      }
    }
    // The licence goes with the site, and whole with each script that is made to be copied by itself.
    const licence = readFileSync(join(root, "LICENSE"), "utf8");
    assert.equal(readFileSync(join(site, "lab/LICENSE"), "utf8"), licence);
    // What is compiled into the WebAssembly has notices of its own, one for every crate that the lock file has for it.
    const crates = [...readFileSync(join(root, "rust/Cargo.lock"), "utf8").matchAll(/name = "(.*?)"\nversion = ".*?"\nsource/g)].map((m) => m[1]).filter((name) => name !== "autocfg"); // which only helps to build
    for (const folder of ["lab", "xr/lab"]) {
      const theirs = readFileSync(join(site, folder, "THIRD-PARTY.txt"), "utf8");
      assert.ok(crates.length > 5 && crates.every((name) => theirs.includes(name)), `${crates}`);
    }
    // The two Python packages are built from folders of their own, and take the copy they find there.
    for (const folder of ["python", "rust/qmkit-py"]) assert.equal(readFileSync(join(root, folder, "LICENSE"), "utf8"), licence, folder);
    const notice = licence.trimEnd().split("\n").map((line) => `// ${line}`.trimEnd()).join("\n");
    for (const file of [join(site, "lab/qmkit.js"), join(root, "js/qmkit.js"), join(root, "rust/qmkit-wasm/js/qmkit_wasm.js"), join(root, "dist/qmkit.js"), join(root, "dist/qmkit-demos.js")]) {
      assert.equal(readFileSync(file, "utf8").split(notice).length, 2, `${file} has the licence once`);
    }
    // The grid is the front page, its addresses all lead under lab/, and every demo leads back to it.
    const read = (file) => readFileSync(join(site, file), "utf8");
    assert.deepEqual([...read("index.html").matchAll(/<a class="card" href="(.*?)"/g)].map((m) => m[1]).sort(),
      [...CARDS.map((name) => `lab/${name}/`), ...XR.scenes.map(({ name }) => `xr/${name}/`)].sort());
    assert.match(read("lab/bell/index.html"), /<a href="\.\.\/\.\.\/docs\/settings\/#bell">/);
    assert.match(read("docs/settings/index.html"), /id="bell"/);
    assert.doesNotMatch(read("embed/bell/index.html"), /https?:/, "a frame asks nothing of any other site");
    for (const name of ["bell", "gpu"]) assert.match(read(`lab/${name}/index.html`), /<a class="all" href="\.\.\/\.\.\/"[ >]/);
    // A page that is no lab has the bar of a lab without its tools, and the labs that go with it at the bottom.
    for (const [file, back, beside] of [["lab/gpu", "../../", ["../quantum-fluid/", "../tunnelling/"]], ["xr/bell", "../../#webxr", ["../../lab/bell/", "../../lab/epr/"]]]) {
      const text = read(`${file}/index.html`);
      assert.ok(text.includes(`<a class="all" href="${back}"`) && !/class="t(abs|ool)\b/.test(text), file);
      assert.deepEqual([...text.matchAll(/<a class="card" href="(.*?)"/g)].map((m) => m[1]), beside);
      for (const to of beside) assert.ok(files.includes(join(file, to, "index.html")), to);
      assert.ok(text.includes('<footer class="kits">'));
    }
    assert.equal(sent(read("lab/index.html"), ""), "../");
    assert.equal(sent(read("demos/index.html"), "#bell"), "../lab/bell/");
    for (const [to] of LINKS) assert.ok(read("index.html").includes(`<a class="link" href="${to}">`));
    const { previews } = JSON.parse(readFileSync(join(site, "previews.json"), "utf8"));
    for (const { path } of previews) assert.ok(existsSync(join(site, path, "index.html")), path);
  } finally {
    rmSync(site, { recursive: true });
  }
});

test("tools/add_preview.mjs puts another branch beside the site and leaves the site as it was", { skip: process.platform === "win32" }, () => {
  const site = mkdtempSync(join(tmpdir(), "qmkit-preview-"));
  try {
    execFileSync("bash", [join(root, "tools/build_site.sh"), site], { stdio: "ignore" });
    const list = () => readdirSync(site, { recursive: true }).filter((f) => /\.(html|js|css)$/.test(f) && !f.startsWith("claude-dev"));
    const was = new Map(list().map((f) => [f, readFileSync(join(site, f), "utf8")]));
    execFileSync("node", [join(root, "tools/add_preview.mjs"), site, root, "claude/dev"], { stdio: "ignore" });
    assert.deepEqual(new Map(list().map((f) => [f, readFileSync(join(site, f), "utf8")])), was);
    const made = readdirSync(join(site, "claude-dev"), { recursive: true });
    assert.ok(!made.includes("previews.json"));
    for (const file of made.filter((f) => f.endsWith(".html"))) assert.match(readFileSync(join(site, "claude-dev", file), "utf8"), /<meta name="robots" content="noindex">/);
    assert.deepEqual(JSON.parse(readFileSync(join(site, "previews.json"), "utf8")).previews.map((p) => p.path), ["./", "claude-dev/"]);
  } finally {
    rmSync(site, { recursive: true });
  }
});

test("the universe page shows a model validity warning rather than zero rotation at invalid galaxy radii", async () => {
  const name = "universe";
  show(name, ".numbers");
  await run(3);
  button(name, "Galaxy").click();
  await run(3);
  const choose = (key, value) => {
    const pick = slider(name, key);
    change(name, key, pick.tag === "select" ? find(name).params[key].options.findIndex(([v]) => v === value) : value);
  };
  choose("galaxy", "ngc2841");
  choose("gravity", "massive");
  choose("dark", "none");
  const advanced = section(name).querySelector("details.advanced");
  advanced.open = true;
  advanced.fire("toggle");
  change(name, "range", 0); // logarithmic slider: its left endpoint is 10 kpc
  change(name, "stars", 0.1);
  await run(3);
  assert.equal(figure(name), "Unavailable");
  assert.equal(beside(name), "no valid circular-speed fit");
  assert.equal(row(name, "No circular speed (model gaps)"), "6 plotted, 2 measured radii");
  assert.equal(row(name, "Outermost speed here"), "27 km/s");
  assert.match(paragraphs(name), /no inward circular orbit/);
  choose("gravity", "einstein");
  await run(3);
  assert.match(figure(name), /km\/s/);
});
