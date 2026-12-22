// The gallery's page, run without a browser: a bare stand-in for the DOM, no WebGL 2 and no workers, so the page falls back on
// its plain pictures and its own thread. It checks what the page does, not how it looks.
//
//     node tests/js/gallery.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { execFile, execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

const root = fileURLToPath(new URL("../..", import.meta.url));

// --- just enough of a page ------------------------------------------------------------------------------------------------
class Element {
  constructor(tag, attributes = {}) {
    Object.assign(this, { tag, attributes, children: [], parent: null, style: {}, listeners: {}, textContent: "" });
    this.id = attributes.id ?? "";
    this.hidden = "hidden" in attributes;
    this.checked = "checked" in attributes;
    this.value = attributes.value ?? "";
    this.dataset = Object.fromEntries(Object.entries(attributes).filter(([k]) => k.startsWith("data-")).map(([k, v]) => [k.slice(5), v]));
    this.classes = new Set((attributes.class ?? "").split(" "));
    this.classList = { add: (c) => this.classes.add(c), toggle: (c, on) => this.classes[on ? "add" : "delete"](c) };
  }
  get showing() {
    for (let e = this; e; e = e.parent) if (e.hidden) return false;
    return true;
  }
  get clientWidth() { return this.showing ? 300 : 0; }
  get clientHeight() { return this.showing ? 200 : 0; }
  get offsetWidth() { return this.clientWidth; }
  get offsetHeight() { return this.clientHeight; }
  get offsetLeft() { return 300 * this.parent.children.indexOf(this); }
  get parentElement() { return this.parent; }
  get previousElementSibling() { return this.parent.children[this.parent.children.indexOf(this) - 1]; }
  focus() { document.activeElement = this; }
  querySelectorAll(tag) { return elements.filter((e) => e.tag === tag && e.within(this)); }
  get type() { return this.attributes.type; }
  get name() { return this.attributes.name; }
  setPointerCapture() {}
  setAttribute(k, v) { this.attributes[k] = v; }
  removeAttribute(k) { delete this.attributes[k]; }
  addEventListener(type, f) { (this.listeners[type] ??= []).push(f); }
  /** Tells this element's listeners and then its parents', as a browser does. */
  fire(type, more = {}) {
    const event = { type, target: this, preventDefault() { this.stopped = true; }, ...more };
    for (let e = this; e; e = e.parent) for (const f of e.listeners[type] ?? []) f(event);
    return event;
  }
  click() { if (!this.fire("click").stopped && this.tag === "a") go(this.attributes.href); }
  replaceChildren(...all) { this.children = all; }
  closest(what) {
    for (let e = this; e; e = e.parent) if (what[0] === "." ? e.classes.has(what.slice(1)) : e.tag === what) return e;
    return null;
  }
  within(other) {
    for (let e = this; e; e = e.parent) if (e === other) return true;
    return false;
  }
  getContext(kind) {
    if (kind !== "2d") return null;
    return (this.context ??= new Context(this));
  }
}
/** Notes what is drawn and draws nothing. */
class Context {
  constructor(canvas) {
    Object.assign(this, { canvas, rects: 0, images: [], put: null, words: [] });
    for (const f of ["setTransform", "transform", "save", "restore", "beginPath", "closePath", "moveTo", "lineTo", "arc", "fill", "stroke", "clearRect", "setLineDash"]) this[f] = () => {};
    for (const f of ["createLinearGradient", "createRadialGradient"]) this[f] = () => ({ addColorStop() {} });
  }
  fillRect() { this.rects++; }
  fillText(text) { this.words.push(text); }
  drawImage(image) { this.images.push(image); }
  createImageData(width, height) { return { width, height, data: new Uint8ClampedArray(4 * width * height) }; }
  putImageData(image) { this.put = image; }
}
function parse(html) {
  const all = [];
  let at = new Element("#document");
  for (const [, close, tag, rest, text] of html.matchAll(/<(\/?)([a-z]\w*)((?:\s+[\w-]+(?:="[^"]*")?)*)\s*>([^<]*)/g)) {
    if (close) {
      at = at.parent;
      continue;
    }
    const e = new Element(tag, Object.fromEntries([...rest.matchAll(/([\w-]+)(?:="([^"]*)")?/g)].map(([, k, v]) => [k, v ?? ""])));
    e.parent = at;
    e.textContent = text.trim();
    at.children.push(e);
    all.push(e);
    if (!["meta", "link", "input"].includes(tag)) at = e;
  }
  assert.equal(at.tag, "#document", "every tag in the page is closed");
  return all;
}

const elements = parse(readFileSync(join(root, "demos/index.html"), "utf8"));
const $ = (id) => elements.find((e) => e.id === id) ?? null;
let clock = 0;
let frames = new Map();
const observers = [];
const sizes = [];
const heard = {};
const past = []; // what Back goes to
const set = (name, value) => Object.defineProperty(globalThis, name, { value, configurable: true, writable: true });
set("document", {
  getElementById: $,
  createElement: (tag) => new Element(tag),
  querySelectorAll: (s) => elements.filter((e) => (s === "[data-for]" ? "for" in e.dataset : e.tag === "input" && e.closest(".controls"))),
  querySelector: (s) => elements.find((e) => (s === '[role="tablist"]' ? e.attributes.role === "tablist" : e.name === /name="(.*?)"/.exec(s)[1] && e.checked)),
});
set("performance", { now: () => clock });
set("devicePixelRatio", 1);
set("matchMedia", () => ({ matches: false, addEventListener() {} }));
set("sessionStorage", { getItem: () => null, setItem() {} });
set("addEventListener", (type, f) => (heard[type] ??= []).push(f));
set("location", { hash: process.env.QMKIT_OPEN_AT ?? "", replace(hash) { go(hash, false); } });
set("scrollY", 0);
set("scrollTo", (x, y) => (globalThis.scrollY = y));
set("Worker", undefined);
set("ResizeObserver", class {
  constructor(tell) { this.tell = tell; }
  observe(element) { sizes.push({ element, tell: this.tell, width: 0 }); }
});
set("IntersectionObserver", class {
  constructor(tell) { this.tell = tell; }
  observe(element) { observers.push(this.entry = { element, tell: this.tell }); }
  disconnect() { observers.splice(observers.indexOf(this.entry), 1); }
});
let next = 1;
set("requestAnimationFrame", (f) => (frames.set(next, f), next++));
set("cancelAnimationFrame", (id) => frames.delete(id));

/** Follows a link to a part of the page. */
function go(hash, keep = true) {
  if (hash === location.hash) return;
  if (keep) past.push(location.hash);
  location.hash = hash;
  for (const f of heard.hashchange) f();
}
/** What a browser tells the page after its layout changed: which demos show any of these elements, and which boxes changed size. */
const settle = (seen) => {
  for (const o of observers) o.tell([{ isIntersecting: o.element.showing && seen.some((e) => e.within(o.element) || o.element.within(e)) }]);
  for (const s of sizes) {
    if (s.width === s.element.clientWidth) continue;
    s.width = s.element.clientWidth;
    s.tell();
  }
};
/** Opens the tab that holds these elements, and scrolls so that only they show. */
const showOnly = (...ids) => {
  if (ids.length) go(`#${$(ids[0]).closest(".demo").id.slice("demo-".length)}`);
  settle(ids.map($));
};
const NAMES = ["tunnelling", "double-slit", "aharonov-bohm", "carpet", "cat", "hydrogen", "bloch", "bell", "eraser", "ghost"];
const opened = () => NAMES.filter((name) => !$(`demo-${name}`).hidden);
const run = async (n, until = () => false) => {
  for (let i = 0; i < n && !until(); i++) {
    clock += 100;
    const due = [...frames.values()];
    frames = new Map();
    for (const f of due) f(clock);
    await new Promise((done) => setTimeout(done, 2)); // the simulation answers on a timer
  }
};
const number = (id) => Number($(id).textContent.replace(/[,%]/g, ""));

await import("../../demos/main.js");

// Started again by the test below, at one address: say what the page looks like and stop.
if ("QMKIT_OPEN_AT" in process.env) {
  settle(elements.filter((e) => e.classes.has("demo")));
  await run(3);
  const drawn = elements.filter((e) => e.tag === "canvas" && e.closest(".demo")?.hidden === false && e.context).length;
  console.log(JSON.stringify({ opened: opened(), built: observers.map((o) => o.element.id), running: frames.size, drawn: drawn > 0 }));
  process.exit(0);
}

// --- what it should do ------------------------------------------------------------------------------------------------------
test("the page opens on the first demo and builds no other", async () => {
  assert.deepEqual(opened(), ["tunnelling"]);
  assert.equal(observers.length, 1);
  assert.equal(document.title, "Tunnelling · QMKit demos");
});

test("each address opened cold shows and runs its own demo and no other", async () => {
  const cold = async (hash) => {
    const { stdout } = await promisify(execFile)(process.execPath, [fileURLToPath(import.meta.url)], { env: { ...process.env, QMKIT_OPEN_AT: hash } });
    return JSON.parse(stdout);
  };
  const seen = await Promise.all([...NAMES.map((name) => `#${name}`), "", "#nowhere"].map(cold));
  [...NAMES, "tunnelling", "tunnelling"].forEach((name, i) => {
    assert.deepEqual(seen[i], { opened: [name], built: [`demo-${name}`], running: 1, drawn: true });
  });
});

test("dots build up while only the double slit's numbers are on screen", async () => {
  showOnly("s-hits");
  await run(3);
  assert.equal(number("s-hits"), 0);
  assert.equal(number("s-fired"), 1000);
  assert.equal($("s-flight").hidden, false, "no dots yet, and the page says why");
  await run(600, () => number("s-hits") > 50);
  assert.ok(number("s-hits") > 50, `${number("s-hits")} dots`);
  assert.equal($("s-flight").hidden, true);
});

test("without WebGL 2 the double slit still draws its wave, and one mark for each dot", async () => {
  showOnly("s-view");
  $("s-play").click(); // hold it still, so the count and the picture are of the same moment
  await run(3);
  const { images } = $("s-view").context;
  const [wave, dots] = images.slice(-2).map((canvas) => canvas.context);
  assert.ok(wave.put.data.some((v, i) => i % 4 < 3 && v > 60), "the wave is lit");
  assert.equal(dots.rects, number("s-hits"));
  assert.match($("s-notice").textContent, /WebGL 2/);
  assert.equal($("s-above").hidden, true);
  $("s-play").click();
});

test("clearing the screen clears the dots drawn on it", async () => {
  $("s-again").click();
  showOnly("s-view");
  await run(3);
  assert.equal(number("s-hits"), 0);
  assert.equal($("s-view").context.images.at(-1).context.rects, 0);
});

test("tunnelling runs from its numbers alone, and is drawn", async () => {
  showOnly("t-beyond");
  await run(400, () => number("t-beyond") > 5);
  assert.ok(number("t-beyond") > 5);
  assert.ok($("t-view").context.images.at(-1).context.put.data.some((v, i) => i % 4 < 3 && v > 60));
});

test("the carpet runs from its numbers alone, and is drawn", async () => {
  showOnly("c-back");
  await run(5);
  assert.ok(Number($("c-time").value) > 0);
  const map = $("c-view").context.images.at(-1);
  assert.ok(map.context.put.data.some((v, i) => i % 4 < 3 && v > 60));
  assert.equal($("c-notice").hidden, true, "it looks the same, so there is nothing to explain");
});

test("the carpet's clock never runs backwards, even when a frame is stamped before it was asked for", async () => {
  showOnly();
  const before = Number($("c-time").value);
  clock += 500;
  showOnly("c-back");
  clock -= 480;
  await run(1);
  assert.ok(Number($("c-time").value) >= before, `from ${before} to ${$("c-time").value}`);
});

test("the coil's page shows the shift it computes", async () => {
  showOnly("f-hits");
  assert.equal($("f-expected").textContent, "180°");
  await run(900, () => $("f-measured").textContent.endsWith("°"));
  assert.equal($("f-measured").textContent, "180°");
  assert.match($("f-inside").textContent, /less than/);
  assert.ok(number("f-hits") > 50);
});

test("the cat's interference fades and its map is drawn", async () => {
  showOnly("w-left");
  await run(2);
  const early = number("w-left");
  await run(120);
  assert.ok(early > 95 && number("w-left") < early - 10, `${early}% then ${number("w-left")}%`);
  assert.ok(number("w-energy") > 90);
  assert.ok($("w-view").context.images.at(-1).context.put.data.some((v, i) => i % 4 < 3 && v > 60));
  assert.equal($("w-above").hidden, true);
});

test("hydrogen says what its two states do", async () => {
  showOnly("h-view");
  await run(3);
  assert.equal($("h-light").textContent, "656 nm");
  assert.equal($("h-period").textContent, "2.19");
  assert.ok($("h-view").context.images.at(-1).context.put.data.some((v, i) => i % 4 < 3 && v > 60));
  const choose = (name, value) => {
    for (const e of elements) if (e.name === name) e.checked = e.value === value;
    for (const f of $("h-form").listeners.input) f({ target: $("h-share") });
  };
  choose("h-second", "none");
  await run(2);
  assert.equal($("h-period").textContent, "still");
  assert.equal($("h-mean").textContent, "none");
  choose("h-second", "2,0,0");
  await run(2);
  assert.match($("h-story").textContent, /same energy/);
  assert.equal($("h-mean").textContent, "none, it stays 3.00 a₀ off centre"); // ⟨2s|z|2p₀⟩ = −3 a₀
  choose("h-second", "3,2,0");
});

test("the qubit runs its sequences, and turns only while a hand is on the button", async () => {
  const mode = (value) => {
    for (const e of elements) if (e.name === "b-mode") e.checked = e.value === value;
    for (const f of $("b-form").listeners.input) f({ target: { id: "", name: "b-mode" } });
  };
  showOnly("b-p1");
  await run(8);
  assert.ok(number("b-p1") > 5);
  mode("ramsey");
  await run(3);
  assert.equal($("b-wait").disabled, false);
  mode("hand");
  assert.equal($("b-hands").hidden, false);
  await run(5);
  assert.equal(number("b-p1"), 0, "left alone, state 0 stays put");
  for (const f of $("b-drive-x").listeners.pointerdown) f({});
  await run(5);
  assert.ok(number("b-p1") > 5);
  for (const f of $("b-drive-x").listeners.pointerup) f({});
  await run(1);
  const held = number("b-p1");
  await run(5);
  assert.equal(number("b-p1"), held);
});

test("the Bell test counts pairs and gives S with its error", async () => {
  showOnly("p-s");
  await run(100);
  assert.ok(Math.abs(number("p-n") - 200) <= 3, `${number("p-n")} pairs in ten seconds at 20 a second`);
  const S = number("p-s");
  const error = Number($("p-error").textContent.slice(2));
  assert.ok(Math.abs(S - 2.83) < 5 * error && error > 0.15 && error < 0.25, `${S} ± ${error}`);
  assert.equal($("p-limit").textContent, "2.828");
  assert.ok($("p-view").context.words.some((w) => w.includes("2√2")));
});

/** Changes a control as a hand would. */
const change = (control, value) => {
  let target = $(control);
  if (target) target.value = String(value);
  else for (const e of elements.filter((e) => e.name === control)) if ((e.checked = e.value === value)) target = e;
  for (const f of target.closest("form").listeners.input) f({ target });
};

test("the eraser's sorted dots have fringes, and all of them together have none", async () => {
  showOnly("e-sorted");
  await run(100);
  assert.ok(Math.abs(number("e-n") - 2000) < 40, `${number("e-n")} pairs in ten seconds at 200 a second`);
  assert.ok(number("e-sorted") > 88);
  const [value, error] = $("e-all").textContent.replace("−", "-").split("±").map(parseFloat);
  assert.ok(Math.abs(value) < 4.5 * error && error < 5, $("e-all").textContent);
  assert.equal($("e-slit").textContent, "50.0%");
  change("e-turn", 0);
  await run(50);
  assert.equal($("e-slit").textContent, "100.0%");
  assert.ok(number("e-sorted") < 25 && number("e-n") > 900 && number("e-n") < 1100, "a new question starts a new count");
  assert.match($("e-story").textContent, /names the slit/);
});

test("dots whose partners wait stay while the question changes, and sort when the partners are measured", async () => {
  change("e-when", "later");
  assert.equal($("e-measure").hidden, false);
  await run(50);
  $("e-play").click();
  await run(1);
  const waiting = number("e-waiting");
  assert.ok(waiting > 900 && waiting === number("e-n"));
  assert.equal($("e-sorted").textContent, "–");
  change("e-turn", 45);
  change("e-phase", 90);
  await run(1);
  assert.equal(number("e-waiting"), waiting);
  $("e-measure").click();
  await run(1);
  assert.deepEqual([number("e-waiting"), number("e-n"), $("e-measure").disabled], [0, waiting, true]);
  assert.ok(number("e-sorted") > 85);
  change("e-coherence", 0);
  $("e-play").click();
  await run(50);
  $("e-measure").click();
  await run(1);
  assert.ok(number("e-sorted") < 25);
  assert.match($("e-story").textContent, /two copies/);
});

test("the ghost image is there with a click, and says what kind of light made it", async () => {
  showOnly("g-kept");
  await run(50);
  assert.ok(Math.abs(number("g-sent") - 5000) < 150 && number("g-kept") > 700 && number("g-kept") < 1300);
  assert.deepEqual([$("g-product").textContent, $("g-genuine").textContent], ["0.06", "100%"]);
  const lit = () => $("g-view").context.images.at(-1).context.put.data.filter((v, i) => i % 4 === 0 && v > 100).length;
  assert.ok(lit() > 100 && lit() < 700, `${lit()} bright pixels, the object's own number being about 310`);
  assert.match($("g-story").textContent, /shape/);
  change("g-source", "classical");
  change("g-plane", "momentum");
  await run(2);
  assert.deepEqual([$("g-blur").textContent, $("g-genuine").textContent, $("g-product").textContent], ["no image", "0%", "1.00"]);
  change("g-source", "thermal");
  change("g-show", "less");
  await run(2);
  assert.ok(number("g-genuine") > 0.5 && number("g-genuine") < 5 && number("g-product") > 1);
  assert.match($("g-key").textContent, /less those expected by chance/);
});

test("only the demo on screen runs", async () => {
  showOnly("p-s");
  await run(2);
  const was = ["w-time-o", "b-clock", "s-fired", "t-beyond"].map((id) => $(id).value + $(id).textContent);
  assert.equal(frames.size, 1);
  await run(5);
  assert.deepEqual(["w-time-o", "b-clock", "s-fired", "t-beyond"].map((id) => $(id).value + $(id).textContent), was);
});

test("each tab shows its own demo and notes, and Back goes to the one before", async () => {
  for (const name of NAMES) {
    $(`tab-${name}`).click();
    assert.equal(location.hash, `#${name}`);
    assert.deepEqual(opened(), [name]);
    assert.deepEqual(NAMES.filter((n) => $(`tab-${n}`).attributes["aria-selected"] === "true"), [name]);
    assert.deepEqual(NAMES.filter((n) => $(`tab-${n}`).tabIndex === 0), [name]);
    const notes = elements.filter((e) => e.dataset.for && !e.hidden);
    assert.ok(notes.length && notes.every((e) => e.dataset.for.split(" ").includes(name)));
  }
  go(past.pop(), false);
  assert.deepEqual(opened(), ["eraser"]);
  go("#nowhere");
  assert.deepEqual(opened(), ["tunnelling"], "an address that is no demo's opens the first");
  for (const e of elements.filter((e) => e.dataset.for)) for (const n of e.dataset.for.split(" ")) assert.ok(NAMES.includes(n), n);
});

test("the arrow keys move along the tabs, round the ends, and leave no steps for Back", async () => {
  $("tab-tunnelling").click();
  const steps = past.length;
  const press = (key, more) => document.activeElement.fire("keydown", { key, ...more });
  $("tab-tunnelling").focus();
  const visited = [["ArrowRight", "double-slit"], ["ArrowLeft", "tunnelling"], ["ArrowLeft", "ghost"], ["ArrowRight", "tunnelling"], ["End", "ghost"], ["Home", "tunnelling"]];
  for (const [key, name] of visited) {
    assert.ok(press(key).stopped);
    assert.deepEqual(opened(), [name]);
    assert.equal(document.activeElement, $(`tab-${name}`));
    assert.equal(location.hash, `#${name}`);
  }
  assert.ok(!press("ArrowLeft", { altKey: true }).stopped, "Alt and an arrow is the browser's own Back");
  assert.ok(!press("Tab").stopped);
  assert.equal(past.length, steps);
});

test("changing tabs far down a demo goes up to the top of the next, and not above the tabs", () => {
  scrollTo(0, 900);
  $("tab-cat").click();
  assert.equal(scrollY, 200);
  scrollTo(0, 50);
  $("tab-bell").click();
  assert.equal(scrollY, 50);
});

test("going round every tab again and again builds nothing twice, runs one demo at a time and frees the others' canvases", async () => {
  const made = [observers.length, sizes.length, heard.pointerup.length];
  assert.equal(made[0], NAMES.length);
  const canvases = elements.filter((e) => e.tag === "canvas" && e.closest(".demo"));
  for (let round = 0; round < 12; round++) {
    for (const name of NAMES) {
      $(`tab-${name}`).click();
      if (round % 2) await run(1); // a frame that was already due when the tab changed
      settle([$(`demo-${name}`)]);
      await run(2);
      assert.equal(frames.size, 1);
      for (const c of canvases) {
        if (c.within($(`demo-${name}`))) assert.ok(c.width > 1 && c.height > 1, `${c.id} in ${name}`);
        else assert.ok(c.width === undefined || c.width * c.height === 1, `${c.id} while ${name} is open: ${c.width} × ${c.height}`);
      }
    }
  }
  assert.deepEqual([observers.length, sizes.length, heard.pointerup.length], made);
});

test("a demo keeps its settings and its place while another tab is open", async () => {
  showOnly("w-view");
  $("w-play").click();
  $("w-time").value = "1.25";
  for (const f of $("w-time").listeners.input) f({ target: $("w-time") });
  await run(2);
  const was = [$("w-time-o").value, $("w-left").textContent];
  showOnly("h-view");
  await run(10);
  showOnly("w-view");
  await run(3);
  assert.deepEqual([$("w-time-o").value, $("w-left").textContent], was);
  assert.equal($("w-play").textContent, "Play");
  $("w-play").click();
  await run(3);
  assert.notEqual($("w-time-o").value, was[0]);
});

test("nothing runs while no demo is on screen", async () => {
  showOnly();
  assert.equal(frames.size, 0);
});

test("the scene from above fits its canvas and keeps its proportions, either way up", async () => {
  const { fromAbove } = await import("../../demos/plain.js");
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

test("tools/build_gallery.sh collects every file the page loads", { skip: process.platform === "win32" }, () => {
  const out = mkdtempSync(join(tmpdir(), "qmkit-gallery-"));
  try {
    execFileSync("bash", [join(root, "tools/build_gallery.sh"), out], { stdio: "ignore" });
    for (const file of readdirSync(out).filter((f) => f.endsWith(".js"))) {
      for (const [, needed] of readFileSync(join(out, file), "utf8").matchAll(/^(?:import|export|}) ?(?:.*?from )?"(.*?)"/gm)) {
        assert.ok(existsSync(join(out, needed)), `${file} needs ${needed}`);
      }
    }
  } finally {
    rmSync(out, { recursive: true });
  }
});
