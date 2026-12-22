// The gallery's page, run without a browser: a bare stand-in for the DOM, no WebGL 2 and no workers, so the page falls back on
// its plain pictures and its own thread. It checks what the page does, not how it looks.
//
//     node tests/js/gallery.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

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
    [this.clientWidth, this.clientHeight] = [300, 200];
  }
  get type() { return this.attributes.type; }
  get name() { return this.attributes.name; }
  setAttribute(k, v) { this.attributes[k] = v; }
  removeAttribute(k) { delete this.attributes[k]; }
  addEventListener(type, f) { (this.listeners[type] ??= []).push(f); }
  click() { for (const f of this.listeners.click ?? []) f({}); }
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
    Object.assign(this, { canvas, rects: 0, images: [], put: null });
    for (const f of ["setTransform", "transform", "save", "restore", "beginPath", "closePath", "moveTo", "lineTo", "arc", "fill", "stroke", "clearRect"]) this[f] = () => {};
  }
  fillRect() { this.rects++; }
  drawImage(image) { this.images.push(image); }
  createImageData(width, height) { return { width, height, data: new Uint8ClampedArray(4 * width * height) }; }
  putImageData(image) { this.put = image; }
}
function parse(html) {
  const all = [];
  let at = new Element("#document");
  for (const [, close, tag, rest] of html.matchAll(/<(\/?)([a-z]\w*)((?:\s+[\w-]+(?:="[^"]*")?)*)\s*>/g)) {
    if (close) {
      at = at.parent;
      continue;
    }
    const e = new Element(tag, Object.fromEntries([...rest.matchAll(/([\w-]+)(?:="([^"]*)")?/g)].map(([, k, v]) => [k, v ?? ""])));
    e.parent = at;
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
const set = (name, value) => Object.defineProperty(globalThis, name, { value, configurable: true, writable: true });
set("document", {
  getElementById: $,
  createElement: (tag) => new Element(tag),
  querySelectorAll: () => elements.filter((e) => e.tag === "input" && e.closest(".controls")),
  querySelector: (s) => elements.find((e) => e.name === /name="(.*?)"/.exec(s)[1] && e.checked),
});
set("performance", { now: () => clock });
set("devicePixelRatio", 1);
set("matchMedia", () => ({ matches: false, addEventListener() {} }));
set("sessionStorage", { getItem: () => null, setItem() {} });
set("addEventListener", () => {});
set("Worker", undefined);
set("ResizeObserver", class { observe() {} });
set("IntersectionObserver", class {
  constructor(tell) { this.tell = tell; }
  observe(element) { observers.push({ element, tell: this.tell }); }
});
let next = 1;
set("requestAnimationFrame", (f) => (frames.set(next, f), next++));
set("cancelAnimationFrame", (id) => frames.delete(id));

/** Scrolls so that only these elements show. An observer hears about its element if any part of it does. */
const showOnly = (...ids) => {
  const seen = ids.map($);
  for (const { element, tell } of observers) tell([{ isIntersecting: seen.some((e) => e.within(element) || element.within(e)) }]);
};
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

// --- what it should do ------------------------------------------------------------------------------------------------------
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
      for (const [, needed] of readFileSync(join(out, file), "utf8").matchAll(/^(?:import|export) .*?from "(.*?)"/gm)) {
        assert.ok(existsSync(join(out, needed)), `${file} needs ${needed}`);
      }
    }
  } finally {
    rmSync(out, { recursive: true });
  }
});
