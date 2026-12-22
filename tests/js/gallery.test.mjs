// The gallery's page, run without a browser: page.mjs stands in for the DOM, with no WebGL 2 and no workers, so the page falls back
// on its plain pictures and its own thread. It checks what the page does, not how it looks.
//
//     node tests/js/gallery.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { execFile, execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";
import { $, all, clock, frames, go, heard, observers, parse, past, run, settle } from "./page.mjs";
import { demos } from "../../demos/all.js";

const root = fileURLToPath(new URL("../..", import.meta.url));

parse(readFileSync(join(root, "demos/index.html"), "utf8"));

const NAMES = demos.map((demo) => demo.name);
const opened = () => NAMES.filter((name) => !$(`demo-${name}`).hidden);
const section = (name) => $(`demo-${name}`);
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
/** Opens a demo, and scrolls so that only one part of it shows. */
const show = (name, part = ".stage") => {
  go(`#${name}`);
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

await import("../../demos/main.js");
const { views } = await import("../../demos/gallery.js");

// Started again by the test below, at one address: say what the page looks like and stop.
if ("QMKIT_OPEN_AT" in process.env) {
  settle(NAMES.map(section));
  await run(3);
  const drawn = all().filter((e) => e.tag === "canvas" && e.closest(".demo")?.hidden === false && e.context).length;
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
  assert.equal(row("aharonov-bohm", "Phase between the paths, 2πΦe/h"), "180°");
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
  assert.equal(slider("hydrogen", "share").disabled, true);
  change("hydrogen", "second", "2s");
  await run(2);
  assert.match(paragraphs("hydrogen"), /same energy/);
  assert.equal(row("hydrogen", "Swing of the mean position"), "none, it stays 3.00 a₀ off centre"); // ⟨2s|z|2p₀⟩ = −3 a₀
});

test("the qubit runs its sequences, and turns only while a hand is on the button", async () => {
  show("bloch", ".numbers");
  await run(8);
  assert.ok(number(figure("bloch")) > 5);
  change("bloch", "mode", "ramsey");
  await run(3);
  assert.equal(slider("bloch", "wait").disabled, false);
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
  assert.deepEqual([row("ghost", "Δ(x₁ − x₂) · Δ(k₁ + k₂)"), row("ghost", "Kept photons that carry the image")], ["0.06", "100%"]);
  const bright = drawing("ghost").images.at(-1).context.put.data.filter((v, i) => i % 4 === 0 && v > 100).length;
  assert.ok(bright > 100 && bright < 700, `${bright} bright pixels, the object's own number being about 310`);
  assert.match(paragraphs("ghost"), /shape/);
  change("ghost", "source", "classical");
  change("ghost", "plane", "momentum");
  await run(2);
  assert.deepEqual(["Blur of the image", "Kept photons that carry the image", "Δ(x₁ − x₂) · Δ(k₁ + k₂)"].map((t) => row("ghost", t)), ["no image", "0%", "1.00"]);
  change("ghost", "source", "thermal");
  const before = pairs("ghost");
  change("ghost", "show", "less");
  await run(2);
  assert.ok(pairs("ghost") >= before, "another way of showing it is not another count");
  assert.match(section("ghost").querySelector(".key").textContent, /less those expected by chance/);
});

test("only the demo on screen runs", async () => {
  show("bell");
  await run(2);
  const now = () => NAMES.filter((n) => n !== "bell").map((n) => views.get(n)?.t);
  const was = now();
  assert.equal(frames.size, 1);
  await run(5);
  assert.deepEqual(now(), was);
});

test("each tab shows its own demo and notes, and Back goes to the one before", async () => {
  for (const name of NAMES) {
    $(`tab-${name}`).click();
    assert.equal(location.hash, `#${name}`);
    assert.deepEqual(opened(), [name]);
    assert.deepEqual(NAMES.filter((n) => $(`tab-${n}`).attributes["aria-selected"] === "true"), [name]);
    assert.deepEqual(NAMES.filter((n) => $(`tab-${n}`).tabIndex === 0), [name]);
    const notes = all().filter((e) => e.dataset.for && !e.hidden);
    assert.ok(notes.length && notes.every((e) => e.dataset.for === name && e.textContent.length > 40));
  }
  go(past.pop(), false);
  assert.deepEqual(opened(), [NAMES.at(-2)]);
  go("#nowhere");
  assert.deepEqual(opened(), ["tunnelling"], "an address that is no demo's opens the first");
});
test("the arrow keys move along the tabs, round the ends, and leave no steps for Back", async () => {
  $("tab-tunnelling").click();
  const steps = past.length;
  const press = (key, more) => document.activeElement.fire("keydown", { key, ...more });
  $("tab-tunnelling").focus();
  const visited = [["ArrowRight", NAMES[1]], ["ArrowLeft", "tunnelling"], ["ArrowLeft", NAMES.at(-1)], ["ArrowRight", "tunnelling"], ["End", NAMES.at(-1)], ["Home", "tunnelling"]];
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
  const made = () => [observers.length, all().length, heard.hashchange.length];
  for (const name of NAMES) { // once round first, as a heavy demo has no figures until its first frame is back
    $(`tab-${name}`).click();
    settle([section(name)]);
    await run(2);
  }
  const was = made();
  assert.equal(was[0], NAMES.length);
  for (let round = 0; round < 6; round++) {
    for (const name of NAMES) {
      $(`tab-${name}`).click();
      if (round % 2) await run(1); // a frame that was already due when the tab changed
      settle([section(name)]);
      await run(2);
      assert.equal(frames.size, 1);
      for (const other of NAMES) {
        for (const c of canvases(other)) {
          if (other === name) assert.ok(c.width > 1 && c.height > 1, `a canvas of ${name}`);
          else assert.equal(c.width * c.height, 1, `a canvas of ${other} while ${name} is open: ${c.width} × ${c.height}`);
        }
      }
    }
  }
  assert.deepEqual(made(), was);
});

test("a demo keeps its settings and its place while another tab is open, and its settings after a reload", async () => {
  show("cat");
  button("cat", "Pause").click();
  change("cat", "time", 1.25);
  change("cat", "loss", 10);
  await run(2);
  const was = [Number(slider("cat", "time").value), figure("cat")];
  assert.equal(was[0], 1.25);
  show("hydrogen");
  await run(10);
  show("cat");
  await run(3);
  assert.deepEqual([Number(slider("cat", "time").value), figure("cat")], was);
  button("cat", "Play").click();
  await run(3);
  assert.notEqual(Number(slider("cat", "time").value), was[0]);
  assert.equal(JSON.parse(sessionStorage.getItem("qmkit-cat")).loss, 10);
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

test("tools/build_gallery.sh collects every file the page loads", { skip: process.platform === "win32" }, () => {
  const out = mkdtempSync(join(tmpdir(), "qmkit-gallery-"));
  try {
    execFileSync("bash", [join(root, "tools/build_gallery.sh"), out], { stdio: "ignore" });
    for (const file of readdirSync(out, { recursive: true }).filter((f) => f.endsWith(".js"))) {
      for (const [, needed] of readFileSync(join(out, file), "utf8").matchAll(/^(?:import|export|}) ?(?:.*?from )?"(.*?)"/gm)) {
        assert.ok(existsSync(join(out, dirname(file), needed)), `${file} needs ${needed}`);
      }
    }
  } finally {
    rmSync(out, { recursive: true });
  }
});
