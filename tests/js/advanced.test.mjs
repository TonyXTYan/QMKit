// What the advanced part of a demo gives: settings of its own, a time to stay at, and pictures and films to save. page.mjs stands in for
// the page, and there are pretend encoders here, so this checks what is asked of a browser and what is made of its answer.
//
//     node tests/js/advanced.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { $, all, clock, heard, parse, run as pass, settle } from "./page.mjs";
import { asked, canvas, encoders } from "./encoder.mjs";
import { choice, define, demos, film, mount, panel, range, run, still } from "../../demos/index.js";
import { asFrame, asPage, asSlide, parse as read } from "../../demos/kit/advanced.js";
import { holds } from "../../demos/kit/define.js";
import { codecs } from "../../demos/kit/film.js";
import { read as readAddress } from "../../demos/kit/given.js";
import { mp4 } from "../../demos/kit/mp4.js";
import { Zip } from "../../demos/kit/zip.js";
import { component } from "../../demos/texcast.js";

parse('<body><div id="a"></div><div id="b"></div></body>');
const find = (name) => demos.find((d) => d.name === name);
const shown = async (n = 3) => {
  settle([$("a"), $("b")]);
  await pass(n);
};
/** Real time goes by the page's frames until this is called again, so that a recording has as many on a fast machine as on a slow one. */
const paced = () => {
  const { now } = performance;
  performance.now = () => clock.now;
  return () => (performance.now = now);
};
/** The boxes of an MP4 file by their path, and their contents. */
const boxes = async (blob) => {
  const bytes = Buffer.from(await blob.arrayBuffer());
  const out = {};
  const walk = (from, to, path) => {
    for (let at = from; at < to; ) {
      const size = bytes.readUInt32BE(at);
      const name = path + bytes.toString("latin1", at + 4, at + 8);
      assert.ok(size >= 8 && at + size <= to, `${name} fits in what holds it`);
      out[name] = bytes.subarray(at + 8, at + size);
      out[`${name}@`] = at + 8;
      if (["moov", "trak", "mdia", "minf", "stbl"].includes(name.split("/").at(-1))) walk(at + 8, at + size, `${name}/`);
      at += size;
    }
  };
  walk(0, bytes.length, "");
  return out;
};

// --- settings -------------------------------------------------------------------------------------------------------------------
test("an advanced setting is a setting like any other, and only a panel keeps it apart", async () => {
  const own = demos.filter((d) => Object.values(d.params).some((p) => p.advanced));
  assert.ok(own.length >= 18, `${own.length} demos have some`);
  for (const demo of own) {
    assert.ok(Object.values(demo.params).some((p) => !p.advanced), `${demo.name} has ordinary ones too`);
    for (const p of Object.values(demo.params)) if (p.note) assert.match(p.note, /[.]$/, `${demo.name}: a note is a sentence`);
  }
  assert.match(component(find("carpet")).svg({ terms: "5", time: 0.1 }, { width: 80, height: 50 }), /^<svg/);
  assert.equal(run("carpet", { terms: 5 }).readings.levels, 5);
  const view = mount($("a"), "carpet", { params: { terms: 7 }, time: 0.1 });
  const box = panel(view, $("b"));
  await shown();
  assert.equal(view.readings.levels, 7);
  assert.equal(box.querySelector(".controls").querySelectorAll('[data-param="terms"]').length, 0);
  const more = box.querySelector("details.advanced");
  assert.equal(more.open, true, "it opens by itself where such a setting is not as usual");
  view.destroy();
  $("b").replaceChildren();
});

test("a count is a whole number, and a size of a grid is one of those on offer, whatever a slide or a hand gives", () => {
  const given = { bloch: ["shots", 10.1, 10], carpet: ["terms", 6.6, 7], condensate: ["atoms", 12345.6, 12346], "path-integral": ["lines", 20.4, 20], "reference-frames": ["samples", 150.5, 151], shor: ["extra", -1.4, -1], cat: ["detail", 130, 160], sculptor: ["detail", 41, 40], ghost: ["pixels", 100, 128], zeno: ["atoms", 500.5, 400] };
  for (const [name, [setting, from, to]] of Object.entries(given)) assert.equal(run(name, { [setting]: from }).params[setting], to, name);
  const ramsey = run("bloch", { mode: "ramsey", detuning: 0, shots: 10.1 }, { seed: 7 });
  ramsey.seek(3);
  assert.ok(ramsey.frame.dots.length && ramsey.frame.dots.every(([, share]) => share >= 0 && share <= 1));
});

test("coarse and fine grids agree with the usual one", { concurrency: true }, () => {
  const beyond = (more) => {
    const it = run("tunnelling", { energy: 5, ...more });
    it.seek(0.6);
    return it.readings.beyond;
  };
  const usual = beyond({});
  assert.ok(Math.abs(beyond({ grid: "coarse" }) - usual) < 0.02);
  assert.ok(Math.abs(beyond({ steps: 0.5 }) - usual) < 1e-3);
  const swing = (more) => {
    const it = run("bloch-oscillations", more);
    it.seek(0.5);
    return it.readings.place;
  };
  assert.ok(Math.abs(swing({ grid: "coarse" }) - swing({ grid: "fine" })) < 0.01);
});

test("with no absorbing edge nothing leaves the table", () => {
  const all = ({ before, inside, beyond }) => before + inside + beyond;
  const open = run("tunnelling", { edge: 0, grid: "coarse", height: 0 });
  open.seek(1);
  assert.ok(Math.abs(all(open.readings) - 1) < 1e-6);
  assert.ok(open.readings.beyond < 0.999, "some of it has come round again");
});

test("the advanced settings do what they say", () => {
  const at = (name, params, t = 0) => {
    const it = run(name, params, { seed: 2 });
    it.seek(t);
    return it;
  };
  const kelvin = (atoms) => at("condensate", { atoms, push: "no" }, 0.5).readings.kelvin;
  assert.ok(Math.abs(kelvin(4e6) / kelvin(5e5) - 2) < 0.05, "the critical temperature goes as the cube root of the number");
  assert.equal(at("ion-gate", { strength: 10 }).end, at("ion-gate", {}).end / 2);
  assert.equal(at("zeno", { atoms: 1600 }).frame.here.length, 1600);
  assert.equal(at("ghost", { pixels: 32 }, 50).frame.kept.length, 1024);
  assert.equal(at("sculptor", { detail: 40 }).frame.block.length, 2 * 40 ** 3);
  assert.equal(at("shor", { extra: -2 }).frame.size, at("shor", {}).frame.size / 4);
  const dip = (sigma) => at("hong-ou-mandel", { sigma }).frame.expected;
  assert.ok(dip(0.02)[18] > dip(0.01)[18], "a wide spread makes a narrow dip");
  assert.ok(at("path-integral", { paths: "wild", spread: 0.3 }).frame.expected[0] > at("path-integral", { paths: "wild" }).frame.expected[0]);
});

test("settings go out as text and come back, for a page and for a slide", async () => {
  assert.deepEqual(read('energy=3, shape = double;\nangle=−5, name="x"'), { energy: "3", shape: "double", angle: "-5", name: "x" });
  assert.throws(() => read("energy 3"), /name=value/);
  const view = mount($("a"), "cat", { params: { alpha: 2 }, time: 0.3, seed: 9 });
  await shown();
  assert.equal(asPage(view), 'mount(element, "cat", { params: { alpha: 2 }, time: 0.3, seed: 9 });');
  const [, address] = /^<iframe src="https:\/\/tonyxtyan\.github\.io\/QMKit\/embed\/cat\/(\?[^"]*)" title="A cat state fading"/.exec(asFrame(view));
  assert.deepEqual(readAddress(view.demo, address), { options: { params: { alpha: 2 }, time: 0.3, seed: 9 }, parts: {}, wrong: [] });
  const chart = mount($("b"), "cat", { picture: "chart", time: 0.3, seed: 7, speed: 2 });
  await shown();
  assert.equal(asPage(chart), 'mount(element, "cat", { time: 0.3, seed: 7, speed: 2, picture: "chart" });');
  assert.match(asFrame(chart), /\?time=0\.3&seed=7&picture=chart"/);
  assert.match(asSlide(chart), /params=\{time=0\.3,seed=7,picture=chart\}/);
  assert.equal(chart.still({ width: 80, height: 50 }), still("cat", { picture: "chart", time: 0.3, theme: "dark", width: 80, height: 50 }), "a still is of the picture that shows");
  chart.destroy();
  const early = mount($("b"), "hanbury-brown-twiss", { worker: false, seed: 7 });
  const made = await early.film({ as: "numbers", seconds: 1, fps: 4 }); // before there is anything to see
  assert.equal(await made.blob.text(), await (await film("hanbury-brown-twiss", { as: "numbers", seed: 7, seconds: 1, fps: 4 })).blob.text());
  early.destroy();
  view.turn(0.5);
  const slide = asSlide(view);
  assert.match(slide, /^\\Component\[.*script=qmkit-demos\.js.*\n {2}params=\{alpha=2,time=0\.3,seed=9,yaw=0\}\]\{qmkit-cat\}$/);
  const params = read(/params=\{(.*)\}\]/.exec(slide)[1]);
  assert.match(component(find("cat")).svg(params, { width: 80, height: 50 }), /^<svg/);
  view.destroy();
});

test("the advanced part sets a seed, a speed and any value, and says what is wrong with one", async () => {
  const view = mount($("a"), "bell", {});
  const box = panel(view, $("b"));
  const more = box.querySelector("details.advanced");
  assert.equal(more.children.length, 1, "nothing is made before it is opened");
  more.open = true;
  more.fire("toggle");
  await shown(4);
  const button = (text) => more.querySelectorAll("button").find((e) => e.textContent === text);
  const [seed] = more.querySelectorAll(".field input");
  seed.value = "77";
  seed.fire("change");
  await pass(2);
  assert.equal(view.seed, 77);
  view.pause();
  await view.seek(300);
  const same = run("bell", {}, { seed: 77 });
  same.seek(300);
  assert.deepEqual(view.readings, same.readings);
  button("One step on").click();
  await view.settled();
  assert.equal(view.t, 301);
  button("Another sample").click();
  await view.settled();
  assert.notEqual(view.seed, 77);
  const text = more.querySelector("textarea");
  text.value = "a=12.5, quality=40";
  text.fire("change");
  await view.settled();
  assert.deepEqual([view.params.a, view.params.quality], [12.5, 40]);
  text.value = "a=wide";
  text.fire("change");
  assert.match(more.textContent, /a must be a number, not "wide"/);
  const fast = more.querySelectorAll('[data-param="speed"]').find((e) => e.value === "4");
  fast.fire("input");
  assert.equal(view.speed, 4);
  view.reset({ seed: 1 });
  view.play();
  await pass(20);
  assert.ok(view.t > 100, `${view.t} pairs in two seconds at four times 20 a second`);
  assert.ok(more.querySelectorAll("th").some((e) => e.textContent === "sigmaS" || e.textContent === "S"), "readings by the names that code uses");
  view.destroy();
  $("b").replaceChildren();
});

// --- staying at a time ------------------------------------------------------------------------------------------------------------
test("it stays at a time whatever is set, with the same chances, and lets go when it plays", async () => {
  const view = mount($("a"), "bell", {});
  await shown(8);
  view.probe(500);
  await view.settled();
  assert.deepEqual([view.t, view.playing, view.probing], [500, false, 500]);
  const { seed } = view;
  const seen = [];
  view.on("frame", () => seen.push(view.t));
  for (const a of [10, 20, 30]) {
    view.set({ a });
    await view.settled();
    assert.equal(view.shown.params.a, a);
  }
  assert.deepEqual([...new Set(seen)], [500], "no other time ever shows");
  assert.equal(view.seed, seed);
  const same = run("bell", { a: 30 }, { seed });
  same.seek(500);
  assert.deepEqual(view.readings, same.readings);
  view.reset();
  await view.settled();
  assert.ok(view.t === 500 && view.seed !== seed, "another sample, at the same time");
  await view.seek(200);
  view.set({ a: 0 });
  await view.settled();
  assert.equal(view.t, 200, "going elsewhere moves the time it stays at");
  view.play();
  await pass(5);
  assert.ok(view.probing === null && view.t > 200);
  view.destroy();
});

test("a slow demo shows a quick look first, then the thorough one, always at that time", async () => {
  const view = mount($("a"), "tunnelling", { worker: false });
  await shown(2);
  view.probe(0.1);
  await view.settled();
  const seen = [];
  view.on("frame", () => seen.push([view.t.toFixed(4), view.shown.frame.grid.nx, view.shown.params.height]));
  view.set({ height: 9 });
  await view.settled();
  assert.deepEqual(seen, [["0.1000", 256, 9], ["0.1000", 512, 9]]);
  assert.equal(view.params.grid, "usual", "the setting itself is left alone");
  view.set({ height: 9.5 });
  view.set({ grid: "coarse" });
  for (const from = performance.now(); performance.now() - from < 130; ); // while the quick look for 9.5 takes its time
  await view.settled();
  assert.deepEqual([view.params.grid, view.shown.params.grid, view.shown.params.height], ["coarse", "coarse", 9.5], "the grid that was picked last stays");
  view.set({ grid: "usual", height: 10 });
  view.probe(null);
  await view.settled();
  assert.equal(view.shown.frame.grid.nx, 512);
  view.destroy();
});

test("another sample at a held time is kept while settings change, and let go of with it", async () => {
  for (const options of [{}, { seed: 7 }]) {
    const view = mount($("a"), "bell", options);
    await shown(2);
    view.probe(100);
    await view.settled();
    const before = view.seed;
    view.reset({ seed: null });
    await view.settled();
    const { seed } = view;
    assert.notEqual(seed, before);
    for (const a of [10, 25]) {
      view.set({ a });
      await view.settled();
      assert.equal(view.seed, seed);
    }
    view.probe(null);
    view.reset();
    await view.settled();
    assert.notEqual(view.seed, seed, "each start is another sample again");
    view.destroy();
  }
});

test("a held time that changes on the way there is the newest one, and a picture waits for the first", async () => {
  const view = mount($("a"), "tunnelling", { worker: false });
  assert.match(await (await view.picture({ width: 64, height: 48 })).text(), /^png 64x48/);
  for (const [t, options, goal] of [[0.01, {}, 0.01], [0.2, { real: true }, 0.2 / view.real]]) {
    const early = mount($("b"), "tunnelling", { worker: false, play: false });
    early.probe(t, options); // before the first answer has said how long a pass is
    await early.settled();
    assert.ok(Math.abs(early.t - goal) < 1e-9 && Math.abs(early.probing - goal * early.real) < 1e-9, `${early.t}, not ${goal}`);
    early.destroy();
  }
  view.probe(0.01);
  await new Promise((done) => setTimeout(done, 0));
  view.probe(0.02);
  await view.settled();
  assert.ok(Math.abs(view.t - view.probing / view.real) < 1e-9 && Math.abs(view.t - 0.02) < 1e-9, `${view.t}`);
  view.destroy();
});

test("a time that is held from the very start keeps the first sample", async () => {
  const view = mount($("a"), "hanbury-brown-twiss", { worker: false, play: false });
  view.probe(4);
  await view.settled();
  const { seed } = view;
  assert.ok(seed !== null);
  view.set({ size: view.demo.params.size.max });
  await view.settled();
  assert.deepEqual([view.seed, view.t], [seed, 4]);
  view.destroy();
});

test("while a slider moves, a run that has started gets to show, and the last value wins", async () => {
  let made = 0;
  const slow = define({
    name: "slow", title: "Slow", heavy: true, params: { a: range("A", [0, 100, 1], 0) }, clock: { unit: "s", most: 1, pace: () => 1 },
    simulate: (p) => (made++, { t: 0, advance(by) { this.t += by; }, frame() { return { a: p.a, spare: [] }; } }),
    pictures: { stage: { live: () => ({ draw() {}, destroy() {} }), still() {} } }, readings: ({ a }) => ({ a }),
  });
  const view = mount($("a"), slow, {});
  await shown(2);
  view.probe(5);
  await view.settled();
  const seen = [];
  view.on("frame", () => seen.push([view.t, view.readings.a]));
  for (let a = 1; a <= 60; a++) {
    view.set({ a });
    await new Promise((done) => setTimeout(done, 2));
  }
  await view.settled();
  assert.ok(seen.length > 2, `${seen.length} pictures on the way`);
  assert.ok(seen.every(([t]) => t === 5));
  assert.equal(seen.at(-1)[1], 60);
  assert.ok(made < 60, "not every value is worked out");
  view.destroy();
});

test("where a clock counts passes, it is the time itself that stays", async () => {
  const view = mount($("a"), "hydrogen", { params: { first: "2p0", second: "3d0" } });
  await shown();
  view.probe(1.5, { real: true });
  await view.settled();
  const beats = view.t;
  assert.ok(Math.abs(beats * view.real - 1.5) < 1e-9);
  view.set({ first: "1s", second: "2p0" });
  await view.settled();
  assert.ok(Math.abs(view.t * view.real - 1.5) < 1e-9 && view.t > 2 * beats, "more beats in the same time");
  view.destroy();
  const end = mount($("a"), "bloch-oscillations", { worker: false, params: { force: 0.5, grid: "coarse", steps: 4 } });
  await shown();
  end.probe(1e4, { real: true });
  await end.settled();
  assert.deepEqual([end.t, end.probing], [4, 1e4], "it stops at the end of the run and remembers what was asked for");
  end.destroy();
});

test("every demo stays at a time through a change of every setting, but games in a hand do not offer it", async () => {
  assert.deepEqual(demos.filter((d) => !holds(d) && d.kind !== "games"), []);
  assert.deepEqual(["bowling", "golf", "sandbox", "galton", "sculptor"].map((name) => holds(find(name))), [false, false, false, true, true]);
  for (const demo of demos.filter((d) => holds(d) && !d.heavy)) {
    const view = mount($("a"), demo, {});
    await shown(2);
    const T = Number.isFinite(view.end) ? 0.3 * view.end : demo.clock.unit === "pairs" ? 40 : 2.5;
    view.probe(T);
    const held = view.probing;
    for (const [name, p] of Object.entries(demo.params)) {
      view.set({ [name]: p.kind === "range" ? p.min : p.options.at(-1)[0] });
      await view.settled();
      const goal = Math.min(held / view.real, view.end);
      assert.ok(Math.abs(view.t - goal) <= 1e-9 * Math.max(goal, 1), `${demo.name}, ${name}: ${view.t} and not ${goal}`);
      // It is what these settings give from the start on, also where a demo that plays would go on counting.
      const other = run(demo, view.params, { seed: view.seed });
      other.seek(goal);
      assert.deepEqual(view.readings, other.readings, `${demo.name}, ${name}`);
    }
    view.destroy();
  }
});

test("the row under the settings turns it on and off, and says when a run is too short", async () => {
  const view = mount($("a"), "ion-gate", {});
  const box = panel(view, $("b"));
  await shown();
  const [on, field] = box.querySelectorAll(".stay input");
  on.checked = true;
  on.fire("input");
  assert.ok(view.probing !== null);
  field.value = "80";
  field.fire("change");
  await view.settled();
  assert.equal(view.t, 80);
  assert.match(box.querySelector(".stay").textContent, /still shows this moment/);
  view.set({ strength: 10 });
  await view.settled();
  assert.ok(Math.abs(view.t - 50) < 1e-9);
  assert.match(box.querySelector(".stay").textContent, /the run ends at 50/);
  on.checked = false;
  on.fire("input");
  assert.equal(view.probing, null);
  view.destroy();
  $("b").replaceChildren();
  const game = mount($("a"), "sandbox", { worker: false });
  assert.equal(panel(game, $("b")).querySelector(".stay"), null);
  game.destroy();
  $("b").replaceChildren();
});

// --- saving -----------------------------------------------------------------------------------------------------------------------
test("a film is worked out frame by frame from the settings and the seed", async () => {
  encoders((codec) => codec.startsWith("avc1"));
  const seen = [];
  const given = await film("cat", { params: { alpha: 2 }, seconds: 5, fps: 24, width: 1279, height: 720, progress: (v) => seen.push(v) });
  assert.deepEqual([given.frames, given.seconds, given.name, given.type], [120, 5, "qmkit-cat-1280x720.mp4", "video/mp4"]);
  assert.equal(asked.closed, 120, "every frame's memory is given back");
  assert.deepEqual(asked.frames[0].size, [1280, 720]);
  assert.deepEqual(asked.frames.filter((f) => f.keyFrame).map((f) => f.timestamp), [0, 2e6, 4e6]);
  assert.ok(seen.every((v, i) => i === 0 || v > seen[i - 1]) && seen.at(-1) === 1);
  const { "moov/mvhd": movie, "moov/trak/mdia/minf/stbl/stsz": sizes, "moov/trak/mdia/minf/stbl/stco": start, "mdat@": data, mdat } = await boxes(given.blob);
  assert.equal(movie.readUInt32BE(16) / movie.readUInt32BE(12), 5);
  assert.equal(sizes.readUInt32BE(8), 120);
  assert.equal(start.readUInt32BE(8), data, "the first piece is where it says");
  assert.equal(mdat[3 * 41], 42);
});

test("a film ends with its run, plays at the pace of the page, and its numbers are those of the run", async () => {
  const whole = await film("reference-frames", { as: "numbers", fps: 10 });
  const rows = (await whole.blob.text()).trim().split("\n").map((l) => l.split(","));
  assert.deepEqual(rows[0].slice(0, 3), ["seconds", "t (jumps)", "frame"]);
  assert.equal(Number(rows.at(-1)[1]), 3);
  assert.equal(rows.length - 1, 101); // three jumps at 0.3 a second, ten times a second, and the end
  const twice = await film("bell", { as: "numbers", seconds: 2, fps: 10, speed: 3, seed: 5, from: 100 });
  const last = (await twice.blob.text()).trim().split("\n").at(-1).split(",").map(Number);
  assert.ok(Math.abs(last[1] - (100 + 1.9 * 60)) < 1e-6);
  const same = run("bell", {}, { seed: 5 });
  same.seek(last[1]);
  assert.ok(Math.abs(last[2] - Object.values(same.readings).filter((v) => typeof v === "number")[0]) < 1e-6);
});

test("frames come as a ZIP archive with their numbers and what made them", async () => {
  const it = await film("bell", { as: "frames", seconds: 0.5, fps: 6, width: 200, height: 100, seed: 3 });
  assert.equal(it.name, "qmkit-bell-200x100.zip");
  const folder = mkdtempSync(join(tmpdir(), "qmkit-"));
  try {
    writeFileSync(join(folder, "x.zip"), Buffer.from(await it.blob.arrayBuffer()));
    const list = execFileSync("python3", ["-I", "-c", "import sys,zipfile; z=zipfile.ZipFile(sys.argv[1]); assert z.testzip() is None; z.extractall(sys.argv[2]); print(*z.namelist())", join(folder, "x.zip"), folder], { encoding: "utf8" });
    assert.deepEqual(list.trim().split(" "), ["bell-00001.png", "bell-00002.png", "bell-00003.png", "numbers.csv", "settings.json"]);
    const made = JSON.parse(readFileSync(join(folder, "settings.json"), "utf8"));
    assert.deepEqual([made.demo, made.seed, made.frames, made.params.rate], ["bell", 3, 3, 20]);
    assert.match(readFileSync(join(folder, "bell-00001.png"), "utf8"), /^png 200x100/);
  } finally {
    rmSync(folder, { recursive: true });
  }
  const two = new Zip();
  await two.add("ψ.txt", "é");
  assert.ok(two.end().size > 100);
});

test("a browser gets the format that it can make, or is told that it has none", async () => {
  assert.equal(codecs({ width: 1920, height: 1080, fps: 30 })[0], "avc1.640028");
  assert.equal(codecs({ width: 1920, height: 1080, fps: 60 })[0], "avc1.64002a");
  assert.equal(codecs({ width: 3840, height: 2160, fps: 60 })[0], "avc1.640034");
  encoders((codec) => codec.startsWith("vp09"));
  const it = await film("bell", { seconds: 0.2, width: 320, height: 200 });
  assert.match(it.codec, /^vp09/);
  assert.match(Buffer.from(await it.blob.arrayBuffer()).toString("latin1"), /vp09[^]*vpcC/);
  delete globalThis.VideoEncoder;
  await assert.rejects(film("bell", { seconds: 0.2 }), /cannot make films/);
  for (const wrong of [{ as: "gif" }, { fps: 0 }, { speed: -1 }, { width: 9000 }, { picture: "none" }, { params: { nothing: 1 } }]) {
    await assert.rejects(film("bell", { as: "frames", seconds: 0.2, ...wrong }), RangeError);
  }
});

test("a film can be stopped, and an endless demo stops by itself", async () => {
  const stop = new AbortController();
  await assert.rejects(film("bell", { as: "numbers", seconds: 50, signal: stop.signal, progress: (v) => v > 0.1 && stop.abort() }), { name: "AbortError" });
  assert.equal((await film("bell", { as: "numbers", fps: 5 })).seconds, 10);
  assert.equal((await film("hydrogen", { as: "numbers", params: { second: "none" }, fps: 5 })).seconds, 10, "nor does one that stands still go on for ever");
});

test("a view saves its own picture and film, waits meanwhile, and records what a hand does", async () => {
  encoders((codec) => codec.startsWith("avc1"));
  const view = mount($("a"), "cat", { params: { alpha: 1.5 } });
  await shown();
  assert.match(await (await view.picture({ width: 640, height: 480 })).text(), /^png 640x480/);
  const making = view.film({ as: "numbers", seconds: 1, fps: 10 });
  assert.equal(view.playing, false);
  await making;
  assert.equal(view.playing, true);
  const real = paced();
  const tape = await view.record();
  await pass(12);
  const n = asked.frames.length;
  assert.ok(n >= 10, `${n} frames`);
  const it = await tape.stop();
  await tape.stopped;
  assert.ok(it.name === "qmkit-cat-recording.mp4" && it.frames >= n && it.blob.size > 500);
  await pass(3);
  real();
  assert.equal(asked.frames.length, it.frames, "and no more once it has stopped");
  assert.equal(view.worked, false);
  view.destroy();
  const bloch = mount($("a"), "bloch", { params: { mode: "hand" } });
  await shown();
  bloch.act("drive", 0);
  await pass(2);
  assert.equal(bloch.worked, true, "a film from the settings would leave this out");
  bloch.destroy();
});

test("a recording that was left alone ends once, at its longest, also where the picture stands still", async () => {
  encoders((codec) => codec.startsWith("avc1"));
  let flushed = 0;
  VideoEncoder.prototype.flush = async () => void flushed++;
  for (const options of [{}, { time: 1 }]) {
    flushed = 0;
    const view = mount($("a"), "cat", options);
    await shown();
    asked.frames.length = 0;
    const tape = await view.record({ longest: 0.05 });
    if (!options.time) await pass(3);
    await tape.stopped;
    const it = await tape.stop();
    assert.ok(it.frames >= 1 && it.seconds >= 0.045 && it.seconds < 2, `${it.frames} frames, ${it.seconds} s`);
    assert.deepEqual([flushed, asked.frames.length], [1, it.frames]);
    await pass(3);
    assert.equal(asked.frames.length, it.frames);
    view.destroy();
  }
});

test("a view that is destroyed ends its recording and its film", async () => {
  encoders((codec) => codec.startsWith("avc1"));
  const made = asked.made;
  let open = 0;
  const { configure, close } = VideoEncoder.prototype;
  VideoEncoder.prototype.configure = function (config) { open++; configure.call(this, config); };
  VideoEncoder.prototype.close = function () { open--; close.call(this); };
  const start = async () => {
    const view = mount($("a"), "cat", {});
    await shown();
    return view;
  };
  const view = await start();
  const tape = await view.record();
  await pass(3);
  assert.equal(open, 1);
  view.destroy();
  await tape.stopped;
  assert.deepEqual([open, view.main.seen, (await tape.stop()).frames > 0], [0, null, true], "what was taken is still there for who asks");
  const early = await start();
  const never = early.record();
  early.destroy();
  await assert.rejects(never, { name: "AbortError" });
  const filming = await start();
  const film = filming.film({ seconds: 5, width: 64, height: 48 });
  filming.destroy();
  await assert.rejects(film, { name: "AbortError" });
  assert.equal(open, 0);
  assert.ok(asked.made >= made + 2);
});

test("without an encoder a film is recorded from a canvas, and lets it go however it ends", async () => {
  encoders(() => false);
  let [stops, live] = [0, 0];
  globalThis.HTMLCanvasElement = class {};
  HTMLCanvasElement.prototype.captureStream = () => {};
  canvas.captureStream = () => (live++, { getTracks: () => [{ stop: () => live-- }] });
  globalThis.MediaRecorder = class {
    static isTypeSupported(type) { return type === "video/webm"; }
    state = "inactive";
    mimeType = "video/webm";
    start() { this.state = "recording"; }
    stop() {
      stops++;
      this.state = "inactive";
      this.ondataavailable({ data: new Blob(["film"]) });
      this.onstop();
    }
  };
  try {
    const it = await film("cat", { seconds: 0.2, fps: 10, width: 64, height: 48 });
    assert.deepEqual([it.name, await it.blob.text(), stops, live], ["qmkit-cat-64x48.webm", "film", 1, 0]);
    const stop = new AbortController();
    await assert.rejects(film("cat", { seconds: 5, fps: 10, width: 64, height: 48, signal: stop.signal, progress: (v) => v > 0.03 && stop.abort() }), { name: "AbortError" });
    assert.deepEqual([stops, live], [2, 0]);
  } finally {
    for (const name of ["MediaRecorder", "HTMLCanvasElement"]) delete globalThis[name];
    delete canvas.captureStream;
  }
});

test("the part that saves goes from its controls to a file, and offers a link to it", async () => {
  encoders((codec) => codec.startsWith("avc1"));
  heard.hashchange = [];
  const view = mount($("a"), "cat", {});
  const more = panel(view, $("b")).querySelector("details.saving");
  await shown();
  more.open = true;
  more.fire("toggle");
  const button = (text) => more.querySelectorAll("button").find((e) => e.textContent === text && !e.hidden);
  const pick = (name, value) => more.querySelectorAll(`[data-param="${name}"]`).find((e) => e.value === value).fire("input");
  const until = async (f) => { for (let i = 0; i < 400 && !f(); i++) await new Promise((done) => setTimeout(done, 5)); };
  assert.match(more.textContent, /An MP4 film of 1560 frames/, "all of its eight turns");
  pick("size", "1280x720");
  const long = more.querySelector('[data-exact="seconds"]');
  long.value = "0.5";
  long.fire("change");
  button("Make the film").click();
  const link = more.querySelector("a");
  await until(() => !link.hidden);
  assert.equal(link.download, "qmkit-cat-1280x720.mp4");
  assert.match(link.textContent, /qmkit-cat-1280x720.mp4, \d+ KB/);
  assert.equal(asked.frames.length, 15);
  pick("what", "picture");
  button("Save it as SVG").click();
  assert.equal(link.download, "qmkit-cat.svg");
  button("Save the picture").click();
  await until(() => link.download.endsWith("png"));
  assert.equal(link.download, "qmkit-cat-1280x720.png");
  pick("what", "film");
  const made = asked.made;
  button("Record what I do").click();
  button("Record what I do").click();
  await until(() => button("Stop and save"));
  assert.equal(asked.made, made + 1, "a double click starts one recording");
  pick("what", "frames");
  assert.ok(button("Stop and save"), "it can be stopped whatever is picked meanwhile");
  pick("what", "film");
  await pass(3);
  button("Stop and save").click();
  await until(() => link.download.includes("recording"));
  assert.equal(link.download, "qmkit-cat-recording.mp4");
  view.probe(1);
  button("Record what I do").click();
  await until(() => button("Stop and save"));
  assert.equal(view.probing, 1, "a recording lets the picture stay at its time");
  assert.equal(view.playing, false);
  await pass(3);
  button("Stop and save").click();
  await until(() => button("Record what I do"));
  long.value = "60";
  long.fire("change");
  button("Make the film").click();
  await until(() => button("Cancel"));
  pick("what", "picture");
  assert.ok(button("Cancel"));
  button("Cancel").click();
  await until(() => /Cancelled/.test(more.textContent));
  assert.match(more.textContent, /Cancelled\./);
  const { revokeObjectURL } = URL;
  const freed = [];
  URL.revokeObjectURL = (url) => (freed.push(url), revokeObjectURL(url));
  view.destroy();
  URL.revokeObjectURL = revokeObjectURL;
  assert.deepEqual(freed, [link.href], "the last file is let go with the view");
  $("b").replaceChildren();
});

test("pictures that an encoder gives out of order keep their own times", async () => {
  const chunks = [0, 0.1, 0.05, 0.15].map((at, i) => ({ at, key: i === 0, data: new Uint8Array(i + 1) }));
  const { "moov/trak/mdia/minf/stbl/ctts": late, "moov/trak/mdia/minf/stbl/stts": long } = await boxes(mp4({ chunks, until: 0.2, width: 16, height: 16, config: { codec: "avc1.42001f", description: new Uint8Array(4) } }));
  assert.deepEqual([4, 8, 12].map((i) => late.readInt32BE(i)), [4, 1, 0]);
  assert.deepEqual([late.readInt32BE(20), late.readInt32BE(28)], [4500, -4500]);
  assert.deepEqual([long.readUInt32BE(8), long.readUInt32BE(12)], [4, 4500]);
});
