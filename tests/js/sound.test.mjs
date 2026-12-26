// What the demos sound like, worked out without anything to hear it on: which notes they give, that these say what the demo says they do, and
// when a page lets them be heard.

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, clock, heard, observers, parse, run as pass, settle } from "./page.mjs";
import { component, demos, mount, still } from "../../demos/index.js";
import { find } from "../../demos/all.js";
import { place } from "../../demos/page.js";
import { inTurn, mix, samples, scale } from "../../demos/kit/effects.js";
import { Run } from "../../demos/kit/run.js";
import { heardAs } from "../../demos/starlight.js";
import { KINDS } from "../../demos/parts/spectra.js";

const near = (a, b, by, what) => assert.ok(Math.abs(a - b) <= by, `${what ?? ""} ${a}, not ${b} ± ${by}`);
const sounding = demos.filter((demo) => demo.sound?.hear);
const needing = demos.filter((demo) => demo.sound?.needed);

/** The notes of a run, with the second on which each comes as `at`, and its time on the demo's clock as `t` if it says so. */
function listen(name, { params, seed = 1, seconds = 6, fps = 60, acts = {}, until = () => false } = {}) {
  const demo = find(name);
  const run = new Run(demo, params, { seed });
  const out = [];
  const snap = () => structuredClone({ frame: run.frame, params: run.params, t: run.t }); // as it comes from a worker
  let was = snap();
  for (let i = 0; i < seconds * fps && !until(run.frame); i++) {
    for (const act of acts[i] ?? []) run.act(...act);
    const { pace } = run;
    run.advance(Math.min(pace / fps, demo.clock.most ?? Infinity));
    const now = snap();
    for (const note of demo.sound.hear(now, was)) out.push({ ...note, at: i / fps + (note.after ?? 0) + ((note.t ?? was.t) - was.t) / pace });
    was = now;
    run.spend();
  }
  return Object.assign(out, { frame: was.frame });
}
const pitches = (notes) => [...new Set(notes.map(({ pitch }) => Math.round(pitch)))].sort((a, b) => a - b);

test("a note starts and ends at nothing, has the pitch it says, and glides where it should", () => {
  const rate = 24000;
  for (const body of ["tone", "tick", "knock"]) {
    const wave = samples({ body, pitch: 400, seconds: 0.3 }, rate);
    assert.equal(wave.length, 7200);
    assert.ok(Math.abs(wave[0]) < 1e-6 && Math.abs(wave.at(-1)) < 1e-3, body);
    const peak = wave.reduce((m, v) => Math.max(m, Math.abs(v)), 0);
    assert.ok(peak > 0.1 && peak < 0.6, `${body}: ${peak}`);
  }
  /** Turns a second over a stretch, from where the wave goes up through 0. A tone late in its life is a sine. */
  const heardPitch = (wave, from, to) => {
    const ups = [];
    for (let i = Math.round(from * rate); i < to * rate; i++) if (wave[i - 1] < 0 && wave[i] >= 0) ups.push(i - wave[i] / (wave[i] - wave[i - 1]));
    return ((ups.length - 1) * rate) / (ups.at(-1) - ups[0]);
  };
  near(heardPitch(samples({ pitch: 440, seconds: 0.6 }, rate), 0.2, 0.5), 440, 0.5);
  const slide = samples({ pitch: 800, to: 200, seconds: 1 }, rate);
  near(heardPitch(slide, 0.24, 0.26), 566, 12);
  near(heardPitch(slide, 0.49, 0.51), 400, 12);
  near(scale(5), 2 * scale(0), 1e-9);
  assert.deepEqual(inTurn([1, 2], { gap: 0.5, after: 1 }).map(({ after }) => after), [1, 1.5]);
  const [left, right] = mix([{ pitch: 440, side: -1, after: 0.1 }], 0.4, rate);
  assert.ok(left.slice(0, 2400).every((v) => v === 0) && left.some((v) => v > 0.1) && right.every((v) => Math.abs(v) < 1e-6));
});

test("every sounding demo gives notes that can be heard, the same ones for the same seed, and never too loud", () => {
  const acts = { sandbox: { 5: [["find"]], 20: [["lookAt", 0, 0]], 40: [["clear"]], 60: [["put", { x: 0, y: 0, kx: 4, ky: 0, sigma: 1.5 }]] } };
  const quiet = { polarisers: { light: "photons", piece2: "none", piece3: "none" } }; // a bright beam makes no sound, and an eighth of a few photons may be none
  for (const { name } of sounding) {
    if (name === "aharonov-bohm") continue; // the double slit's own, and slow to work out
    const given = { seconds: { "double-slit": 6.5, interferometer: 2 }[name] ?? 6, fps: 20, acts: acts[name], params: quiet[name] };
    const notes = listen(name, given);
    assert.ok(notes.length, `${name} is silent`);
    for (const { pitch, to = pitch, loud, side = 0, at, body = "tone" } of notes) {
      assert.ok([pitch, to].every((f) => f >= 55 && f <= 5000) && loud > 0 && loud <= 0.5 && Math.abs(side) <= 1 && at >= 0 && ["tone", "tick", "knock"].includes(body), `${name}: ${pitch} ${to} ${loud} ${side} ${at}`);
    }
    const peak = Math.max(...mix(notes.map((it) => ({ ...it, after: it.at })), 7, 12000).map((wave) => wave.reduce((m, v) => Math.max(m, Math.abs(v)), 0)));
    assert.ok(peak > 0.1 && peak < 0.95, `${name}: ${peak}`);
    // The heavy ones take long, and that a seed gives them the same frames is tested in kit.test.mjs.
    if (!find(name).heavy) assert.deepEqual(listen(name, given), notes, name);
  }
});

test("how time is cut into frames changes no note", () => {
  const list = (name, given, fps) => listen(name, { ...given, fps }).map(({ pitch, loud, t, after = 0 }) => [pitch, loud, t, after].map((v) => +v.toFixed(6)).join(" "));
  for (const [name, given] of [["bell", {}], ["stern-gerlach", { params: { chain: 1 } }], ["galton", { params: { watched: 40 }, seconds: 8 }], ["zeno", {}]]) {
    const [a, b] = [list(name, given, 60), list(name, given, 25)];
    const both = Math.min(a.length, b.length); // the runs end a little apart
    assert.ok(both > 5 && Math.abs(a.length - b.length) <= 2, `${name}: ${a.length} and ${b.length}`);
    assert.deepEqual(a.slice(0, both - 2), b.slice(0, both - 2), name);
  }
});

test("Bell: the two sides are in unison as often as they agree", () => {
  const notes = listen("bell", { params: { a: 0, a2: 0, b: 180, b2: 180 }, seconds: 10 });
  const twos = Array.from({ length: notes.length / 2 }, (_, i) => notes.slice(2 * i, 2 * i + 2));
  assert.ok(twos.length > 30);
  assert.ok(twos.every(([a, b]) => a.pitch === b.pitch && a.side === -b.side), "turned to face each other, opposite spins always agree");
  assert.deepEqual(pitches(notes), [440, 660]);
  const apart = listen("bell", { params: { a: 0, a2: 0, b: 0, b2: 0 }, seconds: 10 });
  assert.ok(apart.every(({ pitch }, i) => i % 2 || pitch !== apart[i + 1].pitch));
});

test("Stern–Gerlach: two pitches for spin ½, three for spin 1, and any for little magnets", () => {
  const go = (atoms) => listen("stern-gerlach", { params: { atoms, chain: 1 }, seconds: 20, fps: 30 });
  assert.equal(pitches(go("half")).length, 2);
  assert.equal(pitches(go("one")).length, 3);
  assert.ok(pitches(go("classical")).length > 25);
  const again = listen("stern-gerlach", { params: { atoms: "half", chain: 2, first: 0, second: 0 }, seconds: 20, fps: 30 });
  assert.equal(pitches(again).length, 1, "asked the same twice, the answer is the same");
});

test("Hong–Ou–Mandel: the counter falls silent where photons leave together, and not for fermions", () => {
  const ticks = (params) => listen("hong-ou-mandel", { params: { scan: "hold", ...params }, seconds: 10 }).length;
  assert.equal(ticks({ delay: 0 }), 0);
  near(ticks({ delay: 300 }), 125, 15);
  near(ticks({ delay: 0, kind: "fermions" }), 250, 3);
});

test("Zeno: the pitch stays for atoms that are looked at often, and falls for those that are not", () => {
  const last = (looks) => listen("zeno", { params: { looks }, seconds: 3.7 }).filter(({ t }) => t <= 1.001).at(-1).pitch;
  assert.ok(last(100) > 1200 && last(6) < 860, `${last(100)} ${last(6)}`);
});

test("Double slit: the pitches come in groups, with gaps at the dark fringes", () => {
  const notes = listen("double-slit", { seconds: 9.4, fps: 30 });
  const run = new Run(find("double-slit"), {}, { seed: 1 });
  run.advance(0.03);
  const fringe = run.readings.fringe;
  const place = (f) => (Math.log2(f / 700) / 1.4) * 24;
  // How far along a fringe each of the inner ones lies, from the middle of a bright one at 0 to the middle of a dark one at 1/2.
  const along = notes.map(({ pitch }) => place(pitch) / fringe).filter((v) => Math.abs(v) < 2.5).map((v) => Math.abs(v - Math.round(v)));
  assert.ok(along.length > 100);
  const [bright, dark] = [along.filter((v) => v < 0.2).length, along.filter((v) => v > 0.3).length];
  assert.ok(bright > 3 * dark, `${bright} ${dark}`);
});

test("Galton: a tick at each row only if something watches, and the walk's notes lie further out than the bell curve's", () => {
  const go = (watched) => listen("galton", { params: { watched, rate: 1000 }, seconds: 2.8 });
  const [free, seen] = [go(0), go(100)];
  assert.equal(free.filter(({ body }) => body === "tick").length, 0);
  assert.equal(seen.filter(({ body }) => body === "tick").length, 12 + 1, "twelve rows, and the first of the next drop");
  const wide = (notes) => {
    const own = notes.filter(({ body }) => !body);
    const all = own.reduce((s, { loud }) => s + loud ** 2, 0);
    return Math.sqrt(own.reduce((s, { loud, side }) => s + loud ** 2 * side ** 2, 0) / all);
  };
  assert.ok(wide(free) > 1.6 * wide(seen), `${wide(free)} ${wide(seen)}`);
});

test("a star's chords are its elements' own lines", () => {
  near(heardAs(656.28), 415.5, 0.3, "Hα is 457 THz");
  const { lines, options } = new Run(find("starlight"), {}, { seed: 1 }).frame;
  const notes = listen("starlight", { seconds: 3 }).filter(({ body }) => !body);
  const it = options.find(({ key }) => KINDS[key].lines.length === notes.length && KINDS[key].lines.every(({ nm }, i) => Math.abs(heardAs(nm) - notes[i].pitch) < 1e-9));
  assert.ok(it, "the first chord is one of the elements on offer");
  if (it.fits) assert.ok(KINDS[it.key].lines.every(({ nm }) => lines.some((line) => Math.abs(line.nm - nm) < 0.6)));
});

test("the games answer what happens in them, and only once", () => {
  const strike = listen("bowling", { seconds: 9, fps: 30, acts: { 0: [["bowl"]] } });
  const { result } = strike.frame;
  assert.equal(strike.filter(({ pitch }) => pitch === 130).length, 1, "and one thud for the throw, though a warm-up ball was rolling");
  assert.equal(strike.filter(({ pitch }) => pitch >= 400 && pitch <= 1100).length - (result.n === result.before ? 3 : 0), result.n, "a knock for each pin");
  const putt = listen("golf", { seconds: 6, fps: 20, acts: { 1: [["putt", 3, 0]] } });
  assert.ok([2, 4].includes(putt.length), "a tap, and one answer of one note or three");
  const table = listen("sandbox", { seconds: 2, fps: 20, acts: { 3: [["find"]], 20: [["find"]] } });
  assert.deepEqual(pitches(table), [784, 1047]);
  assert.equal(table.length, 4, "the same thing twice is two sounds");
  const marks = listen("noughts", { seconds: 1, fps: 20, acts: { 1: [["mark", 0, 8]] } });
  assert.deepEqual(pitches(marks), [scale(0), scale(8)].map(Math.round));
  const atoms = listen("periodic", { params: { clock: "calm" }, seconds: 1, fps: 20, acts: { 0: [["begin"]], 2: [["drop", "1s"]], 4: [["drop", "1s"]], 6: [["drop", "1s"]], 8: [["drop", "2p"]] } });
  const [first, second, ...rest] = atoms;
  assert.ok(second.pitch < first.pitch, "helium holds its electrons more tightly than hydrogen");
  assert.equal(rest.filter(({ body }) => body === "knock").length, 1, "the full level turns the third away");
  const slide = rest.at(-1);
  assert.ok(slide.to < slide.pitch, "from 2p it falls");
  assert.equal(atoms.filter(({ pitch, to }) => !to && [262, 330, 392, 523].includes(pitch)).length, 4, "helium ends the first row");
});

// --- in a page ----------------------------------------------------------------------------------------------------------------------------------
const played = [];
let opened = 0;
const node = { connect: (to) => to };
Object.assign(globalThis, {
  AudioContext: class {
    currentTime = 0;
    sampleRate = 8000;
    state = "suspended";
    constructor() { opened++; }
    resume() { this.state = "running"; }
  },
  AudioBuffer: class { constructor({ sampleRate }) { this.sampleRate = sampleRate; } copyToChannel() {} },
  AudioBufferSourceNode: class { connect(to) { return to; } start(at) { played.push(at); } },
  ...Object.fromEntries(["GainNode", "StereoPannerNode", "DynamicsCompressorNode"].map((name) => [name, class { constructor() { Object.assign(this, node); } }])),
});
parse('<body><main><div id="a"></div><section id="b"></section></main></body>');
const shown = async () => {
  settle([$("a"), $("b")]);
  await pass(3);
};
/** A press somewhere on the page, which is all that a browser waits for. */
const pressAnywhere = () => heard.pointerup?.forEach((f) => f());
const speaker = (id) => $(id).querySelector("button.qmkit-sound");
const heardIn = async (n) => {
  played.length = 0;
  await pass(n);
  return played.length;
};

test("in somebody's page a demo is silent until its loudspeaker is pressed, and a time that is gone to makes no noise", async () => {
  const view = mount($("a"), "bell", { seed: 1, buttons: true, play: true });
  await shown();
  const b = speaker("a");
  assert.equal($("a").querySelectorAll("button").at(-1), b, "it is the last of the buttons");
  assert.deepEqual([b.attributes["aria-label"], b.attributes["aria-pressed"], view.sound], ["Sound", "false", false]);
  pressAnywhere();
  assert.deepEqual([await heardIn(20), opened], [0, 0]);
  b.click();
  assert.deepEqual([view.sound, b.attributes["aria-pressed"], opened], [true, "true", 1]);
  assert.ok((await heardIn(20)) > 8);
  played.length = 0;
  await view.seek(400);
  await view.seek(900);
  assert.equal(played.length, 0);
  view.pause();
  await pass(2);
  assert.equal(await heardIn(10), 0);
  view.play();
  b.click();
  assert.deepEqual([view.sound, await heardIn(20)], [false, 0]);
  view.destroy();
});

test("a page can start with the sound on, do without the button, or ask for the words about it", async () => {
  const quiet = mount($("a"), "bell", { buttons: true, sound: false });
  assert.equal(speaker("a"), null);
  quiet.destroy();
  const mute = mount($("a"), "tunnelling", { buttons: true, sound: true, hint: true });
  assert.deepEqual([speaker("a"), mute.sound, $("a").querySelector("div.qmkit-hint")], [null, false, null], "a demo without sound has none of it");
  mute.destroy();
  const loud = mount($("a"), "bell", { seed: 1, buttons: true, sound: true, hint: true, play: true });
  assert.equal($("a").querySelector("div.qmkit-hint"), null, "it does not need its sound");
  await shown();
  pressAnywhere();
  assert.ok((await heardIn(20)) > 8);
  loud.destroy();
});

test("on the site a demo that needs its sound starts with it and says so for a moment, until the reader has muted one", async () => {
  const words = () => $("b").querySelector("div.qmkit-hint");
  const open = (name) => place(find(name), $("b"));
  const shut = (view) => (view.destroy(), $("b").replaceChildren());
  let view = open("bell");
  assert.deepEqual([view.sound, words()], [false, null]);
  shut(view);
  assert.deepEqual(needing.map(({ name }) => name).sort(), ["bowling", "catch", "eigenstates"]);
  view = open("catch");
  assert.deepEqual([view.sound, words().textContent], [true, "Best with sound on. It starts with your first press."]);
  await shown();
  pressAnywhere();
  await new Promise((done) => setTimeout(done, 450));
  assert.equal(words(), null, "gone with the first press");
  assert.ok((await heardIn(12)) > 2);
  speaker("b").click();
  assert.equal(view.sound, false);
  shut(view);
  for (const { name } of needing) {
    view = open(name);
    assert.deepEqual([view.sound, words()], [false, null], `${name}: a muted tab stays muted`);
    if (name === "eigenstates") view.set({ sound: "on" }); // its own button does that
    else speaker("b").click();
    assert.equal(view.sound, true);
    shut(view);
    view = open(name);
    assert.deepEqual([view.sound, Boolean(words())], [true, true], name);
    view.sound = false;
    shut(view);
  }
  view = open("bell");
  view.sound = true;
  shut(view);
  view = open("bowling");
  assert.equal(view.sound, true);
  shut(view);
});

test("a slide is silent unless it asks for sound, and a picture for print takes no notice", async () => {
  const box = { width: 88, height: 56 };
  const slide = component(find("bell")).mount($("a"), { play: "on" }, box);
  assert.equal(slide.view.sound, false);
  slide.update({ play: "on", sound: "on" });
  assert.equal(slide.view.sound, true);
  slide.update({ play: "on" });
  assert.equal(slide.view.sound, false);
  slide.destroy();
  const loud = component(find("bell")).mount($("a"), { sound: "on" }, box);
  assert.equal(loud.view.sound, true);
  loud.destroy();
  assert.ok(component(find("bell")).svg({ sound: "on", time: 100 }, box).startsWith("<svg"));
  // The eigenstate sandbox has a setting of its own of that name.
  for (const [given, sound] of [[{}, "off"], [{ sound: "on" }, "on"]]) {
    const waiting = heard.pointerup.length;
    const own = component(find("eigenstates")).mount($("a"), { ...given, time: 1 }, box);
    assert.equal(own.view.params.sound, sound);
    assert.equal(heard.pointerup.length - waiting, sound === "on" ? 1 : 0, "a slide takes no presses itself, so one anywhere on the page has to do");
    own.update({ sound: "on", time: 1 });
    assert.equal(own.view.params.sound, "on");
    own.update({ time: 1 });
    assert.equal(own.view.params.sound, "off", "a step back to where nothing was said of sound is silent again");
    own.destroy();
  }
  $("a").replaceChildren();
  assert.ok(still("bell", { time: 10 }).length > 1000 && clock.now > 0 && observers.length >= 0);
});

test("each sounding demo says in its notes what is heard", () => {
  assert.equal(sounding.length, 22);
  for (const demo of sounding) assert.deepEqual(demo.notes.at(-1), ["What you hear", demo.sound.says], demo.name);
});
