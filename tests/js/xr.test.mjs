// The WebXR scenes, without a headset and without a graphics card: their physics against the library and the demos, what hands do, and a
// whole visit in a pretend headset. How they look is for a browser: tools/xr_film.mjs draws one, and tests/js/headset.js runs in a page too.
//
//     node tests/js/xr.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import * as qm from "../../js/qmkit.js";
import { Sculpture } from "../../demos/sculptor.js";
import { scenes } from "../../xr/all.js";
import { Hands, miss, under } from "../../xr/kit/hands.js";
import { after, fromTo, inverse, place, point, product, turnAbout, turned, unit } from "../../xr/kit/math.js";
import { Pace } from "../../xr/kit/pace.js";
import { Bell, HANDS } from "../../xr/bell.js";
import { ATOMS, BENT, Condensate, FAR, PARK, UNIT } from "../../xr/condensate.js";
import { BEAM, GAS, Lookout, Twin, WALL, potential, stepFor } from "../../xr/gas.js";
import { KEYS, Mixture, STATES } from "../../xr/mixture.js";
import { Threads } from "../../xr/threads.js";
import { media } from "../../tools/media.mjs";
import { install } from "./headset.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const all = (a, b, tolerance, words) => a.forEach((v, i) => near(v, b[i], tolerance, `${words ?? ""} [${i}]`));
const root = join(dirname(fileURLToPath(import.meta.url)), "../..");

// --- turns and places ---------------------------------------------------------------------------------------------------------------------
test("turns and matrices agree with each other", () => {
  const q = after(turnAbout([0, 1, 0], 0.7), turnAbout(unit([1, 2, -1]), -1.9));
  const v = [0.3, -1.2, 0.8];
  all(point(place([1, 2, 3], q, 2), v), turned(q, v).map((c, i) => 2 * c + i + 1), 1e-6);
  all(point(product(inverse(place([1, 2, 3], q, 2)), place([1, 2, 3], q, 2)), v), v, 1e-6);
  all(turned(fromTo([1, 0, 0], v), [1, 0, 0]), unit(v), 1e-12);
});

// --- the atom ------------------------------------------------------------------------------------------------------------------------------
const PLANET = { pp: 0.25, d2: 0.65, f3: 0.8 };
test("a mixture keeps the time and the mean place of the demo that it comes from", () => {
  const demo = new Sculpture({ s2: 0, p0: 0, pm: 0, d0: 0, f0: 0, pp: 25, d2: 65, f3: 80 });
  const mix = new Mixture(PLANET);
  near(mix.beat, demo.beat, 1e-9);
  for (let i = 0; i < 5; i++) {
    all(mix.mean, demo.mean(mix.t), 1e-9, `after ${mix.t} fs`);
    mix.advance(0.7);
  }
  near(mix.t, (3.5 * demo.beat) / 7, 1e-9);
  near(mix.scale / demo.scale, 41 / mix.natural, 0.06, "what brightness counts from"); // the demo counts in shares of the block, and looks at other places
});
test("the mean place is that of the density itself", () => {
  // Summed over a grid, with phases that no sign could give.
  const mix = new Mixture({ s2: 0.6, p0: 0.5, pp: 0.4, pm: 0.3 }, { p0: 1, pm: 3 });
  const c = mix.amplitudes;
  const [n, reach] = [64, 22];
  let whole = 0;
  const sum = [0, 0, 0];
  for (let k = 0; k < n ** 3; k++) {
    const p = [k % n, Math.floor(k / n) % n, Math.floor(k / n ** 2)].map((v) => ((2 * v + 1) / n - 1) * reach);
    let [re, im] = [0, 0];
    STATES.forEach((s, i) => {
      if (!mix.sizes[i]) return;
      const v = qm.hydrogen().psi(s, ...p);
      re += c[i][0] * v.re - c[i][1] * v.im;
      im += c[i][0] * v.im + c[i][1] * v.re;
    });
    const d = re * re + im * im;
    whole += d;
    p.forEach((v, axis) => (sum[axis] += v * d));
  }
  all(sum.map((v) => v / whole), mix.mean, 0.01);
  assert.ok(Math.hypot(...mix.mean) > 1, "and it is somewhere");
});
test("shares make a whole, a quarter turn changes no share, and an empty mixture is empty", () => {
  const mix = new Mixture(PLANET);
  const before = mix.frame().shares;
  near(before.reduce((s, v) => s + v, 0), 1, 1e-12);
  mix.turn(KEYS.indexOf("d2"));
  for (let i = 0; i < 300; i++) mix.advance(0, 0.02);
  all(mix.frame().shares, before, 1e-12);
  near(mix.phases[KEYS.indexOf("d2")], Math.PI / 2, 1e-6);
  assert.equal(mix.t, 0, "the clock stood still");
  mix.set({});
  for (let i = 0; i < 300; i++) mix.advance(0.02);
  assert.deepEqual([mix.total, mix.beat, mix.frame().used], [0, null, 0]);
  assert.ok(mix.amplitudes.flat().every((v) => v === 0));
});
test("nothing jumps when a hand brings in a level of another energy", () => {
  const mix = new Mixture({ d0: 0.8 });
  const phases = () => KEYS.map((_, i) => mix.phase(i));
  let was = phases();
  for (let i = 0; i <= 60; i++) {
    mix.size(KEYS.indexOf("s2"), i / 80);
    mix.advance(1 / 90);
    const now = phases();
    now.forEach((v, k) => assert.ok(Math.abs(Math.sin((v - was[k]) / 2)) < 0.12, `${KEYS[k]} from ${was[k]} to ${v}`));
    was = now;
  }
});

// --- hands ----------------------------------------------------------------------------------------------------------------------------------
test("a gaze that is a little off still finds the thing, and a small thing before a large one wins", () => {
  const [small, large] = [{ id: "small", at: [0.3, 0, 0], radius: 0.05, first: 1 }, { id: "large", at: [0, 0, 0], radius: 0.33 }];
  const from = [0, 0, 1.4];
  const to = (p) => ({ from, to: unit(p.map((v, i) => v - from[i])) });
  assert.equal(under([large, small], to([0.3, 0, 0])).id, "small");
  assert.equal(under([large, small], to([0.27, 0.08, 0])).id, "small", "just beside it");
  assert.equal(under([large, small], to([0, 0, 0])).id, "large");
  assert.equal(under([large, small], to([0.9, 0.9, 0])), null);
  const button = { id: "button", board: place([0, -0.5, 0.3], turnAbout([1, 0, 0], -0.6)), rect: [-0.1, -0.05, 0.2, 0.08] };
  assert.ok(miss(button, to([0, -0.5, 0.3])) < 0);
  assert.ok(miss(button, to([0.16, -0.5, 0.3])) > 0);
  assert.equal(miss(button, { from: [0, -0.5, -2], to: [0, 0, 1] }), Infinity, "not from behind");
});
test("a short still pinch is a tap, and a long one that moves is a pull", () => {
  const seen = [];
  const thing = { id: "a", at: [0, 0, 0], radius: 0.1, tap: () => seen.push("tap"), move: ({ by }) => seen.push(by[0]), let: () => seen.push("let") };
  const hands = new Hands(() => [thing]);
  const hand = (x) => ({ ray: { from: [0, 0, 1], to: [0, 0, -1] }, grip: [x, 0, 0.6], exact: false });
  hands.down(1, hand(0), 0);
  hands.move(1, hand(0.004));
  hands.up(1, 0.2);
  assert.deepEqual(seen.splice(0), ["tap", "let"]);
  hands.down(1, hand(0), 1);
  hands.move(1, hand(0.03));
  hands.move(1, hand(0.05));
  hands.up(1, 1.2);
  const [a, b, last] = seen.splice(0);
  near(a, 0.03, 1e-12);
  near(b, 0.02, 1e-12);
  assert.equal(last, "let");
  hands.down(1, hand(0), 2);
  hands.up(1, 2.1, { lost: true });
  assert.deepEqual(seen, ["let"], "a hand that is lost taps nothing");
});

// --- keeping up -----------------------------------------------------------------------------------------------------------------------------
/** A headset of 90 pictures a second whose clouds take `cost` seconds at full resolution, beside `rest` for everything else. */
const wait = (share, { cost, rest = 0.002, rate = 90 }) => Math.ceil((cost * share * share + rest) * rate) / rate;
test("clouds that take too long are drawn with fewer pixels until the frames are on time, and sharper again when there is time", () => {
  const pace = new Pace();
  for (let i = 0; i < 3000; i++) pace.tick(wait(pace.share, { cost: 0.04 }));
  assert.ok(wait(pace.share, { cost: 0.04 }) < 0.0112, `at ${pace.share}`);
  assert.ok(pace.share > 0.36, "and no blurrier than it has to be");
  const calm = pace.share;
  for (let i = 0; i < 20000; i++) pace.tick(wait(pace.share, { cost: 0.004 }));
  assert.ok(pace.share > calm && pace.share <= 0.75);
});
test("a screen that is slower by itself does not blur the clouds for nothing", () => {
  const pace = new Pace({ rate: 90 });
  for (let i = 0; i < 6000; i++) pace.tick(1 / 60);
  assert.equal(pace.share, 0.75);
  near(pace.average, 60, 0.5);
});

// --- the scenes -----------------------------------------------------------------------------------------------------------------------------
const finite = (v, at) => {
  if (typeof v === "number") assert.ok(Number.isFinite(v), at);
  else if (Array.isArray(v) || ArrayBuffer.isView(v)) v.forEach((x, i) => finite(x, `${at}[${i}]`));
};
test("every scene has settings of its own, and is as it was while they are at their usual values", () => {
  for (const scene of scenes) {
    assert.ok(Object.keys(scene.settings).length >= 2, scene.name);
    const it = scene.make();
    for (const [name, p] of Object.entries(scene.settings)) {
      assert.equal(it.given[name], p.value, `${scene.name}: ${name}`);
      for (const v of [p.min, p.max, p.value]) {
        it.tune({ [name]: v });
        assert.ok(!/undefined|NaN/.test(p.text(v)), `${scene.name}: ${name} reads ${p.text(v)}`);
        for (let k = 0; k < 5; k++) it.step(0.03, { head: [0, 0, 1.4], dt: 0.03 });
        finite(it.things({ head: [0, 0, 1.4], hot: new Set() }).balls.map((b) => b.at), name);
      }
      it.tune({ [name]: 1e9 });
      assert.equal(it.given[name], p.max, "nothing goes past what is allowed");
    }
    assert.throws(() => it.tune({ nothing: 1 }), /no setting/);
  }
});
test("worse pairs and wrong answers take S down as they should, and start a new count", () => {
  const it = new Bell({ random: chances(4) });
  it.run.fire(500);
  it.tune({ many: 5000 });
  assert.equal(it.run.n, 500, "how many are sent does not change what was counted");
  it.tune({ quality: 90, wrong: 5 });
  assert.equal(it.run.n, 0);
  near(it.run.limit, 2 * Math.SQRT2 * 0.9 * 0.81, 1e-12);
  it.run.fire(40000);
  const { S, sigmaS } = it.run.frame();
  near(S, it.run.limit, 5 * sigmaS);
  assert.match(it.tell().rows.find(([name]) => name.startsWith("Quantum"))[1], /^2\.06$/);
});
test("a rod that pushes harder takes shorter steps, the flight ends when it is told to, and a beat takes as long as asked", () => {
  const gas = new Condensate();
  const beat = gas.beat;
  gas.tune({ push: 5 });
  assert.equal(gas.beat, beat);
  gas.tune({ push: 30 });
  assert.ok(gas.beat < beat && gas.beat <= stepFor(GAS, 69));
  gas.tune({ flight: 1 });
  gas.buttons().find((b) => b.label === "Let it fly").act();
  for (let i = 0; i < 400; i++) gas.step(0.05, { head: [0, 0, 1.4], dt: 0.05 });
  assert.ok(gas.done && gas.flight >= 1 && gas.flight < 1 + 5 * beat, "at most five steps to a picture");
  const [usual, slow] = [7, 14].map((takes) => {
    const mix = new Mixture({ p0: 1, d0: 1 });
    mix.takes = takes;
    mix.advance(1);
    return mix.t;
  });
  near(usual / slow, 2, 1e-9);
});
for (const scene of scenes) {
  test(`${scene.name}: says what it is, and lists only what can be drawn`, () => {
    assert.match(scene.name, /^[a-z][a-z0-9-]*$/);
    assert.ok(scene.line.length <= 90, `its line is ${scene.line.length} letters long`);
    for (const part of ["words", "headset", "flat", "notes"]) assert.ok(scene[part].length, part);
    media();
    for (const end of ["mp4", "webp"]) assert.ok(existsSync(join(root, "xr/thumbs", `${scene.name}.${end}`)), "run tools/xr_film.mjs for its card");
    const it = scene.make();
    const press = (i) => it.buttons({ vr: true })[i]?.act();
    for (let i = 0; i <= it.buttons({ vr: true }).length; i++) {
      for (let k = 0; k < 40; k++) it.step(0.03, { head: [0.4, 0.1, 1.2], vr: true, dt: 0.03 });
      const seen = it.things({ head: [0.4, 0.1, 1.2], hot: new Set() });
      for (const kind of ["fogs", "lines", "balls", "boards"]) for (const [k, one] of seen[kind].entries()) for (const [name, v] of Object.entries(one)) finite(v, `${kind}[${k}].${name}`);
      assert.equal(new Set(seen.boards.map((b) => b.id)).size, seen.boards.length, "no two boards share a name");
      const { story, rows } = it.tell({ vr: true });
      assert.ok(!/NaN|undefined|Infinity/.test(JSON.stringify([story, rows])), JSON.stringify(rows));
      press(i);
    }
  });
}

test("all that a scene's page loads has one mark, so that a browser never mixes it with an earlier version", { skip: process.platform === "win32" }, () => {
  const out = mkdtempSync(join(tmpdir(), "qmkit-xr-"));
  try {
    execFileSync("bash", [join(root, "tools/build_xr.sh"), out], { stdio: "ignore" });
    const marks = new Set();
    for (const file of readdirSync(out, { recursive: true }).map(String).filter((f) => /\.(js|html)$/.test(f))) {
      const text = readFileSync(join(out, file), "utf8");
      const loads = file.endsWith(".js") ? [...text.matchAll(/^(?:import|export|}) ?(?:.*?from )?"(\..*?)"/gm)] : [...text.matchAll(/ (?:src|href)="(?!https:)([^"]*\.(?:js|css)[^"]*)"/g)];
      for (const [, to] of loads) {
        const [path, mark] = to.split("?v=");
        assert.ok(existsSync(join(out, dirname(file), path)), `${file} needs ${to}`);
        assert.ok(join(out, dirname(file), path).startsWith(out), `${file} takes ${to} from elsewhere`);
        marks.add(mark);
      }
    }
    assert.equal(marks.size, 1);
    assert.match([...marks][0], /^[0-9a-f]{10}$/);
  } finally {
    rmSync(out, { recursive: true });
  }
});

// --- a visit ----------------------------------------------------------------------------------------------------------------------------------
/** WebGL that agrees to everything and draws nothing. */
const glass = (canvas, seen = []) => new Proxy({ canvas, enable: (what) => seen.push(["enable", what]), disable: (what) => seen.push(["disable", what]), drawArrays: () => seen.push(["draw"]) }, {
  get: (it, name) => {
    if (name in it) return it[name];
    if (/^[A-Z_0-9]+$/.test(name)) return name;
    if (name === "getParameter") return () => 8;
    if (name === "getProgramParameter" || name === "getShaderParameter") return () => true;
    if (name === "isContextLost") return () => false;
    return () => ({});
  },
});
test("a ball inside a cloud is drawn without regard to the depth of the cloud's middle, and any other ball with it", async () => {
  const { Things } = await import("../../xr/kit/things.js");
  const seen = [];
  const things = new Things(glass({}, seen));
  const tests = (ball) => {
    seen.length = 0;
    things.ball({ matrix: [], eye: [0, 0, 1] }, { at: [0, 0, -1], radius: 0.01, tint: [1, 1, 1, 1], ...ball });
    return seen.filter(([what, it]) => what === "draw" || it === "DEPTH_TEST").at(-2)[0];
  };
  assert.equal(tests({ inside: true }), "disable");
  assert.equal(tests({}), "enable");
});
// --- the Bell test ------------------------------------------------------------------------------------------------------------------------
/** Always the same chances, so that a test that passes goes on passing. */
const chances = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
const pass = (scene, seconds) => { for (let i = 0; i < 60 * seconds; i++) scene.step(1 / 60, { head: [0, 0, 1.4] }); };
const press = (scene, label) => scene.buttons().find((b) => b.label === label).act();
test("quantum pairs pass 2 by what the library predicts, and no arrows do at any angles", () => {
  const scene = new Bell({ random: chances(5) });
  press(scene, "Many at once");
  pass(scene, 60);
  const { n, S, sigmaS } = scene.run.frame();
  assert.ok(n > 24000 && n < 24300, `${n} pairs in a minute`);
  near(S, 2 * Math.SQRT2, 4 * sigmaS);
  assert.ok(S - 2 > 20 * sigmaS);
  assert.match(scene.tell().story, /standard errors above 2/);
  press(scene, "Give them arrows");
  const random = chances(6);
  for (let i = 0; i < 25; i++) {
    scene.set(i ? HANDS.map(() => 5 * Math.floor(72 * random())) : scene.angles);
    scene.run.fire(3000);
    assert.ok(scene.run.limit <= 2 + 1e-9);
    const its = scene.run.estimate();
    assert.ok(its.S < 2 + 4 * its.sigmaS, `${its.S} at ${scene.angles}`);
  }
});
test("a pair with arrows answers by its arrows, and a quantum pair has none", () => {
  const scene = new Bell({ random: chances(7) });
  pass(scene, 0.5);
  assert.equal(scene.flying[0].hidden, null);
  press(scene, "Give them arrows");
  scene.set([20, 110, 70, 340]);
  let was = null;
  for (let seen = 0; seen < 60; seen++) {
    for (let i = 0; !scene.landed || scene.landed.hidden === was; i++) {
      assert.ok(i < 100, "another pair lands");
      pass(scene, 0.1);
    }
    const { setting, outcome, hidden } = scene.landed;
    was = hidden;
    const points = (side, angle) => Math.cos((angle * Math.PI) / 180 - hidden - side * Math.PI) > 0; // the right one's arrow is the other way round
    assert.equal(outcome < 2, points(0, scene.angles[setting >> 1]));
    assert.equal(outcome % 2 === 0, points(1, scene.angles[2 + (setting & 1)]));
  }
});
test("a hand turns its own setting, and what was counted before does not count for the new one", () => {
  const scene = new Bell({ random: chances(8) });
  scene.spin(0.5, 0.2);
  press(scene, "Many at once");
  pass(scene, 2);
  assert.ok(scene.run.n > 700);
  const hands = new Hands(() => scene.grips());
  HANDS.forEach(([name], i) => {
    const was = [...scene.angles];
    const { at } = scene.grips()[i];
    const from = [0, 0, 1.6];
    const ray = (p) => ({ ray: { from, to: unit(p.map((v, k) => v - from[k])) }, exact: true });
    assert.equal(hands.down(1, ray(at), 0)?.id, name);
    scene.set(was.map((v, k) => (k === i ? (v + 40) % 360 : v)));
    const goal = scene.grips()[i].at;
    scene.set(was);
    scene.run.fire(100);
    for (let s = 1; s <= 10; s++) hands.move(1, ray(at.map((v, k) => v + ((goal[k] - v) * s) / 10)));
    hands.up(1, 1);
    assert.deepEqual(scene.angles, was.map((v, k) => (k === i ? (v + 40) % 360 : v)), name);
    assert.equal(scene.run.n, 0);
  });
});

test("a pointer that points past a dial, or away from it, turns nothing", () => {
  const scene = new Bell({ random: chances(9) });
  const [hand] = scene.grips();
  hand.take();
  const was = [...scene.angles];
  for (const to of [[0, 0, 0.01], [0.3, 0.2, 1], [1, 0, 0], [0.1, 0, -1e-4]]) {
    hand.move({ by: [0, 0, 0], ray: { from: [-0.76, 0.05, 0.2], to } });
    assert.deepEqual(scene.angles, was, `${to}`);
  }
  hand.move({ by: [0, 0, 0], ray: { from: [-0.76, -0.13, 0.2], to: [0.2, 0, -0.2] } });
  assert.equal(scene.angles[0], 90);
});
test("what the board shows is of one moment, and an answer is not shown at settings that did not give it", () => {
  const scene = new Bell({ random: chances(10) });
  const shown = () => {
    const { rows } = scene.tell();
    scene.things({ head: [0, 0, 1.4], hot: new Set() });
    return rows.filter(([name]) => name.startsWith("Agreement")).map(([, v]) => v);
  };
  assert.deepEqual(shown(), ["–", "–", "–", "–"]);
  scene.run.fire(100); // counted since, and not yet news
  assert.deepEqual(shown(), ["–", "–", "–", "–"]);
  const marks = JSON.parse(scene.things({ head: [0, 0, 1.4], hot: new Set() }).boards.find((b) => b.id === "count").key)[0][0];
  assert.ok(marks.every(([, , sigma]) => sigma === null), "nor does the picture mark it");
  pass(scene, 0.3);
  assert.ok(shown().every((v) => v !== "–"));

  while (!scene.landed) scene.step(1 / 60, { head: [0, 0, 1.4] });
  assert.ok(scene.landed.age < 1 / 60, `it has only just landed: ${scene.landed.age}`);
  press(scene, "All alike");
  assert.equal(scene.landed, null);
});

async function visit(scene, options) {
  const words = new Proxy({ canvas: {}, measureText: (t) => ({ width: 500 * t.length }) }, { get: (it, name) => it[name] ?? (() => {}), set: () => true });
  globalThis.document = { hidden: false, addEventListener() {}, createElement: () => ({ getContext: () => words }) };
  globalThis.IntersectionObserver = class { observe() {} };
  globalThis.requestAnimationFrame = () => 0;
  globalThis.cancelAnimationFrame = () => {};
  globalThis.devicePixelRatio = 1;
  const headset = install(globalThis, options);
  const canvas = Object.assign(new EventTarget(), { style: {}, width: 300, height: 200, clientWidth: 300, clientHeight: 200 });
  canvas.getContext = () => (canvas.gl ??= glass(canvas));
  const { Room } = await import("../../xr/kit/room.js");
  const room = new Room(canvas, scene.make());
  const world = (p) => point(room.stage, p);
  const run = (n) => { for (let i = 0; i < n; i++) headset.step(); };
  const press = (label) => {
    const b = room.pressable().find((t) => t.id === `button ${label}`);
    assert.ok(b, `there is a button ${label}`);
    const [x, y, w, h] = b.rect;
    const hand = headset.pinch(world(point(b.board, [x + w / 2, y + h / 2, 0])));
    run(2);
    hand.open();
    run(1);
  };
  return { room, headset, world, run, press };
}
test("a visit: the scene stands before the viewer and stays there, answers to pinches, and lets go", async () => {
  const { Room } = await import("../../xr/kit/room.js");
  const { room, headset, world, run, press } = await visit(scenes[0]);
  assert.ok(await Room.offered());
  headset.head = [1, 1.2, 2];
  headset.yaw = Math.PI / 2; // facing −x
  await room.enter();
  assert.ok(!(headset.wanted.optionalFeatures ?? []).includes("hand-tracking"), "asked for, the headset would stop showing the viewer's own hands");
  run(3);
  const [x, y, z] = world([0, 0, 0]);
  near(Math.hypot(x - 1, z - 2), 1.4, 1e-3);
  near(x, -0.4, 1e-3);
  near(y, 1.2, 0.2);
  headset.head = [0.7, 1.3, 2.2];
  headset.yaw = 1;
  run(5);
  all(world([0, 0, 0]), [x, y, z], 1e-9, "it does not follow the head");

  const mix = room.scene.mix;
  const i = KEYS.indexOf("p0");
  const { at } = room.scene.grips()[i];
  const hand = headset.pinch(world(at));
  run(2);
  const inwards = unit(world([0, 0, 0]).map((v, k) => v - world([at[0], at[1], 0])[k]));
  for (let k = 0; k < 20; k++) {
    hand.move(inwards.map((v) => 0.005 * v));
    run(1);
  }
  hand.open();
  run(1);
  // What fingers hold moves 1.4 times as far as they do, and the first 18 mm only tell a pull from a tap.
  assert.ok(mix.sizes[i] > ((0.1 * 1.4) - 0.03) / 0.18 && mix.sizes[i] <= (0.1 * 1.4) / 0.18, `a tenth of a metre of pull: ${mix.sizes[i]}`);
  const tapped = headset.pinch(world(room.scene.grips()[i].at));
  run(3);
  tapped.open();
  assert.equal(mix.goal.quarters[i], 1);

  const hands = [0.06, -0.06].map((side) => headset.pinch(world([side, 0, 0]), { hand: [0.7 + side, 0.9, 1.9] }));
  run(2);
  for (let k = 0; k < 12; k++) {
    hands[0].move([0.01, 0, 0]);
    hands[1].move([-0.01, 0, 0]);
    run(1);
  }
  hands.forEach((h) => h.open());
  assert.ok(room.scene.scale > 1.7, `apart by three times: ${room.scene.scale}`);

  press("Empty");
  run(400);
  assert.ok(mix.total < 1e-9);
  press("Pause");
  assert.equal(room.playing, false);
  headset.head = [3, 1.6, 0];
  press("Bring it here");
  run(1);
  near(Math.hypot(world([0, 0, 0])[0] - 3, world([0, 0, 0])[2]), 1.4, 1e-3);
  press("Leave VR");
  assert.equal(room.session, null);
  assert.ok(room.visit.rate > 85);
});
test("for someone who asked for less motion a scene stands still until Play is pressed", async () => {
  const before = globalThis.matchMedia;
  globalThis.matchMedia = (query) => ({ matches: query.includes("reduced-motion: reduce") });
  try {
    const { room } = await visit(scenes[0]);
    assert.equal(room.playing, false);
    const play = room.buttons().find((b) => b.label === "Play");
    play.act();
    assert.equal(room.playing, true);
  } finally {
    globalThis.matchMedia = before;
  }
  assert.equal((await visit(scenes[0])).room.playing, true);
});
test("a headset that cannot say where the floor is still works", async () => {
  const { room, world, run } = await visit(scenes[0], { floor: false });
  await room.enter();
  run(3);
  near(Math.hypot(...[0, 2].map((i) => world([0, 0, 0])[i])), 1.4, 1e-3);
});

// --- the gas --------------------------------------------------------------------------------------------------------------------------------
// `Twin` does the sums of the graphics card in plain JavaScript. tests/js/xr_gas.html compares the two in a browser.
const calm = { lift: 1, damping: 0, mu: 1.5 };
test("a gas whose atoms ignore each other swings like a pendulum, and keeps its atoms", () => {
  const gas = new Twin({ ...calm, n: 22, reach: 4.4, push: 0 }).fill((x, y, z) => [Math.exp(-((x - 0.9) ** 2 + y * y + z * z) / 2), 0]);
  const first = gas.mean((x) => x);
  const steps = Math.round(1.2 / gas.dt);
  for (let k = 1; k <= 3; k++) {
    gas.step(steps);
    const { mean, all } = gas.mean((x) => x);
    near(mean, first.mean * Math.cos(k * steps * gas.dt), 0.02);
    near(all / first.all, 1, 0.01);
  }
});
/** The lowest state of a round trap by itself, along r alone: another way to the same answer. Returns ∫|ψ|² and ⟨r²⟩. */
function round(mu, { n = 120, far = 5.2 } = {}) {
  const h = far / n;
  const r = Float64Array.from({ length: n }, (_, i) => (i + 1) * h);
  let u = r.map((v) => v * Math.sqrt(Math.max(mu - (v * v) / 2, 0)));
  for (let s = 0; s < 9000; s++) {
    u = u.map((v, i) => {
      const bend = ((u[i - 1] ?? 0) - 2 * v + (u[i + 1] ?? 0)) / (h * h);
      return v - 0.4 * h * h * (-0.5 * bend + (r[i] ** 2 / 2 + (v / r[i]) ** 2 - mu) * v);
    });
  }
  const all = u.reduce((s, v) => s + v * v, 0);
  return { all: 4 * Math.PI * h * all, r2: u.reduce((s, v, i) => s + (v * r[i]) ** 2, 0) / all };
}
test("atoms that push each other settle into the lowest state, and stay there", () => {
  const exact = round(5);
  const gas = new Twin({ ...calm, n: 30, reach: 4.6, mu: 5 }).fill((x, y, z) => [Math.sqrt(Math.max(5 - (x * x + y * y + z * z) / 2, 0)), 0]);
  const wide = () => gas.mean((x, y, z) => x * x + y * y + z * z);
  gas.step(170, true);
  near(wide().all / exact.all, 1, 0.01);
  near(wide().mean, exact.r2, 0.02);
  gas.step(20);
  near(wide().mean, exact.r2, 0.03);
});
test("the number of atoms on the board is that of the gas in its trap", () => {
  const { mu, lift } = GAS;
  const gas = new Twin({ ...GAS, n: 34, reach: 5.2 }).fill((x, y, z) => [Math.sqrt(Math.max(mu - (x * x + (lift * y) ** 2 + z * z) / 2, 0)), 0]);
  gas.step(80, true);
  const many = ((8 * Math.PI) / 15) * mu * (2 * mu) ** 1.5 / lift; // of a gas that bends for nothing
  near(gas.mean(() => 1).all / many, BENT, 0.01);
  const trap = qm.condensate.trap({ atoms: ATOMS / BENT, axial: lift / UNIT.time, radial: 1 / UNIT.time, a: 7.512e-9, m: 6.6464731e-27, hbar: qm.units.SI.hbar });
  near((trap.chemical(1) * UNIT.time) / qm.units.SI.hbar, mu, 1e-6);
  near(ATOMS, 29930, 40);
  near(UNIT.length * 1e6, 7.107, 1e-3);
});
test("two halves that fly into each other make stripes as far apart as two waves would", () => {
  // Too few atoms to push: two packets from ±d, each as wide as the trap would have it. After a time t the stripes are πt/d apart.
  const d = 1.7;
  const gas = new Twin({ ...calm, n: 44, reach: 6.2, push: 0, damping: 0 });
  gas.tools.trap = 0;
  for (const [turn, middle] of [[1, "bright"], [-1, "dark"]]) {
    gas.fill((x, y, z) => [(Math.exp(-((x - d) ** 2) / 0.72) + turn * Math.exp(-((x + d) ** 2) / 0.72)) * Math.exp(-(y * y + z * z) / 2), 0]);
    const steps = Math.round(1.1 / gas.dt);
    gas.step(steps);
    const t = steps * gas.dt;
    const { n } = gas;
    const row = Array.from({ length: n }, (_, i) => {
      const q = ((n / 2) * n + n / 2) * n + i;
      return gas.re[q] ** 2 + gas.im[q] ** 2;
    });
    // Compared with the exact answer for packets that spread freely.
    const s2 = 0.36;
    const exact = (x) => {
      const w = [1, t / s2]; // 1 + it/σ²
      const size = w[0] ** 2 + w[1] ** 2;
      const one = (c) => {
        const e = (-((x - c) ** 2) / (2 * s2)) / size;
        return [Math.exp(e) * Math.cos(-e * w[1]), Math.exp(e) * Math.sin(-e * w[1])];
      };
      const [a, b] = [one(d), one(-d)];
      return (a[0] + turn * b[0]) ** 2 + (a[1] + turn * b[1]) ** 2;
    };
    const wanted = row.map((_, i) => exact(gas.at(i)));
    const scale = Math.max(...row) / Math.max(...wanted);
    row.forEach((v, i) => near(v / Math.max(...row), (wanted[i] * scale) / Math.max(...row), 0.06, `${middle} at ${gas.at(i).toFixed(2)}:`));
  }
});
/** A block of ψ given by a function of the block's own points, looked through from end to end. */
function threadsOf(f, { n = 32, dense = 0.1 } = {}) {
  const threads = new Threads(n);
  for (let k = 0, q = 0; k < n; k++) for (let j = 0; j < n; j++) for (let i = 0; i < n; i++, q += 2) threads.data.set(f(i, j, k), q);
  threads.look(0, n, dense);
  return threads;
}
test("a vortex is found where the gas has one, a line or a ring, and only there", () => {
  const soft = (x, y) => [x, y].map((v) => v / Math.hypot(x, y, 1));
  const [line, ring] = [threadsOf((x, y) => soft(x - 14.3, y - 17.8)), threadsOf((x, y, z) => soft(Math.hypot(x - 15.5, y - 15.5) - 8, z - 15.2))];
  const one = line.find();
  assert.equal(one.many, 1);
  assert.ok(one.pieces.length > 20);
  for (const p of one.pieces.flat()) all(p.slice(0, 2), [14.3, 17.8], 0.05, "the line");
  const two = ring.find();
  assert.equal(two.many, 1);
  for (const [x, y, z] of two.pieces.flat()) {
    near(Math.hypot(x - 15.5, y - 15.5), 8, 0.08, "the ring's radius");
    near(z, 15.2, 0.05, "the ring's height");
  }
  const round = two.pieces.reduce((sum, [a, b]) => sum + Math.hypot(...a.map((v, i) => v - b[i])), 0);
  near(round, 2 * Math.PI * 8, 1.5, "once round the ring");
  // Gone from the block, gone from the list. And no gas, no vortex, however its phase runs.
  line.data.fill(1);
  line.look(0, 32, 0.1);
  assert.equal(line.find().pieces.length, 0);
  assert.equal(threadsOf((x, y) => soft(x - 14.3, y - 17.8).map((v) => 0.01 * v)).find().pieces.length, 0);
  assert.equal(threadsOf((x) => [Math.cos(x), Math.sin(x)]).find().pieces.length, 0);
});
test("the rod waits where there is no gas, however far the halves are pulled apart", () => {
  for (let apart = 0; apart <= FAR; apart += 0.1) assert.ok(potential(PARK[0], 0, PARK[1], { apart, trap: 1, beam: PARK, push: 0 }, GAS) > 1.1 * GAS.mu, `${apart}`);
});
test("a gas that is read in slabs shows no vortex that no moment of it had", () => {
  // Two moments of the same calm gas, whose phases differ so that a turn stands wherever one is laid on the other.
  const n = 80;
  const at = (phase) => (x) => [Math.cos(phase(x)), Math.sin(phase(x))];
  const [a, b] = [at(() => 0), at((x) => Math.PI + 0.07 * (x - 39.5))];
  for (const f of [a, b]) assert.equal(threadsOf(f, { n, dense: 0.84 }).find().many, 0);
  const slab = (threads, f, from) => { for (let k = from, q = 2 * from * n * n; k < from + 8; k++) for (let j = 0; j < n; j++) for (let i = 0; i < n; i++, q += 2) threads.data.set(f(i, j, k), q); };
  const mixed = threadsOf(a, { n, dense: 0.84 });
  slab(mixed, b, 0);
  mixed.look(-1, 8, 0.84);
  assert.equal(mixed.find().many, 1, "laid on each other they do have one");

  const threads = new Threads(n);
  for (const f of [a, b, a]) for (let from = 0; from < n; from += 8) {
    slab(threads, f, from);
    const all = threads.gather(from, 8, 0.84);
    if (from + 8 < n) assert.equal(all, null, "nothing is said before the last slab");
    else assert.deepEqual([all.many, all.pieces.length], [0, 0]);
  }
  // And one that is there is found as it would be in the whole block at once.
  const real = (x, y) => [x - 30.3, y - 41.6].map((v) => v / Math.hypot(x - 30.3, y - 41.6, 1));
  let last;
  for (let from = 0; from < n; from += 8) {
    slab(threads, real, from);
    last = threads.gather(from, 8, 0.1);
  }
  const whole = threadsOf(real, { n }).find();
  assert.equal(last.many, 1);
  assert.equal(last.pieces.length, whole.pieces.length);
});
/** The scene with a gas that only counts its steps. */
function counted(rate, seconds, script = {}) {
  const scene = new Condensate();
  let steps = 0;
  scene.gas = { tools: {}, dt: stepFor(GAS), step: (n) => (steps += n) };
  const press = (label) => scene.buttons().find((b) => b.label === label).act();
  for (let i = 0; i < rate * seconds; i++) {
    if (script[i]) press(script[i]);
    scene.step(1 / rate, { head: [0, 0, 1.4], dt: 1 / rate });
  }
  return { scene, time: steps * scene.gas.dt };
}
test("the tools and the clock keep to the time that the gas was given, however slow the pictures are", () => {
  for (const rate of [15, 30, 60, 90, 120]) {
    const { scene, time } = counted(rate, 4, { 0: "Stir it", [rate]: "Pull it apart" });
    near(scene.t, time, 1e-9, `at ${rate} pictures a second`);
    near(scene.stirring, time, 1e-9);
    assert.ok(scene.apart <= 1.1 * time);
  }
  assert.ok(counted(15, 4).time < 0.6 * counted(60, 4).time, "what a slow graphics card cannot bear is left out");
});
test("the rod stirs a half as it stirs the whole, can be put back where it waits, and stirs nothing there", () => {
  for (const [split, at, stirs] of [[false, [1, 1], true], [true, [3.5, 0], true], [true, [-3.5, 2], true], [true, [0, 0], false], [false, null, false], [true, null, false]]) {
    const { scene } = counted(60, 6, split ? { 0: "Pull it apart" } : {});
    assert.equal(scene.stirred, false, "it waits");
    if (at) scene.beam = scene.goal = at;
    scene.step(1 / 60, { head: [0, 0, 1.4], dt: 1 / 60 });
    assert.equal(scene.stirred, stirs, `${split ? "a half" : "the whole"}, at ${at}`);
  }
  const scene = new Condensate();
  const rod = scene.grips()[0];
  rod.move({ by: [0, 0, 0] });
  all(scene.goal, PARK, 1e-9, "a first touch moves nothing");
  for (let i = 0; i < 40; i++) rod.move({ by: [0.02, 0, 0] });
  assert.ok(scene.goal[0] > 0);
  for (let i = 0; i < 80; i++) rod.move({ by: [-0.02, 0, 0] });
  near(Math.hypot(...scene.goal), Math.hypot(...PARK), 1e-9);
});
test("ψ is read back only when it has changed", () => {
  const n = 16;
  let [saves, reads] = [0, 0];
  const gl = new Proxy({}, { get: (_, name) => (name === "clientWaitSync" ? () => gl.ALREADY_SIGNALED : name === "readPixels" ? () => reads++ : name === "getBufferSubData" ? (a, b, to) => to.fill(1) : /^[A-Z]/.test(name) ? name : () => ({})) });
  const gas = { gl, gas: { n }, saved: { frames: Array(n / 4).fill({}) }, moment: 0, save: () => saves++ };
  const lookout = new Lookout(gas);
  const look = (times) => { for (let i = 0; i < times; i++) lookout.look(0.1); };
  look(20);
  assert.deepEqual([saves, reads, lookout.rounds], [1, n, 1], "one moment, once");
  gas.moment++;
  look(20);
  assert.deepEqual([saves, reads, lookout.rounds], [2, 2 * n, 2]);
  lookout.reset();
  assert.equal(lookout.threads.passes.size, 0);
  look(20);
  assert.equal(saves, 3, "and again after a new start");
});
test("what is let go stays as far apart as it was then", () => {
  const { scene } = counted(60, 6, { 0: "Pull it apart", 10: "Let it fly" });
  assert.ok(scene.done);
  assert.ok(scene.apart > 0 && scene.apart < 0.3 && !scene.halves, `${scene.apart}`);
  assert.doesNotMatch(scene.tell().story, /Two clouds/);
  assert.ok(counted(60, 8, { 0: "Pull it apart", 170: "Let it fly" }).scene.halves);
});
test("a step is short enough not to run away", () => {
  assert.ok(stepFor(GAS) * (8 / ((2 * GAS.reach) / GAS.n) ** 2 + 30 + BEAM.push + WALL.push + GAS.mu) < 2);
});
