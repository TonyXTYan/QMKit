// The Stern-Gerlach demo: the chances at any angle, against closed forms, atoms sent one by one, and what a hand, a finger and the keys do
// on the picture.
//
//     node tests/js/demos/stern-gerlach.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { mount, still } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { panel } from "../../../demos/kit/panel.js";
import { randomFrom } from "../../../demos/kit/run.js";
import demo, { Beam, chances, within } from "../../../demos/stern-gerlach.js";

const settings = (more = {}) => ({ ...defaults(demo), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);
const NAMES = ["first", "second", "third"];
const MIDDLES = ["keep", "rejoin", "look"];

// --- the physics ------------------------------------------------------------------------------------------------------------------------
/** The chances to go from beam to beam between magnets at two angles, in degrees, as in a textbook. */
const goes = {
  half: (a) => {
    const c = Math.cos((a * Math.PI) / 360) ** 2;
    return [[c, 1 - c], [1 - c, c]];
  },
  one: (a) => {
    const c = Math.cos((a * Math.PI) / 180);
    const [same, over, side] = [((1 + c) / 2) ** 2, ((1 - c) / 2) ** 2, (1 - c * c) / 2];
    return [[same, side, over], [side, c * c, side], [over, side, same]];
  },
};
test("any angles all the way round give the textbook's chances, for both spins and all three ways after the second", () => {
  for (const atoms of ["half", "one"]) {
    for (const [first, second, third] of [[0, 90, 0], [-120, 35, 170], [180, -180, 0], [75, -105, -75], [-5, 5, 180]]) {
      const [a, b, c] = [goes[atoms](second - first)[0], goes[atoms](third - second), goes[atoms](third - first)[0]];
      const n = a.length;
      const start = 1 / n;
      for (const middle of MIDDLES) {
        const it = chances(settings({ atoms, first, second, third, middle }));
        const wanted = { keep: b[0], rejoin: c, look: b.map((_, k) => total(a.map((v, m) => v * b[m][k]))) }[middle];
        near(it.through, start * (middle === "keep" ? a[0] : 1), 1e-14);
        it.beams.forEach((v, k) => near(v, wanted[k], 1e-14, `${atoms} ${middle} ${[first, second, third]}:`));
      }
      chances(settings({ atoms, chain: 2, first, second })).beams.forEach((v, k) => near(v, a[k], 1e-14));
      chances(settings({ atoms, chain: 1, first })).beams.forEach((v) => near(v, start, 1e-14, "nothing is known of an atom from the oven,"));
    }
  }
});
test("turning all the magnets together changes no share, and a whole turn changes nothing", () => {
  for (const atoms of ["half", "one", "classical"]) {
    for (const middle of MIDDLES) {
      const at = (by) => new Beam(settings({ atoms, middle, first: 20 + by, second: 80 + by, third: -50 + by })).frame();
      const [was, turned, whole] = [at(0), at(-110), at(360)];
      const close = atoms === "classical" ? 0.01 : 1e-12;
      for (const it of [turned, whole]) {
        near(it.expected, was.expected, close);
        near(it.through, was.through, close);
      }
    }
  }
});
for (const atoms of ["half", "one", "classical"]) {
  for (const more of [{ chain: 1, first: -70 }, { chain: 2, first: 150, second: -160 }, ...MIDDLES.map((middle) => ({ middle, first: 130, second: -150, third: 60 }))]) {
    test(`atoms fall as expected with the magnets turned: ${atoms}, ${JSON.stringify(more)}`, () => {
      const run = new Beam(settings({ atoms, ...more }), { random: randomFrom(6) });
      run.advance(40000);
      const f = run.frame();
      near(f.landed / f.n, f.through, 4 * Math.sqrt((f.through * (1 - f.through)) / f.n) + 1e-3);
      near(f.share, f.expected, 4 * f.error + 1e-3);
      // Where they are on the screen: along the last magnet, whichever way that is turned.
      const last = (run.magnets.at(-1).angle * 180) / Math.PI;
      const [y, z] = [0, 1].map((k) => total(f.dots.map((d) => d[k] ** 2)) / f.dots.length);
      const yz = total(f.dots.map(([a, b]) => a * b)) / f.dots.length;
      const lies = (Math.atan2(2 * -yz, z - y) * 90) / Math.PI;
      near(Math.sin(((lies - last) * Math.PI) / 180), 0, 0.03, "the spots lie along the last magnet,");
    });
  }
}
test("settings from before the first magnet could turn still mean the same", () => {
  const { first, ...old } = settings({ second: 60, third: 150, middle: "look" });
  assert.deepEqual(chances(old), chances({ ...old, first: 0 }));
  assert.deepEqual([defaults(demo).first, demo.params.second.value, demo.params.third.value], [0, 90, 0]);
  for (const [name, params] of Object.entries(demo.presets)) assert.equal(params.first, 0, `${name} says how the first one stands, or it would not be what it says`);
});
test("angles come round", () => {
  assert.deepEqual([0, 180, 185, -180, -185, 360, 540, -725].map(within), [0, 180, -175, 180, 175, 0, 180, -5]);
});
test("the words follow the angles between the magnets, not the one from upright", () => {
  const story = (more) => demo.tell(new Beam(settings(more)).frame(), settings(more)).story;
  for (const by of [0, 45, -90]) {
    assert.match(story({ first: by, second: by + 90, third: by }), /made them forget the first answer/);
    assert.match(story({ first: by, second: by, third: by }), /they all still are/);
    assert.match(story({ first: by, second: by + 180, third: by }), /none is left to ask/);
    assert.match(story({ first: by, second: by + 180, third: by, middle: "look" }), /nothing is forgotten/);
    assert.match(story({ first: by, second: by + 60, third: by, middle: "look" }), /enough to make it forget/);
  }
  assert.match(story({ first: 180, second: 90, third: -180 }), /made them forget/, "half a turn either way is the same");
  assert.match(story({ first: 40, second: 90, third: 0 }), /Each magnet asks along its own direction/);
});
test("chains of magnets: the textbook numbers", () => {
  const of = (more) => chances(settings(more));
  near(of({ chain: 2, second: 60 }).beams[0], 0.75, 1e-14); // cos² 30°
  near(of({}).beams[1], 0.5, 1e-14, "asking sideways forgets up,");
  near(of({}).through, 0.25, 1e-14);
  near(of({ middle: "rejoin" }).beams[0], 1, 1e-14, "beams brought together unseen change nothing,");
  near(of({ middle: "look" }).beams[0], 0.5, 1e-14, "but looking does,");
  near(of({ second: 180 }).through, 0, 1e-14);
  const one = of({ atoms: "one", chain: 2, second: 90 }).beams;
  [0.25, 0.5, 0.25].forEach((v, i) => near(one[i], v, 1e-14));
});
for (const more of [{}, { second: 60, third: 120 }, { middle: "rejoin", second: 35, third: 70 }, { middle: "look", atoms: "one", second: 50, third: 20 }, { atoms: "classical", chain: 1 }, { atoms: "classical", chain: 2, second: 60 }]) {
  test(`atoms sent one by one land as they should: ${JSON.stringify(more)}`, () => {
    const run = new Beam(settings(more), { random: randomFrom(6) });
    run.advance(60000);
    const f = run.frame();
    near(f.landed / f.n, f.through, 4 * Math.sqrt((f.through * (1 - f.through)) / f.n));
    near(f.share, f.expected, 4 * f.error);
    if (f.spots) f.spots.forEach((v, i) => near(v / f.landed, f.beams[i], 4 * Math.sqrt((f.beams[i] * (1 - f.beams[i]) + 1e-9) / f.landed)));
    near(total(f.shape) * ((2 * 1.6) / f.shape.length), 1, 0.01);
    f.fans.forEach((fan) => near(total(fan), 1, 1e-12, "the beams drawn at each magnet share out all that reach it,"));
    const wide = (2 * 1.6) / f.bins.length;
    f.bins.forEach((v, i) => near(v / f.landed, f.shape[i] * wide, 0.012));
  });
}
for (const atoms of ["half", "one", "classical"]) {
  test(`with the second magnet upside down nothing gets through, and nothing is expected: ${atoms}`, () => {
    const run = new Beam(settings({ atoms, second: 180, third: 60 }), { random: randomFrom(6) });
    run.advance(5000);
    const f = run.frame();
    assert.deepEqual([f.landed, f.share, f.expected], [0, null, null]);
    assert.ok(f.shape.every((v) => v === 0) && f.through < 1e-12 && Number.isFinite(f.error));
    const { figure, rows } = demo.tell(f, run.params);
    assert.ok(!/NaN|null|undefined/.test(JSON.stringify([figure, rows])));
  });
}
test("a classical smear is flat, where quantum atoms leave a gap", () => {
  const middle = (atoms) => {
    const { shape } = new Beam(settings({ atoms, chain: 1 })).frame();
    return shape[Math.floor(shape.length / 2)];
  };
  near(middle("classical"), 0.5, 0.02);
  assert.ok(middle("half") < 1e-6);
});

// --- on the picture ----------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div><div id="b"></div></body>');
const shown = async (n = 3) => {
  settle([$("a")]);
  await pass(n);
};
const spot = ([clientX, clientY], more = {}) => ({ pointerId: 1, pointerType: "mouse", button: 0, clientX, clientY, ...more });
/** Where the point at an angle round a magnet is on the picture. */
const place = (view, i, angle, r = 1.28) => {
  const { eye, middle, stands } = view.main.keep.scene;
  const s = stands[i];
  const x = eye.back[0] > 0 ? s.x0 + (s.after === "rejoin" || s.after === "look" ? 2.65 : 1.3) : s.x0;
  const a = (angle * Math.PI) / 180;
  return eye.put([x - middle, s.from[0] - r * Math.sin(a), s.from[1] + r * Math.cos(a)]);
};
const off = (a, b) => Math.abs(within(a - b));

for (const [words, look] of [["as it starts", {}], ["from beyond the screen", { yaw: 2.4 }], ["from the other side", { yaw: 0.7, pitch: 0.1 }]]) {
  for (const middle of MIDDLES) {
    test(`every magnet follows a hand all the way round, seen ${words}, with "${middle}"`, async () => {
      const view = mount($("a"), demo, { params: { middle }, units: 900, seed: 1 });
      view.look(look);
      await shown();
      const { canvas } = view.main;
      const by = ([x, y]) => [x / 3, y / 3]; // the picture is 900 wide on an element of 300
      for (const [i, name] of NAMES.entries()) {
        const start = view.params[name];
        const scale = view.main.keep.scene.eye.radius;
        canvas.fire("pointerdown", spot(by(place(view, i, start))));
        assert.equal(view.main.busy, true, `there is something to take hold of on the ${name}`);
        for (let turn = 10; turn <= 370; turn += 10) {
          canvas.fire("pointermove", spot(by(place(view, i, start + turn))));
          assert.ok(off(view.params[name], start + turn) <= 5, `${name}: ${view.params[name]} at ${start + turn}`);
          assert.ok(Number.isInteger(view.params[name] / 5));
          await pass(1);
        }
        canvas.fire("pointerup", spot(by(place(view, i, start + 370))));
        assert.equal(view.main.busy, false);
        near(view.main.keep.scene.eye.radius, scale, 1e-9, "the picture keeps its size under the hand,");
      }
      const was = { ...view.params };
      canvas.fire("pointermove", spot([10, 10]));
      assert.deepEqual(view.params, was, "let go, it stays");
      view.destroy();
    });
  }
}
test("seen edge on, a magnet still turns with a hand that goes across", async () => {
  const view = mount($("a"), demo, { params: { chain: 1 }, units: 900, seed: 1 });
  view.look({ yaw: 0, pitch: 0 });
  await shown();
  const [x, y] = place(view, 0, 0).map((v) => v / 3);
  view.main.canvas.fire("pointerdown", spot([x, y]));
  view.main.canvas.fire("pointermove", spot([x + 20, y]));
  assert.ok(Math.abs(view.params.first) >= 20, `${view.params.first}`);
  view.main.canvas.fire("pointerup", spot([x + 20, y]));
  view.destroy();
});
test("no atom from one setting is counted with those of another", async () => {
  const view = mount($("a"), demo, { params: { rate: 4000 }, units: 900, seed: 1 });
  let last = null;
  view.on("frame", () => {
    const { frame, params, t } = view.shown;
    const now = NAMES.map((name) => params[name]).join();
    if (last && last !== now) assert.deepEqual([t, frame.n, frame.landed, total(frame.bins), frame.dots.length, frame.latest.length], [0, 0, 0, 0, 0, 0], "a turned magnet starts the count again");
    last = now;
  });
  await shown(10);
  assert.ok(view.readings.n > 1000);
  const { canvas } = view.main;
  const at = (angle) => spot(place(view, 1, angle).map((v) => v / 3));
  canvas.fire("pointerdown", at(90));
  for (const angle of [100, 130, 160, 130]) {
    canvas.fire("pointermove", at(angle));
    const wanted = chances(view.params);
    assert.deepEqual([view.readings.expected, view.readings.through], [wanted.beams[0], wanted.through], "what is expected follows at once");
    await pass(2);
    assert.ok(view.readings.n > 0 && view.readings.n <= 900, `${view.readings.n}`);
  }
  canvas.fire("pointerup", at(130));
  const { n } = view.readings;
  canvas.fire("pointerdown", at(130));
  canvas.fire("pointermove", at(131));
  canvas.fire("pointerup", at(131));
  assert.ok(view.readings.n >= n, "a touch that turns nothing loses nothing");
  view.destroy();
});
test("a drag beside the magnets turns the view and no magnet", async () => {
  const view = mount($("a"), demo, { units: 900, seed: 1 });
  await shown();
  const [was, { yaw }] = [{ ...view.params }, view.main.table];
  view.main.canvas.fire("pointerdown", spot([100, 190]));
  view.main.canvas.fire("pointermove", spot([140, 190]));
  view.main.canvas.fire("pointerup", spot([140, 190]));
  assert.notEqual(view.main.table.yaw, yaw);
  assert.deepEqual(view.params, was);
  view.destroy();
});
test("a finger on a magnet turns it and does not scroll the page; beside it, it scrolls", async () => {
  const view = mount($("a"), demo, { units: 900, seed: 1 });
  await shown();
  const { canvas } = view.main;
  assert.equal(canvas.style.touchAction, "pan-y");
  const touch = (at) => spot(at.map((v) => v / 3), { pointerType: "touch" });
  const [x, y] = place(view, 2, 0);
  canvas.fire("pointerdown", touch([x, y - 20])); // near is near enough for a finger
  assert.ok(canvas.fire("touchstart", { cancelable: true }).stopped);
  canvas.fire("pointermove", touch(place(view, 2, 60)));
  assert.ok(canvas.fire("touchmove", { cancelable: true }).stopped);
  canvas.fire("pointerup", touch(place(view, 2, 60)));
  assert.ok(off(view.params.third, 60) <= 15, `${view.params.third}`);
  canvas.fire("pointerdown", touch([300, 570]));
  assert.ok(!canvas.fire("touchstart", { cancelable: true }).stopped);
  canvas.fire("pointercancel", touch([300, 500]));
  view.destroy();
});
test("the keys take hold of a magnet, turn it past upside down, and let go; without one they turn the view", async () => {
  const view = mount($("a"), demo, { params: { chain: 2, second: 175 }, seed: 1 });
  await shown();
  const { canvas, table } = view.main;
  const press = (key) => canvas.fire("keydown", { key }).stopped;
  const { yaw } = table;
  assert.ok(press("ArrowRight"));
  assert.notEqual(table.yaw, yaw);
  const turned = table.yaw;
  assert.ok(!press("3"), "there is no third one now");
  assert.ok(press("2"));
  press("ArrowRight");
  assert.equal(view.params.second, 180);
  press("ArrowRight");
  assert.equal(view.params.second, -175);
  press("1");
  press("ArrowLeft");
  assert.deepEqual([view.params.first, view.params.second, table.yaw], [-5, -175, turned]);
  press("Escape");
  press("ArrowLeft");
  assert.equal(view.params.first, -5);
  assert.notEqual(table.yaw, turned);
  view.destroy();
});
test("the sliders and the picture say the same", async () => {
  const view = mount($("a"), demo, { units: 900, seed: 1 });
  panel(view, $("b"));
  await shown();
  const slider = (name) => $("b").querySelector(`[data-param="${name}"]`);
  view.main.canvas.fire("pointerdown", spot(place(view, 0, 0).map((v) => v / 3)));
  view.main.canvas.fire("pointermove", spot(place(view, 0, -60).map((v) => v / 3)));
  view.main.canvas.fire("pointerup", spot(place(view, 0, -60).map((v) => v / 3)));
  assert.equal(+slider("first").value, view.params.first);
  assert.ok(off(view.params.first, -60) <= 5);
  slider("first").value = "135";
  slider("first").fire("input");
  view.main.canvas.context.words.length = 0;
  await shown();
  assert.ok(view.main.canvas.context.words.includes("135°"));
  view.destroy();
  $("b").replaceChildren();
});
test("where no hand can reach, no knobs are drawn: on a slide and in a still", async () => {
  const view = mount($("a"), demo, { hands: false, seed: 1 });
  await shown();
  assert.equal(view.main.keep.scene, undefined);
  assert.ok(!view.main.canvas.context.words.some((v) => /Drag/.test(v)));
  view.destroy();
  assert.doesNotMatch(still(demo, { time: 100 }), /Drag/);
  const live = mount($("a"), demo, { seed: 1 });
  await shown();
  assert.ok(live.main.canvas.context.words.includes("Drag a magnet to turn it"));
  live.destroy();
});
