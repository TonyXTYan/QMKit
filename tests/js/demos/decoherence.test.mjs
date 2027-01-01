// Noise on one qubit: the ball's image by the library against the closed forms of docs/decoherence.md, the single qubits against the image, and the picture.
//
//     node tests/js/demos/decoherence.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { layoutOf, noiseOf, purityText, shownBy, storyOf } from "../../../demos/decoherence.js";
import { find } from "../../../demos/all.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { ballCloud, thickness } from "../../../demos/parts/ball-image.js";
import { Globe } from "../../../demos/kit/globe.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { draw } from "../../../demos/kit/pictures.js";
import { AXES, LUCK, Single, arrowOf, imageOf, jumpsOf, meanOf, moved, pathOf, pointAt, shakeOf, throwLuck, turningBy, volumeOf } from "../../../demos/parts/qubit-noise.js";
import { $, parse, run as pass, settle } from "../page.mjs";
import { asFile, fromFile } from "../../../demos/kit/share.js";
import { asLink } from "../../../demos/kit/advanced.js";
import { read } from "../../../demos/kit/given.js";
import { mount } from "../../../demos/index.js";
import { html } from "../../../demos/kit/tex.js";
import { lindblad } from "../../../js/qmkit.js";

const { PI, abs, cos, exp, hypot, max, sin, sqrt } = Math;
const near = (a, b, by, words = "") => assert.ok(abs(a - b) <= by, `${words} got ${a}, wanted ${b} to ${by}`);
const all = (a, b, by, words) => a.forEach((v, k) => near(v, b[k], by, `${words} [${k}]`));
/** Points all over the ball, inside it too. */
const points = (n) => Array.from({ length: n }, (_, i) => {
  const z = 1 - (2 * i + 1) / n;
  return [sqrt(1 - z * z) * cos(2.4 * i), sqrt(1 - z * z) * sin(2.4 * i), z].map((v) => v * (i % 3 ? 1 : 0.6));
});

test("each kind of noise takes the arrow where its closed form says", () => {
  for (const rate of [0.3, 2]) for (const t of [0, 0.4, 3, 12]) {
    const keep = exp(-rate * t);
    for (const v of points(20)) {
      const [x, y, z] = v;
      all(moved(imageOf({ depolarise: rate }, t), v), [keep * x, keep * y, keep * z], 1e-12, "depolarising");
      for (const axis of AXES) all(moved(imageOf({ dephase: rate, axis }, t), v), v.map((q, k) => (AXES[k] === axis ? q : keep * q)), 1e-12, `dephasing about ${axis}`);
      for (const warm of [0, 0.2, 0.5]) {
        const end = 1 - 2 * warm;
        all(moved(imageOf({ damp: rate, warm }, t), v), [sqrt(keep) * x, sqrt(keep) * y, end + keep * (z - end)], 1e-12, `damping, ${warm}`);
      }
    }
  }
});

test("turning goes with the clock, once in 1/turning, and with everything at once the times are T1 and T2", () => {
  const noise = { dephase: 0.4, depolarise: 0.25, damp: 0.6, warm: 0.1, turning: 0.7 };
  const t = 0.9;
  const [across, along] = [exp(-(0.4 + 0.25 + 0.3) * t), exp(-(0.25 + 0.6) * t)];
  const a = -2 * PI * 0.7 * t;
  const settled = (0.6 * 0.8) / (0.25 + 0.6);
  for (const [x, y, z] of points(12)) {
    all(moved(imageOf(noise, t), [x, y, z]), [across * (x * cos(a) - y * sin(a)), across * (x * sin(a) + y * cos(a)), settled + along * (z - settled)], 1e-12, "at once");
  }
});

test("a state sent through the library by itself lands on the image", () => {
  const noise = { dephase: 0.5, axis: "x", depolarise: 0.1, damp: 0.7, warm: 0.3, turning: 1.3 };
  for (const [x, y, z] of points(9)) {
    const rho = { re: [(1 + z) / 2, x / 2, x / 2, (1 - z) / 2], im: [0, -y / 2, y / 2, 0] };
    all(arrowOf(rho), [x, y, z], 1e-15, "there and back");
    const [one] = lindblad.evolve({ H: turningBy(1.3), jumps: jumpsOf(noise), rho, times: [1.7] });
    all(moved(imageOf(noise, 1.7), [x, y, z]), arrowOf(one), 1e-12, "one state");
  }
});

test("no state leaves the ball, and what is left of its volume is the product of the three", () => {
  for (const noise of [{ dephase: 1 }, { depolarise: 1 }, { damp: 1 }, { damp: 1, warm: 0.3 }, { dephase: 0.7, axis: "y", depolarise: 0.2, damp: 0.4, turning: 0.6 }]) {
    for (const t of [0.05, 0.7, 4]) for (const v of points(60)) assert.ok(hypot(...moved(imageOf(noise, t), v)) <= 1 + 1e-12);
  }
  near(volumeOf(imageOf({ dephase: 0.8 }, 1.5)), exp(-2 * 0.8 * 1.5), 1e-12);
  near(volumeOf(imageOf({ depolarise: 0.8 }, 1.5)), exp(-3 * 0.8 * 1.5), 1e-12);
  near(volumeOf(imageOf({ damp: 0.8 }, 1.5)), exp(-2 * 0.8 * 1.5), 1e-12);
  // From state 1 the arrow passes the centre when half is gone, and is whole again at the end.
  const from1 = (t) => moved(imageOf({ damp: 0.8 }, t), [0, 0, -1])[2];
  near(from1(Math.LN2 / 0.8), 0, 1e-12);
  near(from1(60), 1, 1e-12);
});

test("the way of the arrow, step after step, is where one long step ends", () => {
  const noise = { dephase: 0.9, axis: "x", depolarise: 0.2, damp: 0.5, warm: 0.1, turning: 1.1 };
  const start = pointAt(1.1, 0.4);
  const path = pathOf(noise, start, 6, 120);
  assert.equal(path.length, 121);
  for (const k of [0, 1, 37, 120]) all(path[k], moved(imageOf(noise, (6 * k) / 120), start), 1e-11, `step ${k}`);
});

test("the single qubits stay pure, and their average is the arrow to within what so many can tell", () => {
  const start = pointAt(1.9, 0.8);
  const kinds = [{ dephase: 0.8 }, { dephase: 0.8, axis: "x" }, { depolarise: 0.8 }, { damp: 0.8 }, { damp: 0.8, warm: 0.3 }, { dephase: 0.4, turning: 0.9 }, { dephase: 0.5, depolarise: 0.3, damp: 0.6, warm: 0.1, axis: "y", turning: 0.6 }];
  const SAMPLES = 12;
  const lucks = Array.from({ length: SAMPLES }, (_, seed) => throwLuck(randomFrom(seed + 11)));
  const n = SAMPLES * LUCK.qubits;
  for (const noise of kinds) for (const t of [0.6, 2.013, 5]) {
    const sum = [0, 0, 0];
    for (const luck of lucks) {
      const dots = new Single(luck, noise, start, 5, LUCK.qubits).at(t);
      for (let i = 0; i < dots.length; i += 3) near(hypot(dots[i], dots[i + 1], dots[i + 2]), 1, 1e-6);
      meanOf(dots).forEach((v, k) => (sum[k] += v / SAMPLES));
    }
    const arrow = moved(imageOf(noise, t), start);
    // Each qubit's part along an axis is within ±1, with the variance 1 − (its mean)² at most. The steps themselves add a little when kinds that do not commute act together.
    sum.forEach((v, k) => near(v, arrow[k], 4.2 * sqrt(max(1 - arrow[k] ** 2, 0) / n) + 0.004, `${JSON.stringify(noise)}, ${t}, ${AXES[k]}`));
  }
});

test("the steps have the right average too: at any time within one, at the highest rates, and with kinds that disturb each other", () => {
  const averageOf = (noise, start, span, t, runs) => {
    const sum = [0, 0, 0];
    for (let seed = 0; seed < runs; seed++) meanOf(new Single(throwLuck(randomFrom(seed + 40)), noise, start, span, LUCK.qubits).at(t)).forEach((v, k) => (sum[k] += v / runs));
    return sum;
  };
  // Part of the first step of the longest run, where the dots have hardly spread, so that 40,000 of them tell the average to 0.0003.
  near(averageOf({ dephase: 2 }, [1, 0, 0], 12, 0.02, 100)[0], exp(-0.04), 0.0015, "dephasing");
  near(averageOf({ depolarise: 2 }, [1, 0, 0], 12, 0.02, 100)[0], exp(-0.04), 0.0015, "depolarising");
  near(averageOf({ damp: 2 }, [1, 0, 0], 12, 0.02, 100)[0], exp(-0.02), 0.0015, "damping");
  for (const a of [0, 1e-9, 0.004, 0.1]) near((1 + 2 * (1 - shakeOf(a)) * exp(-shakeOf(a) / 2)) / 3, exp(-a), 1e-14, "turns about all three axes");
  // Damping draws the qubits up while dephasing about x pulls them down: they settle half way.
  const both = { dephase: 2, axis: "x", damp: 2 };
  near(moved(imageOf(both, 12), [0, 0, 1])[2], 0.5, 1e-9);
  near(averageOf(both, [0, 0, 1], 12, 4, 100)[2], 0.5, 4.2 * sqrt(0.75 / 40000), "both");

  // What the order of a step costs, without any luck: the maps of its parts, one after another.
  const after = (p, q) => ({ m: [0, 1, 2].flatMap((i) => [0, 1, 2].map((j) => p.m[3 * i] * q.m[j] + p.m[3 * i + 1] * q.m[3 + j] + p.m[3 * i + 2] * q.m[6 + j])), b: moved(p, q.b) });
  for (const span of [5, 12]) for (const axis of AXES) for (const turning of [0, 0.25, 0.5, 1, 2]) for (const dephase of [0, 0.5, 2]) for (const depolarise of [0, 0.2, 2]) {
    for (const damp of [0, 0.2, 0.6, 2]) for (const warm of [0, 0.3]) {
      const dt = span / LUCK.steps;
      const [leak, turn, blur] = [imageOf({ damp, warm }, dt / 2), imageOf({ turning }, dt / 2), imageOf({ dephase, axis, depolarise }, dt)];
      const step = [turn, blur, turn, leak].reduce((done, it) => after(it, done), leak);
      const right = imageOf({ dephase, axis, depolarise, damp, warm, turning }, dt);
      for (const start of [[0, 0, 1], [0, 0, -1], [1, 0, 0], [0, 1, 0]]) {
        let [a, b] = [start, start];
        for (let k = 0; k < LUCK.steps; k++) {
          [a, b] = [moved(step, a), moved(right, b)];
          assert.ok(hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2]) < 0.01, JSON.stringify({ span, axis, turning, dephase, depolarise, damp, warm, start, k }));
        }
      }
    }
  }
});

test("a seed gives the run that it always gave", () => {
  const dots = new Single(throwLuck(randomFrom(3)), { dephase: 0.4, axis: "x", depolarise: 0.3, damp: 0.6, warm: 0.1, turning: 0.6 }, [0.6, 0, -0.8], 5, LUCK.qubits).at(3.21);
  all([...dots.slice(0, 3)], [0.47902, 0.332861, 0.812246], 2e-6, "the first");
  all([...dots.slice(-3)], [0.410582, 0.359361, 0.838023], 2e-6, "the last");
});

test("one qubit moves without a jump in time but for its quanta, and a jump stays done", () => {
  const luck = throwLuck(randomFrom(3));
  const calm = new Single(luck, { dephase: 0.8, depolarise: 0.8 }, pointAt(1.2, 0), 5, 50);
  const leaky = new Single(luck, { damp: 1 }, pointAt(2, 0), 5, 200);
  let [was, up] = [calm.at(0), new Set()];
  for (let k = 1; k <= 900; k++) {
    const now = calm.at((5 * k) / 900);
    now.forEach((v, q) => assert.ok(abs(v - was[q]) < 0.45));
    was = now;
    const dots = leaky.at((5 * k) / 900);
    for (const i of up) assert.equal(dots[3 * i + 2], 1);
    for (let i = 0; i < 200; i++) if (dots[3 * i + 2] === 1) up.add(i);
  }
  // Not all of them jump: as many as were in 1. The others only creep up, since no quantum ever came.
  near(up.size, (200 * (1 - cos(2)) * (1 - exp(-5))) / 2, 4 * sqrt(200 * 0.7 * 0.3));
  assert.deepEqual(leaky.at(1.234), new Single(luck, { damp: 1 }, pointAt(2, 0), 5, 200).at(1.234), "a time shows the same whatever was asked before");
});

test("the soft cloud: qubits that are part of random pure states lie as thick as it is drawn", () => {
  const random = randomFrom(8);
  const bell = () => sqrt(-2 * Math.log(1 - random())) * cos(2 * PI * random());
  for (const rest of [2, 3, 6]) {
    const n = 40000;
    const rings = new Float64Array(8);
    let size = 0;
    for (let k = 0; k < n; k++) {
      // A random pure state of 2 × rest amplitudes, and the arrow of its first part.
      let [zero, one, re, im] = [0, 0, 0, 0];
      for (let j = 0; j < rest; j++) {
        const [a, b, c, d] = [bell(), bell(), bell(), bell()];
        zero += a * a + b * b;
        one += c * c + d * d;
        re += a * c + b * d;
        im += a * d - b * c;
      }
      const [x, y, z] = [2 * re, 2 * im, zero - one].map((v) => v / (zero + one));
      size += (x * x + y * y + z * z) / n;
      rings[Math.floor(8 * (x * x + y * y))] += 1 / n; // seen from above, in rings of the same area
    }
    near(size, 3 / (2 * rest + 1), 0.01, "mean r²");
    // The share in a ring is the integral of the thickness over it.
    const upTo = (s) => 1 - (1 - s) ** (rest - 0.5);
    for (let i = 0; i < 8; i++) {
      near(rings[i], upTo((i + 1) / 8) - upTo(i / 8), 0.011, `${rest}, ring ${i}`);
      near((upTo((i + 0.51) / 8) - upTo((i + 0.49) / 8)) / (0.0025 * (rest - 0.5)), thickness((i + 0.5) / 8, rest), 1e-3);
    }
  }
  assert.equal(thickness(1.01, 6), 0, "no states beyond the rim");
  // And it can be drawn for a map that has flattened everything, or taken it to a point.
  for (const t of [0, 1, 400]) for (const noise of [{ dephase: 1 }, { depolarise: 1 }, { damp: 1 }]) {
    const c = new Recorder("x-");
    ballCloud(c, new Globe({ yaw: 2, pitch: 0.3 }, [100, 100], 80), themes.dark, imageOf(noise, t), { rest: 6 });
    assert.doesNotMatch(c.svg(200, 200, { title: "" }).replace(/base64,[^"]*/g, ""), /NaN/);
  }
});

test("the lab: one ball for each kind, settings that leave the time alone, and words that fit", () => {
  const demo = find("decoherence");
  const run = new Run(demo, {}, { seed: 1 });
  run.seek(1.1);
  assert.deepEqual(run.frame.balls.map(({ id }) => id), ["dephase", "depolarise", "damp"]);
  assert.equal(run.set({ dephase: 0.3 }), "kept");
  assert.equal(run.t, 1.1);
  near(run.readings.dephaseVolume, exp(-0.6 * 1.1), 1e-12);
  run.set({ show: "qubits", kind: "damp" });
  assert.equal(run.frame.balls.length, 1);
  assert.equal(run.frame.balls[0].qubits.length, 3 * 160);
  run.set({ kind: "together", span: 2 });
  assert.equal(run.end, 2);
  // Pure at the start, mixed on the way, pure again.
  const back = new Run(demo, demo.presets["Pure, mixed, pure again"], { seed: 1 });
  assert.equal(back.end, 12, "the preset supplies its own full relaxation window");
  assert.equal(back.params.show, "qubits", "the preset opens the pure-state and ensemble comparison");
  const lengths = [0, Math.LN2 / 0.8, 12].map((t) => (back.seek(t), back.readings.dampLength));
  all(lengths, [1, 0, 1], 2e-4, "the length of the arrow");
  back.seek(Math.LN2 / 0.8);
  const middle = demo.tell(back.frame, back.params);
  assert.deepEqual(middle.figure, ["50.0%", "ensemble purity, $\\mathrm{Tr} \\rho^2$"]);
  assert.match(middle.key, /dotted line stays at 100% for each qubit/);
  assert.ok(middle.rows.some(([name, value]) => name === "Ensemble purity: amplitude damping" && value === "50.0%"));
  assert.ok(middle.rows.some(([name, value]) => name === "Purity of each qubit" && value === "100% (pure)"));
  const stage = draw(demo, { frame: back.frame, params: back.params, t: back.t }, { width: 390, height: 420, theme: themes.light });
  assert.match(stage, /Ensemble purity 50.0%/);
  assert.match(stage, /Each qubit 100%/);
  assert.match(stage, /Expected .*50.0% · .*50.0%/);
  const sample = /Sample: (\d+) in .+? · (\d+) in /.exec(stage);
  assert.ok(sample);
  assert.equal(+sample[1] + +sample[2], back.params.qubits);
  assert.ok(middle.rows.some(([name, value]) => name === "Sample trajectories near |0⟩" && value.startsWith(sample[1] + " of ")));
});

test("the balls fit the picture and keep apart, whatever its shape", () => {
  for (const count of [1, 3]) for (const [w, h] of [[900, 560], [390, 520], [340, 700], [440, 260], [1400, 700], [320, 200]]) {
    const { radius, balls, line } = layoutOf(count, { w, h, room: 50, head: 50 });
    assert.ok(line - 13 > 56, "the line of words is under the buttons, which end at 56");
    assert.equal(balls.length, count);
    assert.ok(radius > 12);
    for (const { x, y, words } of balls) {
      assert.ok(x - radius > 0 && x + radius < w && y - radius > 50 && words < h - 50, `${count} on ${w} by ${h}`);
    }
    for (const a of balls) for (const b of balls) if (a !== b) assert.ok(hypot(a.x - b.x, a.y - b.y) > 2 * radius);
  }
});

test("a picture with little height drops its words, and always has balls that can be drawn", () => {
  const demo = find("decoherence");
  for (const count of [1, 3]) for (const w of [160, 320, 900]) for (let h = 0; h <= 260; h += 10) for (const [room, head] of [[0, 0], [50, 0], [50, 50]]) {
    const { radius, balls, bare } = layoutOf(count, { w, h, room, head });
    assert.ok(radius > 0, `${count} on ${w} by ${h}`);
    if (!bare) assert.ok(radius >= 12);
    if (h > 0) for (const { x, y } of balls) assert.ok(x - radius >= 0 && x + radius <= w && y - radius >= 0 && y + radius <= h, `${count} on ${w} by ${h}`);
  }
  assert.ok(layoutOf(3, { w: 320, h: 120, room: 50, head: 50 }).bare);
  assert.ok(!layoutOf(3, { w: 320, h: 260, room: 50, head: 50 }).bare);
  for (const params of [{}, { edge: "soft" }, { show: "qubits" }, { kind: "damp", names: "all" }]) for (const height of [8, 30, 90]) {
    const run = new Run(demo, params, { seed: 1 });
    run.seek(1);
    const svg = draw(demo, { frame: run.frame, params: run.params, t: 1 }, { width: 320, height, theme: themes.dark }).replace(/base64,[^"]*/g, "");
    assert.doesNotMatch(svg, /NaN|\br="-|width="-|height="-/, `${JSON.stringify(params)}, ${height}`);
  }
});

test("the story is that of the settings: what is switched off, warm surroundings, and a cloud that began evenly spread", () => {
  const demo = find("decoherence");
  const told = (changes) => {
    const p = { ...new Run(demo, {}, { seed: 1 }).params, ...changes };
    return storyOf(shownBy(p.kind).map((id) => ({ id, noise: noiseOf(id, p) })), p);
  };
  assert.match(told({}), /Dephasing squeezes it to a needle along z, depolarising shrinks it to its centre and amplitude damping draws it up to the state 0\./);
  assert.match(told({ warm: 0.5 }), /amplitude damping takes it to the centre, because the surroundings are warm/);
  assert.match(told({ warm: 0.2 }), /to a point below the state 0/);
  assert.match(told({ axis: "x", turning: 1 }), /Dephasing shrinks it to its centre, because the qubit turns/);
  assert.match(told({ dephase: 0, damp: 0 }), /Depolarising shrinks it to its centre\. Dephasing and amplitude damping are switched off\./);
  for (const kind of ["dephase", "depolarise", "damp"]) for (const show of ["states", "qubits"]) {
    assert.match(told({ kind, show, [kind]: 0 }), /^Without noise nothing happens/);
    assert.match(told({ kind, show, [kind]: 0, turning: 1 }), /^Without noise the .* only turn/);
    assert.doesNotMatch(told({ kind, show }), /Without noise/);
  }
  assert.match(told({ kind: "together", depolarise: 0 }), /^Dephasing and amplitude damping act on the same qubit/);
  assert.match(told({ kind: "together", depolarise: 0, damp: 0 }), /^Dephasing squeezes the ball/);
  assert.match(told({ kind: "together", dephase: 0, depolarise: 0, damp: 0 }), /^Without noise/);
  assert.match(told({ kind: "dephase", axis: "x", turning: 1, show: "qubits" }), /average of all directions is the centre/);
  assert.match(told({ edge: "soft" }), /few of them began nearly pure/);
  assert.match(told({ edge: "soft", rest: 2 }), /spread evenly through the ball/);
  // The arrow comes back only if it was ever gone.
  const key = (changes) => { const run = new Run(demo, { kind: "damp", ...changes }, { seed: 1 }); return demo.tell(run.frame, run.params).key; };
  assert.match(key({ polar: 180 }), /comes back/);
  assert.doesNotMatch(key({ polar: 0 }), /comes back/);
});

test("the ring is dragged to another start, and over the rim to the far side", async () => {
  parse('<!DOCTYPE html><div id="a"></div>');
  const view = mount($("a"), "decoherence", { seed: 1, play: false, params: { kind: "damp" } });
  settle([$("a")]);
  await pass(3);
  await view.settled();
  const at = (clientX, clientY) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0 });
  const { canvas, keep } = view.main;
  const [{ at: [x, y], ball }] = keep.starts;
  const angle = { ...view.main.angle };
  canvas.fire("pointerdown", at(x, y));
  canvas.fire("pointermove", at(ball.x, ball.y - 0.3 * ball.radius));
  await view.settled();
  const facing = pointAt((view.params.polar * PI) / 180, (view.params.azimuth * PI) / 180);
  assert.ok(ball.near(facing));
  all(ball.put(facing), [ball.x, ball.y - 0.3 * ball.radius], 0.02 * ball.radius, "under the pointer");
  canvas.fire("pointermove", at(ball.x + 1.2 * ball.radius, ball.y));
  canvas.fire("pointermove", at(ball.x + 0.4 * ball.radius, ball.y));
  canvas.fire("pointerup", at(ball.x + 0.4 * ball.radius, ball.y));
  await view.settled();
  const behind = pointAt((view.params.polar * PI) / 180, (view.params.azimuth * PI) / 180);
  assert.ok(!ball.near(behind));
  assert.deepEqual({ ...view.main.angle }, angle, "the view stayed as it was");
  view.destroy();
});

test("the chart seeks to the same time as the slider, including the purity chart margins", () => {
  const { hand } = find("decoherence").pictures.chart;
  const state = { w: 339, frame: { end: 5, t: 2 }, params: { show: "qubits" }, keep: {} };
  const times = [];
  let paused = false;
  const view = { pause() { paused = true; }, seek(t) { times.push(t); } };
  hand.down({ x: 184 }, state, view);
  assert.ok(paused);
  hand.move({ x: -10 }, state, view);
  hand.move({ x: 344 }, state, view);
  assert.equal(hand.key("ArrowLeft", state, view), true);
  assert.equal(hand.key("Enter", state, view), false);
  state.params.show = "states";
  hand.down({ x: 169.5 }, state, view);
  assert.deepEqual(times, [2.5, 0, 5, 1.99, 2.5]);
});

test("the purity experiment shows finite-time near-pure separately from exact purity", () => {
  const demo = find("decoherence"), run = new Run(demo, demo.presets["Pure, mixed, pure again"], { seed: 123 });
  assert.equal(purityText(1), "100.0%");
  assert.equal(purityText(0.5), "50.0%");
  assert.equal(purityText(0.9999999), "<100%");
  assert.equal(purityText(0.0000001), ">0%");
  assert.equal(purityText(exp(-9.6)), "≈0.007%");
  run.seek(12);
  const expected = exp(-9.6) ** 2 + (1 - exp(-9.6)) ** 2;
  near(run.readings.dampPurity, expected, 1e-12);
  const told = demo.tell(run.frame, run.params);
  assert.equal(told.figure[0], "≈99.986%");
  assert.match(told.story, /ground state.*infinite-time limit/);
  run.set({ polar: 0 });
  run.seek(0);
  const ground = demo.tell(run.frame, run.params);
  assert.ok(ground.rows.some(([name, value]) => name === "Sample trajectories near |0⟩" && value === "160 of 160"));
  assert.ok(ground.rows.every(([name]) => !/have come|jumps/i.test(name)));
});

test("checkpoint buttons pause, seek exactly, and reproduce the same sampled state from a saved setup and link", async () => {
  parse('<!DOCTYPE html><div id="a"></div>');
  const view = mount($("a"), "decoherence", { seed: 123, play: false, worker: false, buttons: true });
  settle([$("a")]);
  await pass(3);
  await view.settled();
  const button = (label) => $("a").querySelectorAll("button").find((b) => b.textContent === label);
  assert.ok(button("Purity experiment").showing);
  assert.ok(!button("Equal populations").showing);
  button("Purity experiment").click();
  await view.settled();
  await pass(3);
  assert.equal(view.t, 0);
  assert.equal(view.playing, false);
  assert.equal(view.params.show, "qubits");
  assert.equal(view.params.span, 12);
  assert.ok(button("Equal populations").showing);
  view.play();
  button("Equal populations").click();
  await view.settled();
  await pass(2);
  near(view.t, Math.LN2 / 0.8, 1e-12);
  assert.equal(view.playing, false);
  const saved = asFile(view);
  const replay = read(view.demo, new URLSearchParams(asLink(view)));
  assert.equal(replay.wrong.length, 0);
  near(replay.options.time, Math.LN2 / 0.8, 1e-6);
  assert.equal(replay.options.params.show, "qubits");
  const sampled = Array.from(view.shown.frame.balls[0].qubits);
  button("Near ground |0⟩").click();
  await view.settled();
  await pass(2);
  assert.equal(view.t, 12);
  assert.equal(view.playing, false);
  assert.equal(fromFile(view, saved).length, 0);
  await view.settled();
  await pass(2);
  near(view.t, Math.LN2 / 0.8, 1e-6);
  assert.deepEqual(Array.from(view.shown.frame.balls[0].qubits), sampled);
  button("Start |1⟩").click();
  await view.settled();
  await pass(2);
  assert.equal(view.t, 0);
  assert.equal(view.playing, false);
  view.set({ damp: 0.1, span: 2 });
  await view.settled();
  await pass(2);
  assert.ok(!button("Equal populations").showing);
  assert.ok(!button("Near ground |0⟩").showing);
  view.destroy();
});

test("the chart retains legend and units at narrow and wide sizes", () => {
  const demo = find("decoherence");
  for (const show of ["states", "qubits"]) for (const width of [160, 240, 320, 640]) {
    const run = new Run(demo, { show }, { seed: 1 });
    const svg = draw(demo, { frame: run.frame, params: run.params, t: run.t }, { picture: "chart", width, height: 140, theme: themes.light });
    assert.doesNotMatch(svg, /NaN|Infinity/);
    if (show === "qubits") {
      assert.match(svg, /each qubit/);
      assert.match(svg, /5 µs/);
      assert.match(svg, /50%/);
    }
    if (width <= 320 || show === "qubits") {
      assert.match(svg, /Dephase/);
      assert.match(svg, /Depolarise/);
      assert.match(svg, /Damp/);
    }
  }
});

test("cold damping distinguishes a rounded scrub time from the half-life checkpoint", () => {
  const demo = find("decoherence"), run = new Run(demo, demo.presets["Pure, mixed, pure again"], { seed: 123 });
  run.seek(Math.LN2 / 0.8);
  assert.match(demo.tell(run.frame, run.params).story, /has equal .*purity is 50%/);
  run.seek(0.87);
  assert.match(demo.tell(run.frame, run.params).story, /approximately equal .*purity is close to 50%/);
});

test("wrapped checkpoint buttons reserve actual bottom room and retain their focus", async () => {
  // Our page stub has no CSS layout. Supply a row-height fixture derived from the native
  // styles: 44px button height, 8px gap, 12px inset and 16px horizontal button padding.
  // Then exercise the real mounted draw path, with width and height read back by the view.
  for (const w of [320, 390]) {
    parse('<!DOCTYPE html><div id="a"></div>');
    const view = mount($("a"), "decoherence", { seed: 123, play: false, worker: false, buttons: true });
    settle([$("a")]);
    await pass(3);
    await view.settled();
    const { canvas, row } = view.main;
    let height = 560, scale = 1;
    const button = (label) => row.querySelectorAll("button").find((b) => b.textContent === label);
    Object.defineProperty(canvas, "clientWidth", { get: () => w });
    Object.defineProperty(canvas, "clientHeight", { get: () => height });
    const wrapped = () => {
      let n = 1, used = 0;
      for (const b of row.querySelectorAll("button").filter((b) => !b.hidden)) {
        const size = 34 + 7 * scale * b.textContent.length;
        if (used && used + 8 + size > w - 24) { n++; used = 0; }
        used += (used ? 8 : 0) + size;
      }
      return n * Math.ceil(44 * scale) + (n - 1) * 8;
    };
    Object.defineProperty(row, "offsetHeight", { get: wrapped });
    // Current main measures the top mode row as well. The two labels fit one row.
    Object.defineProperty(view.main.bar, "offsetHeight", { get: () => 44 });
    const action = button("Purity experiment");
    action.focus();
    action.click();
    await view.settled();
    await pass(3);
    assert.equal(document.activeElement, action, "entry action stays present and focused");
    assert.ok(wrapped() > 44, "six visible actions wrap");
    const equal = button("Equal populations");
    equal.focus();
    equal.click();
    await view.settled();
    await pass(2);
    assert.equal(document.activeElement, equal);
    assert.ok(equal.showing);

    const words = [];
    const context = canvas.context;
    const fill = context.fillText.bind(context);
    context.fillText = (text, x, y, maxWidth) => { words.push({ text, x, y }); fill(text, x, y, maxWidth); };
    view.resize();
    await view.settled();
    await pass(2);
    assert.equal(view.main.room, wrapped() + 12);
    const top = height - wrapped() - 12;
    const meter = words.find(({ text }) => text.startsWith("Ensemble") && text.includes("50.0%"));
    assert.ok(meter, JSON.stringify({w, height, room:view.main.room, head:view.main.head, words}));
    assert.ok(meter.y + 14 < top, "bar stays above wrapped controls including stroke");

    // Simulate text reflow at a fixed canvas size. The paused animation loop must
    // notice the changed row geometry without a physics frame or a canvas resize.
    const oldRoom = view.main.room;
    scale = 1.3;
    await pass(3);
    assert.ok(!view.playing);
    assert.ok(view.main.room > oldRoom);
    assert.equal(view.main.room, wrapped() + 12);
    scale = 1;
    await pass(3);
    assert.equal(view.main.room, oldRoom);

    words.length = 0;
    height = 360;
    await pass(3);
    assert.equal(view.main.room, wrapped() + 12);
    const compact = words.find(({ text }) => text.startsWith("Purity: ensemble"));
    if (compact) assert.ok(compact.y < height - wrapped() - 12, "inline purity label stays above controls");
    else {
      const layout = layoutOf(1, { w, h: height, room: view.main.room, head: view.main.head });
      assert.ok(layout.bare, "a very short stage leaves the comparison in its separate readout");
      const ball = layout.balls[0];
      assert.ok(ball.y + layout.radius < height - wrapped() - 12, "ball does not overlap controls");
    }
    assert.ok(!words.some(({ text }) => /^Ensemble.*50.0%/.test(text)), "meter omitted when insufficient height");

    const chartBox = document.createElement("div");
    $("a").append(chartBox);
    const chart = view.show(chartBox, "chart");
    await pass(3);
    assert.equal(chart.room, 0, "separate chart has no toolbar");

    view.set({ show: "states" });
    await view.settled();
    await pass(2);
    assert.ok(!equal.showing);
    assert.equal(view.main.room, wrapped() + 12, "room shrinks when checkpoint controls hide");
    view.destroy();
  }
});


test("the sampled-pole threshold is a rendered LaTeX formula, not bare superscripts", () => {
  const [, note] = find("decoherence").notes.find(([title]) => title === "Mixed on the way, pure in the limit");
  const rendered = html(note);
  assert.match(rendered, /<math[^>]*>.*?<\/math>/s);
  assert.ok(note.includes("$z > 1 - 10^{-6}$"));
  const rest = rendered.replace(/<math.*?<\/math>|<bdi.*?<\/bdi>/gs, "▪").replace(/[eW][⁻⁺]/g, "particle");
  assert.doesNotMatch(rest, /[√∂∇∫∑∝†⟨⟩ħℏ⁻]|[a-zA-Z)][²³]|(?:^|[\s(])[b-z] ?[=<>+−] ?|▪ ?[=+] ?|[=+] ?▪/);
});


test("phone guidance is integrated above the balls, never over channel names", async () => {
  const demo = find("decoherence");
  const picture = demo.pictures.stage;
  assert.equal(picture.hint, null, "do not mount the floating generic hint over the canvas");
  assert.match(picture.label, /Drag to turn; two fingers tilt; arrow keys turn/);
  parse('<!DOCTYPE html><div id="a"></div>');
  const mounted = mount($("a"), "decoherence", { seed: 1, play: false, worker: false, buttons: true, hints: true });
  settle([$("a")]);
  await pass(3);
  await mounted.settled();
  assert.ok($("a").querySelector(".qmkit-way")?.hidden, "the generic floating hint is hidden even on first visit");
  assert.match(mounted.main.canvas.attributes["aria-label"], /arrow keys turn/);
  mounted.destroy();
  for (const [w, h, head, room] of [[320, 332, 84, 56], [390, 332, 84, 56], [920, 812, 56, 56]]) {
    const layout = layoutOf(3, { w, h, head, room, guide: true });
    assert.ok(layout.guide && !layout.bare);
    for (const {y, words} of layout.balls) {
      assert.ok(y - layout.radius * 1.24 > layout.line + 18, "guide is above upper pole labels");
      assert.ok(words + 32 < h - room, "channel captions remain above buttons");
    }
    const run = new Run(demo, {}, { seed: 1 });
    run.seek(1);
    const c = new Recorder('guide-');
    picture.still(c, { frame: run.frame, params: run.params, t: 1, w, h, head, room, theme: themes.dark, ratio: 1, keep: {}, hands: true, angle: { yaw: 2.04, pitch: 0.3, closer: 1 } });
    const svg = c.svg(w, h, { title: picture.label, paper: themes.dark.paper });
    assert.match(svg, /Drag to turn · two fingers tilt · arrow keys turn/);
    for (const name of ["Dephasing", "Depolarising", "Amplitude damping"]) assert.match(svg, new RegExp(name));
  }
});
