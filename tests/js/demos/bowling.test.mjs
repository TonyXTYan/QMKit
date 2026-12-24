// Quantum bowling: the pins and the rules, the wave on the lane and the game, against closed forms, counts and numbers worked out another
// way, and what a hand does on the picture.
//
//     node tests/js/demos/bowling.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { Game, LANE, TIMES, Throw, draw, path } from "../../../demos/bowling.js";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { BODIES, PINS, freshRack, marks, score, topple } from "../../../demos/parts/pins.js";
import { SANDBOX } from "../../../demos/sandbox.js";
import { Table } from "../../../demos/parts/table.js";
import * as qm from "../../../js/qmkit.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const sum = (a) => a.reduce((s, v) => s + v, 0);
const ALL = PINS.map((_, i) => i);
const table = (more = {}) => new Table({ ...SANDBOX, ...more });

// --- pins and rules ----------------------------------------------------------------------------------------------------------------------
test("a knock keeps momentum and gives back the speed it should", () => {
  const { mass, bounce, ball, pin, slide, dt } = BODIES;
  const { path: trace, step, down } = topple({ standing: [0], first: 0, at: Math.PI, heading: 0, speed: 6 }, { trace: true });
  const v = [0, 1].map((i) => (trace[1][i][0] - trace[0][i][0]) / step);
  const after = [(6 * (mass - bounce)) / (mass + 1), (6 * mass * (1 + bounce)) / (mass + 1)];
  near(v[0], after[0], 0.02, "ball");
  near(v[1], after[1] * Math.exp(-slide * dt), 0.05, "pin"); // which has begun to slow down
  near(mass * after[0] + after[1], 6 * mass, 1e-12);
  assert.deepEqual(down.map((d) => [d.pin, d.time]), [[0, 0]]);
  near(trace[0][0][0], -(ball + pin), 1e-12);
});
test("a ball down the middle and its mirror image do the same", () => {
  const pairs = [[1, 2], [3, 5], [6, 9], [7, 8]];
  const mirror = (i) => pairs.flatMap(([a, b]) => (a === i ? [b] : b === i ? [a] : []))[0] ?? i;
  for (const [first, at, heading] of [[0, 2.9, 0.05], [1, 3.4, -0.1], [2, 2.6, 0.2]]) {
    const one = topple({ standing: ALL, first, at, heading, speed: 6 }).down.map((d) => d.pin).sort();
    const other = topple({ standing: ALL, first: mirror(first), at: -at, heading: -heading, speed: 6 }).down.map((d) => mirror(d.pin)).sort();
    assert.deepEqual(one, other);
  }
});
test("games are scored as bowlers score them", () => {
  const total = (balls) => score(balls).score;
  assert.equal(total(new Array(12).fill(10)), 300);
  assert.equal(total(new Array(21).fill(5)), 150);
  assert.equal(total(new Array(20).fill(4)), 80);
  assert.equal(total([10, 7, 3, 9, 0, 10, 0, 8, 8, 2, 0, 6, 10, 10, 10, 8, 1]), 167);
  assert.deepEqual(score([10, 7, 3, 9]).frames.map((f) => f.total), [20, 39, null]);
  assert.deepEqual([score([10]).frame, score([10]).ball, score([3]).frame, score([3]).ball, score([3, 4]).frame], [2, 1, 1, 2, 2]);
  assert.ok(!score([...new Array(9).fill(10), 10, 10]).over && score([...new Array(9).fill(10), 10, 10, 3]).over);
  assert.ok(!score(new Array(19).fill(0)).over && score(new Array(20).fill(0)).over);
  assert.deepEqual([[10], [3, 7], [0, 10], [0, 0], [10, 10, 10], [10, 3, 7], [3, 7, 10], [10, 0, 10], [10, 4, 2]].map((b) => marks(b).join("")), ["X", "3/", "–/", "––", "XXX", "X3/", "3/X", "X–/", "X42"]);
  assert.deepEqual([[], [3], [3, 4], [10]].map(freshRack), [true, false, true, true]);
  const nine = new Array(9).fill(10);
  assert.deepEqual([[...nine, 10], [...nine, 4], [...nine, 4, 6], [...nine, 10, 3], [...nine, 10, 10]].map(freshRack), [true, false, true, false, true]);
});

// --- the wave on the lane ----------------------------------------------------------------------------------------------------------------
const plain = { stand: 0, aim: 0, waist: 0.9, speed: 6.5, spin: "none" };
test("one pin soaks up what partial waves say it should", () => {
  // From tests/reference/absorbing_disc.py, which knows of no gutters, and they take a little of a wide wave before it gets there.
  for (const [more, expected] of [[{}, 0.6808], [{ stand: 1.2, waist: 0.6 }, 0.3403], [{ waist: 2, speed: 5 }, 0.3513]]) {
    const ball = new Throw({ ...plain, ...more }, [0]);
    ball.to(1);
    near(ball.touched()[0], expected, 0.01, JSON.stringify(more));
  }
});
test("every ball ends somewhere, and the chances of all its ends add up to 1", () => {
  for (const more of [{}, { spin: "both", waist: 1.2 }, { aim: 6, stand: -3, speed: 5 }]) {
    const ball = new Throw({ ...plain, ...more }, ALL);
    ball.to(0.4);
    near(sum([...ball.taken]) + ball.left(), 1, 1e-9);
    ball.to(1);
    assert.ok(ball.left() < 0.005, `${ball.left()} still on its way`);
    const ways = ball.outcomes();
    near(sum(ways.map((w) => w.p)), 1, 1e-7);
    const by = new Array(10).fill(0);
    for (const w of ways) if (w.kind === "pin") by[w.pin] += w.p;
    ball.touched().forEach((p, i) => near(p, by[i], 1e-7));
  }
});
test("a straight ball down the middle is even-handed, and so is one that hooks both ways", () => {
  for (const spin of ["none", "both"]) {
    const ball = new Throw({ ...plain, spin }, ALL);
    ball.to(1);
    const p = ball.touched();
    // The grid has one more point on the right than on the left, hence the tolerance.
    for (const [a, b] of [[1, 2], [3, 5], [6, 9], [7, 8]]) near(p[a], p[b], 2e-3, `pins ${a + 1} and ${b + 1}, spin ${spin}`);
  }
});
test("spin bends the way of the wave's middle by the constant push it feels, and both at once is half of each", () => {
  const share = 0.3;
  const throws = Object.fromEntries(["none", "left", "right", "both"].map((spin) => {
    const ball = new Throw({ ...plain, spin }, []);
    ball.to(share);
    return [spin, ball];
  }));
  const time = throws.left.done * LANE.chunk * LANE.dt;
  const middle = (spin) => {
    const { psi } = throws[spin].parts[0];
    return throws[spin].grid.moments(psi).meanY;
  };
  near(middle("none"), 0, 1e-6);
  near(middle("left"), (LANE.push * time * time) / 2, 0.01);
  near(middle("right"), -(LANE.push * time * time) / 2, 0.01);
  near(path({ stand: 0, aim: 0, speed: 6.5 }, 1, 6.5 * time), (LANE.push * time * time) / 2, 1e-12, "the marks on the lane");
  const { taken } = throws.both;
  taken.forEach((v, q) => near(v, (throws.left.taken[q] + throws.right.taken[q]) / 2, 1e-15));
});
test("the wave is as narrow at the head pin as it was asked to be, and as wide at the start as that takes", () => {
  const ball = new Throw({ ...plain, waist: 0.8, speed: 6.5 }, []);
  near(ball.grid.moments(ball.parts[0].psi).sigmaY, qm.packets.freeGaussian({ sigma0: 0.8 }).sigma(15 / 6.5), 5e-3);
  ball.to(15 / 6.5 / (ball.steps * LANE.chunk * LANE.dt));
  near(ball.grid.moments(ball.parts[0].psi).sigmaY, 0.8, 0.02);
});
test("the pins that fall follow the computed odds", () => {
  const ball = new Throw(plain, ALL);
  ball.to(1);
  const ways = ball.outcomes();
  const random = randomFrom(11);
  const n = 20000;
  const seen = new Map(ways.map((w) => [w, 0]));
  for (let i = 0; i < n; i++) {
    const w = draw(ways, random);
    seen.set(w, seen.get(w) + 1);
  }
  let [chi, bins] = [0, 0];
  for (const [w, k] of seen) if (w.p * n > 8) (chi += (k - w.p * n) ** 2 / (w.p * n)), bins++;
  assert.ok(bins > 40 && chi < bins + 4 * Math.sqrt(2 * bins), `χ² = ${chi} over ${bins}`);
});

// --- the game ----------------------------------------------------------------------------------------------------------------------------
const game = (more = {}, seed = 3) => new Game({ ...defaults(run("bowling").demo), ...more }, { random: randomFrom(seed) });
const whole = TIMES.roll + TIMES.fall + TIMES.rest;
test("warm-up balls do not count, a game waits for each ball, and pins that fell stay down for the second", () => {
  const it = game({ stand: 3, speed: 8, waist: 0.6 });
  it.advance(whole + 0.5);
  assert.deepEqual([it.warm, it.phase, it.balls.length, it.standing.length], [true, "roll", 0, 10]);
  it.bowl();
  assert.deepEqual([it.warm, it.phase], [false, "roll"]);
  it.advance(1);
  const { ball } = it;
  it.set({ ...it.params, aim: 5 }, ["aim"]);
  assert.equal(it.ball, ball, "a ball on its way is not to be steered");
  it.advance(whole);
  assert.equal(it.phase, "aim");
  const [first] = it.balls;
  assert.ok(first < 10, "this ball goes for the side");
  assert.equal(it.standing.length, 10 - first);
  it.advance(100);
  assert.deepEqual([it.phase, it.balls.length], ["aim", 1]);
  it.bowl();
  it.advance(whole);
  assert.equal(it.balls.length, 2);
  assert.ok(it.balls[1] <= 10 - first);
  assert.equal(it.standing.length, 10);
});
test("following the pins for the picture changes nothing about which fall, or when", () => {
  for (let first = 0; first < 10; first++) {
    for (let k = 0; k < 48; k++) {
      const at = (2 * Math.PI * (k + 0.5)) / 48;
      for (const lean of [0, 0.5, -0.9]) {
        const throwing = { standing: ALL, first, at, heading: at + Math.PI + lean, speed: 5 };
        assert.deepEqual(topple(throwing, { trace: true }).down, topple(throwing).down, `${first}, ${k}, ${lean}`);
      }
    }
  }
});
test("two tables have the same version only if their grounds are the same", () => {
  const [a, b] = [table(), table()];
  assert.equal(a.version, b.version);
  a.shape((x) => (Math.abs(x) < 1 ? 5 : 0));
  b.shape((x, y) => (Math.abs(y) < 1 ? 5 : 0));
  assert.notEqual(a.version, b.version);
  const was = a.version;
  a.stroke({ from: [5, 5], to: [6, 5], radius: 1, height: 8 });
  assert.notEqual(a.version, was);
});
test("a game ends after its tenth frame, and the next ball starts another", () => {
  const it = game({ speed: 8 });
  it.bowl();
  // Only the last ball matters here, so the ones before it are written down.
  it.balls = [...new Array(9).fill(10), 3];
  it.standing = [6];
  it.advance(whole);
  assert.ok(it.over && it.balls.length === 11);
  const frame = it.frame();
  assert.match(run("bowling").demo.tell(frame, it.params).story, /tenth frame/);
  it.bowl();
  assert.deepEqual([it.over, it.balls, it.standing.length], [false, [], 10]);
});
test("the split goes to both corners, and one ball seldom gets both pins", () => {
  const it = game({ play: "split", spin: "both" });
  it.advance(TIMES.roll);
  const { touched, odds } = it.result;
  near(touched[6], touched[9], 2e-3);
  assert.ok(touched[6] > 0.2);
  near(sum(odds), 1, 1e-9);
  assert.ok(odds[2] < 0.1, `${odds}`);
});

// --- hands -------------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');
const shown = async (n = 3) => {
  settle([$("a")]);
  await pass(n);
};
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
test("on the lane a press aims, the ball can be moved, and Enter bowls", async () => {
  const view = mount($("a"), "bowling", { seed: 2, buttons: true, play: false });
  await shown();
  const { canvas, drawn } = view.main;
  const press = async (x, y) => {
    // The view from above, whose own map says where a place shows.
    const [a, b, c, d, e, f] = drawn.at;
    const at = [(a * x + c * y + e) / canvas.width * 300, (b * x + d * y + f) / canvas.height * 200];
    canvas.fire("pointerdown", spot(at));
    canvas.fire("pointerup", spot(at));
    await view.settled();
  };
  await press(-15, 2);
  near(view.params.stand, 2, 0.11);
  await press(0, 0);
  near(view.params.aim, (-Math.atan2(2, 15) * 180) / Math.PI, 0.6);
  canvas.fire("keydown", { key: "ArrowLeft" });
  canvas.fire("keydown", { key: "Enter" });
  await pass(3);
  assert.deepEqual([view.playing, view.shown.frame.warm, view.shown.frame.phase], [true, false, "roll"]);
  assert.equal($("a").querySelectorAll("button").find((b) => b.textContent === "Bowl").disabled, true);
  view.destroy();
  assert.equal($("a").children.length, 0);
});
