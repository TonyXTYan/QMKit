// Catch the electron: against closed forms, and what a hand does to the trap.
//
//     node tests/js/demos/catch.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { CHASE, Chase, jitter, worth } from "../../../demos/catch.js";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { lay } from "../../../demos/kit/field.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { Table } from "../../../demos/parts/table.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const own = (name) => defaults(run(name).demo);

// --- catch the electron ------------------------------------------------------------------------------------------------------------------
const chase = (more = {}, random = randomFrom(3)) => new Chase({ ...own("catch"), ...more }, { random });
test("a deep trap has the ground state and the energy that the panel says", () => {
  // A round well −D e^{−r²/2s²} is near its floor a harmonic trap with ω = √D/s, whose two directions hold ω/2 each.
  const [depth, size] = [40, 1.5];
  near(jitter(depth, size), Math.sqrt(depth) / size, 0);
  const table = new Table({ ...CHASE, edge: 0, dt: 0.005 });
  const w = jitter(depth, size);
  table.shape((x, y) => -depth * Math.exp(-(x * x + y * y) / (2 * size * size)));
  table.throwIn({ x: 0, y: 0, sigma: Math.sqrt(1 / (2 * w)) });
  const { kinetic, potential } = table.energy();
  near(kinetic + potential + depth, w, 0.06 * w, "energy above the floor");
  table.advance(400);
  const m = table.grid.moments(table.psi);
  near(m.sigmaX, Math.sqrt(1 / (2 * w)), 0.03, "it stays as it is");
});
test("the show catches its electron, holds it, and loses it by squeezing", () => {
  const it = chase();
  const at = [];
  for (let t = 0.5; t <= CHASE.time / CHASE.pace - 0.05; t += 0.5) {
    it.advance(0.5);
    at.push(it.inside());
  }
  assert.ok(at[4] > 0.98, `held on the way: ${at[4]}`); // at 2.5 s
  assert.ok(at.at(-1) < 0.5 * at[8], `burst out: ${at.at(-1)} after ${at[8]}`);
  assert.equal(it.rounds.length, 0);
});
test("a game has five electrons, scores what is caught, and starts anew after the last", () => {
  assert.deepEqual([3, 1, 0.5, 0.35].map(worth), [1, 10, 40, 82]);
  const it = chase();
  it.next();
  assert.deepEqual([it.show, it.phase], [false, "run"]);
  const { steps } = it;
  it.next();
  assert.equal(it.steps, steps, "one electron at a time");
  it.aim(it.electron.x, it.electron.y);
  const left = CHASE.time / CHASE.pace;
  // The last moment decides, so the rest of the time is skipped.
  const end = () => {
    it.since = left - 0.05;
    it.steps = Math.floor((it.since * CHASE.pace) / (CHASE.dt * CHASE.chunk)) * CHASE.chunk;
    it.advance(0.1);
  };
  it.random = () => 0;
  it.trap = { ...it.target };
  end();
  assert.deepEqual([it.phase, it.result.caught, it.rounds], ["over", true, [worth(it.result.size)]]);
  it.advance(20);
  assert.equal(it.phase, "over", "it waits");
  it.random = () => 0.999999;
  for (let i = 1; i < CHASE.rounds; i++) {
    it.next();
    end();
    assert.deepEqual([it.result.caught, it.rounds.length, it.rounds[i]], [false, i + 1, 0]);
  }
  assert.match(run("catch").demo.tell(it.frame(), it.params).story, /last of 5/);
  it.next();
  assert.deepEqual(it.rounds, []);
});
test("the trap follows the pointer no faster than it may, and shrinks only while it is held", () => {
  const it = chase();
  it.next();
  it.trap = { x: 0, y: 0 };
  it.aim(20, 0);
  const { size } = it;
  it.advance(1);
  assert.ok(it.trap.x > 5 && it.trap.x <= CHASE.fastest * CHASE.pace + 1e-9, `${it.trap.x}`);
  assert.equal(it.size, size);
  it.squeeze(true);
  it.advance(1);
  near(it.size, size * Math.exp(-CHASE.squeeze * CHASE.pace), 0.03);
});

// --- hands -------------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');
const shown = async (n = 3) => {
  settle([$("a")]);
  await pass(n);
};
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
const over = (view) => lay(view.shown.frame.extent, { w: 300, h: 200, room: 50, head: 0 }); // neither has a row of tools
test("a press starts the chase, the trap follows, and a second press squeezes", async () => {
  const view = mount($("a"), "catch", { seed: 2, buttons: true, play: false });
  await shown();
  const { canvas } = view.main;
  canvas.fire("pointerdown", spot(over(view).put(-8, 3)));
  canvas.fire("pointerup", spot(over(view).put(-8, 3)));
  await view.settled();
  view.pause();
  assert.deepEqual([view.shown.frame.show, view.shown.frame.phase, view.shown.frame.held], [false, "run", false]);
  canvas.fire("pointerdown", spot(over(view).put(-8, 3)));
  await view.settled();
  assert.equal(view.shown.frame.held, true);
  canvas.fire("pointerup", spot(over(view).put(-8, 3)));
  await view.settled();
  assert.equal(view.shown.frame.held, false);
  canvas.fire("keydown", { key: " " });
  await view.settled();
  assert.equal(view.shown.frame.held, true);
  assert.ok(canvas.fire("keydown", { key: " ", repeat: true }).stopped, "nor does the page scroll");
  await view.settled();
  assert.equal(view.shown.frame.held, true, "held down, a key counts once");
  const { x } = view.shown.frame.trap;
  for (let i = 0; i < 4; i++) canvas.fire("keydown", { key: "ArrowRight", repeat: true });
  await view.seek(view.t + 0.1 * CHASE.time / CHASE.pace);
  assert.ok(view.shown.frame.trap.x > x + 0.5, "but an arrow goes on moving");
  view.destroy();
  assert.equal($("a").children.length, 0);
});
