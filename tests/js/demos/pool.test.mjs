// Quantum pool: the short cut against other ways of working it out, and what a hand does on the table.
//
//     node tests/js/demos/pool.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import * as qm from "../../../js/qmkit.js";
import { RACKS, Pool, film, struck } from "../../../demos/pool.js";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { lay } from "../../../demos/kit/field.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { Branches, POOL, TOUCH, classical, later, resting, roll, wave, fold } from "../../../demos/parts/pool.js";
import { soft } from "../../../demos/parts/table.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const own = defaults(run("pool").demo);
const pool = (more = {}, random = randomFrom(3)) => new Pool({ ...own, ...more }, { random });
const sum = (list) => list.reduce((a, b) => a + b, 0);

// --- the physics -----------------------------------------------------------------------------------------------------------------------------
test("a ball that rests is the wave that is narrowest when the shot is over", () => {
  const hbar = 0.02;
  const end = (s) => later(wave({ x: 0, y: 0 }, s, hbar), POOL.run).c[0];
  const s = resting(hbar);
  near(Math.sqrt(end(s)), Math.SQRT2 * s, 1e-12);
  assert.ok(end(0.9 * s) > end(s) && end(1.1 * s) > end(s));
  near(wave({ x: 0, y: 0 }, s, hbar).c[0] * wave({ x: 0, y: 0 }, s, hbar).c[10], hbar ** 2 / 4, 1e-15, "Heisenberg");
});
test("a hit keeps momentum and energy, in all branches together and as ordinary balls do", () => {
  const it = new Branches({ balls: [{ x: -3, y: 0 }, { x: 3, y: 0.8 }], v: [5, 0], sigma: 0.3, hbar: 0.05, random: randomFrom(1) });
  it.to(0.3);
  const before = it.totals();
  it.to(1.6);
  const after = it.totals();
  assert.ok(it.hits > 0.99);
  near(after.px, before.px, 0.02);
  near(after.py, before.py, 0.02);
  near(after.moving + after.width, before.moving + before.width, 0.05);
  near(sum(it.list.map((b) => b.w)), 1, 1e-9);
});
test("the odds are those of many ordinary shots with an unsure strike", () => {
  const balls = [{ x: -10, y: 0 }, { x: 4, y: 0.6 }, { x: 9, y: 3 }, { x: 8, y: -3 }];
  const shot = { balls, v: [5, 0], sigma: 0.3, hbar: 0.03 };
  const [random, tries] = [randomFrom(5), 12000];
  const wanted = balls.map(() => 0);
  for (let k = 0; k < tries; k++) {
    const them = classical({ ...shot, random });
    roll(them, POOL.run);
    them.forEach((b, i) => (wanted[i] += b.in === undefined ? 0 : 1 / tries));
  }
  const it = new Branches({ ...shot, random: randomFrom(2) });
  it.to(POOL.run);
  it.potted().forEach((p, i) => near(sum(p), wanted[i], 0.05, `ball ${i}`));
  assert.ok(it.count <= POOL.most && it.full > 5 * it.count);
});
test("two balls that meet go off as the Schrödinger equation says, to within a tenth", () => {
  // In their relative motion they are one particle of half the mass and a hard disc of radius TOUCH. ħ = 0.3, half a ball off centre.
  const [hbar, b, v, s] = [0.3, 1.2, 5, 0.4];
  const [n, L, T] = [256, 18, 1.4];
  const grid = qm.Grid2D.periodic({ n: [n, n], length: [L, L] });
  const V = new Float64Array(grid.size);
  for (let i = 0, q = 0; i < n; i++) for (let j = 0; j < n; j++, q++) V[q] = 30 * soft(Math.hypot(grid.x[i], grid.y[j]) - TOUCH, 0.25 * grid.dx);
  const part = (x0, k0, x) => qm.packets.freeGaussian({ sigma0: s * Math.SQRT2, x0, k0, hbar, m: 0.5 }).psi(x);
  const steps = 300;
  const psi = qm.evolve2d.splitStep({ grid, V, dt: T / steps, m: 0.5, hbar }).step(grid.normalize(grid.product(part(-4, (0.5 * v) / hbar, grid.x), part(b, 0, grid.y))), steps);
  const bins = 12;
  const at = (x, y) => Math.floor(((Math.atan2(y, x) / (2 * Math.PI) + 1 + 0.5 / bins) % 1) * bins);
  const wanted = new Float64Array(bins); // by place, far enough out that it goes with the way
  const got = new Float64Array(bins);
  for (let i = 0, q = 0; i < n; i++) for (let j = 0; j < n; j++, q++) wanted[at(grid.x[i], grid.y[j])] += (psi.re[q] ** 2 + psi.im[q] ** 2) * grid.dA;
  for (let k = 1; k <= 6; k++) {
    const it = new Branches({ balls: [{ x: -2, y: b / 2 }, { x: 2, y: -b / 2 }], v: [v, 0], sigma: s, rest: s, hbar, random: randomFrom(k) });
    it.to(T);
    for (const { w, balls: [p, q] } of it.now()) got[at(p.x - q.x, p.y - q.y)] += w / 6;
  }
  const off = sum([...got].map((p, k) => Math.abs(p - wanted[k]))) / 2;
  assert.ok(off < 0.12, `${off}: ${[...got].map((v) => v.toFixed(3))} and ${[...wanted].map((v) => v.toFixed(3))}`);
});
test("one look settles every ball at once, as often as the branches say", () => {
  const shot = { balls: [{ x: -8, y: 0 }, { x: 9, y: 3.6 }], v: [5, 0.95], sigma: 0.17, hbar: 0.03 };
  const it = new Branches({ ...shot, random: randomFrom(8) });
  it.to(POOL.run);
  const [cue, one] = it.potted().map(sum);
  const both = sum(it.list.filter(({ balls: [a, b] }) => a.in !== undefined && b.in !== undefined).map((b) => b.w));
  const seen = [0, 0, 0];
  const tries = 3000;
  for (let k = 0; k < tries; k++) {
    const { balls: [a, b] } = it.look();
    seen[0] += a.in !== undefined;
    seen[1] += b.in !== undefined;
    seen[2] += a.in !== undefined && b.in !== undefined;
  }
  [cue, one, both].forEach((p, k) => near(seen[k] / tries, p, 4 * Math.sqrt((p * (1 - p)) / tries) + 1e-3));
});
test("the collapse picks one branch and leaves the odds as they were", () => {
  const shot = { balls: [{ x: -8, y: 0 }, { x: 6, y: 1 }], v: [5, 0], sigma: 0.17, hbar: 0.03, most: 300 };
  const still = new Branches({ ...shot, random: randomFrom(1) });
  still.to(POOL.run);
  const wanted = sum(still.potted()[1]);
  let [in_, live] = [0, 0];
  const tries = 120;
  for (let k = 0; k < tries; k++) {
    const it = new Branches({ ...shot, rate: 2, random: randomFrom(k + 10) });
    it.to(POOL.run);
    near(sum(it.list.map((b) => b.w)), 1, 1e-9);
    in_ += sum(it.potted()[1]) / tries;
    live += 1 / sum(it.list.map((b) => b.w ** 2)) / tries;
  }
  near(in_, wanted, 4 * Math.sqrt((wanted * (1 - wanted)) / tries) + 0.02);
  assert.ok(live < 4, `${live} branches still count`);
});

// --- the game --------------------------------------------------------------------------------------------------------------------------------
const long = 2 * POOL.run / 2.6;
test("a shot is the same however the time is cut up", () => {
  const [a, b] = [1, 2].map(() => pool({ settle: "rate", rate: 1 }));
  for (let k = 0; k < 40; k++) a.advance(0.1);
  b.advance(4);
  assert.deepEqual(a.wave.look().balls, b.wave.look().balls);
  near(film(long), POOL.run, 1e-9);
});
test("the clouds collapse a moment after the balls have stopped, or only when somebody looks, or by themselves all the time", () => {
  const it = pool();
  it.strike(6, 0.3);
  assert.deepEqual([it.show, it.shots, it.phase], [false, 1, "run"]);
  it.strike(6, 0);
  assert.equal(it.shots, 1, "one shot at a time");
  it.advance(long + 1);
  assert.equal(it.phase, "wait", "the clouds can be seen first");
  assert.ok(it.frame().map.some(Boolean));
  it.advance(0.5);
  assert.equal(it.phase, "done");
  it.advance(5);
  assert.equal(it.phase, "aim");
  const by = pool({ settle: "look" });
  by.strike(6, 0.3);
  by.advance(100);
  assert.equal(by.phase, "wait");
  by.look();
  assert.equal(by.phase, "done");
  const other = pool({ settle: "rate", rate: 0.1 });
  other.strike(6, 0.3);
  other.advance(long + 5);
  assert.equal(other.phase, "done", "the slowest collapse has settled within five seconds of the end");
});
test("to point at a cloud puts the collapse off, to point beside one does not", () => {
  const at = (it) => it.wave.now()[0].balls.find((b) => b.in === undefined);
  const it = pool();
  it.strike(6, 0.3);
  it.advance(long + 1);
  const b = at(it);
  it.ask(b.x, b.y);
  it.advance(1);
  assert.equal(it.phase, "wait");
  it.ask(b.x, b.y, true);
  it.advance(30);
  assert.equal(it.phase, "wait", "a finger holds it");
  it.ask();
  it.advance(1.5);
  assert.equal(it.phase, "done");
  const by = pool();
  by.strike(0.6, 0);
  by.advance(long + 1);
  by.ask(-15, 7);
  by.advance(0.5);
  assert.equal(by.phase, "done");
});
test("between two ticks the picture goes on moving, for clouds and for ordinary balls", () => {
  for (const mode of ["quantum", "classical"]) {
    const it = pool({ mode });
    it.strike(6, 0.3);
    it.advance(4.5);
    const seen = new Set();
    for (let k = 0; k < 30; k++) {
      it.advance(1 / 60);
      const { map, balls } = it.frame();
      seen.add(map ? map.map((m) => m?.reduce((s, v, q) => s + v * (q % 240), 0)).join() : JSON.stringify(balls));
    }
    assert.equal(seen.size, 30, mode);
  }
});
test("what is drawn between two ticks is where the balls get to", () => {
  // Drawn just before the next tick, and after it.
  for (const time of [0.6, 1.1, 1.7, 2.6]) {
    const it = pool({ hbar: 0.03 });
    it.strike(6, 0.3);
    while (film(it.since) < time || (it.wave.ticks + 1) * POOL.tick - film(it.since) > 0.003) it.advance(1 / 2000);
    const [was, n] = [it.frame(), it.wave.ticks];
    while (it.wave.ticks === n) it.advance(1 / 2000);
    const now = it.frame();
    const off = Math.max(...now.map.map((m, i) => (m && was.map[i] ? sum([...m].map((v, q) => Math.abs(v - was.map[i][q]))) / sum([...m]) : 0)));
    assert.ok(off < 0.12, `${off} at ${time}`);
  }
});
test("a look while the balls roll leaves an ordinary table that rolls on", () => {
  const it = pool();
  it.strike(6, 0.3);
  it.advance(2);
  it.look();
  assert.equal(it.phase, "run");
  assert.ok(it.real && !it.wave);
  it.advance(long - 1.9);
  assert.equal(it.phase, "done");
});
test("the switch plays the last shot the other way, and the game goes on from where it was", () => {
  const it = pool({ mode: "classical" });
  it.strike(6, 0.3);
  it.advance(20);
  const lie = JSON.stringify(it.balls);
  it.set({ ...own, mode: "quantum" }, ["mode"]);
  assert.ok(it.wave, "it plays again");
  it.advance(long + 0.1);
  it.look();
  it.advance(5);
  assert.equal(JSON.stringify(it.balls), lie);
  assert.equal(it.shots, 1);
});
test("a dropped cue ball costs a shot and comes back to its spot", () => {
  const it = pool({ mode: "classical", rack: "one" });
  it.strike(...struck([-9, 0], [0, 8.4]).map((v) => v * 1));
  it.advance(20);
  assert.equal(it.shots, 2);
  assert.deepEqual([it.balls[0].x, it.balls[0].y, it.phase], [-9, 0, "aim"]);
});
test("to ask changes nothing, and shows the branches in which that ball is there", () => {
  const it = pool({ settle: "look" });
  it.strike(6, 0.3);
  it.advance(10);
  const before = it.wave.list.map((b) => b.w);
  const b = it.wave.now().find(({ balls }) => balls[1].in === undefined).balls[1];
  it.ask(b.x, b.y);
  const { map } = it.frame();
  assert.deepEqual(it.wave.list.map((b) => b.w), before);
  assert.ok(map.some((m, i) => (m ? m[Math.floor((b.y + 9) / 0.15) * 240 + Math.floor((b.x + 18) / 0.15)] : Math.hypot((it.frame().balls[i]?.x ?? 99) - b.x, (it.frame().balls[i]?.y ?? 99) - b.y) < 1.2) > 0.6), "one ball is there for certain");
});
test("the cheat puts a ball where it is wanted, and the others where they belong with that", () => {
  // Half the chance: ball 1 left and ball 2 up, or ball 1 right and ball 2 down.
  const it = new Branches({ balls: [{ x: 0, y: 0 }, { x: 5, y: 0 }], v: [1, 0], sigma: 0.1, hbar: 0.01, random: randomFrom(3) });
  const at = (x, y) => ({ x, y, vx: 0, vy: 0 });
  it.list = [[0.3, -8, 5], [0.7, 8, -5]].map(([w, x, y]) => ({ w, many: 1, t: 0, balls: [at(x, 0), at(0, y)], next: null, last: -1 }));
  for (let k = 0; k < 20; k++) {
    const { chance, balls } = it.choose(0, [-7.5, 0.2]);
    near(chance, 0.3, 1e-12);
    assert.deepEqual([balls[0].x, balls[0].y, balls[1].x, balls[1].y], [-7.5, 0.2, 0, 5]);
  }
  assert.equal(it.choose(0, [0, 0]), null, "no chance there");
  // Two branches that both go with it come up by their chances.
  it.list = [[0.2, 5], [0.6, -5], [0.2, 0]].map(([w, y], m) => ({ w, many: 1, t: 0, balls: [at(m < 2 ? -8 : 8, 0), at(0, y)], next: null, last: -1 }));
  let up = 0;
  for (let k = 0; k < 2000; k++) up += it.choose(0, [-8, 0]).balls[1].y > 0;
  near(up / 2000, 0.25, 0.04);
});
test("the cheat's odds are those of a look, for a wave and for a pocket too", () => {
  const it = new Branches({ balls: [{ x: 0, y: 0 }, { x: 9, y: 0 }], v: [0.01, 0], sigma: 1, hbar: 0.01, random: randomFrom(5) });
  const spot = [0.9, 0.6];
  let found = 0;
  for (let k = 0; k < 4000; k++) {
    const [b] = it.look().balls;
    found += Math.hypot(b.x - spot[0], b.y - spot[1]) < POOL.ball;
  }
  near(it.choose(0, spot).chance, found / 4000, 0.03);
  const game = pool({ settle: "look", cheat: "on" });
  game.strike(6, 0.3);
  game.advance(long + 1);
  const all = game.wave.potted().map((v) => [...v]);
  const [ball, hole] = [1, 2, 3].flatMap((i) => all[i].map((v, p) => [i, p, v])).sort((a, b) => b[2] - a[2])[0];
  const wanted = all[ball][hole];
  game.cheat(...POOL.pockets[hole].slice(0, 2));
  assert.deepEqual([game.phase, game.balls[ball].in, game.cheats], ["done", hole, 1]);
  near(game.event.chance, wanted, 1e-12);
});
test("a ball that lies at a cushion is hit as one there, with what is beyond the cushion reflected", () => {
  const shot = { balls: [{ x: 0, y: 0 }, { x: 13.6, y: -7.75 }], v: [5, -2.7], sigma: Math.sqrt(0.05), hbar: 0.05 };
  const random = randomFrom(5);
  const inside = ({ x, y, vx, vy }) => {
    const [p, q] = [fold(x, POOL.half[0]), fold(y, POOL.half[1])];
    return { x: p, y: q, vx: p === x ? vx : -vx, vy: q === y ? vy : -vy };
  };
  const tries = 20000;
  let wanted = 0;
  for (let k = 0; k < tries; k++) {
    const balls = classical({ ...shot, random }).map(inside);
    roll(balls, POOL.run);
    wanted += (balls[0].in !== undefined) / tries;
  }
  let got = 0;
  for (let k = 0; k < 20; k++) {
    const it = new Branches({ ...shot, random: randomFrom(k + 1) });
    it.to(POOL.run);
    got += sum([...it.potted()[0]]) / 20;
  }
  near(got, wanted, 0.012, "0.11 more if it is not reflected");
});
test("near a cushion, too, the cheat's odds are those of a look", () => {
  const it = new Branches({ balls: [{ x: 16.7, y: 0 }], v: [0, 0], sigma: 1.2, hbar: 0.1, random: randomFrom(7) });
  const spot = [15.6, 0];
  let found = 0;
  for (let k = 0; k < 6000; k++) {
    const [b] = it.look().balls;
    found += Math.hypot(b.x - spot[0], b.y - spot[1]) < POOL.ball;
  }
  near(it.choose(0, spot).chance, found / 6000, 0.03);
});
test("a look draws the velocity together with the place, and the cheat the velocity that goes with its place", () => {
  const shot = { balls: [{ x: -5, y: 0 }], v: [1, 0], sigma: 0.25, hbar: 0.1 };
  const it = new Branches({ ...shot, random: randomFrom(9) });
  const spread = (list) => {
    const mean = sum(list) / list.length;
    return [mean, Math.sqrt(sum(list.map((v) => (v - mean) ** 2)) / list.length)];
  };
  const looks = (n) => Array.from({ length: n }, () => it.look().balls[0]);
  const [mean, wide] = spread(looks(3000).map((b) => b.vx));
  near(mean, 1, 0.015);
  near(wide, 0.2, 0.01, "ħ/2σ");
  it.to(4);
  // By now what is ahead is what was faster.
  const { c, x } = it.now()[0].balls[0];
  const all = looks(4000);
  near(sum(all.map((b) => (b.x - x) * (b.vx - 1))) / all.length, c[2], 0.1 * c[2]);
  const [fast, left] = spread(Array.from({ length: 2000 }, () => it.choose(0, [x + 0.8, 0]).balls[0].vx));
  near(fast, 1 + (0.8 * c[2]) / c[0], 0.01);
  near(left, Math.sqrt(c[10] - c[2] ** 2 / c[0]), 0.01);
});
test("a wave can be pointed at, and cheated with, away from its middle too", () => {
  const it = pool({ hbar: 0.1, grip: 2.5, settle: "look", cheat: "on" });
  it.strike(1, 0);
  it.advance(0.1);
  const [cue] = it.wave.now()[0].balls;
  const spot = [cue.x, cue.y + 1.3];
  it.ask(...spot);
  const { asked, map } = it.frame();
  const { chance } = it.wave.choose(0, spot);
  assert.equal(asked.ball, 0);
  near(asked.chance, chance, 0.02);
  const heavy = map[0].reduce(([s, y], v, q) => [s + v, y + v * ((Math.floor(q / 240) + 0.5) * 0.15 - 9)], [0, 0]);
  assert.ok(heavy[1] / heavy[0] > cue.y + 0.4, "its cloud is then where somebody points");
  it.cheat(...spot);
  assert.deepEqual([it.cheats, it.real[0].x, it.real[0].y], [1, ...spot]);
});
test("the cheat does nothing while it is off, or where there is no chance", () => {
  const it = pool({ settle: "look" });
  it.strike(6, 0.3);
  it.advance(3);
  it.cheat(5, 0);
  assert.ok(it.wave);
  it.set({ ...own, settle: "look", cheat: "on" }, ["cheat"]);
  it.cheat(-13, 0);
  assert.ok(it.wave && it.frame().refused);
  assert.equal(it.cheats, 0);
});
test("every rack fits its table", () => {
  for (const { balls } of Object.values(RACKS)) balls.forEach(([x, y], i) => {
    assert.ok(Math.abs(x) < POOL.half[0] && Math.abs(y) < POOL.half[1]);
    balls.slice(0, i).forEach(([a, b]) => assert.ok(Math.hypot(a - x, b - y) > TOUCH));
  });
});

// --- hands ------------------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');
const shown = async (n = 3) => {
  settle([$("a")]);
  await pass(n);
};
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
const over = (view) => lay(view.shown.frame.extent, { w: 300, h: 200, room: 50, head: view.main.state?.head ?? 38 });
test("with the cheat on, a press on a cloud chooses, and with it off it only asks", async () => {
  for (const cheat of ["off", "on"]) {
    const view = mount($("a"), "pool", { seed: 2, play: false, params: { cheat, settle: "look" } });
    await shown();
    view.act("strike", 6, 0.3);
    view.seek(3);
    await view.settled();
    view.act("strike", 6, 0.3);
    view.step(8);
    await view.settled();
    const { map, extent } = view.shown.frame;
    const m = map.find(Boolean);
    const q = m.indexOf(Math.max(...m));
    const at = over(view).put(((q % 240) + 0.5) * 0.15 - 18, (Math.floor(q / 240) + 0.5) * 0.15 - 9);
    const { canvas } = view.main;
    canvas.fire("pointerdown", spot(at));
    canvas.fire("pointerup", spot(at));
    await view.settled();
    assert.equal(Boolean(view.shown.frame.map), cheat === "off", cheat);
    assert.equal(view.shown.frame.cheats, cheat === "on" ? 1 : 0);
    assert.ok(extent);
    view.destroy();
  }
});
test("a pull strikes, the keys do too, and Look looks", async () => {
  const view = mount($("a"), "pool", { seed: 2, buttons: true, play: false });
  await shown();
  const { canvas } = view.main;
  canvas.fire("pointerdown", spot(over(view).put(-4, 0)));
  canvas.fire("pointermove", spot(over(view).put(3, 0)));
  canvas.fire("pointerup", spot(over(view).put(3, 0)));
  await view.settled();
  assert.equal(view.readings.shots, 1);
  view.pause();
  view.act("look");
  await view.settled();
  assert.equal(view.shown.frame.map, undefined);
  view.destroy();
  const other = mount($("a"), "pool", { seed: 2, buttons: true, play: false });
  await shown();
  for (const key of ["ArrowUp", "ArrowLeft", "Enter"]) assert.ok(other.main.canvas.fire("keydown", { key }).stopped, key);
  await other.settled();
  assert.equal(other.readings.shots, 1);
  other.destroy();
});
