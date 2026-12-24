// The later games: mini golf, the Galton board, the orbital sculptor and catch the electron, against closed forms, sums over every
// path, and numbers worked out another way.
//
//     node tests/js/play-more.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "./page.mjs";
import { CHASE, Chase, jitter, worth } from "../../demos/catch.js";
import { LANDS, Board, binomial, bins, spread, walk } from "../../demos/galton.js";
import { GREEN, Golf, HOLES } from "../../demos/golf.js";
import { mount, run } from "../../demos/index.js";
import { defaults } from "../../demos/kit/define.js";
import { lay } from "../../demos/kit/field.js";
import { randomFrom } from "../../demos/kit/run.js";
import { places } from "../../demos/kit/volume.js";
import { CLAY, N, Sculpture, amplitudes } from "../../demos/sculptor.js";
import { Table } from "../../demos/parts/table.js";
import * as qm from "../../js/qmkit.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const sum = (a) => a.reduce((s, v) => s + v, 0);
const own = (name) => defaults(run(name).demo);
/** Random numbers that somebody has chosen, and after them a half for ever. */
const chosen = (...list) => () => list.shift() ?? 0.5;

// --- mini golf ----------------------------------------------------------------------------------------------------------------------
const golf = (more = {}, random = randomFrom(3)) => new Golf({ ...own("golf"), ...more }, { random });
const roll = GREEN.run / GREEN.pace;
test("every hole has its tee and its cup in the open, and its show putt has a chance", () => {
  HOLES.forEach(({ name, tee, cup }, i) => {
    const it = golf({ hole: i + 1 });
    const { grid, V } = it.table;
    for (const [x, y] of [tee, cup]) {
      for (let p = 0, q = 0; p < grid.nx; p++) {
        for (let r = 0; r < grid.ny; r++, q++) if (Math.hypot(grid.x[p] - x, grid.y[r] - y) < 1.4) assert.ok(V[q] < 5, `${name}: ${V[q]} at ${x}, ${y}`);
      }
    }
    it.advance(roll - 0.01);
    assert.ok(it.table.lost > 0.03 && it.table.lost < 0.75, `${name}: ${it.table.lost}`);
    near(it.table.lost + it.table.norm(), 1, 1e-9, "in the cup or on the green");
  });
});
test("the wave gets through the thin wall round the cup, and hardly through a thicker one", () => {
  const { tee, putt, ground } = HOLES[3];
  assert.ok(putt[0] ** 2 / 2 < 16);
  const it = golf({ hole: 4 });
  it.advance(roll - 0.01);
  const thin = it.table.lost;
  const thick = golf({ hole: 4 });
  thick.table.shape((x, y) => Math.max(thick.table.V[0] * 0, Math.abs(Math.hypot(x - 13, y) - 4) < 0.6 ? 16 : 0, Math.abs(x) > 24.5 || Math.abs(y) > 11.5 ? 40 : 0));
  thick.table.throwIn({ x: tee[0], y: tee[1], kx: putt[0], ky: putt[1], sigma: 1.8 });
  thick.advance(roll - 0.01);
  assert.ok(ground(13, 4, 0.08) > 12);
  assert.ok(thin > 15 * thick.table.lost, `${thin} and ${thick.table.lost}`);
});
test("the first putt goes back to the tee and counts one, and the ball is putted from where it was found", () => {
  const it = golf({}, chosen(0.999, 0.5, 0.5, 0.5, 0.5));
  it.advance(1);
  assert.deepEqual([it.show, it.strokes], [true, 0]);
  it.look(); // the show's own look changes nobody's card
  assert.deepEqual(it.card, {});
  const mine = golf({}, () => 0.1); // an early number, so it is found on the green
  mine.putt(3, 0);
  assert.deepEqual([mine.show, mine.strokes, mine.phase, mine.ball], [false, 1, "roll", HOLES[0].tee]);
  mine.putt(3, 0);
  assert.equal(mine.strokes, 1, "one putt at a time");
  mine.advance(1);
  mine.look();
  assert.equal(mine.phase, "found");
  const { at } = mine.event;
  mine.advance(10);
  assert.deepEqual([mine.phase, mine.ball], ["lie", at]);
  const m = mine.table.grid.moments(mine.table.psi);
  near(m.meanX, at[0], 1e-3);
  near(m.meanY, at[1], 1e-3);
  mine.putt(0, 2);
  assert.equal(mine.strokes, 2);
  // The cup: a number beyond everything that is still on the green.
  mine.random = () => 2;
  mine.look();
  assert.deepEqual([mine.phase, mine.card], ["in", { 1: 2 }]);
  mine.advance(50);
  assert.equal(mine.phase, "in", "it waits for the next putt");
  mine.again();
  assert.deepEqual([mine.phase, mine.card, mine.strokes], ["lie", {}, 0]);
});
test("the ball drops as often as the chance says", () => {
  const it = golf({});
  it.advance(roll - 0.01);
  const { table } = it;
  const chance = table.lost;
  const kept = [table.psi.re.slice(), table.psi.im.slice()];
  const random = randomFrom(11);
  let inside = 0;
  const tries = 1500;
  for (let i = 0; i < tries; i++) {
    table.psi.re.set(kept[0]);
    table.psi.im.set(kept[1]);
    table.lost = chance;
    if (!table.find(GREEN.blur, random)) inside++;
  }
  near(inside / tries, chance, 4 * Math.sqrt((chance * (1 - chance)) / tries));
});
test("a ball found in a wall is laid beside it", () => {
  const it = golf({ hole: 2 });
  it.putt(1, 0);
  // Everything that is left is put into the bank, where a blurred find can end up as well.
  it.table.throwIn({ x: -1, y: -9, kx: 0, ky: 0, sigma: 0.3 });
  it.look();
  const [x, y] = it.event.at;
  const { grid, V } = it.table;
  const q = grid.x.indexOf(x) * grid.ny + grid.y.indexOf(y);
  assert.ok(V[q] <= 5);
  assert.ok(Math.abs(x + 1) < 2.5, `${x}, ${y}`);
});

// --- the Galton board ----------------------------------------------------------------------------------------------------------------
/** The same board by adding up all 2ⁿ paths one by one: 1/√2 at every peg, and i more at every turn back. */
function byPaths(rows, way) {
  const out = Array.from({ length: rows + 1 }, () => [[0, 0], [0, 0]]); // for each bin, what comes from its left and its right
  for (const start of [0, 1]) {
    for (let path = 0; path < 1 << rows; path++) {
      let [turns, going, right] = [0, start, 0];
      for (let row = 0; row < rows; row++) {
        const next = (path >> row) & 1;
        turns += next !== going;
        right += next;
        going = next;
      }
      const size = 2 ** (-rows / 2);
      const [c, s] = [[1, 0], [0, 1], [-1, 0], [0, -1]][turns % 4];
      const [a, b] = way[start];
      out[right][going][0] += size * (a * c - b * s);
      out[right][going][1] += size * (a * s + b * c);
    }
  }
  return out.map((z) => sum(z.map(([a, b]) => a * a + b * b)));
}
const h = Math.SQRT1_2;
const BOTH = [[h, 0], [h, 0]];
test("an unwatched board adds up all its paths", () => {
  for (const rows of [1, 2, 5, 9]) {
    for (const way of [BOTH, [[0, 0], [1, 0]], [[h, 0], [0.3 * h, Math.sqrt(1 - 0.09) * h]]]) {
      const got = bins(walk({ rows, watched: 0, way }).at(-1));
      byPaths(rows, way).forEach((v, k) => near(got[k], v, 1e-12, `row ${rows}, bin ${k}`));
    }
  }
});
test("a board that is always watched is an ordinary one, and between the two every chance stays one", () => {
  for (const rows of [2, 12, 20]) {
    const got = bins(walk({ rows, watched: 1, way: BOTH }).at(-1));
    binomial(rows).forEach((v, k) => near(got[k], v, 1e-12));
    near(spread(got), Math.sqrt(rows) / 2, 1e-12);
  }
  let last = Infinity;
  for (const watched of [0, 0.05, 0.15, 0.4, 1]) {
    const stages = walk({ rows: 12, watched, way: BOTH });
    for (const { p, a } of stages) {
      near(sum(p), 1, 1e-12);
      p.forEach((v, i) => assert.ok(a[i][0] ** 2 + a[i][1] ** 2 <= v + 1e-12, "the unseen part is no more than the whole"));
    }
    near(sum(stages.at(-1).a.map(([x, y]) => x * x + y * y)), (1 - watched) ** 12, 1e-12);
    const now = spread(bins(stages.at(-1)));
    assert.ok(now < last, `${watched}: ${now}`);
    last = now;
    const all = bins(stages.at(-1));
    all.forEach((v, k) => near(v, all[12 - k], 1e-12, "both sides alike"));
  }
});
test("a few watched rows match a sum over who saw what", () => {
  // Three rows, each watched or not: the board's answer has to be the average over the eight cases.
  const watched = 0.3;
  const step = (rho, seen) => { // one row on a list of [weight, amplitudes]
    const next = rho.map(([w, a]) => {
      const b = Array.from({ length: a.length + 2 }, () => [0, 0]);
      for (let j = 0; j < a.length / 2; j++) {
        const [l, r] = [a[2 * j], a[2 * j + 1]];
        b[2 * j] = [h * (l[0] - r[1]), h * (l[1] + r[0])];
        b[2 * j + 3] = [h * (r[0] - l[1]), h * (r[1] + l[0])];
      }
      return [w, b];
    });
    return seen ? next.flatMap(([w, b]) => b.map((z, i) => [w, b.map((_, k) => (k === i ? z : [0, 0]))])) : next;
  };
  const want = new Array(8).fill(0);
  for (let cases = 0; cases < 8; cases++) {
    let rho = [[1, BOTH]];
    let weight = 1;
    for (let row = 0; row < 3; row++) {
      const seen = (cases >> row) & 1;
      weight *= seen ? watched : 1 - watched;
      rho = step(rho, seen);
    }
    for (const [w, a] of rho) a.forEach(([x, y], i) => (want[i] += weight * w * (x * x + y * y)));
  }
  walk({ rows: 3, watched, way: BOTH }).at(-1).p.forEach((v, i) => near(v, want[i], 1e-12));
});
test("at 90° the whole wave starts out to one side", () => {
  const { p } = walk({ rows: 1, watched: 0, way: [[h, 0], [0, h]] }).at(-1);
  near(Math.max(...bins({ p })), 1, 1e-12);
});
test("balls land at the end of each drop and follow the chances, however time is cut", () => {
  const board = () => new Board({ ...own("galton"), rate: 1000 }, { random: randomFrom(5) });
  const [a, b] = [board(), board()];
  a.advance(LANDS - 0.01);
  assert.equal(a.n, 0);
  a.advance(0.02);
  assert.equal(a.n, 1000);
  a.advance(39);
  for (let i = 0; i < 400; i++) b.advance((LANDS + 39.01) / 400);
  assert.deepEqual(a.piles, b.piles);
  assert.equal(sum(a.piles), a.n);
  a.odds.forEach((p, k) => near(a.piles[k] / a.n, p, 4.5 * Math.sqrt((p * (1 - p)) / a.n) + 1e-9, `bin ${k}`));
});

// --- the sculptor --------------------------------------------------------------------------------------------------------------------
const mix = (some) => ({ ...Object.fromEntries(Object.keys(CLAY).map((k) => [k, 0])), ...some });
test("the shares of a mixture add up to one, and a minus sign turns a state over", () => {
  const c = amplitudes(mix({ s2: 30, p0: -40 }));
  near(c.s2, 0.6, 1e-12);
  near(c.p0, -0.8, 1e-12);
  assert.ok(Object.values(amplitudes(mix({}))).every((v) => v === 0));
  const it = new Sculpture(mix({}));
  assert.ok(it.frame().block.every((v) => v === 0) && it.beat === null);
});
test("the block holds the mixture at its places, and its phases run with the energies", () => {
  const it = new Sculpture(mix({ p0: 60, d2: 80 }));
  const atom = qm.hydrogen();
  const { reach } = it.samples;
  const at = places(N);
  const [i, j, k] = [20, 33, 38];
  const where = [i, j, k].map((v) => [at[v] * reach]);
  const [p, d] = [CLAY.p0, CLAY.d2].map((s) => atom.psi(s, ...where));
  const ratio = (atom.energy(2) - atom.energy(3)) / (qm.CONSTANTS?.fs ?? 1);
  assert.ok(ratio < 0);
  for (const share of [0, 0.25, 0.5]) {
    it.seek(share * it.beat);
    const [cos, sin] = [Math.cos(2 * Math.PI * share), -Math.sin(2 * Math.PI * share)]; // e^{−i(E₃−E₂)t} after a share of a beat
    const block = it.block();
    const q = 2 * ((k * N + j) * N + i);
    const re = 0.6 * p.re[0] + 0.8 * (d.re[0] * cos - d.im[0] * sin);
    const im = 0.6 * p.im[0] + 0.8 * (d.re[0] * sin + d.im[0] * cos);
    near(block[q] * it.scale, re, 1e-6 * Math.hypot(re, im) + 1e-9);
    near(block[q + 1] * it.scale, im, 1e-6 * Math.hypot(re, im) + 1e-9);
  }
  // 2 → 3 is the Balmer α line: 656 nm, a period of 2.19 fs.
  near(it.beat, 2.19, 0.005);
});
test("the mean position is the integral over the cloud", () => {
  const it = new Sculpture(mix({ s2: 50, p0: 60, pp: 20, d0: -40, f3: 30 }));
  // A grid of its own, of midpoints in a wide cube: the block's places are too few far out.
  const atom = qm.hydrogen();
  const n = 96;
  const wide = 60;
  const d = (2 * wide) / n;
  const axis = Float64Array.from({ length: n }, (_, q) => (q + 0.5) * d - wide);
  const size = n ** 3;
  const [x, y, z] = [0, 1, 2].map((a) => Float64Array.from({ length: size }, (_, q) => axis[Math.floor(q / n ** a) % n]));
  const t = 0.7;
  const [re, im] = [new Float64Array(size), new Float64Array(size)];
  for (const k of it.used) {
    const psi = atom.psi(CLAY[k], x, y, z);
    const level = it.levels.find((l) => l.n === CLAY[k][0]);
    const a = -(level.energy - it.levels[0].energy) * t * (2 * Math.PI) / ((atom.energy(4) - atom.energy(3)) * it.beat);
    for (let q = 0; q < size; q++) {
      re[q] += it.c[k] * (psi.re[q] * Math.cos(a) - psi.im[q] * Math.sin(a));
      im[q] += it.c[k] * (psi.re[q] * Math.sin(a) + psi.im[q] * Math.cos(a));
    }
  }
  const mean = [0, 0, 0];
  let norm = 0;
  for (let q = 0; q < size; q++) {
    const p = (re[q] ** 2 + im[q] ** 2) * d ** 3;
    norm += p;
    mean[0] += p * x[q];
    mean[1] += p * y[q];
    mean[2] += p * z[q];
  }
  near(norm, 1, 4e-3, "norm"); // points 1.25 a₀ apart miss a little of the peak that 2s has at the nucleus
  it.mean(t).forEach((v, a) => near(v, mean[a], 0.01, "xyz"[a]));
  assert.ok(Math.hypot(...mean) > 1);
});
test("states of one energy stand still, and the planet's lump goes round", () => {
  const still = new Sculpture(mix({ s2: 70, p0: 70 }));
  assert.equal(still.beat, null);
  const before = still.block();
  still.advance(3);
  assert.deepEqual(still.block(), before);
  near(Math.hypot(...still.mean(0)), 3, 1e-6, "3 a₀, as in the Stark effect"); // ⟨2s|z|2p₀⟩ = −3 a₀, times 2·½
  const planet = new Sculpture(mix({ pp: 25, d2: 65, f3: 80 }));
  const angle = (t) => { const [x, y] = planet.mean(t); return Math.atan2(y, x); };
  const go = (angle(0.05 * planet.beat) - angle(0) + 3 * Math.PI) % (2 * Math.PI) - Math.PI;
  assert.ok(go > 0.2, `it goes round the way that +m says: ${go}`);
});

// --- catch the electron ----------------------------------------------------------------------------------------------------------------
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

// --- hands ----------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');
const shown = async (n = 3) => {
  settle([$("a")]);
  await pass(n);
};
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
const over = (view) => lay(view.shown.frame.extent, { w: 300, h: 200, room: 50, head: 0 }); // neither has a row of tools
const button = (text) => $("a").querySelectorAll("button").find((b) => b.textContent === text);
test("on the green a pull putts from the ball, and the keys do too", async () => {
  const view = mount($("a"), "golf", { seed: 2, buttons: true, play: false });
  await shown();
  const { canvas } = view.main;
  assert.equal(button("Look now").disabled, true, "nobody looks into the show");
  canvas.fire("pointerdown", spot(over(view).put(-10, 0)));
  canvas.fire("pointermove", spot(over(view).put(-9, 0)));
  canvas.fire("pointerup", spot(over(view).put(-9, 0)));
  await view.settled();
  view.pause();
  assert.deepEqual([view.shown.frame.show, view.readings.strokes, view.shown.frame.phase], [false, 1, "roll"]);
  assert.equal(button("Look now").disabled, false);
  button("Look now").click();
  await view.settled();
  assert.match(view.caption, /^(Not in the cup|In the cup)/);
  button("Next hole").click();
  await view.settled();
  assert.deepEqual([view.params.hole, view.readings.strokes, view.shown.frame.phase], [2, 0, "lie"]);
  for (const key of ["ArrowRight", "ArrowRight", "ArrowUp", "Enter"]) assert.ok(canvas.fire("keydown", { key }).stopped, key);
  await view.settled();
  assert.equal(view.readings.strokes, 1);
  view.destroy();
});
test("a new hole shows its own ground, and after a hole the line starts from the tee again", async () => {
  const view = mount($("a"), "golf", { seed: 2, buttons: true, play: false });
  await shown();
  const { canvas, keep } = view.main;
  const first = keep.shade;
  view.set({ hole: 2 });
  await shown();
  assert.notEqual(keep.shade, first);
  // In the cup from a place on the way, then a tap on the tee: the ball stands still there.
  const { frame } = view.shown;
  Object.assign(frame, { show: false, phase: "in", ball: [-6, 1], event: { kind: "in", chance: 0.5 } });
  const { tee } = HOLES[1];
  canvas.fire("pointerdown", spot(over(view).put(...tee)));
  assert.deepEqual(keep.draft.from, tee);
  canvas.fire("pointerup", spot(over(view).put(...tee)));
  await view.settled();
  assert.equal(view.readings.strokes, 0, "a tap is no putt");
  view.destroy();
});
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

test("without WebGL 2 the sculptor's slice leaves out what is thin too", async () => {
  const view = mount($("a"), "sculptor", { play: false, params: { cut: 0 } });
  settle([$("a")]);
  await view.settled();
  const lit = () => {
    const { data } = view.main.canvas.context.images.at(-1).context.put;
    let n = 0;
    for (let q = 0; q < data.length; q += 4) n += Math.max(data[q], data[q + 1], data[q + 2]) > 8;
    return n;
  };
  const seen = [lit()];
  for (const cut of [20, 60]) {
    view.set({ cut });
    await view.settled();
    seen.push(lit());
  }
  assert.ok(seen[0] > seen[1] && seen[1] > seen[2] && seen[2] > 0, seen.join(", "));
  view.destroy();
});
