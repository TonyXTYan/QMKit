// demos/parts/table.js, the table under the demos that are played with, and its measurements: against closed forms, counts and numbers worked
// out another way.
//
//     node tests/js/demos/table.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { lay } from "../../../demos/kit/field.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { camera, project } from "../../../demos/kit/surface.js";
import { onFloor } from "../../../demos/kit/pictures.js";
import { SANDBOX, SCENES, SandboxRun } from "../../../demos/sandbox.js";
import { Table } from "../../../demos/parts/table.js";
import * as qm from "../../../js/qmkit.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const sum = (a) => a.reduce((s, v) => s + v, 0);
const table = (more = {}) => new Table({ ...SANDBOX, ...more });
const moments = (t) => t.grid.moments(t.psi);

// --- the table ---------------------------------------------------------------------------------------------------------------------------
test("a wave on an empty table moves and spreads as the closed form says, and none of it is lost", () => {
  const t = table({ edge: 0 });
  t.throwIn({ x: -6, y: 2, kx: 3, ky: -1, sigma: 1.5 });
  t.advance(150);
  const free = qm.packets.freeGaussian({ sigma0: 1.5 }).sigma(3);
  const m = moments(t);
  near(m.meanX, 3, 1e-6, "x");
  near(m.meanY, -1, 1e-6, "y");
  near(m.sigmaX, free, 1e-6, "width");
  near(m.sigmaY, free, 1e-6, "width");
  near(t.norm(), 1, 1e-12, "norm");
  const { kinetic, potential } = t.energy();
  near(kinetic, 5 + 1 / (4 * 1.5 ** 2), 0.02, "energy"); // of the grid's own differences, so not quite exact
  assert.equal(potential, 0);
});

test("the round bowl swings a wave of the right width round without spreading it", () => {
  const { ground, packet, omega } = SCENES.bowl;
  const t = table();
  t.shape(ground);
  t.throwIn(packet);
  const quarter = Math.PI / 2 / omega;
  t.advance(Math.round(quarter / t.dt));
  const m = moments(t);
  near(m.meanX, 0, 0.03, "x"); // from (x₀, 0) with momentum p to (0, p/ω)
  near(m.meanY, packet.ky / omega, 0.02, "y");
  near(m.sigmaX, packet.sigma, 0.01, "width");
});

test("the edges take a wave and send next to nothing back", () => {
  for (const [kx, most] of [[1.5, 0.03], [3, 0.004], [5, 0.004]]) {
    const t = table();
    t.throwIn({ x: 12, y: 0, kx, ky: 0, sigma: 2 });
    t.advance(Math.round(40 / kx / t.dt));
    assert.ok(t.norm() < most, `${t.norm()} left at momentum ${kx}`);
    near(t.lost + t.norm(), 1, 1e-12);
  }
});

test("half the time step changes next to nothing among hard pillars", () => {
  const runs = [1, 2].map((k) => {
    const t = table({ dt: SANDBOX.dt / k });
    t.shape((x, y) => SCENES.pinball.ground(x, y, 0.35 * t.grid.dx));
    t.throwIn(SCENES.pinball.packet);
    t.advance(300 * k);
    return t;
  });
  const { re, im } = runs[0].grid.overlap(runs[0].psi, runs[1].psi);
  near(Math.hypot(re, im) / Math.sqrt(runs[0].norm() * runs[1].norm()), 1, 2e-3, "overlap");
  near(runs[0].norm(), runs[1].norm(), 5e-3); // the edges are a little stronger, being applied twice as often
});

test("a stroke raises, lowers and flattens the ground, and undoes", () => {
  const it = new SandboxRun({ ...defaults(run("sandbox").demo), scene: "empty" }, { random: Math.random });
  const { grid, V } = it.table;
  const at = (x, y) => V[Math.round((x - grid.x[0]) / grid.dx) * grid.ny + Math.round((y - grid.y[0]) / grid.dy)];
  it.mark();
  it.paint("wall", [-3, 0], [3, 0]);
  near(at(0, 0), 12, 0.6);
  near(at(0, 3), 0, 1e-6);
  it.mark();
  it.paint("erase", [0, 0], [0, 0]);
  near(at(0, 0), 0, 0.6);
  near(at(2.7, 0), 12, 0.6);
  it.undo();
  near(at(0, 0), 12, 0.6);
  it.undo();
  assert.equal(at(0, 0), 0);
  it.undo(); // nothing left to undo
  it.paint("well", [0, 0], [0, 0]);
  near(at(0, 0), -12, 0.6);
});

test("a second throw joins the first as one particle, each way as likely as the other", () => {
  const t = table();
  for (const x of [-15, 0, 15]) t.throwIn({ x, y: 0, kx: 2, ky: 1, sigma: 1.2 }, { add: true });
  near(t.norm(), 1, 1e-12);
  for (const x of [-15, 0, 15]) near(t.chanceAt(x, 0, 3) / t.chanceAt(0, 0, 3), 1, 1e-4);
  t.throwIn({ x: 5, y: 5, sigma: 1.2 });
  near(t.chanceAt(-15, 0, 1), 0, 1e-9, "a throw that starts over leaves nothing of the old wave");
});

// --- measurements ------------------------------------------------------------------------------------------------------------------------
test("a look finds the particle as often as it should, and leaves the wave that the rules of measurement say", () => {
  const random = randomFrom(4);
  const [sigma, w] = [1.5, 1.3];
  const chance = (w * w) / (w * w + sigma * sigma); // of a Gaussian spot in the middle of a Gaussian wave, in two dimensions
  let yes = 0;
  const n = 300;
  for (let i = 0; i < n; i++) {
    const t = table({ n: [64, 64], length: [24, 24] });
    t.throwIn({ x: 0, y: 0, kx: 1, sigma });
    const it = t.lookAt(0, 0, w, random);
    near(it.chance, chance, 1e-6);
    near(t.norm(), 1, 1e-12);
    if (it.yes) {
      yes++;
      near(moments(t).sigmaX, 1 / Math.sqrt(1 / sigma ** 2 + 1 / w ** 2), 1e-3, "width after yes");
    } else {
      // What is left is (|ψ|² − E|ψ|²)/(1 − P), whose spread follows from those of the two Gaussians.
      const narrow = 1 / (1 / sigma ** 2 + 1 / w ** 2);
      near(moments(t).sigmaX ** 2, (sigma ** 2 - chance * narrow) / (1 - chance), 1e-3, "spread after no");
      near(t.chanceAt(0, 0, 0.2), 0, 0.012, "a hole where it was looked for");
    }
  }
  near(yes / n, chance, 4 * Math.sqrt((chance * (1 - chance)) / n), "how often");
});

test("a look that finds nothing makes it likelier that the particle has left", () => {
  const t = table();
  t.throwIn({ x: 0, y: 0, sigma: 1.5 });
  t.lost = 0.4;
  for (const part of [t.psi.re, t.psi.im]) part.forEach((v, q) => (part[q] = v * Math.sqrt(0.6)));
  const { chance } = t.lookAt(0, 0, 1.3, () => 0.999);
  near(t.lost, 0.4 / (1 - chance), 1e-9);
  near(t.lost + t.norm(), 1, 1e-9);
});

test("asked where it is, it turns up where |ψ|² says, blurred by the measurement, or not at all if it has left", () => {
  const random = randomFrom(9);
  const [sigma, blur, n] = [1.5, 0.6, 600];
  const t = table({ n: [128, 64], length: [32, 16], edge: 0 });
  const found = [];
  for (let i = 0; i < n; i++) {
    t.throwIn({ x: 2, y: -1, kx: 2, sigma });
    found.push(t.find(blur, random));
    if (i === 0) near(moments(t).sigmaX, 1 / Math.sqrt(1 / sigma ** 2 + 1 / blur ** 2), 2e-3, "width afterwards");
  }
  const spread = Math.hypot(sigma, blur);
  for (const [axis, mean] of [["x", 2], ["y", -1]]) {
    const v = found.map((p) => p[axis]);
    const m = sum(v) / n;
    near(m, mean, (4 * spread) / Math.sqrt(n), axis);
    near(Math.sqrt(sum(v.map((a) => (a - m) ** 2)) / n), spread, (4 * spread) / Math.sqrt(2 * n), `spread of ${axis}`);
  }
  t.throwIn({ x: 0, y: 0, sigma });
  for (const part of [t.psi.re, t.psi.im]) part.forEach((v, q) => (part[q] = v * Math.sqrt(0.5)));
  t.lost = 0.5;
  assert.equal(t.find(blur, () => 0.8), null);
  assert.deepEqual([t.norm(), t.lost], [0, 1]);
});

// --- hands -------------------------------------------------------------------------------------------------------------------------------

test("a place in a picture and the place on the table under it belong together", () => {
  for (const [w, h] of [[1200, 560], [390, 560]]) {
    const on = lay({ x0: -25, x1: 25, y0: -12, y1: 12 }, { w, h, room: 50, head: 50 });
    assert.equal(on.turned, w < h);
    const [x, y] = on.find(...on.put(7, -3));
    near(x, 7, 1e-9);
    near(y, -3, 1e-9);
    const [left, top, wide, tall] = on.at;
    assert.ok(left >= 0 && top >= 60 && left + wide <= w && top + tall <= h - 60);
  }
  const { matrix } = camera({ target: [0, 0, 0], yaw: -1.4, pitch: 0.4, distance: 50, aspect: 2 });
  const at = onFloor(matrix, ...project(matrix, [4, -2, 0]));
  near(at[0], 4, 1e-4);
  near(at[1], -2, 1e-4);
  assert.equal(onFloor(camera({ target: [0, 0, 0], yaw: 0, pitch: 0.1, distance: 50, aspect: 2 }).matrix, 0, 0.9), null, "there is no floor above the horizon");
});

test("a sloping table pulls a wave along as it would a ball", () => {
  const table = new Table({ ...SANDBOX, slope: 0.4 });
  table.throwIn({ x: -12, y: 0, kx: 1, ky: 0, sigma: 2 });
  table.advance(200);
  const { grid } = table;
  const t = 200 * SANDBOX.dt;
  near(grid.moments(table.psi).meanX, -12 + t + (0.4 * t * t) / 2, 1e-3);
});
test("a table without its absorbing edge shows all of itself", () => {
  const { extent, grid } = new Table({ ...SANDBOX, edge: 0 });
  assert.deepEqual([extent.x0, extent.x1], [grid.x[0], grid.x.at(-1)]);
});
