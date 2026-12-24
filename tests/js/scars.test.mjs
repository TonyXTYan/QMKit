// Quantum scars: the circle's levels against Bessel zeros, the stadium's scarred states against the usual ones,
// and a packet built from the states, holding together and coming back.
//
//     node tests/js/scars.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import scars, { ORBITS, ORBIT_KIND, STATES, Scars, boxOf, drawnOrbit, packet, scarred, usual } from "../../demos/scars.js";
import { defaults } from "../../demos/kit/define.js";
import { Run } from "../../demos/kit/run.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const own = defaults(scars);
const run = (more = {}) => new Scars({ ...own, ...more });

test("the circle's lowest levels are the Bessel zeros', and its states are whole and apart", () => {
  const circle = boxOf("circle");
  // Zeros of J0, J1, J1, J2, J2, J0, J3, J3, J1, J1: a state with turning m and its mirror share a level.
  const zeros = [2.4048255577, 3.8317059702, 3.8317059702, 5.1356223018, 5.1356223018, 5.5200781103, 6.3801618959, 6.3801618959, 7.0155866698, 7.0155866698];
  zeros.forEach((z, i) => near(circle.energies[i] / (z * z / 18), 1, 0.003, `level ${i + 1}`)); // E = z²/(2R²), R = 3 nm
  assert.equal(circle.energies.length, STATES);
  for (const n of [0, 50, 101, STATES - 1]) {
    const psi = circle.states[n];
    near(psi.reduce((sum, v) => sum + v * v, 0) * circle.grid.dA, 1, 1e-9, `norm of level ${n + 1}`);
    assert.ok(psi.every((v, q) => circle.region[q] > 0 || v === 0), `level ${n + 1} is nothing outside the walls`);
  }
  const apart = circle.states[10].reduce((sum, v, q) => sum + v * circle.states[60][q], 0) * circle.grid.dA;
  near(apart, 0, 1e-12, "levels 11 and 61 are apart");
});

test("the stadium has scarred states on its isolated unstable paths, and bouncing-ball modes on the marginal family", () => {
  const stadium = boxOf("stadium");
  // Only the isolated unstable paths carry Heller scars; up and down is the marginal bouncing-ball family.
  assert.equal(ORBIT_KIND.vertical, "bouncing-ball");
  assert.equal(ORBIT_KIND.horizontal, "scar");
  assert.equal(ORBIT_KIND.bowtie, "scar");
  for (const orbit of ["vertical", "horizontal"]) {
    const values = stadium.enhancement[orbit];
    const middle = usual(values);
    assert.ok(middle > 0.6 && middle < 1.2, `${orbit}: the usual level is spread about evenly, ${middle}`);
    const best = scarred(values);
    assert.ok(best > 40 && best <= STATES, `${orbit}: the most gathered is level ${best}`);
    assert.ok(values[best - 1] > 2 * middle, `${orbit}: level ${best} holds ${values[best - 1]}× an even share, against a usual ${middle}×`);
    assert.ok(values[best - 1] > 2, `${orbit}: and more than twice an even share outright`);
  }
  // The bow-tie scars less strongly, but its best still stands clear of the usual.
  const bowtie = stadium.enhancement.bowtie;
  assert.ok(bowtie[scarred(bowtie) - 1] > 1.4 * usual(bowtie), "bow-tie");
});

test("the bow-tie meets the caps and crosses the middle", () => {
  const segments = ORBITS.bowtie;
  for (let k = 0; k < segments.length; k += 4) {
    const [x1, y1, x2, y2] = segments.slice(k, k + 4);
    for (const [x, y] of [[x1, y1], [x2, y2]]) {
      near(Math.hypot(Math.abs(x) - 3, y), 3, 1e-12, "a corner on its cap, 3 nm from the cap centre");
    }
  }
  // The first segment passes through the middle: its ends are opposite each other.
  near(segments[0] + segments[2], 0, 1e-12);
  near(segments[1] + segments[3], 0, 1e-12);
});

test("a packet is held by the states there are, at the energy it was let go with", () => {
  const stadium = boxOf("stadium");
  for (const launch of ["horizontal", "vertical", "bowtie"]) {
    const it = packet(stadium, launch, own.width, own.push);
    assert.ok(it.caught > 0.99, `${launch}: ${(100 * it.caught).toFixed(2)}% in ${STATES} states`);
    // Half the push squared, and what confining it to its width costs: 1/(8σ²) in each of two directions.
    near(it.mean / (own.push ** 2 / 2 + 1 / (4 * own.width ** 2)), 1, 0.08, `${launch} mean energy`);
  }
});

test("the packet holds together, spreads, and comes back in part; a state only turns", () => {
  const it = run();
  const norm = (frame) => {
    let sum = 0;
    for (let q = 0; q < frame.data.length; q += 2) sum += frame.data[q] ** 2 + frame.data[q + 1] ** 2;
    return sum * it.box.grid.dA;
  };
  near(it.frame().back, 1, 1e-9, "at the start it is all back");
  it.seek(8); // 8 fs at a push of 3/nm along 30°: the middle of the packet has gone about 2 nm across
  const moved = it.frame();
  let across = 0;
  let whole = 0;
  for (let i = 0, q = 0; i < moved.grid.nx; i++) for (let j = 0; j < moved.grid.ny; j++, q++) {
    const density = moved.data[2 * q] ** 2 + moved.data[2 * q + 1] ** 2;
    across += density * moved.grid.x[i];
    whole += density;
  }
  assert.ok(across / whole > 1.4 && across / whole < 3.2, `its middle is at ${across / whole} nm across after 8 fs`);
  it.seek(0);
  near(norm(it.frame()), it.frame().caught, 1e-4, "and whole");
  let least = 1;
  let most = 0;
  for (let t = 4; t <= 280; t += 4) {
    it.seek(t);
    const frame = it.frame();
    least = Math.min(least, frame.back);
    if (t > 40) most = Math.max(most, frame.back);
    near(norm(frame), frame.caught, 1e-4, `whole at ${t} fs`);
  }
  assert.ok(least < 0.2, `it spreads: overlap falls to ${least}`);
  assert.ok(most > 0.1, `and comes back in part: overlap rises again to ${most}`);

  const one = run({ mode: "eigenstate", orbit: "vertical", level: 102 });
  const first = one.frame();
  assert.equal(first.kind, "bouncing-ball", "level 102 on the up-and-down family is a bouncing-ball mode, not a Heller scar");
  assert.ok(first.enhancement > 2 * first.usual, `level 102 is gathered, ${first.enhancement}× against a usual ${first.usual}×`);
  one.seek(37);
  const later = one.frame();
  for (let q = 0; q < first.data.length; q += 2) {
    near(later.data[q] ** 2 + later.data[q + 1] ** 2, first.data[q] ** 2 + first.data[q + 1] ** 2, 1e-6 * Math.max(1, first.data[q] ** 2 + first.data[q + 1] ** 2), "a state's density does not move");
  }
});

test("changing the path reaches the simulation, and Find a scar goes through the run's settings", () => {
  const it = new Run(scars, { mode: "eigenstate" }, { seed: 1 });
  const find = scars.buttons.find((button) => button.label === "Find a scar");
  const findBall = scars.buttons.find((button) => button.label === "Find a bouncing-ball mode");
  assert.ok(find.when(it.params), "on the bow-tie the button offers to find a scar");
  assert.ok(!findBall.when(it.params), "and not a bouncing-ball mode");
  assert.equal(it.params.orbit, "bowtie");
  assert.equal(it.frame.orbit, "bowtie");
  // As mount.js presses it: view.set(button.set(view.params)).
  it.set(find.set(it.params));
  assert.equal(it.params.level, scarred(boxOf("stadium").enhancement.bowtie), "the run's level is the scarred one");
  assert.equal(it.frame.level, it.params.level, "and the picture shows that level");
  it.set({ orbit: "vertical" });
  assert.equal(it.frame.orbit, "vertical", "the chart and readings follow the chosen path");
  assert.equal(it.frame.kind, "bouncing-ball");
  assert.equal(it.frame.best, scarred(boxOf("stadium").enhancement.vertical));
  assert.equal(it.frame.level, it.params.level, "changing another setting does not restore a stale level");
  assert.ok(!find.when(it.params), "on the marginal family there is no scar to find");
  assert.ok(findBall.when(it.params), "the button offers a bouncing-ball mode instead");
  it.set(findBall.set(it.params));
  assert.equal(it.params.level, scarred(boxOf("stadium").enhancement.vertical));
  assert.equal(it.frame.level, it.params.level);
});

test("the circle takes the same packet, and the readings say what the picture shows", () => {
  const it = run({ shape: "circle" });
  const frame = it.frame();
  assert.ok(frame.caught > 0.99, `${(100 * frame.caught).toFixed(2)}% of the packet in the circle's states`);
  const readings = scars.readings(frame, it.params);
  assert.equal(readings.level, own.level);
  near(readings.back, 1, 1e-9);
  assert.ok(readings.best > 40 && readings.best <= STATES);
});

test("presets name a Heller scar, a bouncing-ball mode, and no stadium path in the circle", () => {
  const scar = scars.presets["A Heller scar"];
  assert.equal(ORBIT_KIND[scar.orbit], "scar");
  assert.equal(scar.level, scarred(boxOf("stadium").enhancement[scar.orbit]), "the preset is the best scar on its path");
  const ball = scars.presets["A bouncing-ball mode"];
  assert.equal(ORBIT_KIND[ball.orbit], "bouncing-ball");
  assert.equal(ball.level, scarred(boxOf("stadium").enhancement.vertical));
  const circle = scars.presets["The circle instead"];
  assert.deepEqual(drawnOrbit(circle.shape, circle.orbit), [], "the circle preset draws no stadium path");
});

test("no drawn path leaves its box: the stadium bow-tie is never drawn in the circle", () => {
  assert.deepEqual(drawnOrbit("circle", "bowtie"), [], "the bow-tie belongs to the stadium");
  assert.deepEqual(drawnOrbit("circle", "none"), []);
  for (const orbit of ["vertical", "horizontal", "bowtie"]) {
    const segments = drawnOrbit("circle", orbit);
    for (let k = 0; k < segments.length; k += 2) {
      assert.ok(Math.hypot(segments[k], segments[k + 1]) <= 3 + 1e-12, `${orbit} in the circle stays within its 3 nm radius`);
    }
    assert.deepEqual(drawnOrbit("stadium", orbit), ORBITS[orbit], `${orbit} is drawn whole in the stadium`);
  }
});
