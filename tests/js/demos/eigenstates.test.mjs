// The eigenstate sandbox: boxes with exact answers, the twins that share theirs, what a hand can do to a box, and what is heard.
//
//     node tests/js/demos/eigenstates.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle as watch } from "../page.mjs";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { Box, BOXES, height, hertz, pitch, places, rungs, voices } from "../../../demos/eigenstates.js";
import { LEVELS, MEV, contour, depth, hold, nodes, squeeze, thin, turned, weyl } from "../../../demos/parts/shapes.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const { PI } = Math;
const circle = (r, x = 0, y = 0, n = 90) => Array.from({ length: n }, (_, i) => [x + r * Math.cos((2 * PI * i) / n), y + r * Math.sin((2 * PI * i) / n)]);
const lowest = (f, most = 20) => {
  const out = [];
  for (let i = 1; i < most; i++) for (let j = 1; j < most; j++) if (f(i, j)) out.push(f(i, j));
  return out.sort((a, b) => a - b).slice(0, LEVELS);
};
/** The zeros of the Bessel functions, from their integral: J_n(x) = ∫ cos(nθ − x sin θ) dθ/π. */
const bessel = (() => {
  const J = (n, x) => Array.from({ length: 200 }, (_, i) => (PI * (i + 0.5)) / 200).reduce((s, a) => s + Math.cos(n * a - x * Math.sin(a)) / 200, 0);
  const zeros = [];
  for (let n = 0; n < 10; n++) {
    for (let x = n + 0.3; x < 12; x += 0.1) {
      if (J(n, x) * J(n, x + 0.1) > 0) continue;
      let [a, b] = [x, x + 0.1];
      for (let k = 0; k < 40; k++) J(n, a) * J(n, (a + b) / 2) <= 0 ? (b = (a + b) / 2) : (a = (a + b) / 2);
      zeros.push(...Array(n ? 2 : 1).fill(a));
    }
  }
  return zeros.sort((a, b) => a - b).slice(0, LEVELS);
})();

// --- boxes and their states --------------------------------------------------------------------------------------------------------------------
test("the levels of a square, a circle and half a square are the exact ones, as closely as the page says", () => {
  const side = 7.6;
  const exact = {
    square: lowest((i, j) => ((i * i + j * j) * PI ** 2) / (2 * side ** 2)),
    circle: bessel.map((z) => z ** 2 / (2 * 4.2 ** 2)),
    triangle: lowest((i, j) => i > j && ((i * i + j * j) * PI ** 2) / (2 * side ** 2)),
  };
  near(bessel[0], 2.404825557695773, 1e-9);
  for (const [name, want] of Object.entries(exact)) {
    const { energies, area, edge } = hold(BOXES[name][1]);
    assert.equal(energies.length, LEVELS);
    near(energies[0] / want[0], 1, 0.001, name);
    energies.forEach((E, i) => near(E / want[i], 1, 0.008, `${name}, level ${i + 1}`));
    const [A, L] = { square: [side ** 2, 4 * side], circle: [PI * 4.2 ** 2, 8.4 * PI], triangle: [side ** 2 / 2, (2 + Math.SQRT2) * side] }[name];
    near(area / A, 1, 0.003, "area");
    near(edge / L, 1, 0.01, "walls");
  }
});
test("the twins share their levels, which are Driscoll's, and not their shape", () => {
  const [a, b] = ["twinA", "twinB"].map((name) => hold(BOXES[name][1]));
  // T. A. Driscoll, SIAM Review 39, 1 (1997), Table 3.1: −∇²u = λu, where the shortest side is 2 long. Here it is 2.9.
  const table = [2.5379439998, 3.65550971352, 5.17555935622, 6.53755744376, 7.24807786256, 9.2092949984, 10.5969856913, 11.5413953956, 12.3370055014, 13.0536540557];
  a.energies.forEach((E, i) => near(E / b.energies[i], 1, 0.003, `level ${i + 1}`));
  table.forEach((v, i) => [a, b].forEach(({ energies }) => near(energies[i] / ((v * (2 / 2.9) ** 2) / 2), 1, 0.008, `level ${i + 1}`)));
  near(a.area, b.area, 0.03);
  near(a.edge / b.edge, 1, 0.01);
});
test("a tiny box and a thin one are as well resolved as a large one, and no box at all is said to be none", () => {
  const large = hold([{ how: "add", points: circle(4) }]);
  const tiny = hold([{ how: "add", points: circle(0.4) }]);
  large.energies.forEach((E, i) => near(tiny.energies[i] / (100 * E), 1, 1e-6));
  const strip = hold([{ how: "add", points: [[-8, -0.15], [8, -0.15], [8, 0.15], [-8, 0.15]] }]);
  near(strip.energies[0], (PI ** 2 / 2) * (1 / 0.3 ** 2 + 1 / 16 ** 2), 0.03 * strip.energies[0]);
  assert.equal(hold([{ how: "add", points: circle(0.2) }]), null);
  assert.equal(hold([{ how: "add", points: [[0, 0], [3, 3], [5, 5]] }]), null, "a line");
  assert.equal(hold([{ how: "add", points: circle(1) }, { how: "cut", points: circle(1.5) }]), null, "all cut away");
});
test("outlines: inside and out, loops that cross themselves, layers, and strokes with fewer points", () => {
  const square = [[0, 0], [2, 0], [2, 2], [0, 2]];
  assert.deepEqual([depth(square, 1, 0.5), depth(square, 3, 1), depth([...square].reverse(), 1, 0.5)], [0.5, -1, 0.5]);
  const eight = [[0, 0], [2, 2], [2, 0], [0, 2]];
  assert.ok(depth(eight, 0.2, 1) > 0 && depth(eight, 1.8, 1) > 0 && depth(eight, 1, 0.2) < 0);
  assert.equal(thin(Array.from({ length: 101 }, (_, i) => [i / 100, 0]), 0.095).length, 11);
  const ring = hold(BOXES.ring[1]);
  near(ring.area, PI * (4.4 ** 2 - 2.1 ** 2), 0.05);
  for (const psi of ring.states) assert.ok(psi.every((v, q) => ring.region[q] > 0 || v === 0));
});
test("the contour of a round hill is a circle, and a state has the nodes of its kind", () => {
  const grid = { nx: 41, ny: 41, x: Array.from({ length: 41 }, (_, i) => (i - 20) / 10), y: Array.from({ length: 41 }, (_, i) => (i - 20) / 10) };
  const f = Float64Array.from({ length: 1681 }, (_, q) => 1.5 ** 2 - grid.x[Math.floor(q / 41)] ** 2 - grid.y[q % 41] ** 2);
  const all = contour(f, grid);
  for (let k = 0; k < all.length; k += 2) near(Math.hypot(all[k], all[k + 1]), 1.5, 0.002);
  const states = hold(BOXES.square[1]);
  assert.equal(nodes(states.states[0], states).length, 0);
  assert.ok(nodes(states.states[1], states).length > 100);
});
test("Weyl's curve runs through the staircase", () => {
  for (const [name, [, layers]] of Object.entries(BOXES)) {
    const it = hold(layers);
    it.energies.forEach((E, i) => near(weyl(E, it), i + 0.5, name === "circle" || name === "square" ? 3 : 2.5, `${name}, level ${i + 1}`));
  }
  assert.equal(weyl(-1, { area: 1, edge: 1 }), 0);
});

// --- what a hand can do to it -------------------------------------------------------------------------------------------------------------------
const own = defaults(run("eigenstates").demo);
const box = (more = {}, seed = 1) => new Box({ ...own, ...more }, { random: randomFrom(seed) });
test("the show draws a box, climbs its levels and ends on three of them together, until a hand takes over", () => {
  const it = box();
  assert.equal(it.frame().drawn, 0);
  it.advance(1);
  assert.ok(it.frame().drawn > 0.6 && it.frame().outline.length === 1);
  const seen = [];
  for (let k = 0; k < 250; k++) {
    it.advance(0.1);
    if (String(seen.at(-1)) !== String(it.chosen)) seen.push(it.chosen);
  }
  assert.deepEqual(seen.slice(0, 14), [...Array.from({ length: 12 }, (_, i) => [i]), [0, 1, 2], [0]]);
  it.pick(4);
  it.advance(5);
  assert.deepEqual([it.chosen, it.frame().show], [[4], false]);
  it.climb();
  it.advance(1.4);
  assert.deepEqual(it.chosen, [1]);
});
test("a new outline makes a new box, others join it or are cut out of it, and all of it can be undone", () => {
  const it = box();
  it.outline(circle(2, -2), "draw");
  const one = it.frame();
  near(one.area, PI * 4, 0.05);
  near(one.energies[0], bessel[0] ** 2 / 8, 0.002);
  it.outline(circle(2, 3), "add"); // a second room of the same size, apart from the first
  const two = it.frame();
  assert.ok(two.energies.every((E, i) => Math.abs(E / one.energies[Math.floor(i / 2)] - 1) < 0.01), "every level twice");
  it.outline(circle(1, 3), "cut");
  near(it.frame().area, PI * 7, 0.08);
  it.pick(6);
  const kept = [it.chosen, it.lines, it.rates, it.since];
  it.outline(circle(0.1), "draw");
  assert.deepEqual([it.event, it.layers.length, it.past.length], ["small", 3, 3], "too small to be one");
  assert.deepEqual([it.chosen, it.lines, it.rates, it.since], kept, "and the box before stays in the state it was in");
  near(it.frame().area, PI * 7, 0.08);
  while (it.past.length) it.undo();
  it.undo();
  assert.deepEqual([it.layers, it.V.some(Boolean)], [BOXES.pebble[1], false]);
});
test("the brush changes only the ground that it reaches", () => {
  const it = box({ start: "circle", strength: 50, size: 2 });
  it.paint("dip", [1.4, 1.4], [1.4, 1.4]);
  it.paint("hill", [0, 0], [0, 0]); // near the dip, but not on it
  near(height(it.V, 1.4, 1.4) * MEV, -50, 0.01);
  near(height(it.V, 0, 0) * MEV, 50, 0.01);
  it.paint("dip", [-1.4, 0], [-1.4, 0]);
  near(height(it.V, 0, 0) * MEV, 50, 0.01);
});
test("a hill lifts the levels, a dip lowers them, and first-order perturbation theory says by how much", () => {
  const it = box({ start: "circle", strength: 5, size: 2 });
  const before = it.frame();
  const psi = it.states.states[0];
  it.mark();
  it.paint("hill", [0, 0], [0, 0]);
  assert.deepEqual([it.frame().painted, it.frame().energies], [true, before.energies], "not before the brush is lifted");
  const { grid } = it.states;
  const shift = psi.reduce((s, v, q) => s + v * v * height(it.V, grid.x[Math.floor(q / grid.ny)], grid.y[q % grid.ny]), 0) * grid.dA;
  it.settle();
  const lifted = it.frame().energies[0] - before.energies[0];
  near(lifted / shift, 1, 0.05);
  assert.equal(it.event, "ground");
  it.undo();
  assert.deepEqual(it.frame().energies, before.energies);
  it.params = { ...it.params, strength: 200 };
  it.mark();
  it.paint("dip", [-1, 0], [1, 0]);
  it.paint("dip", [-1, 0], [1, 0]); // twice is as once
  near(Math.min(...it.V) * MEV, -200, 1e-3);
  it.settle();
  assert.ok(it.frame().energies[0] < 0 && it.frame().energies[0] * MEV > -200);
});
test("states are added and taken out, and together they move while each alone stands still", () => {
  const it = box({ start: "square", mix: "many" });
  it.pick(1);
  assert.deepEqual(it.chosen, [0, 1]);
  const density = () => {
    const { data } = it.frame();
    return Float64Array.from({ length: data.length / 2 }, (_, q) => data[2 * q] ** 2 + data[2 * q + 1] ** 2);
  };
  const change = (seconds) => {
    const a = density();
    it.advance(seconds);
    return density().reduce((s, v, q) => s + Math.abs(v - a[q]), 0) * it.states.grid.dA;
  };
  near(density().reduce((s, v) => s + v, 0) * it.states.grid.dA, 1, 1e-5, "one particle");
  assert.ok(change(2) > 1, "half a beat on, it is on the other side");
  assert.ok(change(4) < 1e-3, "and a whole beat later back");
  it.pick(1);
  assert.deepEqual(it.chosen, [0]);
  it.pick(0);
  assert.deepEqual(it.chosen, [0], "one always stays");
  assert.ok(change(1.7) < 1e-5);
  it.pick(5);
  it.set({ ...it.params, mix: "one" }, ["mix"]);
  assert.deepEqual(it.chosen, [5]);
  for (const n of [-1, 99, NaN]) it.pick(n);
  assert.deepEqual(it.chosen, [5]);
  it.step(-6);
  assert.deepEqual(it.chosen, [LEVELS - 1]);
  for (const n of [0, 1, 2, 3]) it.pick(n);
  assert.deepEqual(it.chosen, [3]);
});
test("the particle turns up as often as |ψ|² says, whichever way the time is cut", () => {
  const it = box({ start: "square", view: "finds" }, 5);
  it.pick(1);
  it.advance(17);
  const finds = it.frame().finds;
  assert.equal(finds.length, 2 * 4000);
  const { states, grid } = it.states;
  const psi = states[1];
  const want = psi.reduce((s, v, q) => s + (Math.hypot(grid.x[Math.floor(q / grid.ny)], grid.y[q % grid.ny]) < 1.5 ? v * v : 0), 0) * grid.dA;
  let got = 0;
  for (let k = 0; k < finds.length; k += 2) got += Math.hypot(finds[k], finds[k + 1]) < 1.5;
  near(got / 4000, want, 5 * Math.sqrt((want * (1 - want)) / 4000) + 0.01);
  const [one, other] = [1, 7].map((parts) => {
    const run_ = box({ start: "square", view: "finds" }, 5);
    for (let i = 0; i < parts; i++) run_.advance(2.7 / parts);
    return Array.from(run_.frame().finds);
  });
  near(one.length, other.length, 4);
  one.slice(0, 100).forEach((v, i) => near(v, other[i], 0.3));
});

test("a spot is made of the states that it overlaps, stays while it is held, and spreads when it is let go", () => {
  const it = box({ start: "square" });
  it.pluck(1, -0.5);
  const { grid } = it.states;
  const frame = it.frame();
  assert.deepEqual([it.event, frame.show, frame.held], ["spot", false, undefined]);
  near(frame.parts.reduce((s, c) => s + c * c, 0), 1, 1e-12);
  assert.ok(frame.parts.every((c, k) => !k || Math.abs(c) <= Math.abs(frame.parts[k - 1])), "the strongest first");
  // Against the overlaps of a Gaussian of 2/3 nm with sin sin, which far from the walls are its transform: exp(−k²w²) each way.
  const wave = (n, x) => Math.sin((n * PI * (x + 3.8)) / 7.6) * Math.exp(-(((n * PI) / 7.6) ** 2) * (4 / 9));
  const want = (nx, ny) => wave(nx, 1) * wave(ny, -0.5);
  const share = (n) => frame.parts[frame.chosen.indexOf(n)] ** 2;
  near(share(0) / share(3), (want(1, 1) / want(2, 2)) ** 2, 0.02 * share(0) / share(3));
  assert.ok(it.caught > 0.95 && it.caught < 1, `caught ${it.caught}`);
  // The wave that shows is that spot.
  const at = (f, x, y) => {
    let best = 0;
    for (let q = 0; q < grid.size; q++) {
      const far = (k) => Math.hypot(grid.x[Math.floor(k / grid.ny)] - x, grid.y[k % grid.ny] - y);
      if (far(q) < far(best)) best = q;
    }
    return Math.hypot(f.data[2 * best], f.data[2 * best + 1]);
  };
  near(at(frame, 1.9, -0.5) / at(frame, 1, -0.5), Math.exp(-(0.9 ** 2) / (4 * (4 / 9))), 0.08);
  assert.ok(at(frame, -2, 2) < 0.1 * at(frame, 1, -0.5));
  it.advance(2);
  assert.deepEqual(it.frame().data, frame.data, "held, it does not move");
  it.release();
  it.advance(1.5);
  const later = it.frame();
  near(later.data.reduce((s, v) => s + v * v, 0) * grid.dA, 1, 1e-4);
  assert.ok(at(later, 1, -0.5) < 0.7 * at(frame, 1, -0.5), "let go, it spreads");
  // Outside the walls there is nothing to hold, and what was there stays.
  const { chosen } = it;
  it.pluck(6, 0);
  assert.deepEqual([it.event, it.chosen], ["outside", chosen]);
  // From a spot, a step goes from its strongest level, and a press on a rung leaves the spot, also while levels are added together.
  it.set({ ...it.params, mix: "many" }, ["mix"]);
  it.pick(4);
  assert.deepEqual([it.chosen, it.parts], [[4], null]);
  it.pluck(0, 0);
  it.mark();
  it.pick(2);
  it.undo();
  near(it.parts.reduce((s, c) => s + c * c, 0), 1, 1e-12);
  const [strongest] = it.chosen;
  it.step(1);
  assert.deepEqual(it.chosen, [strongest + 1]);
});

// --- the pitch wheel ------------------------------------------------------------------------------------------------------------------------------
test("a small symmetric matrix is turned into its eigenvalues and vectors", () => {
  const n = 9;
  const A = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, k) => Math.cos(3 * i * k + i + k) + (i === k ? i : 0)));
  const { values, vectors } = turned(A.map((row) => [...row]));
  vectors.forEach((v, m) => {
    A.forEach((row, i) => near(row.reduce((s, a, k) => s + a * v[k], 0), values[m] * v[i], 1e-10));
    vectors.forEach((u, k) => near(u.reduce((s, a, i) => s + a * v[i], 0), +(k === m), 1e-10));
    assert.ok(!m || values[m] >= values[m - 1]);
  });
});
test("a squeezed box has the states of a box of that shape", () => {
  const square = hold(BOXES.square[1]);
  const still = squeeze(square, 1);
  still.energies.forEach((E, n) => near(E / square.energies[n], 1, 1e-9, "by nothing"));
  for (const by of [Math.exp(-0.2), Math.exp(0.2)]) {
    const it = squeeze(square, by);
    const exact = [];
    for (let i = 1; i < 12; i++) for (let j = 1; j < 12; j++) exact.push((PI ** 2 / 2) * ((i / (7.6 * by)) ** 2 + (j / 7.6) ** 2));
    exact.sort((a, b) => a - b).slice(0, LEVELS).forEach((E, n) => near(it.energies[n] / E, 1, 0.02, `level ${n + 1}`));
    near(it.area, 7.6 ** 2 * by, 0.3);
    near(it.edge, 15.2 * (1 + by), 0.3);
    for (const n of [0, 5, 23]) near(it.state(n).reduce((s, v) => s + v * v, 0) * it.grid.dA, 1, 1e-6);
    // And with ground in it, and no symmetry, against a fresh solution.
    const ground = (x, y) => 0.4 * Math.exp(-((x - 1) ** 2) - y * y);
    const plain = hold(BOXES.pebble[1], ground);
    const middle = (plain.grid.x[0] + plain.grid.x.at(-1)) / 2;
    const longer = [{ how: "add", points: BOXES.pebble[1][0].points.map(([x, y]) => [middle + by * (x - middle), y]) }];
    const fresh = hold(longer, (x, y) => ground(middle + (x - middle) / by, y));
    const bent = squeeze(plain, by);
    fresh.energies.forEach((E, n) => near(bent.energies[n] / E, 1, n < 12 ? 0.004 : 0.02, `level ${n + 1}`));
  }
});
test("the wheel pulls a pair apart, goes smoothly, keeps the state, and springs back", () => {
  const it = box({ start: "square" });
  it.pick(1);
  const rest = it.frame();
  near(rest.energies[2] / rest.energies[1], 1, 1e-3);
  assert.deepEqual(rest.rest.voices.slice(0, 4), [0, 0, 1, 0]);
  it.bend(1);
  const seen = [];
  for (let i = 0; i < 20; i++) {
    it.advance(0.05);
    seen.push(it.frame());
  }
  seen.forEach(({ energies }, i) => assert.ok(!i || energies[1] >= seen[i - 1].energies[1], "up, step by step"));
  const end = seen.at(-1);
  assert.equal(end.wheel, 1);
  near(end.energies[2] / end.energies[1], (4 * Math.exp(0.4) + 1) / (4 + Math.exp(0.4)), 0.01, "2, 1 and 1, 2 have parted");
  near(end.data.reduce((s, v) => s + v * v, 0) * end.grid.dx * end.grid.dy, 1, 1e-3);
  assert.deepEqual([end.chosen, end.struck, end.rest], [[1], rest.struck, rest.rest]);
  near(hertz(end), hertz(rest), 1e-12);
  assert.ok(end.grid.dx < rest.grid.dx);
  // A spot can be put into the squeezed box, where it is.
  it.pluck(2.5, 0);
  assert.equal(it.event, "spot");
  it.pluck(3.5, 0);
  assert.equal(it.event, "outside", "the wall is at 3.1 now");
  it.bend(0);
  const back = it.frame();
  assert.deepEqual([back.wheel, Array.from(back.energies), back.grid.dx], [0, Array.from(rest.energies), rest.grid.dx]);
  it.bend(-1);
  it.advance(2);
  assert.ok(it.frame().energies.every((E, n) => E < rest.energies[n]), "stretched, all go down");
  it.outline(circle(3), "draw");
  assert.equal(it.wheel, 0, "a new box starts from rest");
});

// --- what is heard -------------------------------------------------------------------------------------------------------------------------------
test("a note goes with the energy, a drum's with the wavenumber, the light's with the energy above the lowest level", () => {
  const it = box({ start: "square" });
  const frame = it.frame();
  assert.equal(hertz(frame), 16);
  frame.energies.forEach((E, n) => near(pitch(frame, "energy", n), 16 * E * MEV, 1e-9));
  const small = box({ start: "square" });
  small.outline([[0, 0], [2, 0], [2, 2], [0, 2]], "draw");
  near(Math.log2(16 / hertz(small.frame())) % 1, 0, 1e-12);
  assert.ok(pitch(small.frame(), "energy", LEVELS - 1) <= 6000 && pitch(small.frame(), "energy", LEVELS - 1) > 3000);
  const drum = Array.from(frame.energies, (_, n) => pitch(frame, "drum", n));
  near(drum[3] / drum[0], 2, 0.004, "level 4 of a square has four times the energy, and is one octave up");
  near(drum[0], 350 * Math.SQRT2 * (PI / 7.6), 0.3);
  assert.equal(pitch(frame, "light", 0), null);
  near(pitch(frame, "light", 3) / pitch(frame, "light", 1), 2, 0.01); // (8 − 2)/(5 − 2)
  // E/h of the light, 34 octaves or so down: 3 ħ²π²/2mL² = 19.5 meV is 4.7 THz.
  const real = ((frame.energies[1] - frame.energies[0]) * MEV * 1e-3 * 1.602176634e-19) / 6.62607015e-34;
  const down = Math.log2(real / pitch(frame, "light", 1));
  near(down, Math.round(down), 1e-6);
  near(real, 4.72e12, 0.03e12);
  it.mark();
  it.paint("hill", [0, 0], [1, 0]);
  it.settle();
  assert.equal(pitch(it.frame(), "drum", 2), null, "no drum has hills");
  assert.ok(pitch(it.frame(), "light", 2) > 30);
  it.params = { ...it.params, strength: 200 };
  it.mark();
  it.paint("dip", [-1, 0], [1, 0]);
  it.settle();
  const deep = it.frame();
  near(deep.bottom * MEV, -200, 0.5);
  assert.ok(deep.energies[0] < 0 && pitch(deep, "energy", 0) > 0, "from the bottom of the dip");
});

// --- the picture and hands --------------------------------------------------------------------------------------------------------------------------
test("states of one energy get different waveforms", () => {
  assert.deepEqual(voices([1, 2, 2.0001, 3, 5, 5.001, 5.002, 5.003, 9]), [0, 0, 1, 0, 0, 1, 2, 2, 0]);
  assert.deepEqual(voices([-2, -2, -1]), [0, 1, 0]);
});
test("the sheet and the ladder have room, wide or narrow, and no level is hidden behind another", () => {
  const { energies } = box({ start: "rooms" }).frame();
  for (const [w, h, room, head] of [[1440, 850, 50, 50], [390, 700, 50, 50], [320, 480, 50, 50], [440, 260, 0, 0], [200, 120, 0, 0]]) {
    const { on, ladder } = places({ w, h, room, head });
    assert.ok(on.at[0] >= 0 && on.at[0] + on.at[2] <= ladder.x && on.at[1] >= 0 && on.at[1] + on.at[3] <= h, `${w} by ${h}`);
    assert.ok(ladder.h > 30 && ladder.x + ladder.w <= w && ladder.y + ladder.h <= h);
    const all = rungs({ energies }, ladder).rungs;
    assert.equal(all.length, energies.length);
    all.forEach((a, i) => all.slice(i + 1).forEach((b) => assert.ok(Math.abs(a.y - b.y) > 0.4 || a.x1 < b.x0 || b.x1 < a.x0 || ladder.h < 200)));
  }
});
parse('<body><div id="a"></div></body>');
const shown = async (n = 3) => {
  watch([$("a")]);
  await pass(n);
};
const size = { w: 300, h: 200, room: 50, head: 50 };
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
const button = (text) => $("a").querySelectorAll("button").find((b) => b.textContent === text);
test("a drag draws, cuts and paints, a press on a rung picks its level, and the arrow keys climb", async () => {
  const view = mount($("a"), "eigenstates", { seed: 2, buttons: true, params: { start: "square" }, play: false });
  await shown();
  await view.settled();
  const { canvas } = view.main;
  const frame = () => view.shown.frame;
  const at = places(size);
  const drag = async (points, more) => {
    const way = points.map((p) => spot(at.on.put(...p), more));
    canvas.fire("pointerdown", way[0]);
    for (const p of way.slice(1)) canvas.fire("pointermove", p);
    canvas.fire("pointerup", way.at(-1));
    await view.settled();
  };
  await drag(circle(3).slice(0, 80), { pointerType: "touch" }); // left open, so the last side closes it
  assert.deepEqual([frame().event, frame().show, button("Undo").disabled], ["draw", false, false]);
  near(frame().area, PI * 9, 0.4);
  await drag([[0, 0]]);
  assert.deepEqual([frame().undo, frame().event, frame().parts.length > 5], [1, "spot", true], "a press without a stroke draws nothing, and puts the particle there");
  view.set({ tool: "pluck" });
  canvas.fire("pointerdown", spot(at.on.put(0, 0)));
  await view.settled();
  const { struck } = frame();
  canvas.fire("pointermove", spot(at.on.put(1, 1)));
  canvas.fire("pointerup", spot(at.on.put(1, 1)));
  await view.settled();
  assert.deepEqual([frame().undo, frame().event, frame().struck > struck], [1, "spot", true]);
  view.set({ tool: "cut" });
  await drag(circle(1));
  near(frame().area, PI * 8, 0.4);
  view.set({ tool: "dip" });
  await drag([[-2, 0], [-2, 0.5]]);
  assert.deepEqual([frame().event, frame().painted, frame().undo], ["ground", true, 3]);
  const rung = rungs(frame(), at.ladder).rungs[6];
  const press = async (x, y) => {
    canvas.fire("pointerdown", spot([x, y]));
    canvas.fire("pointerup", spot([x, y]));
    await view.settled();
  };
  await press((rung.x0 + rung.x1) / 2, rung.y);
  near(frame().chosen[0], 6, 1);
  const from = frame().chosen[0];
  canvas.fire("keydown", { key: "ArrowUp" });
  await view.settled();
  assert.deepEqual(frame().chosen, [from + 1]);
  for (const [key, want] of [["ArrowDown", from], ["ArrowUp", from + 1], ["Home", 0]]) {
    assert.ok(canvas.fire("keydown", { key }).stopped, key);
    await view.settled();
    assert.deepEqual(frame().chosen, [want]);
  }
  button("Mix").click();
  await press((rung.x0 + rung.x1) / 2, rung.y);
  assert.equal(frame().chosen.length, 2);
  assert.match(view.caption, /^2 states at once/);
  for (let i = 0; i < 3; i++) button("Undo").click();
  await view.settled();
  assert.deepEqual([frame().undo, frame().painted], [0, false]);
  near(frame().area, 7.6 ** 2, 0.2);
  view.destroy();
});
test("nothing sounds before a press, then states, ladder and spots do, and Mute ends it", async () => {
  const tones = [];
  let opened = 0;
  let sizes = [];
  const [waves, glides, going] = [[], [], []];
  const fade = () => going.splice(0).forEach((tone) => tone.onended?.());
  const parameter = () => ({ setValueAtTime() {}, linearRampToValueAtTime() {}, exponentialRampToValueAtTime() {}, cancelScheduledValues() {}, setTargetAtTime: (v) => v && sizes.push(v) });
  Object.assign(globalThis, {
    AudioContext: class { currentTime = 0; constructor() { opened++; } resume() {} },
    DynamicsCompressorNode: class { connect() {} },
    GainNode: class { gain = parameter(); connect() {} },
    OscillatorNode: class { frequency = { setTargetAtTime: (f) => glides.push(f) }; constructor(_, { frequency, type }) { tones.push(frequency); waves.push(type); going.push(this); } connect() {} start() {} stop() {} },
  });
  const view = mount($("a"), "eigenstates", { seed: 2, buttons: true, sound: true, params: { start: "square" }, play: false });
  await shown();
  await view.settled();
  const { canvas } = view.main;
  const { ladder, on } = places(size);
  const x = ladder.x + ladder.w / 2;
  const after = async (go) => {
    tones.length = 0;
    go();
    await view.settled();
    await pass(2);
    return [...tones];
  };
  const { energies } = view.shown.frame;
  const all = Array.from(energies, (E) => 16 * E * MEV);
  const along = (from, to, type = "pointermove") => () => {
    for (let i = 0; i <= 5; i++) canvas.fire(type, spot([x, from + ((to - from) * i) / 5]));
  };
  const [top, bottom] = [ladder.y - 8, ladder.y + ladder.h + 4];
  assert.deepEqual([await after(along(bottom, top)), opened], [[], 0], "a cursor that passes is no press");
  const step = (key) => after(() => canvas.fire("keydown", { key }));
  near((await step("Home"))[0], all[0], 1e-6);
  assert.equal(opened, 1);
  near((await step("ArrowUp"))[0], all[1], 1e-6);
  canvas.fire("pointerleave", {});
  const up = await after(along(bottom, top));
  assert.equal(up.length, LEVELS, "past the whole ladder: every level, once");
  up.forEach((f, n) => near(f, all[n], 1e-6));
  assert.equal(view.shown.frame.chosen[0], 1, "and the picture stays");
  // Held down, the picture goes along, and nothing sounds twice.
  canvas.fire("pointerdown", spot([x, top + 1]));
  await view.settled();
  await pass(2);
  assert.equal((await after(along(top + 1, bottom))).length, LEVELS);
  assert.equal(view.shown.frame.chosen[0], 0);
  canvas.fire("pointerup", spot([x, bottom]));
  // A spot sounds its states, each as loud as its share.
  fade();
  sizes = [];
  const press = () => ["pointerdown", "pointerup"].forEach((type) => canvas.fire(type, spot(on.put(1, 0.5))));
  const chord = await after(press);
  const { parts, chosen } = view.shown.frame;
  assert.ok(chord.length === chosen.length && chord.every((f) => all.some((g) => Math.abs(f - g) < 1e-6)));
  const loud = (f, n) => Math.min(Math.max((440 / f) ** 0.5, 0.35), 2) * [1, 0.9, 0.35][voices(energies)[n]];
  const want = parts.map((c, k) => 0.35 * c * c * loud(all[chosen[k]], chosen[k])).sort((a, b) => a - b);
  assert.equal(sizes.length, want.length);
  sizes.sort((a, b) => a - b).forEach((v, k) => near(v, want[k], 1e-9));
  assert.deepEqual(await after(press), [], "the same tones go on");
  // The wheel carries what sounds along, and the second of a pair is another waveform.
  await step("Home");
  await step("ArrowUp");
  fade();
  waves.length = 0;
  await step("ArrowUp");
  assert.deepEqual(waves, ["triangle"]);
  // Another box has tones of its own, also while those of the last one still sound.
  view.set({ start: "pebble" });
  await view.settled();
  await pass(2);
  waves.length = 0;
  for (const key of ["Home", "ArrowUp", "ArrowUp"]) await step(key);
  assert.equal(waves.at(-1), "sine");
  assert.equal(view.shown.frame.chosen[0], 2);
  view.set({ start: "square" });
  await view.settled();
  await pass(2);
  for (const key of ["Home", "ArrowUp", "ArrowUp"]) await step(key);
  view.act("bend", 1);
  view.press(true);
  glides.length = 0;
  await pass(30);
  await view.settled();
  await pass(2);
  assert.ok(view.shown.frame.wheel > 0.5 && glides.at(-1) > 1.1 * all[2], `${view.shown.frame.wheel} ${glides.at(-1)} ${all[2]}`);
  canvas.fire("keydown", { key: "ArrowLeft" });
  canvas.fire("keyup", { key: "ArrowUp" });
  await pass(30);
  await view.settled();
  assert.ok(view.shown.frame.wheel < -0.5, "another key coming up is nothing to the wheel");
  canvas.fire("keyup", { key: "ArrowLeft" });
  await view.settled();
  assert.equal(view.shown.frame.wheel, 0);
  button("Mute").click();
  await view.settled();
  assert.deepEqual([await step("ArrowUp"), await after(along(bottom, top)), await after(press)], [[], [], []]);
  fade();
  button("Sound").click();
  assert.equal((await step("ArrowUp")).length, 1);
  view.destroy();
});
