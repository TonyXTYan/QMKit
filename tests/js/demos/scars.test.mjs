// Quantum scars: the states of a circle against Bessel zeros and those of a stadium against Weyl's law and a grid, which of them are scarred and
// where, and what the page says of them.
//
//     node tests/js/demos/scars.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import scars, { BOXES, FROM, PATHS, STATES, STRONGEST, Scars, along, boxOf, inStep, long, packet, waves } from "../../../demos/scars.js";
import { paint } from "../../../demos/parts/billiard.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { Run } from "../../../demos/kit/run.js";
import { hold } from "../../../demos/parts/shapes.js";

const { PI, abs, cos, hypot, max, min, sin, sqrt } = Math;
const near = (a, b, tolerance, words = "") => assert.ok(abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const own = defaults(scars);
const run = (more = {}) => new Scars({ ...own, ...more });
const tell = (more) => {
  const params = settle(scars, more);
  return scars.tell(new Scars(params).frame(), params);
};

/** The zeros of every Bessel function below `end`, twice for those with a turning, which has two ways round. */
function zeros(end) {
  const J = (m, x) => {
    let sum = 0;
    for (let i = 0; i < 160; i++) sum += cos((m * PI * (i + 0.5)) / 160 - x * sin((PI * (i + 0.5)) / 160));
    return sum / 160;
  };
  const out = [];
  for (let m = 0; m < end; m++) {
    for (let x = max(m, 0.5), step = 0.05; x < end; x += step) {
      let [a, b] = [x, x + step];
      const up = J(m, a) > 0;
      if (up === J(m, b) > 0) continue;
      for (let i = 0; i < 40; i++) {
        const c = (a + b) / 2;
        if (J(m, c) > 0 === up) a = c;
        else b = c;
      }
      if (a < end) out.push(...(m ? [a, a] : [a]));
    }
  }
  return out.sort((a, b) => a - b);
}

test("all levels of the circle are the zeros of Bessel functions, with none missing and none twice", () => {
  const { k } = boxOf("circle");
  assert.equal(k.length, STATES);
  const right = zeros(3 * k.at(-1) + 0.5);
  k.forEach((v, n) => near(v, right[n] / 3, 1.5e-3, `level ${n + 1}`)); // the radius is 3 nm
});

test("the levels of the stadium are as many as Weyl's law says, all the way up, and the low ones are those of a grid", () => {
  const { k } = boxOf("stadium");
  const { area } = BOXES.stadium;
  const edge = 12 + 6 * PI;
  // How many there should be below k, with the term for the round walls. A level counts as half below itself.
  const off = Array.from(k, (v, n) => n + 0.5 - ((area * v * v - edge * v) / (4 * PI) + 1 / 6));
  const mean = (list) => list.reduce((a, b) => a + b, 0) / list.length;
  near(mean(off), 0, 0.1, "one lost or counted twice would show");
  for (let from = 0; from < STATES; from += 100) near(mean(off.slice(from, from + 100)), 0, 0.5, `levels ${from + 1} on`);
  const grid = hold([{ how: "add", points: BOXES.stadium.line.slice(0, -1) }]);
  grid.energies.forEach((E, n) => near((k[n] * k[n]) / 2 / E, 1, 0.012, `level ${n + 1}`));
});

test("the states vanish on the walls, are whole, and are apart from each other", () => {
  for (const shape of ["stadium", "circle"]) {
    const { states, inside } = boxOf(shape);
    const usual = 1 / sqrt(BOXES[shape].area);
    for (let n = 0; n < STATES; n += 7) {
      const worst = max(...BOXES[shape].wall(20).map(([x, y]) => abs(paint(states[n], [x], [y])[0])));
      assert.ok(worst < 0.03 * usual, `${shape}, level ${n + 1}: ${worst / usual} of the usual on the wall`);
    }
    const dot = (a, b) => (a.kind === b.kind ? 4 * 0.075 ** 2 * a.psi.reduce((sum, v, q) => sum + v * b.psi[q], 0) : 0);
    for (const n of [0, 60, 201, 333, 433, STATES - 1]) {
      near(dot(states[n], states[n]), 1, 4e-3, `${shape}, level ${n + 1}: norm`);
      for (let m = max(n - 12, 0); m < min(n + 12, STATES); m++) if (m !== n) near(dot(states[n], states[m]), 0, 6e-3, `${shape}, levels ${n + 1} and ${m + 1}`);
      assert.ok(states[n].psi.every((v, q) => inside[q] || v === 0), "nothing outside");
    }
  }
});

test("every path obeys the law of reflection and comes back to where it set out", () => {
  for (const shape of ["stadium", "circle"]) {
    for (const [orbit, path] of Object.entries(PATHS[shape])) {
      assert.deepEqual(path[0], path.at(-1));
      const way = (a, b) => { const l = hypot(b[0] - a[0], b[1] - a[1]); return [(b[0] - a[0]) / l, (b[1] - a[1]) / l]; };
      for (let i = 1; i < path.length - 1; i++) {
        const [x, y] = path[i];
        const from = shape === "circle" || abs(x) <= 3 ? [shape === "circle" ? 0 : x, 0] : [3 * Math.sign(x), 0]; // the middle of its arc, or straight below
        const out = [(x - from[0]) / 3, (y - from[1]) / 3];
        near(hypot(...out), 1, 1e-12, `${shape} ${orbit}: bounce ${i} is on the wall`);
        const [u, v] = [way(path[i - 1], path[i]), way(path[i], path[i + 1])];
        const hit = u[0] * out[0] + u[1] * out[1];
        near(u[0] - 2 * hit * out[0], v[0], 1e-12);
        near(u[1] - 2 * hit * out[1], v[1], 1e-12);
      }
      near(hypot(...along(path, 2 * long(path) + 1)), 1, 1e-9, "a nanometre into the third time round");
    }
  }
  near(long(PATHS.stadium.bowtie), 18 * sqrt(3), 1e-12);
});

test("some levels gather on the unstable paths, and they are the ones that the button goes to", () => {
  const { strips } = boxOf("stadium");
  for (const [orbit, list] of Object.entries(STRONGEST)) {
    const { gathered, usual, much, best } = strips[orbit];
    const order = Array.from(gathered.keys()).slice(FROM - 1).sort((a, b) => gathered[b] - gathered[a]).slice(0, list.length);
    // Two that differ by a hair may change places.
    assert.deepEqual(order.map((n) => n + 1).sort(), [...list].sort(), orbit);
    assert.equal(order[0] + 1, list[0], orbit);
    assert.equal(best, gathered[order[0]]);
    assert.ok(usual > 0.9 && usual < 1, `${orbit}: the usual level is spread evenly, ${usual}`);
    for (const level of list) assert.ok(gathered[level - 1] > much && much > 1.5 * usual, `${orbit}: level ${level} is well above the usual`);
  }
});

test("levels gather on a path where a wave of their symmetry comes back in step", () => {
  const { states, k, strips } = boxOf("stadium");
  for (const [orbit, least] of [["bowtie", 1.2], ["horizontal", 1.3], ["vertical", 1.1]]) {
    const groups = [[], []];
    states.forEach(({ of }, n) => {
      if (n < FROM - 1 || (orbit === "horizontal" && of[1] === "odd")) return; // zero along the middle line
      const off = abs(waves(orbit, k[n]) - inStep(orbit, of, waves(orbit, k[n])));
      assert.ok(off <= 1 + 1e-9);
      if (off < 0.25) groups[0].push(strips[orbit].gathered[n]);
      if (off > 0.75) groups[1].push(strips[orbit].gathered[n]);
    });
    const [near_, far] = groups.map((list) => list.reduce((a, b) => a + b, 0) / list.length);
    assert.ok(near_ > least * far, `${orbit}: ${near_} in step, ${far} out of step`);
    for (const level of STRONGEST[orbit]) {
      const n = waves(orbit, k[level - 1]);
      near(n, inStep(orbit, states[level - 1].of, n), 0.4, `${orbit}: level ${level}`);
    }
  }
});

test("a packet is held by the states there are, at the energy it was let go with", () => {
  for (const shape of ["stadium", "circle"]) {
    for (const orbit of Object.keys(PATHS[shape])) {
      for (const [width, push, least] of [[own.width, own.push, 0.999], [0.4, 6, 0.99], [1, 1.5, 0.99]]) {
        const it = packet(boxOf(shape), orbit, width, push);
        assert.ok(it.caught > least && it.caught < 1.001, `${shape}, ${orbit}: ${it.caught}`);
        // Half the push squared, and 1/(8σ²) for being confined, each way. A wide one is cut by the walls, which costs a little more.
        if (width < 1) near(it.mean / (push ** 2 / 2 + 1 / (4 * width ** 2)), 1, 0.02, `${shape}, ${orbit}: energy`);
      }
    }
  }
});

test("the packet starts beside the ball and goes with it, and is whole all the time; a state only turns", () => {
  const it = run({ mode: "packet", view: "wave" });
  const look = (t) => {
    it.seek(t);
    const f = it.frame();
    let [all, x, y] = [0, 0, 0];
    for (let i = 0, q = 0; i < f.grid.nx; i++) for (let j = 0; j < f.grid.ny; j++, q++) {
      const p = (f.data[2 * q] ** 2 + f.data[2 * q + 1] ** 2) * f.grid.dx * f.grid.dy;
      all += p;
      x += p * f.grid.x[i];
      y += p * f.grid.y[j];
    }
    return { ...f, all, x: x / all, y: y / all };
  };
  const start = look(0);
  near(start.back, 1, 1e-6);
  near(hypot(start.x, start.y), 0, 1e-3);
  const later = look(6);
  near(later.x, later.ball[0], 0.1, "across");
  near(later.y, later.ball[1], 0.1, "up");
  for (const t of [0, 6, 100, 250]) near(look(t).all, 1, 3e-3, `whole at ${t} fs`);
  assert.ok(max(...Array.from({ length: 220 }, (_, i) => look(60 + i).back)) < 0.2, "little of it is ever back at once");
  const state = run({ view: "density" });
  const before = state.frame().density;
  state.seek(77.7);
  state.frame().density.forEach((v, q) => near(v, before[q], 1e-6));
});

test("a blurred picture holds as much as a sharp one, but for what goes over the walls", () => {
  const sum = (view) => run({ view }).frame().density.reduce((a, b) => a + b, 0);
  near(sum("blurred") / sum("density"), 1, 0.02);
});

test("the words fit the numbers: every scar the page offers is called one, and nothing else is", () => {
  for (const words of ["A scar on the bow-tie", "A scar across", "The same, blurred"]) assert.match(tell(scars.presets[words]).story, /That is a scar\./, words);
  for (const [orbit, list] of Object.entries(STRONGEST)) {
    for (const level of list) assert.match(tell({ orbit, level }).story, orbit === "vertical" ? /bouncing-ball mode and not a scar/ : /That is a scar\./, `${orbit} ${level}`);
  }
  assert.match(tell(scars.presets["No scar"]).story, /no scar here/);
  for (const orbit of ["horizontal", "vertical"]) {
    const { gathered, usual } = boxOf("stadium").strips[orbit];
    assert.ok(gathered[scars.presets["No scar"].level - 1] < 1.25 * usual, "and none on the other paths");
  }
  assert.match(tell({ shape: "circle" }).story, /no scar/);
  assert.match(tell({ level: 82 }).story, /too coarse/);
  const { figure, story, rows } = tell({});
  const { gathered, shares } = boxOf("stadium").strips.bowtie;
  assert.equal(figure[0], `${gathered[STRONGEST.bowtie[0] - 1].toFixed(2)}×`);
  assert.ok(story.startsWith(`${Math.round(100 * shares[STRONGEST.bowtie[0] - 1])}% of level ${STRONGEST.bowtie[0]}`));
  assert.ok(rows.some(([, text]) => text === "46.9, in step at 47"), JSON.stringify(rows));
  assert.ok(max(...shares.slice(FROM - 1)) < 0.5, "more than half of even the strongest is somewhere else, as the notes say");
});

test("the buttons and settings reach the simulation, and a new way to show brings its picture", () => {
  const it = new Run(scars, {});
  const press = (label) => it.set({ ...it.params, ...settle(scars, scars.buttons.find((b) => b.label === label).set(it.params), it.params) });
  const seen = [it.params.level];
  for (let i = 0; i < 6; i++) {
    press("Next scar");
    seen.push(it.params.level);
    near(it.frame.k, boxOf("stadium").k[it.params.level - 1], 1e-12);
  }
  assert.deepEqual(seen, [...STRONGEST.bowtie, STRONGEST.bowtie[0]]);
  it.advance(40);
  press("Let a packet go");
  assert.equal(it.t, 0, "a packet is seen from the moment it is let go");
  near(it.frame.back, 1, 1e-6);
  assert.equal(it.params.view, "wave");
  assert.equal(it.frame.density, null);
  press("Back to the states");
  assert.equal(it.params.view, "density");
  it.set({ ...it.params, orbit: "vertical", level: 9 });
  press("Next bouncing ball");
  assert.equal(it.params.level, STRONGEST.vertical[0]);
  assert.equal(it.frame.best, it.frame.gathered);
});

test("a press on a dot of the chart shows its level", () => {
  const params = settle(scars, { level: 446 });
  const frame = new Scars(params).frame();
  const state = { frame, params, w: 420, h: 240 };
  let set = null;
  const view = { set: (more) => (set = more) };
  const { down } = scars.pictures.chart.hand;
  // Level 434 is by itself near the top.
  let found = false;
  for (let x = 380; x < 412 && !found; x++) for (let y = 40; y < 100 && !found; y++) found = down({ x, y }, state, view) && set.level === 434;
  assert.ok(found && set.mode === "eigenstate");
  assert.equal(down({ x: 60, y: 30 }, state, view), false);
});
