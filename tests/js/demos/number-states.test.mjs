// The box of light whose photons are counted: against closed forms, against general solvers that share nothing with it, and through a page.
//
//     node tests/js/demos/number-states.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import * as qm from "../../../js/qmkit.js";
import { mount, run } from "../../../demos/index.js";
import { randomFrom } from "../../../demos/kit/run.js";
import * as light from "../../../demos/number-states.js";

const near = (a, b, tol, what = "") => assert.ok(Math.abs(a - b) <= tol, `${what} ${a} is not ${b} to ${tol}`);
const apart = (a, b) => a.reduce((most, v, i) => Math.max(most, Math.abs(v - b[i])), 0);

// --- the box of light --------------------------------------------------------------------------------------------------------------------
const LASER = { light: "laser", bright: 4 };
const LAMP = { light: "lamp", warm: 2 };

test("a photon in and a photon out, against closed forms and the matrices of a and a†", () => {
  const { startOf, added, taken, meanOf, varianceOf } = light;
  const [laser, lamp] = [startOf(LASER), startOf(LAMP)];
  near(meanOf(laser), 4, 1e-12);
  near(varianceOf(laser), 4, 1e-9);
  near(meanOf(lamp), 2, 1e-9);
  near(varianceOf(lamp), 2 * 3, 1e-8);
  assert.ok(apart(taken(laser), laser) < 1e-12, "laser light does not notice");
  near(meanOf(taken(lamp)), 4, 1e-9, "twice as much is left in lamp light");
  near(meanOf(added(lamp)), 5, 1e-9);
  near(meanOf(added(laser)), 4 + 1 + 4 / 5, 1e-9); // ⟨n⟩ + 1 + variance/(⟨n⟩ + 1)
  assert.equal(taken(startOf({ light: "exact", exact: 5 })).findIndex((v) => v > 0), 4);
  assert.equal(added(startOf({ light: "exact", exact: 5 })).findIndex((v) => v > 0), 6);
  assert.equal(taken(startOf({ light: "exact", exact: 0 })), null);
  const full = run("number-states", { light: "exact", exact: 15, leak: 0 });
  for (let k = 0; k < 130; k++) full.act("change", "add");
  assert.deepEqual([full.readings.likely, full.readings.sure, full.frame.event.kind], [light.SIZE - 1, 1, "full"]);
  // Out and then in leaves no chance of an empty box, in and then out does.
  assert.equal(added(taken(lamp))[0], 0);
  assert.ok(taken(added(lamp))[0] > 0.02);
  const size = 40;
  const a = qm.fock.lower(size);
  const p = startOf({ light: "lamp", warm: 0.5 }).slice(0, size);
  const rho = new Float64Array(size * size);
  p.forEach((v, n) => (rho[n * (size + 1)] = v));
  const { multiply, dagger } = qm.matrix;
  for (const [L, mine] of [[a, taken], [dagger(a), added]]) {
    const { re } = multiply(multiply(L, rho), dagger(L));
    const chances = Array.from({ length: size }, (_, n) => re[n * (size + 1)]);
    const sum = chances.reduce((s, v) => s + v);
    assert.ok(apart(chances.map((v) => v / sum).slice(0, 30), mine(startOf({ light: "lamp", warm: 0.5 })).slice(0, 30)) < 1e-12);
  }
});

test("photons leak as the Lindblad equation has it", () => {
  const stay = Math.exp(-0.3);
  const poisson = qm.fock.poisson(4 * stay, Array.from({ length: light.SIZE }, (_, n) => n));
  assert.ok(apart(light.leaked(light.startOf(LASER), stay), poisson) < 1e-12, "laser light stays laser light");
  const size = 16;
  const even = light.startOf({ light: "even" });
  const rho = new Float64Array(size * size);
  for (let n = 0; n < size; n++) rho[n * (size + 1)] = even[n];
  const [{ re }] = qm.lindblad.evolve({ H: new Float64Array(size * size), jumps: [qm.fock.lower(size)], rho, times: [0.3] });
  const mine = light.leaked(even, stay);
  for (let n = 0; n < size; n++) near(mine[n], re[n * (size + 1)], 1e-12);
  near(mine.reduce((a, b) => a + b), 1, 1e-12);
});

test("an answer weighs the numbers as the two results of the atom do, and on average it changes nothing", () => {
  const comb = { period: 8, shift: 1.5 };
  // An atom in two states at once, turned by φ for each photon and then by a pulse: |½(1 + e^{iφ(n − n₀)})|².
  for (let n = 0; n < 30; n++) {
    const phase = (2 * Math.PI * (n - 1.5)) / 8;
    near(light.yes(n, comb), ((1 + Math.cos(phase)) ** 2 + Math.sin(phase) ** 2) / 4, 1e-12);
  }
  const p = light.startOf(LAMP);
  const chance = p.reduce((s, v, n) => s + v * light.yes(n, comb), 0);
  const [a, b] = [light.after(p, comb, true), light.after(p, comb, false)];
  assert.ok(apart(p, a.map((v, n) => chance * v + (1 - chance) * b[n])) < 1e-15);
  // What an atom tells on average is what is not known any more.
  near(light.worth(p, comb), light.bitsOf(p) - chance * light.bitsOf(a) - (1 - chance) * light.bitsOf(b), 1e-7);
  // Only half of the shifts have to be tried, and among them there is no better one.
  const top = light.worth(p, light.best(p));
  for (const period of [2, 4, 8, 16, 32]) for (let shift = 0; shift < period; shift += 0.5) assert.ok(light.worth(p, { period, shift }) <= top + 1e-9);
});

test("sixteen numbers all alike take four of the best questions, always", () => {
  const ends = new Set();
  for (let seed = 1; seed <= 60; seed++) {
    const it = run("number-states", { ask: "best", light: "even", leak: 0 }, { seed });
    it.seek(4 * 8);
    assert.equal(it.readings.settled, 4);
    near(it.readings.sure, 1, 1e-12);
    ends.add(it.readings.likely);
  }
  assert.ok(ends.size > 12);
  // A long tail takes wider combs too, since numbers that lie a period apart look the same to an atom.
  for (let seed = 1; seed <= 20; seed++) {
    const lamp = run("number-states", { ask: "best", light: "lamp", warm: 5, leak: 0 }, { seed });
    lamp.seek(60 * 8);
    assert.ok(lamp.readings.settled !== null && lamp.readings.sure > 0.99, `seed ${seed}`);
  }
  // By hand, from even or odd on: the second question has to be moved by one for odd numbers.
  const it = run("number-states", { ask: "you", light: "even", period: 2, shift: 0, leak: 0 }, { seed: 4 });
  let [step, from] = [1, 0];
  for (const period of [2, 4, 8, 16]) {
    it.set({ period, shift: from });
    it.act("send");
    if (!it.frame.event.yes) from += step;
    step *= 2;
  }
  assert.deepEqual([it.readings.settled, it.readings.likely], [4, from]);
  it.act("send");
  assert.equal(it.readings.likely, from, "asked again it stays");
});

test("a stream ends on each number as often as the light had it, and sees a photon leave", () => {
  const RUNS = 1500;
  const ends = new Float64Array(light.SIZE);
  for (let seed = 0; seed < RUNS; seed++) {
    const box = new light.LightBox({ ask: "steady", ...LASER, period: 16, shift: 0, leak: 0 }, { random: randomFrom(seed) });
    box.advance(160);
    const { likely, sure } = box.frame();
    if (sure > 0.9) ends[likely] += 1 / RUNS;
  }
  const p = light.startOf(LASER);
  for (let n = 0; n < 10; n++) near(ends[n], p[n], 4 * Math.sqrt(p[n] / RUNS) + 0.004, `${n} photons`);
  const box = run("number-states", { light: "exact", exact: 6, leak: 0.001 }, { seed: 2 });
  const seen = [];
  for (let t = 20; t <= 4000; t += 20) {
    box.seek(t);
    if (box.readings.sure > 0.95) seen.push(box.readings.likely);
  }
  assert.ok(seen[0] === 6 && seen.at(-1) === 0 && new Set(seen).size >= 3 && seen.every((n, k) => k === 0 || n <= seen[k - 1]), `down and never up: ${seen}`);
  // No way of asking takes fewer atoms on average than there are bits to find out.
  let [atoms, bits] = [0, 0];
  for (let seed = 0; seed < 200; seed++) {
    const it = new light.LightBox({ ask: "best", ...LASER, leak: 0 }, { random: randomFrom(seed) });
    bits = it.unknown;
    while (it.settled === null) it.advance(8);
    atoms += it.settled / 200;
  }
  assert.ok(atoms > bits && atoms < 2.2 * bits, `${atoms} atoms for ${bits.toFixed(2)} bits`);
});

// --- in a page ---------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');
const shown = async () => {
  settle([$("a")]);
  await pass(3);
};
const BOX = { w: 300, h: 200 };
const spot = ({ x, y }, more = {}) => ({ clientX: x, clientY: y, pointerId: 1, pointerType: "mouse", button: 0, ...more });

test("you aim the comb, choose its teeth and send an atom, and a stream is left alone", async () => {
  const view = mount($("a"), "number-states", { seed: 1, play: false, params: { ask: "you", light: "even", leak: 0 } });
  await shown();
  const { canvas } = view.main;
  const on = light.layout(BOX, view.params, true);
  canvas.fire("pointerdown", spot({ x: on.x(5), y: on.teeth.y + 2 }));
  assert.equal(view.params.shift, 5);
  canvas.fire("pointermove", spot({ x: on.x(18), y: on.teeth.y }));
  assert.equal(view.params.shift, 2);
  canvas.fire("pointerup", spot({ x: on.x(18), y: on.teeth.y }));
  canvas.fire("pointermove", spot({ x: on.x(3), y: on.teeth.y }));
  assert.equal(view.params.shift, 2);
  canvas.fire("pointerdown", spot({ x: (on.left + on.right) / 2, y: on.chips.y + 5 })); // the third of five
  canvas.fire("pointerup", spot({ x: 0, y: 0 }));
  assert.equal(view.params.period, 8);
  for (const key of ["ArrowDown", "ArrowDown", "ArrowRight", "ArrowRight", "ArrowLeft"]) assert.ok(canvas.fire("keydown", { key }).stopped, key);
  assert.deepEqual([view.params.period, view.params.shift], [2, 0.5]);
  canvas.fire("keydown", { key: "Enter" });
  await view.settled();
  assert.equal(view.readings.atoms, 1);
  view.act("change", "take");
  await view.settled();
  assert.match(view.caption, /took/);
  view.set({ ask: "steady" });
  assert.equal(view.readings.atoms, 1, "the light stays");
  assert.ok(!canvas.fire("keydown", { key: "Enter" }).stopped);
  view.destroy();
});
