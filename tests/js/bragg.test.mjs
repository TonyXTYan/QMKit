// The Bragg pulse tool: its numbers against closed forms and published ones, what it finds against what others found, and its controls.
//
//     node tests/js/bragg.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { parse, run as pass, settle } from "./page.mjs";
import * as qm from "../../js/qmkit.js";
import bragg, { bestMirror, classes, outcome, pulseOf, quick, scales, solve, transferred } from "../../demos/bragg.js";
import { atoms, lattice, light, spins } from "../../demos/parts/helium.js";
import { defaults, settle as settings } from "../../demos/kit/define.js";
import { run } from "../../demos/index.js";

const near = (a, b, by, what = "") => assert.ok(Math.abs(a - b) <= by, `${what} ${a}, not ${b}`);
const P = (given = {}) => settings(bragg, given);
const read = (given) => run(bragg, given).readings;

test("recoils, against arXiv:2502.12392: beams at 90°, 1083.19 nm, and halos of about 65 mm/s", () => {
  const { k, recoil, rate } = lattice("he4", { angle: 90, laser: 2.3 });
  near((2 * Math.PI) / k, 1083.197e-9 * Math.SQRT2, 2e-12);
  near(1e3 * recoil, 65, 0.2);
  near(rate / (2 * Math.PI), 21.24e3, 10);
  // Head on, ħ²k²/2M is the recoil energy of one photon: h/(2Mλ²) in Hz.
  near(lattice("he4", { angle: 180 }).rate / (2 * Math.PI), 6.62607015e-34 / (2 * atoms.he4.mass * (1083.2057e-9) ** 2), 1);
  near(lattice("he3", { angle: 90 }).rate / lattice("he4", { angle: 90 }).rate, 4.002603254 / 3.016029322, 1e-9);
});

test("light: every set of strengths is whole, one line gives the textbook forms, and the units are right", () => {
  for (const [name, list] of Object.entries(spins)) near(list.reduce((a, b) => a + b), 1, 1e-12, name);
  for (const { lines } of Object.values(atoms)) near(lines.reduce((sum, [, , w]) => sum + w, 0), 1, 1e-4);
  // Close to one line the others hardly count: Ω = Γ²I/(4·I_sat·Δ) times its strength, and Ω·Γ/Δ photons a second.
  const it = light("he4", { power: Math.PI / 2, waist: 1, laser: 0.05, spin: "zeroAlong" }); // 1 mW/mm² at the centre
  near(it.intensity, 1000, 1e-9);
  const [gamma, delta] = [1.0216e7, 2 * Math.PI * 0.05e9];
  near(it.rabi / ((gamma ** 2 * 1000) / (3 * 4 * 1.67 * delta)), 1, 0.01);
  near(it.scatter / ((it.rabi * gamma) / delta), 1, 0.01);
  assert.equal(it.near[0], "D0");
  // Below the line it is red, and twice the power is twice the strength.
  assert.ok(light("he4", { power: 1, waist: 1, laser: -1, spin: "mean" }).rabi < 0);
  near(light("he3", { power: 2, waist: 1, laser: 2.3 }).rabi / light("he3", { power: 1, waist: 1, laser: 2.3 }).rabi, 2, 1e-12);
});

test("the duration is the full width at half maximum of Ω, for every shape", () => {
  for (const shape of ["gaussian", "sine"]) {
    const p = P({ shape, duration: 12 });
    const pulse = pulseOf(p);
    near(pulse.envelope(6 * scales(p).perMicrosecond) / pulse.envelope(0), 0.5, 1e-12, shape);
  }
  near(pulseOf(P({ shape: "square", duration: 12 })).end, 6 * scales(P()).perMicrosecond, 1e-12);
});

test("a cloud's velocities are weighed to 1, and give back its spread", () => {
  for (const [spread, duration] of [[2, 7], [30, 60], [0.1, 1]]) {
    const p = P({ spread, duration, detuning: 10 });
    const list = classes(p);
    const { miss, recoil } = scales(p);
    near(list.reduce((s, [, w]) => s + w, 0), 1, 1e-12);
    near(Math.sqrt(list.reduce((s, [q, w]) => s + w * (q - miss) ** 2, 0)) * recoil * 1e3, spread, 2e-3 * spread);
  }
});

test("the best mirror for a cloud, against figure 2(a) of Szigeti and others, New J. Phys. 14, 023009 (2012)", () => {
  // Read off the figure to about 0.005: [order, width in ħk, fidelity].
  for (const [order, width, share] of [[1, 0.2, 0.9], [1, 0.5, 0.655], [2, 0.1, 0.92], [2, 0.5, 0.56], [3, 0.2, 0.775], [4, 0.1, 0.915]]) {
    const { recoil } = scales(P());
    const p = { ...P({ order }), spread: 1e3 * recoil * width };
    near(bestMirror(p, { give: 0 }).value, share, 0.012, `order ${order}, ${width} ħk:`);
  }
});

test("Mirror and Beam splitter find what they say", () => {
  for (const given of [{}, { order: 2, duration: 20 }, { order: 3, duration: 8, spread: 3 }, { atom: "he3", shape: "sine" }, { shape: "square", duration: 15 }]) {
    const p = P(given);
    const mirror = solve(p);
    const most = (by) => transferred(p, { rabi: mirror.rabi * by });
    assert.ok(most(1) >= Math.max(most(0.98), most(1.02)) - 2e-4, JSON.stringify(given));
    const { rabi, reached } = solve(p, "splitter");
    assert.ok(reached && rabi < mirror.rabi);
    const { go, stay } = outcome(pulseOf(p, { rabi }), classes(p));
    near(go, stay, 5e-3, JSON.stringify(given));
  }
  // In a long weak pulse the area alone decides: π for a mirror and π/2 for a splitter.
  const long = P({ duration: 60, spread: 0 });
  for (const [goal, area] of [["mirror", Math.PI], ["splitter", Math.PI / 2]]) near(pulseOf(long, { rabi: solve(long, goal).rabi }).area, area, 0.03, goal);
});

test("a difference frequency δ moves the resonance by δ/2k, in the direction of the kick", () => {
  const p = P({ detuning: 40, duration: 20, rabi: 23.5 });
  const { profile } = run(bragg, p).frame;
  const best = profile.reduce((a, b) => (b[1] > a[1] ? b : a))[0];
  near(best, (1e3 * 2 * Math.PI * 40e3) / (2 * scales(p).k), 2);
});

test("nothing is left out: transfer in lobes beyond a gap, and loss into other orders far from the resonance", () => {
  const lobes = P({ order: 3, shape: "square", duration: 100, rabi: 359.0294, spread: 40 });
  const [pulse, list] = [pulseOf(lobes), classes(lobes, { wide: 3.5, fewest: 5 })];
  near(quick(pulse, list), list.reduce((sum, [q, w]) => sum + w * pulse.transfer(q), 0), 2e-3);
  const wide = P({ atom: "he3", angle: 129, order: 2, shape: "square", duration: 31.5, rabi: 2, spread: 15.5, detuning: -164 });
  let stay = 0;
  for (const [q, w] of classes(wide)) {
    const { orders, re, im } = pulseOf(wide).amplitudes(q);
    stay += w * (re[orders.indexOf(-2)] ** 2 + im[orders.indexOf(-2)] ** 2);
  }
  near(outcome(pulseOf(wide), classes(wide)).stay, stay, 2e-3);
  near(read(wide).stayed, stay, 2e-3);
});

test("a lattice far off resonance does nothing, and Mirror and Beam splitter look far enough to beat a detuning", () => {
  const far = P({ angle: 10, duration: 100, rabi: 100, detuning: 200, spread: 0 });
  near(pulseOf(far).transfer(scales(far).miss), 0, 1e-9);
  const p = P({ shape: "square", duration: 100, detuning: 20, spread: 0 });
  const by = (goal) => outcome(pulseOf(p, { rabi: solve(p, goal).rabi }), classes(p));
  assert.ok(by("mirror").go > 0.75);
  near(by("splitter").go, by("splitter").stay, 0.01);
});

test("a narrow resonance far from the middle is still resolved", () => {
  for (const given of [{ order: 4, duration: 100, rabi: 209.4056, spread: 0, detuning: 200 }, { duration: 100, rabi: 4.8, spread: 40 }, { order: 2, duration: 60, rabi: 45, detuning: -150 }]) {
    const { frame, params: p } = run(bragg, given);
    const { recoil, miss } = scales(p);
    const pulse = pulseOf(p);
    const wide = (2 * Math.PI) / (4 * p.order * p.duration * scales(p).perMicrosecond);
    const at = Array.from({ length: 2001 }, (_, i) => (3 * wide * (i - 1000)) / 1000);
    const go = at.map((q) => pulse.transfer(q));
    const top = go.indexOf(Math.max(...go));
    let [a, b] = [top, top];
    while (go[a] > go[top] / 2) a--;
    while (go[b] > go[top] / 2) b++;
    near(Math.max(...frame.profile.map(([, v]) => v)), go[top], 0.01, JSON.stringify(given));
    near(frame.accepts / (1e3 * recoil * (at[b] - at[a])), 1, 0.03, JSON.stringify(given));
    assert.ok(frame.profile.some(([v]) => Math.abs(v + 1e3 * recoil * miss) < 1e-9 || frame.profile.length === 101));
  }
});

test("the shares add up, the end is the sum over the cloud, and the map agrees with it", () => {
  for (const given of [{}, { order: 2, duration: 4, rabi: 230 }, { duration: 50, rabi: 9.4, spread: 5 }, { drive: "laser", atom: "he3", laser: -30 }]) {
    const it = run(bragg, given);
    const { frame, readings: r, params: p } = it;
    near(r.transferred + r.stayed + r.lost, 1, 1e-6);
    near(r.transferred, transferred(p), 1e-3);
    const { map } = frame;
    const [x, y] = [p.duration / map.long, frame.kHz / map.strong].map((s, i) => Math.min(Math.floor(s * [map.width, map.height][i]), [map.width, map.height][i] - 1));
    near(map.data[y * map.width + x] / 255, r.transferred, 0.05, JSON.stringify(given));
    for (const [, line] of frame.lines) assert.ok(line.every((v) => v >= -1e-12 && v <= 1 + 1e-9));
  }
});

test("broad clouds and long pulses: every number resolves the narrow resonance, and does not mistake a gap for the cloud", () => {
  for (const given of [{ duration: 100, rabi: 4.7, spread: 40 }, { duration: 74, rabi: 6.52, spread: 5.3 }, { duration: 60, rabi: 30, spread: 20, order: 2, detuning: 30 }]) {
    const it = run(bragg, given);
    const p = it.params;
    const pulse = pulseOf(p, { step: 0.05 });
    const list = classes(p, { fine: 8 });
    const share = list.reduce((sum, [q, w]) => sum + w * pulse.transfer(q), 0);
    const { frame: { map }, readings: r } = it;
    near(r.transferred, share, 2e-3, JSON.stringify(given));
    near(r.transferred + r.stayed + r.lost, 1, 1e-6);
    near(map.data[Math.floor((map.height * r.rabi) / map.strong) * map.width + Math.floor((map.width * p.duration) / map.long)] / 255, share, 0.03, `map ${JSON.stringify(given)}`);
    const { go, stay } = outcome(pulse, list);
    near(go, share, 2e-3);
    near(stay, r.stayed, 4e-3);
  }
});

test("light past the strongest lattice the page follows is held there, and it says so", () => {
  const p = P({ drive: "laser", power: 1000, waist: 0.2 });
  const it = run(bragg, p);
  near(it.readings.rabi, 1000, 1e-9);
  near(it.readings.transferred + it.readings.stayed + it.readings.lost, 1, 1e-6);
  assert.equal(it.readings.other, null);
  assert.match(bragg.tell(it.frame, p).story, /stronger lattice than this page follows/);
  // Mirror still turns the power down to where it belongs.
  const { power } = bragg.buttons[0].set(p);
  near(run(bragg, { ...p, power }).readings.rabi, solve(p).rabi, 0.1);
});

test("a short second-order pulse leaks, and shifts the phase between its ports; a long one does not", () => {
  const short = read({ order: 2, duration: 4, rabi: 230 });
  const long = read({ order: 2, duration: 40, rabi: 45, spread: 0 });
  assert.ok(short.lost > 0.1 && short.skew > 5, `${short.lost} ${short.skew}`);
  assert.ok(long.lost < 1e-4 && (long.skew === null || long.skew < 1), `${long.lost} ${long.skew}`);
});

test("one beam reaches both isotopes: the same light, by way of each one's lines and recoil", () => {
  const p = P({ drive: "laser", power: 14.6 });
  const four = read(p);
  const three = read({ ...p, atom: "he3", spread: 0 });
  near(four.other, three.transferred, 1e-6);
  assert.ok(four.photons > 0 && four.photons < 0.01);
});

// --- its controls ---------------------------------------------------------------------------------------------------------------------
const { place } = await import("../../demos/page.js");
parse('<body><section class="demo"></section></body>');
const section = document.querySelector(".demo");
const view = place(bragg, section);
settle([section]);
const typed = (name) => section.querySelectorAll("input").find((e) => e.dataset.exact === name);
const slider = (name) => section.querySelector(`[data-param="${name}"]`);
const press = async (text) => {
  section.querySelectorAll("button").find((e) => e.textContent === text).click();
  await view.settled();
};

test("a number can be typed, wrong ones are put right, and a slider by ratios follows", async () => {
  await pass(3);
  await view.settled();
  const field = typed("duration");
  field.value = "12.34";
  field.fire("change");
  await view.settled();
  assert.equal(view.params.duration, 12.34);
  near(Number(slider("duration").value), (1000 * Math.log(12.34)) / Math.log(100), 1);
  field.value = "900";
  field.fire("change");
  assert.deepEqual([view.params.duration, field.value], [100, "100"]);
  field.value = "";
  field.fire("change");
  assert.deepEqual([view.params.duration, field.value], [100, "100"]);
  slider("duration").value = "500";
  slider("duration").fire("input");
  assert.deepEqual([view.params.duration, field.value], [10, "10"]);
});

test("the laser's controls show only when it drives the lattice, and the buttons then set its power", async () => {
  const hidden = (name) => slider(name).parentElement.hidden;
  view.set(defaults(bragg));
  await view.settled();
  assert.deepEqual(["rabi", "power", "waist", "laser"].map(hidden), [false, true, true, true]);
  view.set({ drive: "laser", duration: 9 });
  await view.settled();
  assert.deepEqual(["rabi", "power", "waist", "laser"].map(hidden), [true, false, false, false]);
  const { waist, laser } = view.params;
  await press("Mirror");
  assert.ok(view.readings.transferred > 0.98);
  await press("Beam splitter");
  near(view.readings.transferred, view.readings.stayed, 0.01);
  assert.deepEqual([view.params.waist, view.params.laser, view.params.rabi], [waist, laser, defaults(bragg).rabi]);
});

test("Best mirror sets both, and a press on the map takes the pulse from there", async () => {
  view.set({ ...defaults(bragg), order: 2, spread: 5 });
  await press("Best mirror");
  const best = view.readings.transferred;
  view.set({ duration: view.params.duration * 1.6 });
  await press("Mirror");
  assert.ok(best > view.readings.transferred - 0.006);
  const canvas = section.querySelector("canvas");
  const { long, strong } = view.shown.frame.map;
  canvas.fire("pointerdown", { clientX: 0.8 * canvas.clientWidth, clientY: 0.6 * canvas.clientHeight, pointerId: 1 });
  canvas.fire("pointerup", { clientX: 0.8 * canvas.clientWidth, clientY: 0.6 * canvas.clientHeight, pointerId: 1 });
  await view.settled();
  assert.ok(view.params.duration <= long && view.params.rabi <= strong);
  canvas.fire("keydown", { key: "ArrowUp" });
  view.destroy();
});
